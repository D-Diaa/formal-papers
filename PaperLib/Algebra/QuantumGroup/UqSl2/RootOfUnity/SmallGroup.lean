/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.UqSl2.FrobeniusCenter
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Basic
public import TauCeti.Algebra.HopfAlgebra.Subalgebra
public import TauCeti.QuantumGroups.UqSl2.Hopf

import PaperLib.Algebra.QuantumGroup.UqSl2.Symmetry.Hopf
import TauCeti.QuantumGroups.QuantumInteger.Lucas
import TauCeti.QuantumGroups.UqSl2.ComulPow

/-!
# Lusztig's Small Quantum Group $\mathfrak{u}_q(\mathfrak{sl}_2)$ at Roots of Unity

This module constructs Lusztig's small (restricted) quantum group `SmallUqSl2 q ℓ` of dimension
`ℓ ^ 3`, establishes primitive-root sign, coproduct, counit, and antipode formulas on `ℓ`-th
generator powers, proves the Hopf subalgebra structure of `frobeniusCenter q ℓ` and the quotient
Hopf algebra structure of `SmallUqSl2 q ℓ` when `q ^ 2` is a primitive `ℓ`-th root of unity
(`2 ≤ ℓ`), and provides concrete parameter and dimension witnesses at `q = Complex.I` (`ℓ = 2`).

## Main declarations

* `TauCeti.UqSl2.smallIdeal`, `TauCeti.UqSl2.SmallUqSl2`, `TauCeti.UqSl2.isTwoSided_smallIdeal`,
  `TauCeti.UqSl2.smallPbwBasis`, `TauCeti.UqSl2.finiteDimensional_smallUqSl2`,
  `TauCeti.UqSl2.nontrivial_smallUqSl2`, `TauCeti.UqSl2.finrank_smallUqSl2`: small quantum group
  $\mathfrak{u}_q(\mathfrak{sl}_2)$ and its `ℓ ^ 3`-element PBW basis.
* `TauCeti.UqSl2.ne_zero_of_isPrimitiveRoot_sq`,
  `TauCeti.UqSl2.sub_inv_ne_zero_of_isPrimitiveRoot_sq`,
  `TauCeti.UqSl2.pow_two_mul_eq_one_of_isPrimitiveRoot_sq`,
  `TauCeti.UqSl2.neg_one_pow_mul_pow_mul_sub_one_of_isPrimitiveRoot_sq`,
  `TauCeti.UqSl2.neg_one_pow_mul_inv_pow_mul_sub_one_of_isPrimitiveRoot_sq`,
  `TauCeti.UqSl2.comul_e_pow_of_isPrimitiveRoot_sq`,
  `TauCeti.UqSl2.comul_f_pow_of_isPrimitiveRoot_sq`,
  `TauCeti.UqSl2.antipode_e_pow_of_isPrimitiveRoot_sq`,
  `TauCeti.UqSl2.antipode_f_pow_of_isPrimitiveRoot_sq`,
  `TauCeti.UqSl2.isHopfSubalgebra_frobeniusCenter`, `TauCeti.UqSl2.smallHopfIdeal`,
  `TauCeti.UqSl2.smallHopfAlgebra`: primitive-root Hopf identities, Frobenius Hopf subalgebra, and
  quotient Hopf algebra structure on `SmallUqSl2 q ℓ`.
* `TauCeti.UqSl2.finrank_smallUqSl2_I_two`: concrete small quantum group dimension witness at
  `q = Complex.I` (`ℓ = 2`).
-/

public noncomputable section

open scoped TensorProduct
open Module

namespace TauCeti.UqSl2

/-! ### 1. Small quantum group $\mathfrak{u}_q(\mathfrak{sl}_2)$, dimension $\ell^3$, and Hopf
structure -/

section SmallQuantumGroup

/-- The defining left ideal `I_ℓ(q) = Ideal.span {E^ℓ, F^ℓ, K^ℓ - 1}` of the small quantum group
in `UqSl2 q` (two-sided whenever `q - q⁻¹ ≠ 0` and `q ^ (2 * ℓ) = 1`; see `isTwoSided_smallIdeal`).
-/
def smallIdeal (q : ℂ) (ℓ : ℕ) : Ideal (UqSl2 q) :=
  Ideal.span {e q ^ ℓ, f q ^ ℓ, k q ^ ℓ - 1}

/-- Explicit unfolding of `smallIdeal` as the ideal spanned by `{E^ℓ, F^ℓ, K^ℓ - 1}`. -/
theorem smallIdeal_def (q : ℂ) (ℓ : ℕ) :
    smallIdeal q ℓ = Ideal.span {e q ^ ℓ, f q ^ ℓ, k q ^ ℓ - 1} := (rfl)

/-- The small (restricted) quantum group $\mathfrak{u}_q(\mathfrak{sl}_2) = U_q(\mathfrak{sl}_2) /
I_\ell(q)$ (a quotient `ℂ`-algebra whenever `(smallIdeal q ℓ).IsTwoSided`). -/
abbrev SmallUqSl2 (q : ℂ) (ℓ : ℕ) : Type :=
  UqSl2 q ⧸ smallIdeal q ℓ

variable {q : ℂ} {ℓ : ℕ}

/-- The generator `e q ^ ℓ` lies in `smallIdeal q ℓ`. -/
@[simp] theorem e_pow_mem_smallIdeal : e q ^ ℓ ∈ smallIdeal q ℓ := Ideal.subset_span (by simp)

/-- The generator `f q ^ ℓ` lies in `smallIdeal q ℓ`. -/
@[simp] theorem f_pow_mem_smallIdeal : f q ^ ℓ ∈ smallIdeal q ℓ := Ideal.subset_span (by simp)

/-- The generator `k q ^ ℓ - 1` lies in `smallIdeal q ℓ`. -/
@[simp] theorem k_pow_sub_one_mem_smallIdeal : k q ^ ℓ - 1 ∈ smallIdeal q ℓ :=
  Ideal.subset_span (by simp)

/-- When `q - q⁻¹ ≠ 0` and `q ^ (2 * ℓ) = 1`, `smallIdeal q ℓ` is a two-sided ideal of `UqSl2 q`. -/
theorem isTwoSided_smallIdeal (hq : q - q⁻¹ ≠ 0) (hqℓ : q ^ (2 * ℓ) = 1) :
    (smallIdeal q ℓ).IsTwoSided := by
  refine ⟨fun {x} b hx ↦ ?_⟩
  induction hx using Submodule.span_induction with
  | mem s hs =>
    have hsc : s ∈ Subalgebra.center ℂ (UqSl2 q) := by
      rcases hs with rfl | rfl | rfl
      exacts [(e_pow_mem_center_iff hq ℓ).mpr hqℓ, (f_pow_mem_center_iff hq ℓ).mpr hqℓ,
        sub_mem (k_pow_mem_center_of_pow_two_mul_eq_one hqℓ) (one_mem _)]
    rw [← Subalgebra.mem_center_iff.mp hsc b]
    exact Ideal.mul_mem_left _ b (Ideal.subset_span hs)
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ a hx

/-- Typeclass instance making `smallIdeal q ℓ` two-sided from `Fact`s. -/
instance instIsTwoSidedSmallIdeal [Fact (q - q⁻¹ ≠ 0)] [Fact (q ^ (2 * ℓ) = 1)] :
    (smallIdeal q ℓ).IsTwoSided := isTwoSided_smallIdeal Fact.out Fact.out

private def frobeniusAugAlgHom (hq : q - q⁻¹ ≠ 0) (hℓ : 1 ≤ ℓ) (hqℓ : q ^ (2 * ℓ) = 1) :
    frobeniusCenter q ℓ →ₐ[ℂ] ℂ :=
  (Algebra.TensorProduct.productMap (Polynomial.aeval (0 : ℂ))
    (Algebra.TensorProduct.productMap (laurentEval (R := ℂ) (1 : ℂˣ))
      (Polynomial.aeval (0 : ℂ)))).comp (frobeniusCenterAlgEquiv hq hℓ hqℓ).symm.toAlgHom

private lemma frobeniusAugAlgHom_generators (hq : q - q⁻¹ ≠ 0) (hℓ : 1 ≤ ℓ)
    (hqℓ : q ^ (2 * ℓ) = 1) :
    frobeniusAugAlgHom hq hℓ hqℓ ⟨e q ^ ℓ, e_pow_mem_frobeniusCenter⟩ = 0 ∧
      frobeniusAugAlgHom hq hℓ hqℓ ⟨f q ^ ℓ, f_pow_mem_frobeniusCenter⟩ = 0 ∧
      frobeniusAugAlgHom hq hℓ hqℓ ⟨k q ^ ℓ, k_pow_mem_frobeniusCenter⟩ = 1 ∧
      frobeniusAugAlgHom hq hℓ hqℓ ⟨kInv q ^ ℓ, kInv_pow_mem_frobeniusCenter⟩ = 1 := by
  have he : (⟨e q ^ ℓ, e_pow_mem_frobeniusCenter⟩ : frobeniusCenter q ℓ) =
      frobeniusCenterBasis hq hℓ hqℓ (0, 0, 1) := by simp [frobeniusCenterBasis_apply]
  have hf : (⟨f q ^ ℓ, f_pow_mem_frobeniusCenter⟩ : frobeniusCenter q ℓ) =
      frobeniusCenterBasis hq hℓ hqℓ (1, 0, 0) := by simp [frobeniusCenterBasis_apply]
  have hk : (⟨k q ^ ℓ, k_pow_mem_frobeniusCenter⟩ : frobeniusCenter q ℓ) =
      frobeniusCenterBasis hq hℓ hqℓ (0, 1, 0) := by simp [frobeniusCenterBasis_apply]
  have hkInv : (⟨kInv q ^ ℓ, kInv_pow_mem_frobeniusCenter⟩ : frobeniusCenter q ℓ) =
      frobeniusCenterBasis hq hℓ hqℓ (0, -1, 0) := by
    simp [frobeniusCenterBasis_apply, mul_neg, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [he, frobeniusAugAlgHom]; simp
  · rw [hf, frobeniusAugAlgHom]; simp
  · rw [hk, frobeniusAugAlgHom]; simp
  · rw [hkInv, frobeniusAugAlgHom]; simp

/-- **Restricted PBW `ℂ`-basis of the small quantum group `SmallUqSl2 q ℓ`.** When
`q - q⁻¹ ≠ 0`, `1 ≤ ℓ`, and `q ^ (2 * ℓ) = 1`, the residue classes of `F ^ i * K ^ j * E ^ r`
(`0 ≤ i, j, r < ℓ`) form a `ℂ`-basis of `SmallUqSl2 q ℓ`. -/
def smallPbwBasis (hq : q - q⁻¹ ≠ 0) (hℓ : 1 ≤ ℓ) (hqℓ : q ^ (2 * ℓ) = 1) :
    Basis (Fin ℓ × Fin ℓ × Fin ℓ) ℂ (SmallUqSl2 q ℓ) := by
  let : (smallIdeal q ℓ).IsTwoSided := isTwoSided_smallIdeal hq hqℓ
  let π : UqSl2 q →ₐ[ℂ] SmallUqSl2 q ℓ := Ideal.Quotient.mkₐ ℂ (smallIdeal q ℓ)
  let bM := frobeniusModuleBasis hq hℓ hqℓ
  obtain ⟨hεe, hεf, hεk, hεkInv⟩ := frobeniusAugAlgHom_generators hq hℓ hqℓ
  let vbar : Fin ℓ × Fin ℓ × Fin ℓ → SmallUqSl2 q ℓ :=
    fun p ↦ Submodule.Quotient.mk (f q ^ (p.1 : ℕ) * k q ^ (p.2.1 : ℕ) * e q ^ (p.2.2 : ℕ))
  let ρ : UqSl2 q →ₗ[ℂ] (Fin ℓ × Fin ℓ × Fin ℓ →₀ ℂ) :=
    (Finsupp.mapRange.linearMap (frobeniusAugAlgHom hq hℓ hqℓ).toLinearMap).comp
      (bM.repr.toLinearMap.restrictScalars ℂ)
  have hρ_smul (z : frobeniusCenter q ℓ) (u : UqSl2 q) :
      ρ (z • u) = frobeniusAugAlgHom hq hℓ hqℓ z • ρ u := by
    ext p
    simp only [ρ, LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_coe,
      bM.repr.map_smul, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, AlgHom.toLinearMap_apply, map_mul]
  have hker : (smallIdeal q ℓ).restrictScalars ℂ ≤ LinearMap.ker ρ := by
    let J : Ideal (UqSl2 q) :=
      { carrier := {x | ∀ u : UqSl2 q, ρ (u * x) = 0}
        zero_mem' := fun u ↦ by simp
        add_mem' := fun {x y} hx hy u ↦ by rw [mul_add, map_add, hx u, hy u, add_zero]
        smul_mem' := fun v {x} hx u ↦ by rw [smul_eq_mul, ← mul_assoc]; exact hx (u * v) }
    have hle : smallIdeal q ℓ ≤ J := by
      refine Ideal.span_le.mpr ?_
      rintro s (rfl | rfl | rfl) u
      · rw [Subalgebra.mem_center_iff.mp ((e_pow_mem_center_iff hq ℓ).mpr hqℓ) u]
        change ρ ((⟨e q ^ ℓ, e_pow_mem_frobeniusCenter⟩ : frobeniusCenter q ℓ) • u) = 0
        rw [hρ_smul, hεe, zero_smul]
      · rw [Subalgebra.mem_center_iff.mp ((f_pow_mem_center_iff hq ℓ).mpr hqℓ) u]
        change ρ ((⟨f q ^ ℓ, f_pow_mem_frobeniusCenter⟩ : frobeniusCenter q ℓ) • u) = 0
        rw [hρ_smul, hεf, zero_smul]
      · rw [Subalgebra.mem_center_iff.mp
          (sub_mem (k_pow_mem_center_of_pow_two_mul_eq_one hqℓ) (one_mem _)) u]
        change ρ (((⟨k q ^ ℓ, k_pow_mem_frobeniusCenter⟩ : frobeniusCenter q ℓ) - 1) • u) = 0
        rw [hρ_smul, map_sub, map_one, hεk, sub_self, zero_smul]
    exact fun x hx ↦ by simpa only [LinearMap.mem_ker, one_mul] using hle hx 1
  let ρbar : SmallUqSl2 q ℓ →ₗ[ℂ] (Fin ℓ × Fin ℓ × Fin ℓ →₀ ℂ) :=
    Submodule.liftQ ((smallIdeal q ℓ).restrictScalars ℂ) ρ hker
  have hρ_vbar (p : Fin ℓ × Fin ℓ × Fin ℓ) : ρbar (vbar p) = Finsupp.single p 1 := by
    have hv : f q ^ (p.1 : ℕ) * k q ^ (p.2.1 : ℕ) * e q ^ (p.2.2 : ℕ) = bM p :=
      (frobeniusModuleBasis_apply hq hℓ hqℓ p.1 p.2.1 p.2.2).symm
    change ρ (f q ^ (p.1 : ℕ) * k q ^ (p.2.1 : ℕ) * e q ^ (p.2.2 : ℕ)) = _
    simp [hv, ρ]
  refine Basis.mk (v := vbar) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro g hg p₀
    have h := congrArg (fun z ↦ ρbar z p₀) hg
    simp only [map_sum, map_smul, hρ_vbar, map_zero, Finsupp.finsetSum_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at h
    rw [Finset.sum_eq_single p₀] at h
    · simpa using h
    · exact fun _ _ hne ↦ by simp [hne]
    · simp
  · intro z _
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have hπZ : π.comp (frobeniusCenter q ℓ).val =
        (Algebra.ofId ℂ (SmallUqSl2 q ℓ)).comp (frobeniusAugAlgHom hq hℓ hqℓ) := by
      have hk1 : π (k q ^ ℓ) = 1 := sub_eq_zero.mp <| by
        rw [← map_one π, ← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr k_pow_sub_one_mem_smallIdeal
      refine frobeniusCenter_algHom_ext ?_ ?_ ?_ ?_
      · simp [hεe, π, Ideal.Quotient.eq_zero_iff_mem.mpr e_pow_mem_smallIdeal]
      · simp [hεf, π, Ideal.Quotient.eq_zero_iff_mem.mpr f_pow_mem_smallIdeal]
      · simp [hεk, hk1]
      · have hkInv1 : π (kInv q ^ ℓ) = 1 := by
          have hc : Commute (kInv q) (k q) := by simpa using (kUnit q).commute_inv_coe
          have hmul : π (kInv q ^ ℓ) * π (k q ^ ℓ) = 1 := by
            rw [← map_mul, ← hc.mul_pow, kInv_mul_k, one_pow, map_one]
          simpa [hk1] using hmul
        simp [hεkInv, hkInv1]
    have hπu : π u ∈ Submodule.span ℂ (Set.range vbar) := by
      have hu_sum := bM.sum_repr u
      rw [← hu_sum, map_sum]
      refine Submodule.sum_mem _ fun p _ ↦ ?_
      change π (((bM.repr u p : frobeniusCenter q ℓ) : UqSl2 q) * bM p) ∈ _
      rw [map_mul]
      have hz_eq := DFunLike.congr_fun hπZ (bM.repr u p)
      simp only [AlgHom.comp_apply, Subalgebra.coe_val, Algebra.ofId_apply,
        Algebra.algebraMap_eq_smul_one] at hz_eq
      rw [hz_eq, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨p, congrArg π (frobeniusModuleBasis_apply hq hℓ hqℓ p.1 p.2.1 p.2.2).symm⟩)
    exact hπu

/-- Evaluation of `smallPbwBasis` on index `(i, j, r)` gives the residue class of
`f q ^ (i : ℕ) * k q ^ (j : ℕ) * e q ^ (r : ℕ)` in `SmallUqSl2 q ℓ`. -/
@[simp, grind =] theorem smallPbwBasis_apply (hq : q - q⁻¹ ≠ 0) (hℓ : 1 ≤ ℓ)
    (hqℓ : q ^ (2 * ℓ) = 1) (i j r : Fin ℓ) :
    smallPbwBasis hq hℓ hqℓ (i, j, r) =
      Submodule.Quotient.mk (f q ^ (i : ℕ) * k q ^ (j : ℕ) * e q ^ (r : ℕ)) := by
  rw [smallPbwBasis, Basis.mk_apply]

/-- Under these root-of-unity hypotheses, `SmallUqSl2 q ℓ` is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_smallUqSl2 (hq : q - q⁻¹ ≠ 0) (hℓ : 1 ≤ ℓ)
    (hqℓ : q ^ (2 * ℓ) = 1) : FiniteDimensional ℂ (SmallUqSl2 q ℓ) :=
  Module.Finite.of_basis (smallPbwBasis hq hℓ hqℓ)

/-- Typeclass instance providing `FiniteDimensional ℂ (SmallUqSl2 q ℓ)` from `Fact`s. -/
instance instFiniteDimensionalSmallUqSl2 [Fact (q - q⁻¹ ≠ 0)] [Fact (1 ≤ ℓ)]
    [Fact (q ^ (2 * ℓ) = 1)] : FiniteDimensional ℂ (SmallUqSl2 q ℓ) :=
  finiteDimensional_smallUqSl2 Fact.out Fact.out Fact.out

/-- Under these root-of-unity hypotheses, `SmallUqSl2 q ℓ` is nontrivial. -/
theorem nontrivial_smallUqSl2 (hq : q - q⁻¹ ≠ 0) (hℓ : 1 ≤ ℓ)
    (hqℓ : q ^ (2 * ℓ) = 1) : Nontrivial (SmallUqSl2 q ℓ) :=
  ⟨⟨smallPbwBasis hq hℓ hqℓ (⟨0, hℓ⟩, ⟨0, hℓ⟩, ⟨0, hℓ⟩), 0,
    (smallPbwBasis hq hℓ hqℓ).ne_zero _⟩⟩

/-- **Dimension of the small quantum group.** When `q - q⁻¹ ≠ 0`, `1 ≤ ℓ`, and `q ^ (2 * ℓ) = 1`,
the complex dimension of `SmallUqSl2 q ℓ` is `ℓ ^ 3`. -/
theorem finrank_smallUqSl2 (hq : q - q⁻¹ ≠ 0) (hℓ : 1 ≤ ℓ) (hqℓ : q ^ (2 * ℓ) = 1) :
    finrank ℂ (SmallUqSl2 q ℓ) = ℓ ^ 3 := by
  rw [finrank_eq_card_basis (smallPbwBasis hq hℓ hqℓ)]
  simp only [Fintype.card_prod, Fintype.card_fin]; ring

/-! #### Primitive roots of unity and Hopf algebra structure -/

/-- If `q ^ 2` is a primitive `ℓ`-th root of unity with `1 ≤ ℓ`, then `q ≠ 0`. -/
theorem ne_zero_of_isPrimitiveRoot_sq (hq : IsPrimitiveRoot (q ^ 2) ℓ) (hℓ : 1 ≤ ℓ) :
    q ≠ 0 :=
  right_ne_zero_of_mul (by simpa only [sq] using hq.ne_zero (by omega))

/-- If `q ^ 2` is a primitive `ℓ`-th root of unity with `2 ≤ ℓ`, then `q - q⁻¹ ≠ 0`. -/
theorem sub_inv_ne_zero_of_isPrimitiveRoot_sq (hq : IsPrimitiveRoot (q ^ 2) ℓ) (hℓ : 2 ≤ ℓ) :
    q - q⁻¹ ≠ 0 := by
  have hq0 : q ≠ 0 := ne_zero_of_isPrimitiveRoot_sq hq (by omega)
  refine fun hsub ↦ hq.ne_one (by omega) ?_
  rw [sq, ← mul_inv_cancel₀ hq0]
  exact congrArg (q * ·) (sub_eq_zero.mp hsub)

/-- If `q ^ 2` is a primitive `ℓ`-th root of unity, then `q ^ (2 * ℓ) = 1`. -/
theorem pow_two_mul_eq_one_of_isPrimitiveRoot_sq (hq : IsPrimitiveRoot (q ^ 2) ℓ) :
    q ^ (2 * ℓ) = 1 := by rw [pow_mul]; exact hq.pow_eq_one

/-- **Root-of-unity antipode sign identity.** If `q ^ 2` is a primitive `ℓ`-th root of unity with
`1 ≤ ℓ`, then `(-1) ^ ℓ * q ^ (ℓ * (ℓ - 1)) = -1`. -/
theorem neg_one_pow_mul_pow_mul_sub_one_of_isPrimitiveRoot_sq (hq : IsPrimitiveRoot (q ^ 2) ℓ)
    (hℓ : 1 ≤ ℓ) : (-1 : ℂ) ^ ℓ * q ^ (ℓ * (ℓ - 1)) = -1 := by
  rcases Nat.even_or_odd' ℓ with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    have hsign : (-1 : ℂ) ^ (2 * m) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    have hsq : ((q ^ 2) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm m 2, hq.pow_eq_one]
    have hne1 : (q ^ 2) ^ m ≠ 1 := fun h1 ↦ by
      have hdvd := Nat.le_of_dvd hm (hq.dvd_of_pow_eq_one m h1); omega
    have hqm : (q ^ 2) ^ m = -1 := (sq_eq_one_iff.mp hsq).resolve_left hne1
    have hsub : 2 * m - 1 = 2 * (m - 1) + 1 := by omega
    rw [hsign, one_mul, hsub, pow_mul q (2 * m), pow_mul q 2 m, hqm, pow_add, pow_mul,
      neg_one_sq, one_pow, one_mul, pow_one]
  · have hsign : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
    have hexp : (2 * m + 1) * (2 * m + 1 - 1) = 2 * (2 * m + 1) * m := by
      rw [Nat.add_sub_cancel]; ring
    rw [hsign, hexp, pow_mul, pow_mul, hq.pow_eq_one, one_pow, mul_one]

/-- Inverse-parameter companion sign identity: `(-1) ^ ℓ * (q⁻¹) ^ (ℓ * (ℓ - 1)) = -1`. -/
theorem neg_one_pow_mul_inv_pow_mul_sub_one_of_isPrimitiveRoot_sq (hq : IsPrimitiveRoot (q ^ 2) ℓ)
    (hℓ : 1 ≤ ℓ) : (-1 : ℂ) ^ ℓ * (q⁻¹) ^ (ℓ * (ℓ - 1)) = -1 :=
  neg_one_pow_mul_pow_mul_sub_one_of_isPrimitiveRoot_sq (inv_pow q 2 ▸ hq.inv) hℓ

/-- Typeclass instance making `smallIdeal q ℓ` two-sided from primitive-root `Fact`s. -/
instance instIsTwoSidedSmallIdealOfPrimitiveRoot [Fact (IsPrimitiveRoot (q ^ 2) ℓ)]
    [Fact (2 ≤ ℓ)] : (smallIdeal q ℓ).IsTwoSided :=
  isTwoSided_smallIdeal
    (sub_inv_ne_zero_of_isPrimitiveRoot_sq (Fact.out : IsPrimitiveRoot (q ^ 2) ℓ) Fact.out)
    (pow_two_mul_eq_one_of_isPrimitiveRoot_sq (Fact.out : IsPrimitiveRoot (q ^ 2) ℓ))

section HopfOperations

variable [Fact (q ≠ 0)]

/-- At a primitive `ℓ`-th root of unity (`1 ≤ ℓ`), `Δ(E^ℓ) = E^ℓ ⊗ 1 + K^ℓ ⊗ E^ℓ`. -/
theorem comul_e_pow_of_isPrimitiveRoot_sq (hq : IsPrimitiveRoot (q ^ 2) ℓ) (hℓ : 1 ≤ ℓ) :
    Coalgebra.comul (R := ℂ) (e q ^ ℓ) =
      (e q ^ ℓ) ⊗ₜ[ℂ] 1 + (k q ^ ℓ) ⊗ₜ[ℂ] (e q ^ ℓ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  rw [comul_e_pow, Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid : ∑ i ∈ Finset.range m,
      (q ^ ((i + 1) * (m + 1 - (i + 1))) * quantumBinomial q (m + 1) (i + 1)) •
        ((e q ^ (i + 1) * k q ^ (m + 1 - (i + 1))) ⊗ₜ[ℂ] (e q ^ (m + 1 - (i + 1)))) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_lt : i < m := Finset.mem_range.mp hi
    have hndvd : ¬ (m + 1 ∣ i + 1) := fun hd ↦ by
      have hle_dvd := Nat.le_of_dvd (Nat.succ_pos i) hd; omega
    rw [quantumBinomial_eq_zero_of_dvd_of_not_dvd hq dvd_rfl hndvd, mul_zero, zero_smul]
  rw [hmid, zero_add]; simp [add_comm]

/-- At a primitive `ℓ`-th root of unity (`1 ≤ ℓ`), `Δ(F^ℓ) = F^ℓ ⊗ K⁻¹^ℓ + 1 ⊗ F^ℓ`. -/
theorem comul_f_pow_of_isPrimitiveRoot_sq (hq : IsPrimitiveRoot (q ^ 2) ℓ) (hℓ : 1 ≤ ℓ) :
    Coalgebra.comul (R := ℂ) (f q ^ ℓ) =
      (f q ^ ℓ) ⊗ₜ[ℂ] (kInv q ^ ℓ) + 1 ⊗ₜ[ℂ] (f q ^ ℓ) := by
  have hf : f q ^ ℓ = chevalley q (e q ^ ℓ) := by rw [map_pow, chevalley_e]
  rw [hf, comul_chevalley, comul_e_pow_of_isPrimitiveRoot_sq hq hℓ]
  simp only [map_add, TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply, map_one, map_pow,
    chevalley_e, chevalley_k, TensorProduct.comm_tmul, add_comm]

/-- `K ^ r` is group-like: `Δ(K^r) = K^r ⊗ K^r`. -/
@[grind =] theorem comul_k_pow (r : ℕ) :
    Coalgebra.comul (R := ℂ) (k q ^ r) = (k q ^ r) ⊗ₜ[ℂ] (k q ^ r) := by
  rw [Bialgebra.comul_pow, comul_k, Algebra.TensorProduct.tmul_pow]

/-- `K⁻¹ ^ r` is group-like: `Δ(K⁻¹^r) = K⁻¹^r ⊗ K⁻¹^r`. -/
@[grind =] theorem comul_kInv_pow (r : ℕ) :
    Coalgebra.comul (R := ℂ) (kInv q ^ r) = (kInv q ^ r) ⊗ₜ[ℂ] (kInv q ^ r) := by
  rw [Bialgebra.comul_pow, comul_kInv, Algebra.TensorProduct.tmul_pow]

/-- For `1 ≤ r`, the counit vanishes on `E ^ r`. -/
theorem counit_e_pow {r : ℕ} (hr : 1 ≤ r) : Coalgebra.counit (R := ℂ) (e q ^ r) = 0 := by
  rw [Bialgebra.counit_pow, counit_e, zero_pow (by omega)]

/-- For `1 ≤ r`, the counit vanishes on `F ^ r`. -/
theorem counit_f_pow {r : ℕ} (hr : 1 ≤ r) : Coalgebra.counit (R := ℂ) (f q ^ r) = 0 := by
  rw [Bialgebra.counit_pow, counit_f, zero_pow (by omega)]

/-- The counit maps `K ^ r` to `1`. -/
@[grind =] theorem counit_k_pow (r : ℕ) : Coalgebra.counit (R := ℂ) (k q ^ r) = 1 := by
  rw [Bialgebra.counit_pow, counit_k, one_pow]

/-- The counit maps `K⁻¹ ^ r` to `1`. -/
@[grind =] theorem counit_kInv_pow (r : ℕ) :
    Coalgebra.counit (R := ℂ) (kInv q ^ r) = 1 := by
  rw [Bialgebra.counit_pow, counit_kInv, one_pow]

/-- At a primitive `ℓ`-th root of unity (`1 ≤ ℓ`), `S(E^ℓ) = -(K⁻¹^ℓ * E^ℓ)`. -/
theorem antipode_e_pow_of_isPrimitiveRoot_sq (hq : IsPrimitiveRoot (q ^ 2) ℓ) (hℓ : 1 ≤ ℓ) :
    HopfAlgebra.antipode ℂ (e q ^ ℓ) = -(kInv q ^ ℓ * e q ^ ℓ) := by
  rw [antipode_e_pow, neg_one_pow_mul_pow_mul_sub_one_of_isPrimitiveRoot_sq hq hℓ, neg_one_smul]

/-- At a primitive `ℓ`-th root of unity (`1 ≤ ℓ`), `S(F^ℓ) = -(F^ℓ * K^ℓ)`. -/
theorem antipode_f_pow_of_isPrimitiveRoot_sq (hq : IsPrimitiveRoot (q ^ 2) ℓ) (hℓ : 1 ≤ ℓ) :
    HopfAlgebra.antipode ℂ (f q ^ ℓ) = -(f q ^ ℓ * k q ^ ℓ) := by
  rw [antipode_f_pow, neg_one_pow_mul_inv_pow_mul_sub_one_of_isPrimitiveRoot_sq hq hℓ,
    neg_one_smul]

/-- The antipode maps `K ^ r` to `K⁻¹ ^ r`. -/
@[simp, grind =] theorem antipode_k_pow (r : ℕ) :
    HopfAlgebra.antipode ℂ (k q ^ r) = kInv q ^ r := by
  rw [← kUnit_zpow_natCast, antipode_kUnit_zpow, kUnit_zpow_neg_natCast]

/-- The antipode maps `K⁻¹ ^ r` to `K ^ r`. -/
@[simp, grind =] theorem antipode_kInv_pow (r : ℕ) :
    HopfAlgebra.antipode ℂ (kInv q ^ r) = k q ^ r := by
  rw [← kUnit_zpow_neg_natCast, antipode_kUnit_zpow, neg_neg, kUnit_zpow_natCast]

/-- **Hopf subalgebra structure of the Frobenius subalgebra.** When `q ^ 2` is a primitive `ℓ`-th
root of unity with `1 ≤ ℓ`, `frobeniusCenter q ℓ` is a Hopf subalgebra of `UqSl2 q`. -/
theorem isHopfSubalgebra_frobeniusCenter (hq : IsPrimitiveRoot (q ^ 2) ℓ) (hℓ : 1 ≤ ℓ) :
    (frobeniusCenter q ℓ).IsHopfSubalgebra where
  comul_mem := by
    let A := frobeniusCenter q ℓ
    let ι2 : A ⊗[ℂ] A →ₐ[ℂ] UqSl2 q ⊗[ℂ] UqSl2 q := Algebra.TensorProduct.map A.val A.val
    have hle : A ≤ ι2.range.comap (Bialgebra.comulAlgHom ℂ (UqSl2 q)) :=
      frobeniusCenter_le
        ⟨⟨e q ^ ℓ, e_pow_mem_frobeniusCenter⟩ ⊗ₜ 1 +
            ⟨k q ^ ℓ, k_pow_mem_frobeniusCenter⟩ ⊗ₜ ⟨e q ^ ℓ, e_pow_mem_frobeniusCenter⟩,
          by simp [ι2, comul_e_pow_of_isPrimitiveRoot_sq hq hℓ]⟩
        ⟨⟨f q ^ ℓ, f_pow_mem_frobeniusCenter⟩ ⊗ₜ ⟨kInv q ^ ℓ, kInv_pow_mem_frobeniusCenter⟩
            + 1 ⊗ₜ ⟨f q ^ ℓ, f_pow_mem_frobeniusCenter⟩,
          by simp [ι2, comul_f_pow_of_isPrimitiveRoot_sq hq hℓ]⟩
        ⟨⟨k q ^ ℓ, k_pow_mem_frobeniusCenter⟩ ⊗ₜ ⟨k q ^ ℓ, k_pow_mem_frobeniusCenter⟩,
          by simp [ι2]⟩
        ⟨⟨kInv q ^ ℓ, kInv_pow_mem_frobeniusCenter⟩ ⊗ₜ
            ⟨kInv q ^ ℓ, kInv_pow_mem_frobeniusCenter⟩, by simp [ι2]⟩
    exact fun x hx ↦ let ⟨w, hw⟩ := hle hx; ⟨w, hw⟩
  antipode_mem := fun x hx ↦ by
    induction hx using frobeniusCenter_induction with
    | he =>
      rw [antipode_e_pow_of_isPrimitiveRoot_sq hq hℓ]
      exact neg_mem (mul_mem kInv_pow_mem_frobeniusCenter e_pow_mem_frobeniusCenter)
    | hf =>
      rw [antipode_f_pow_of_isPrimitiveRoot_sq hq hℓ]
      exact neg_mem (mul_mem f_pow_mem_frobeniusCenter k_pow_mem_frobeniusCenter)
    | hk => rw [antipode_k_pow]; exact kInv_pow_mem_frobeniusCenter
    | hkInv => rw [antipode_kInv_pow]; exact k_pow_mem_frobeniusCenter
    | algebraMap c =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one]
      exact Subalgebra.smul_mem _ (one_mem _) c
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul a b _ _ ha hb => rw [HopfAlgebra.antipode_mul_antidistrib]; exact mul_mem hb ha

/-- **Hopf ideal structure of `smallIdeal q ℓ`.** When `q ^ 2` is a primitive `ℓ`-th root of unity
with `2 ≤ ℓ`, `smallIdeal q ℓ = ⟨E^ℓ, F^ℓ, K^ℓ - 1⟩` is a Hopf ideal of `UqSl2 q`. -/
def smallHopfIdeal (hq : IsPrimitiveRoot (q ^ 2) ℓ) (hℓ : 2 ≤ ℓ) :
    HopfIdeal ℂ (UqSl2 q) :=
  let : (Ideal.span ({e q ^ ℓ, f q ^ ℓ, k q ^ ℓ - 1} : Set (UqSl2 q))).IsTwoSided :=
    isTwoSided_smallIdeal
      (sub_inv_ne_zero_of_isPrimitiveRoot_sq hq hℓ) (pow_two_mul_eq_one_of_isPrimitiveRoot_sq hq)
  HopfIdeal.ofSpan (R := ℂ) (H := UqSl2 q) {e q ^ ℓ, f q ^ ℓ, k q ^ ℓ - 1}
    (fun s hs ↦ by
      rcases hs with rfl | rfl | rfl
      · rw [comul_e_pow_of_isPrimitiveRoot_sq hq (by omega)]
        exact add_mem
          (Ideal.mem_sup_left
            (Ideal.tmul_mem_leftTensorIdeal ℂ (UqSl2 q) e_pow_mem_smallIdeal 1))
          (Ideal.mem_sup_right
            (Ideal.tmul_mem_rightTensorIdeal ℂ (UqSl2 q) (k q ^ ℓ) e_pow_mem_smallIdeal))
      · rw [comul_f_pow_of_isPrimitiveRoot_sq hq (by omega)]
        exact add_mem
          (Ideal.mem_sup_left
            (Ideal.tmul_mem_leftTensorIdeal ℂ (UqSl2 q) f_pow_mem_smallIdeal (kInv q ^ ℓ)))
          (Ideal.mem_sup_right
            (Ideal.tmul_mem_rightTensorIdeal ℂ (UqSl2 q) 1 f_pow_mem_smallIdeal))
      · have hdecomp : Coalgebra.comul (R := ℂ) (k q ^ ℓ - 1) =
            (k q ^ ℓ - 1) ⊗ₜ[ℂ] (k q ^ ℓ) + 1 ⊗ₜ[ℂ] (k q ^ ℓ - 1) := by
          rw [map_sub, comul_k_pow, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
            TensorProduct.sub_tmul, TensorProduct.tmul_sub, sub_add_sub_cancel]
        rw [hdecomp]
        exact add_mem
          (Ideal.mem_sup_left
            (Ideal.tmul_mem_leftTensorIdeal ℂ (UqSl2 q) k_pow_sub_one_mem_smallIdeal (k q ^ ℓ)))
          (Ideal.mem_sup_right
            (Ideal.tmul_mem_rightTensorIdeal ℂ (UqSl2 q) 1 k_pow_sub_one_mem_smallIdeal)))
    (fun s hs ↦ by
      rcases hs with rfl | rfl | rfl
      exacts [counit_e_pow (by omega), counit_f_pow (by omega),
        by rw [map_sub, counit_k_pow, Bialgebra.counit_one, sub_self]])
    (fun s hs ↦ by
      rcases hs with rfl | rfl | rfl
      · rw [antipode_e_pow_of_isPrimitiveRoot_sq hq (by omega), ← neg_mul]
        exact Ideal.mul_mem_left _ _ e_pow_mem_smallIdeal
      · rw [antipode_f_pow_of_isPrimitiveRoot_sq hq (by omega), ← neg_mul]
        exact Ideal.mul_mem_right (k q ^ ℓ) _ (neg_mem f_pow_mem_smallIdeal)
      · have hc : Commute (kInv q) (k q) := by simpa using (kUnit q).commute_inv_coe
        have hkInv : HopfAlgebra.antipode ℂ (k q ^ ℓ - 1) = (-kInv q ^ ℓ) * (k q ^ ℓ - 1) := by
          rw [map_sub, antipode_k_pow, HopfAlgebra.antipode_one, mul_sub, neg_mul, ← hc.mul_pow,
            kInv_mul_k, one_pow, mul_one]; abel
        exact hkInv ▸ Ideal.mul_mem_left _ _ k_pow_sub_one_mem_smallIdeal)

/-- The underlying ideal of `smallHopfIdeal hq hℓ` is `smallIdeal q ℓ`. -/
@[simp, grind =] theorem smallHopfIdeal_toIdeal (hq : IsPrimitiveRoot (q ^ 2) ℓ) (hℓ : 2 ≤ ℓ) :
    (smallHopfIdeal hq hℓ).toIdeal = smallIdeal q ℓ :=
  HopfIdeal.ofSpan_toIdeal (hS := _) ..

/-- Typeclass instance making `smallIdeal q ℓ` a Mathlib `IsHopfIdeal ℂ` from `Fact`s. -/
instance instIsHopfIdealSmallIdeal [Fact (IsPrimitiveRoot (q ^ 2) ℓ)] [Fact (2 ≤ ℓ)] :
    (smallIdeal q ℓ).IsHopfIdeal ℂ :=
  smallHopfIdeal_toIdeal (Fact.out : IsPrimitiveRoot (q ^ 2) ℓ) (Fact.out : 2 ≤ ℓ) ▸
    HopfIdeal.instIsHopfIdeal
      (smallHopfIdeal (Fact.out : IsPrimitiveRoot (q ^ 2) ℓ) (Fact.out : 2 ≤ ℓ))

/-- **Hopf algebra structure on `SmallUqSl2 q ℓ`** when `q ^ 2` is a primitive `ℓ`-th root of unity
with `2 ≤ ℓ`. -/
@[instance_reducible]
def smallHopfAlgebra [(smallIdeal q ℓ).IsTwoSided] (hq : IsPrimitiveRoot (q ^ 2) ℓ)
    (hℓ : 2 ≤ ℓ) : HopfAlgebra ℂ (SmallUqSl2 q ℓ) :=
  let : (smallIdeal q ℓ).IsHopfIdeal ℂ :=
    smallHopfIdeal_toIdeal hq hℓ ▸ HopfIdeal.instIsHopfIdeal (smallHopfIdeal hq hℓ)
  inferInstance

end HopfOperations

end SmallQuantumGroup

/-! ### 2. Concrete small quantum group dimension witness at $q = i$, $\ell = 2$ -/

section Witnesses

/-- Concrete small quantum group dimension witness:
$\dim_{\mathbb{C}} \mathfrak{u}_i(\mathfrak{sl}_2) = 8$. -/
theorem finrank_smallUqSl2_I_two : finrank ℂ (SmallUqSl2 Complex.I 2) = 8 := by
  have hI : IsPrimitiveRoot (Complex.I ^ 2) 2 := by
    simpa using IsPrimitiveRoot.neg_one (R := ℂ) 0 (by norm_num)
  exact finrank_smallUqSl2 (sub_inv_ne_zero_of_isPrimitiveRoot_sq hI le_rfl)
    (by decide) (pow_two_mul_eq_one_of_isPrimitiveRoot_sq hI)

end Witnesses

end TauCeti.UqSl2
