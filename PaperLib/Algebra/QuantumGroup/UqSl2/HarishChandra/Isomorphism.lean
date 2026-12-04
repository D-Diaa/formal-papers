/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.UqSl2.HarishChandra.Projection
public import TauCeti.QuantumGroups.UqSl2.Verma.Basic

import TauCeti.QuantumGroups.UqSl2.Center

/-!
# Multiplicativity, Verma Eigenvalues, and the Quantum Harish-Chandra Isomorphism for `U_q(sl₂)`

This module establishes the multiplicativity of the quantum Harish-Chandra projection `π_HC` and
its `q⁻¹`-shifted counterpart `ψ_HC` on the weight-zero subalgebra `U_q(sl₂)₀`, identifies their
algebra-homomorphism kernels, derives the highest-weight and Verma central-character eigenvalue
formulas, and proves the generic quantum Harish-Chandra algebra isomorphism
`Subalgebra.center ℂ (UqSl2 q) ≃ₐ[ℂ] weylInvariantSubalgebra`. All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.UqSl2.harishChandraWeightZeroAlgHom`,
  `PaperLib.UqSl2.shiftedHarishChandraWeightZeroAlgHom`: restrictions of `π_HC` and `ψ_HC` to the
  weight-zero subalgebra `weightZeroSubalgebra q` as `ℂ`-algebra homomorphisms at generic `q`.
* `PaperLib.UqSl2.harishChandraCenterAlgHom`: restriction of `π_HC` to the center
  `Subalgebra.center ℂ (UqSl2 q)` as a `ℂ`-algebra homomorphism.
* `PaperLib.UqSl2.harishChandraEquiv`: the shifted quantum Harish-Chandra `ℂ`-algebra isomorphism
  `Subalgebra.center ℂ (UqSl2 q) ≃ₐ[ℂ] weylInvariantSubalgebra` at generic `q`.

## Main results

* `PaperLib.UqSl2.harishChandraProj_mul_of_mem_weightZeroSubalgebra`: multiplicativity of `π_HC`
  on `weightZeroSubalgebra q` at generic parameters.
* `PaperLib.UqSl2.ker_harishChandraWeightZeroAlgHom`,
  `PaperLib.UqSl2.mem_ker_harishChandraWeightZeroAlgHom_iff`,
  `PaperLib.UqSl2.ker_shiftedHarishChandraWeightZeroAlgHom`: kernel characterizations of the
  weight-zero Harish-Chandra algebra homomorphisms.
* `PaperLib.UqSl2.smul_of_mem_weightZeroSubalgebra_of_e_smul_eq_zero`,
  `PaperLib.UqSl2.verma_smul_eq_harishChandraProj_of_mem_center`: highest-weight eigenvalue formula
  on `weightZeroSubalgebra q` and Verma central-character eigenvalue formula.
* `PaperLib.UqSl2.harishChandraCenterAlgHom_injective`,
  `PaperLib.UqSl2.harishChandraEquiv_symm_T_add_T_neg`,
  `PaperLib.UqSl2.harishChandraEquiv_two_casimir_ne_zero`: injectivity of the unshifted center
  homomorphism, explicit inverse value on `T + T⁻¹`, and concrete nonvanishing at `q = 2`.

## References

* J. C. Jantzen, *Lectures on Quantum Groups* (1995), Graduate Studies in Mathematics, American
  Mathematical Society, doi:10.1090/gsm/006.
* C. Kassel, *Quantum Groups* (1995), Graduate Texts in Mathematics, Springer-Verlag, New York,
  doi:10.1007/978-1-4612-0783-2.
* M. Rosso, *Finite dimensional representations of the quantum analog of the enveloping algebra of
  a complex simple Lie algebra*, Communications in Mathematical Physics (1988),
  doi:10.1007/bf01218386.
* T. Tanisaki, *Killing forms, Harish-Chandra isomorphisms, and universal R-matrices for quantum
  algebras*, International Journal of Modern Physics A (1992), doi:10.1142/s0217751x92004117.

## Tags

quantum group, Uq(sl2), Harish-Chandra homomorphism, Harish-Chandra isomorphism, center,
Verma module
-/

public noncomputable section

namespace PaperLib.UqSl2

open LaurentPolynomial TauCeti TauCeti.UqSl2

/-! ### Multiplicativity, Verma eigenvalues, and the quantum Harish-Chandra isomorphism -/

section HarishChandraIso

variable {q : ℂ} [Fact (q ≠ 0)]

/-- At a generic quantum parameter `q`, every weight-zero element `u ∈ weightZeroSubalgebra q`
differs from `laurentEval (kUnit q) (harishChandraProj q u)` by an element lying in both
`F U_q(sl₂)` and `U_q(sl₂) E`. -/
private theorem sub_laurentEval_harishChandraProj_mem (hq : IsGenericQuantumParameter q)
    {u : UqSl2 q} (hu : u ∈ weightZeroSubalgebra q) :
    u - laurentEval (kUnit q) (harishChandraProj q u) ∈
      LinearMap.range (LinearMap.mulLeft ℂ (f q)) ⊓
        LinearMap.range (LinearMap.mulRight ℂ (e q)) := by
  have hsupp := (mem_weightZeroSubalgebra_iff_pbwBasis hq).mp hu
  have hsum := (pbwBasis q).linearCombination_repr u
  have hu_eq : u = ∑ i ∈ ((pbwBasis q).repr u).support,
      ((pbwBasis q).repr u i) • pbwBasis q i := by
    conv_lhs => rw [← hsum]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
  have hexp : u - laurentEval (kUnit q) (harishChandraProj q u) =
      ∑ i ∈ ((pbwBasis q).repr u).support,
        ((pbwBasis q).repr u i) •
          (pbwBasis q i - laurentEval (kUnit q) (harishChandraProj q (pbwBasis q i))) := by
    have hproj_eq : laurentEval (kUnit q) (harishChandraProj q u) =
        ∑ i ∈ ((pbwBasis q).repr u).support,
          ((pbwBasis q).repr u i) •
            laurentEval (kUnit q) (harishChandraProj q (pbwBasis q i)) := by
      conv_lhs => rw [hu_eq, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul]
    rw [hproj_eq]
    conv_lhs => enter [1]; rw [hu_eq]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
  rw [hexp]
  refine Submodule.sum_mem _ fun ⟨a, b, c⟩ hi ↦ ?_
  have hac : a = c := hsupp (a, b, c) hi
  subst hac
  rcases a with _ | n
  · simp
  · have hproj0 : harishChandraProj q (pbwBasis q (n + 1, b, n + 1)) = 0 := by
      simp only [harishChandraProj_pbwBasis, Nat.add_one_ne_zero, false_and, ↓reduceIte]
    refine Submodule.smul_mem _ _ ⟨?_, ?_⟩
    · rw [hproj0, map_zero, sub_zero]
      exact ⟨pbwBasis q (n, b, n + 1), f_mul_pbwBasis n b (n + 1)⟩
    · rw [hproj0, map_zero, sub_zero]
      refine ⟨pbwBasis q (n + 1, b, n), ?_⟩
      simp [pbwBasis_apply, pow_succ, mul_assoc]

/-- At a generic quantum parameter `q`, `harishChandraProj q` is multiplicative on elements of
`weightZeroSubalgebra q`. -/
theorem harishChandraProj_mul_of_mem_weightZeroSubalgebra
    (hq : IsGenericQuantumParameter q) {x y : UqSl2 q}
    (hx : x ∈ weightZeroSubalgebra q) (hy : y ∈ weightZeroSubalgebra q) :
    harishChandraProj q (x * y) = harishChandraProj q x * harishChandraProj q y := by
  obtain ⟨⟨xf, hxf⟩, -⟩ := sub_laurentEval_harishChandraProj_mem hq hx
  obtain ⟨-, ⟨ye, hye⟩⟩ := sub_laurentEval_harishChandraProj_mem hq hy
  simp only [LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at hxf hye
  set rx := laurentEval (kUnit q) (harishChandraProj q x)
  set ry := laurentEval (kUnit q) (harishChandraProj q y)
  have hx_eq : x = rx + f q * xf := eq_add_of_sub_eq' hxf.symm
  have hy_eq : y = ry + ye * e q := eq_add_of_sub_eq' hye.symm
  have hprod : x * y = rx * ry + (rx * ye) * e q + f q * (xf * ry) + f q * (xf * (y - ry)) := by
    conv_lhs =>
      rw [hx_eq, add_mul]
      enter [1, 2]
      rw [hy_eq]
    have hy_split : y = ry + (y - ry) := (add_sub_cancel ry y).symm
    conv_lhs =>
      enter [2, 2]
      rw [hy_split]
    simp only [mul_add, mul_assoc]
    abel
  rw [hprod, map_add, map_add, map_add, harishChandraProj_mul_e, harishChandraProj_f_mul,
    harishChandraProj_f_mul, add_zero, add_zero, add_zero]
  rw [← map_mul (laurentEval (kUnit q)), harishChandraProj_laurentEval_kUnit]

/-- At a generic quantum parameter `q`, the restriction of `harishChandraProj q` to
`weightZeroSubalgebra q` is a `ℂ`-algebra homomorphism into `ℂ[T;T⁻¹]`. -/
def harishChandraWeightZeroAlgHom (hq : IsGenericQuantumParameter q) :
    weightZeroSubalgebra q →ₐ[ℂ] ℂ[T;T⁻¹] :=
  AlgHom.ofLinearMap
    ((harishChandraProj q).comp (weightZeroSubalgebra q).val.toLinearMap)
    (harishChandraProj_one (q := q))
    (fun x y ↦ harishChandraProj_mul_of_mem_weightZeroSubalgebra hq x.2 y.2)

/-- Defining formula for `PaperLib.UqSl2.harishChandraWeightZeroAlgHom`. -/
theorem harishChandraWeightZeroAlgHom_def (hq : IsGenericQuantumParameter q) :
    harishChandraWeightZeroAlgHom hq =
      AlgHom.ofLinearMap
        ((harishChandraProj q).comp (weightZeroSubalgebra q).val.toLinearMap)
        (harishChandraProj_one (q := q))
        (fun x y ↦ harishChandraProj_mul_of_mem_weightZeroSubalgebra hq x.2 y.2) := by
  rw [harishChandraWeightZeroAlgHom]

/-- Pointwise evaluation of `harishChandraWeightZeroAlgHom hq` agrees with
`harishChandraProj q`. -/
@[simp, grind =]
theorem harishChandraWeightZeroAlgHom_apply (hq : IsGenericQuantumParameter q)
    (u : weightZeroSubalgebra q) :
    harishChandraWeightZeroAlgHom hq u = harishChandraProj q (u : UqSl2 q) := by
  rw [harishChandraWeightZeroAlgHom_def]
  rfl

/-- At a generic quantum parameter `q`, the restriction of `shiftedHarishChandraProj q` to
`weightZeroSubalgebra q` is a `ℂ`-algebra homomorphism into `ℂ[T;T⁻¹]`. -/
def shiftedHarishChandraWeightZeroAlgHom (hq : IsGenericQuantumParameter q) :
    weightZeroSubalgebra q →ₐ[ℂ] ℂ[T;T⁻¹] :=
  (LaurentPolynomial.rescale ℂ (Units.mk0 q Fact.out)⁻¹).comp (harishChandraWeightZeroAlgHom hq)

/-- Defining formula for `PaperLib.UqSl2.shiftedHarishChandraWeightZeroAlgHom`. -/
theorem shiftedHarishChandraWeightZeroAlgHom_def (hq : IsGenericQuantumParameter q) :
    shiftedHarishChandraWeightZeroAlgHom hq =
      (LaurentPolynomial.rescale ℂ (Units.mk0 q Fact.out)⁻¹).comp
        (harishChandraWeightZeroAlgHom hq) := by
  rw [shiftedHarishChandraWeightZeroAlgHom]

/-- Pointwise evaluation of `shiftedHarishChandraWeightZeroAlgHom hq` agrees with
`shiftedHarishChandraProj q`. -/
@[simp, grind =]
theorem shiftedHarishChandraWeightZeroAlgHom_apply (hq : IsGenericQuantumParameter q)
    (u : weightZeroSubalgebra q) :
    shiftedHarishChandraWeightZeroAlgHom hq u = shiftedHarishChandraProj q (u : UqSl2 q) := by
  rw [shiftedHarishChandraWeightZeroAlgHom_def, AlgHom.comp_apply,
    harishChandraWeightZeroAlgHom_apply, shiftedHarishChandraProj_apply]

/-- As a `ℂ`-submodule of `weightZeroSubalgebra q`, the kernel of
`harishChandraWeightZeroAlgHom hq` is the pullback of `F U_q(sl₂) + U_q(sl₂) E`, i.e., an element
`u` lies in `RingHom.ker (harishChandraWeightZeroAlgHom hq)` if and only if `(u : UqSl2 q)` belongs
to `F U_q(sl₂) + U_q(sl₂) E`. -/
theorem ker_harishChandraWeightZeroAlgHom (hq : IsGenericQuantumParameter q) :
    (RingHom.ker (harishChandraWeightZeroAlgHom hq).toRingHom).restrictScalars ℂ =
      Submodule.comap (weightZeroSubalgebra q).val.toLinearMap
        (LinearMap.range (LinearMap.mulLeft ℂ (f q)) ⊔
          LinearMap.range (LinearMap.mulRight ℂ (e q))) := by
  ext u
  rw [Submodule.restrictScalars_mem, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    harishChandraWeightZeroAlgHom_apply, ← LinearMap.mem_ker, ker_harishChandraProj]
  rfl

/-- Membership in `RingHom.ker (harishChandraWeightZeroAlgHom hq)` holds if and only if
`(u : UqSl2 q)` belongs to `F U_q(sl₂) + U_q(sl₂) E`. -/
theorem mem_ker_harishChandraWeightZeroAlgHom_iff (hq : IsGenericQuantumParameter q)
    (u : weightZeroSubalgebra q) :
    u ∈ RingHom.ker (harishChandraWeightZeroAlgHom hq).toRingHom ↔
      (u : UqSl2 q) ∈
        LinearMap.range (LinearMap.mulLeft ℂ (f q)) ⊔
          LinearMap.range (LinearMap.mulRight ℂ (e q)) := by
  rw [← Submodule.restrictScalars_mem ℂ, ker_harishChandraWeightZeroAlgHom hq, Submodule.mem_comap,
    AlgHom.toLinearMap_apply, Subalgebra.coe_val]

/-- The kernel of `shiftedHarishChandraWeightZeroAlgHom hq` coincides with the kernel of
`harishChandraWeightZeroAlgHom hq`. -/
theorem ker_shiftedHarishChandraWeightZeroAlgHom (hq : IsGenericQuantumParameter q) :
    RingHom.ker (shiftedHarishChandraWeightZeroAlgHom hq).toRingHom =
      RingHom.ker (harishChandraWeightZeroAlgHom hq).toRingHom := by
  ext u
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    shiftedHarishChandraWeightZeroAlgHom_apply, harishChandraWeightZeroAlgHom_apply,
    shiftedHarishChandraProj_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have hresc := congrArg (LaurentPolynomial.rescale ℂ (Units.mk0 q Fact.out)) h
  simpa using hresc

omit [Fact (q ≠ 0)] in
private theorem laurentEval_kUnit_smul_of_mem_weightSpace
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (UqSl2 q) V] [IsScalarTower ℂ (UqSl2 q) V]
    {μ : ℂˣ} {v : V} (hv : v ∈ weightSpace q V (μ : ℂ)) (r : ℂ[T;T⁻¹]) :
    laurentEval (kUnit q) r • v = (laurentEval μ r : ℂ) • v := by
  induction r using LaurentPolynomial.induction_on' with
  | add p s hp hs =>
    rw [map_add, map_add, add_smul, add_smul, hp, hs]
  | C_mul_T b a =>
    rw [map_mul, map_mul, AlgHom.apply_laurentPolynomial_C, AlgHom.apply_laurentPolynomial_C,
      laurentEval_T, laurentEval_T, ← Algebra.smul_def, ← Algebra.smul_def, smul_assoc,
      kUnit_zpow_smul_of_mem_weightSpace hv, Units.val_zpow_eq_zpow_val, smul_smul]
    rfl

/-- **Highest-weight eigenvalue formula on `U_q(sl₂)₀`.** At a generic quantum parameter `q`, if a
vector `v` in a `UqSl2 q`-module `V` has weight `μ : ℂˣ` and satisfies `E v = 0`, then every
`u ∈ weightZeroSubalgebra q` acts on `v` by the scalar `laurentEval μ (harishChandraProj q u)`. -/
theorem smul_of_mem_weightZeroSubalgebra_of_e_smul_eq_zero (hq : IsGenericQuantumParameter q)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (UqSl2 q) V] [IsScalarTower ℂ (UqSl2 q) V]
    {μ : ℂˣ} {v : V} (hv : v ∈ weightSpace q V (μ : ℂ)) (he : e q • v = 0)
    {u : UqSl2 q} (hu : u ∈ weightZeroSubalgebra q) :
    u • v = (laurentEval μ (harishChandraProj q u) : ℂ) • v := by
  obtain ⟨-, ⟨ue, hue⟩⟩ := sub_laurentEval_harishChandraProj_mem hq hu
  simp only [LinearMap.mulRight_apply] at hue
  have hu_eq : u = laurentEval (kUnit q) (harishChandraProj q u) + ue * e q :=
    eq_add_of_sub_eq' hue.symm
  calc
    u • v = (laurentEval (kUnit q) (harishChandraProj q u) + ue * e q) • v := by rw [← hu_eq]
    _ = (laurentEval μ (harishChandraProj q u) : ℂ) • v := by
      rw [add_smul, mul_smul, he, smul_zero, add_zero,
        laurentEval_kUnit_smul_of_mem_weightSpace hv]

private theorem laurentEval_mul_shiftedHarishChandraProj (μ : ℂˣ) (u : UqSl2 q) :
    laurentEval (Units.mk0 q Fact.out * μ) (shiftedHarishChandraProj q u) =
      laurentEval μ (harishChandraProj q u) := by
  rw [shiftedHarishChandraProj_apply]
  have hhom : (laurentEval (R := ℂ) (Units.mk0 q Fact.out * μ)).comp
      (LaurentPolynomial.rescale ℂ (Units.mk0 q Fact.out)⁻¹) = laurentEval μ := by
    refine laurentEval_unique μ _ ?_
    simp only [AlgHom.comp_apply, rescale_T, zpow_one, map_mul, AlgHom.apply_laurentPolynomial_C,
      laurentEval_T, Algebra.algebraMap_self, RingHom.id_apply, Units.val_mul,
      Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [← mul_assoc, inv_mul_cancel₀ (Fact.out : q ≠ 0), one_mul]
  exact DFunLike.congr_fun hhom (harishChandraProj q u)

/-- **Verma central eigenvalue formula.** At a generic quantum parameter `q`, every central element
`z ∈ Subalgebra.center ℂ (UqSl2 q)` acts on every vector `w` of the Verma module
`VermaModule q (μ : ℂ)` (`μ : ℂˣ`) by the scalar `laurentEval μ (harishChandraProj q z)`, which
equals `laurentEval (q * μ) (shiftedHarishChandraProj q z)`. -/
theorem verma_smul_eq_harishChandraProj_of_mem_center (hq : IsGenericQuantumParameter q)
    {μ : ℂˣ} {z : UqSl2 q} (hz : z ∈ Subalgebra.center ℂ (UqSl2 q))
    (w : VermaModule q (μ : ℂ)) :
    z • w = (laurentEval μ (harishChandraProj q z) : ℂ) • w ∧
      z • w =
        (laurentEval (Units.mk0 q Fact.out * μ) (shiftedHarishChandraProj q z) : ℂ) • w := by
  have h1 : z • w = (laurentEval μ (harishChandraProj q z) : ℂ) • w := by
    obtain ⟨a, rfl⟩ := VermaModule.mk_surjective w
    rw [VermaModule.mk_eq_smul_vec_zero, ← mul_smul, ← Subalgebra.mem_center_iff.mp hz a, mul_smul]
    have hv0 : VermaModule.vec q (μ : ℂ) 0 ∈ weightSpace q (VermaModule q (μ : ℂ)) (μ : ℂ) :=
      mem_weightSpace_iff.mpr VermaModule.k_smul_vec_zero
    rw [smul_of_mem_weightZeroSubalgebra_of_e_smul_eq_zero hq hv0 VermaModule.e_smul_vec_zero
      (center_le_weightZeroSubalgebra hz), smul_comm]
  exact ⟨h1, h1.trans (by rw [laurentEval_mul_shiftedHarishChandraProj])⟩

/-- At a generic quantum parameter `q`, the restriction of `harishChandraProj q` to the center
`Subalgebra.center ℂ (UqSl2 q)` as a `ℂ`-algebra homomorphism into `ℂ[T;T⁻¹]`. -/
def harishChandraCenterAlgHom (hq : IsGenericQuantumParameter q) :
    Subalgebra.center ℂ (UqSl2 q) →ₐ[ℂ] ℂ[T;T⁻¹] :=
  (harishChandraWeightZeroAlgHom hq).comp (Subalgebra.inclusion center_le_weightZeroSubalgebra)

/-- Defining formula for `PaperLib.UqSl2.harishChandraCenterAlgHom`. -/
theorem harishChandraCenterAlgHom_def (hq : IsGenericQuantumParameter q) :
    harishChandraCenterAlgHom hq =
      (harishChandraWeightZeroAlgHom hq).comp
        (Subalgebra.inclusion center_le_weightZeroSubalgebra) := by
  rw [harishChandraCenterAlgHom]

/-- Pointwise evaluation of `harishChandraCenterAlgHom hq` agrees with `harishChandraProj q`. -/
@[simp, grind =]
theorem harishChandraCenterAlgHom_apply (hq : IsGenericQuantumParameter q)
    (z : Subalgebra.center ℂ (UqSl2 q)) :
    harishChandraCenterAlgHom hq z = harishChandraProj q (z : UqSl2 q) := by
  rw [harishChandraCenterAlgHom_def, AlgHom.comp_apply, harishChandraWeightZeroAlgHom_apply,
    Subalgebra.coe_inclusion]

omit [Fact (q ≠ 0)] in
private lemma polynomialAlgEquivCenter_X (hq : IsGenericQuantumParameter q) :
    polynomialAlgEquivCenter hq Polynomial.X = ⟨casimir q, casimir_mem_center⟩ := by
  apply Subtype.ext
  rw [coe_polynomialAlgEquivCenter_apply, Polynomial.aeval_X]

private def shiftedHarishChandraCenterRawAlgHom (hq : IsGenericQuantumParameter q) :
    Subalgebra.center ℂ (UqSl2 q) →ₐ[ℂ] ℂ[T;T⁻¹] :=
  (shiftedHarishChandraWeightZeroAlgHom hq).comp
    (Subalgebra.inclusion center_le_weightZeroSubalgebra)

private theorem shiftedHarishChandraCenterRawAlgHom_apply (hq : IsGenericQuantumParameter q)
    (z : Subalgebra.center ℂ (UqSl2 q)) :
    shiftedHarishChandraCenterRawAlgHom hq z = shiftedHarishChandraProj q (z : UqSl2 q) := by
  rw [shiftedHarishChandraCenterRawAlgHom, AlgHom.comp_apply,
    shiftedHarishChandraWeightZeroAlgHom_apply, Subalgebra.coe_inclusion]

private theorem shiftedHarishChandraCenterRawAlgHom_mem_weylInvariantSubalgebra
    (hq : IsGenericQuantumParameter q) (z : Subalgebra.center ℂ (UqSl2 q)) :
    shiftedHarishChandraCenterRawAlgHom hq z ∈ weylInvariantSubalgebra := by
  obtain ⟨p, rfl⟩ := (polynomialAlgEquivCenter hq).surjective z
  have hcas : shiftedHarishChandraCenterRawAlgHom hq ⟨casimir q, casimir_mem_center⟩ =
      ((q - q⁻¹) ^ 2)⁻¹ • (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) := by
    rw [shiftedHarishChandraCenterRawAlgHom_apply, shiftedHarishChandraProj_casimir]
  have haeval : shiftedHarishChandraCenterRawAlgHom hq (polynomialAlgEquivCenter hq p) =
      Polynomial.aeval
        (((q - q⁻¹) ^ 2)⁻¹ • (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))) p := by
    have hcomp : (shiftedHarishChandraCenterRawAlgHom hq).comp
        (polynomialAlgEquivCenter hq).toAlgHom =
        Polynomial.aeval
          (((q - q⁻¹) ^ 2)⁻¹ • (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))) := by
      apply Polynomial.algHom_ext
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Polynomial.aeval_X,
        polynomialAlgEquivCenter_X hq, hcas]
    exact DFunLike.congr_fun hcomp p
  rw [haeval]
  clear haeval
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add]
    exact weylInvariantSubalgebra.add_mem hf hg
  | monomial n a =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
    exact weylInvariantSubalgebra.smul_mem
      (weylInvariantSubalgebra.pow_mem
        (weylInvariantSubalgebra.smul_mem T_add_T_neg_mem_weylInvariantSubalgebra _) n) a

private def shiftedHarishChandraCenterToWeyl (hq : IsGenericQuantumParameter q) :
    Subalgebra.center ℂ (UqSl2 q) →ₐ[ℂ] weylInvariantSubalgebra :=
  (shiftedHarishChandraCenterRawAlgHom hq).codRestrict weylInvariantSubalgebra
    (shiftedHarishChandraCenterRawAlgHom_mem_weylInvariantSubalgebra hq)

private theorem coe_shiftedHarishChandraCenterToWeyl_apply (hq : IsGenericQuantumParameter q)
    (z : Subalgebra.center ℂ (UqSl2 q)) :
    (shiftedHarishChandraCenterToWeyl hq z : ℂ[T;T⁻¹]) =
      shiftedHarishChandraProj q (z : UqSl2 q) :=
  shiftedHarishChandraCenterRawAlgHom_apply hq z

private theorem shiftedHarishChandraCenter_bijective (hq : IsGenericQuantumParameter q) :
    Function.Bijective (shiftedHarishChandraCenterToWeyl hq) := by
  set c : ℂ := ((q - q⁻¹) ^ 2)⁻¹
  have hc0 : c ≠ 0 := inv_ne_zero (pow_ne_zero 2 hq.sub_inv_ne_zero)
  let scalePoly : Polynomial ℂ ≃ₐ[ℂ] Polynomial ℂ :=
    AlgEquiv.ofAlgHom
      (Polynomial.aeval (c • Polynomial.X : Polynomial ℂ))
      (Polynomial.aeval (c⁻¹ • Polynomial.X : Polynomial ℂ))
      (by
        apply Polynomial.algHom_ext
        rw [AlgHom.comp_apply, Polynomial.aeval_X, map_smul, Polynomial.aeval_X, smul_smul,
          inv_mul_cancel₀ hc0, one_smul, AlgHom.id_apply])
      (by
        apply Polynomial.algHom_ext
        rw [AlgHom.comp_apply, Polynomial.aeval_X, map_smul, Polynomial.aeval_X, smul_smul,
          mul_inv_cancel₀ hc0, one_smul, AlgHom.id_apply])
  have hfactor :
      ((polynomialAlgEquivWeylInvariant.symm.toAlgHom).comp
          (shiftedHarishChandraCenterToWeyl hq)).comp
        (polynomialAlgEquivCenter hq).toAlgHom = scalePoly.toAlgHom := by
    apply Polynomial.algHom_ext
    apply polynomialAlgEquivWeylInvariant.injective
    apply Subtype.ext
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply,
      scalePoly, AlgEquiv.ofAlgHom_apply, Polynomial.aeval_X, map_smul,
      coe_polynomialAlgEquivWeylInvariant_apply, Subalgebra.coe_smul]
    rw [polynomialAlgEquivCenter_X hq, coe_shiftedHarishChandraCenterToWeyl_apply,
      shiftedHarishChandraProj_casimir]
  have hbij_comp : Function.Bijective
      (((polynomialAlgEquivWeylInvariant.symm.toAlgHom).comp
          (shiftedHarishChandraCenterToWeyl hq)).comp
        (polynomialAlgEquivCenter hq).toAlgHom) := by
    rw [hfactor]
    exact scalePoly.bijective
  constructor
  · intro z₁ z₂ hz
    obtain ⟨p₁, rfl⟩ := (polynomialAlgEquivCenter hq).surjective z₁
    obtain ⟨p₂, rfl⟩ := (polynomialAlgEquivCenter hq).surjective z₂
    congr 1
    exact hbij_comp.1 (by simp [hz])
  · intro w
    obtain ⟨p, hp⟩ := hbij_comp.2 (polynomialAlgEquivWeylInvariant.symm w)
    refine ⟨polynomialAlgEquivCenter hq p, ?_⟩
    exact polynomialAlgEquivWeylInvariant.symm.injective hp

/-- **Quantum Harish-Chandra Isomorphism for `U_q(sl₂)`.** At a generic quantum parameter `q`, the
shifted Harish-Chandra homomorphism restricts to a `ℂ`-algebra isomorphism
`Subalgebra.center ℂ (UqSl2 q) ≃ₐ[ℂ] weylInvariantSubalgebra`. -/
def harishChandraEquiv (hq : IsGenericQuantumParameter q) :
    Subalgebra.center ℂ (UqSl2 q) ≃ₐ[ℂ] weylInvariantSubalgebra :=
  AlgEquiv.ofBijective (shiftedHarishChandraCenterToWeyl hq)
    (shiftedHarishChandraCenter_bijective hq)

/-- Coercion to `ℂ[T;T⁻¹]` of `PaperLib.UqSl2.harishChandraEquiv` agrees with
`shiftedHarishChandraProj q`. -/
@[simp, grind =]
theorem coe_harishChandraEquiv_apply (hq : IsGenericQuantumParameter q)
    (z : Subalgebra.center ℂ (UqSl2 q)) :
    (harishChandraEquiv hq z : ℂ[T;T⁻¹]) = shiftedHarishChandraProj q (z : UqSl2 q) := by
  rw [harishChandraEquiv, AlgEquiv.ofBijective_apply, coe_shiftedHarishChandraCenterToWeyl_apply]

/-- Applying `shiftedHarishChandraProj q` after `(harishChandraEquiv hq).symm` recovers the
Weyl-invariant Laurent polynomial. -/
@[simp]
theorem shiftedHarishChandraProj_coe_harishChandraEquiv_symm (hq : IsGenericQuantumParameter q)
    (r : weylInvariantSubalgebra) :
    shiftedHarishChandraProj q (((harishChandraEquiv hq).symm r : Subalgebra.center ℂ (UqSl2 q)) :
      UqSl2 q) = (r : ℂ[T;T⁻¹]) := by
  rw [← coe_harishChandraEquiv_apply hq, AlgEquiv.apply_symm_apply]

/-- The inverse of `harishChandraEquiv hq` sends `T + T⁻¹` to `(q - q⁻¹)^2 • casimir q`. -/
theorem harishChandraEquiv_symm_T_add_T_neg (hq : IsGenericQuantumParameter q) :
    (harishChandraEquiv hq).symm
        ⟨LaurentPolynomial.T 1 + LaurentPolynomial.T (-1),
          T_add_T_neg_mem_weylInvariantSubalgebra⟩ =
      ⟨(q - q⁻¹) ^ 2 • casimir q,
        Subalgebra.smul_mem _ casimir_mem_center ((q - q⁻¹) ^ 2)⟩ := by
  apply (harishChandraEquiv hq).injective
  apply Subtype.ext
  rw [AlgEquiv.apply_symm_apply, coe_harishChandraEquiv_apply]
  change LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) =
    shiftedHarishChandraProj q ((q - q⁻¹) ^ 2 • casimir q)
  rw [map_smul, shiftedHarishChandraProj_casimir, smul_smul,
    mul_inv_cancel₀ (pow_ne_zero 2 hq.sub_inv_ne_zero), one_smul]

/-- At a generic quantum parameter `q`, the unshifted Harish-Chandra homomorphism
`harishChandraCenterAlgHom hq` on `Subalgebra.center ℂ (UqSl2 q)` is injective. -/
theorem harishChandraCenterAlgHom_injective (hq : IsGenericQuantumParameter q) :
    Function.Injective (harishChandraCenterAlgHom hq) := by
  intro z₁ z₂ h
  apply (harishChandraEquiv hq).injective
  apply Subtype.ext
  rw [coe_harishChandraEquiv_apply, coe_harishChandraEquiv_apply, shiftedHarishChandraProj_apply,
    shiftedHarishChandraProj_apply, ← harishChandraCenterAlgHom_apply hq,
    ← harishChandraCenterAlgHom_apply hq, h]

end HarishChandraIso

/-! ### Concrete nonvanishing at `q = 2` -/

section Nonvanishing

/-- Concrete nonvanishing at the generic parameter `q = 2`: the quantum Harish-Chandra isomorphism
`harishChandraEquiv` maps the Casimir element `casimir 2` to a nonzero Weyl-invariant Laurent
polynomial. -/
theorem harishChandraEquiv_two_casimir_ne_zero :
    harishChandraEquiv isGenericQuantumParameter_two
      ⟨casimir (2 : ℂ), casimir_mem_center⟩ ≠ 0 := by
  intro h
  have hval : ((harishChandraEquiv isGenericQuantumParameter_two
      ⟨casimir (2 : ℂ), casimir_mem_center⟩ : weylInvariantSubalgebra) : ℂ[T;T⁻¹]) = 0 :=
    congrArg Subtype.val h
  rw [coe_harishChandraEquiv_apply, shiftedHarishChandraProj_casimir] at hval
  have hc := congrArg (fun p : ℂ[T;T⁻¹] ↦ p.coeff 1) hval
  rw [AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, T_apply,
    T_apply, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, smul_eq_mul] at hc
  norm_num at hc

end Nonvanishing

end PaperLib.UqSl2
