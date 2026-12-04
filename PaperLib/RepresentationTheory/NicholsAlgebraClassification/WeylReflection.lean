module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.ReflectedFactor

import Mathlib.Tactic.Group

/-!
# Weyl Reflection of Two-Component Yetter–Drinfeld Nichols Algebras

Given finite-dimensional `ℬ(M₁ × M₂)` and `m : ℕ` satisfying `∀ k > m, R_{(k, 1)} = ⊥` where
`R = ydCoinv K G M₁ M₂`, this file completes the braided left differential
`ydSmashLeftDiff = ydSmashDiff1 + ydSmashDiff2` on `H # R = YDSmashProd K G M₁ M₂` and proves:

1. **`ker_ydSmashLift_le_radical`**: `ker (TensorAlgebra.lift K ydSmashEmbed) ≤ radical(M₁* × W_m)`.
2. **`finite_ydNicholsAlgebra_reflection`**: `ℬ(M₁* × W_m)` is finite-dimensional.
3. **`finrank_ydNicholsAlgebra_reflection_le`** and **`finrank_ydBidegSpace_reflection_le`**:
   total and bidegree-wise dimension bounds `dim ℬ(M₁* × W_m) ≤ dim ℬ(M₁ × M₂)` and
   `dim ℬ(M₁* × W_m)_{(p, q)} ≤ dim (H # R)_{(p, q)}`.

## Source correspondence

- Heckenberger–Schneider, *Proc. London Math. Soc.* (3) 101 (2010), 623–654, §3–§4, Thm. 3.12.
-/

public section

open scoped Quandles TensorProduct
open TauCeti.Comodule (weightSpace weightProj weightDecomposition weightDecomposition_sum
  weightDecomposition_apply weightProj_mem_weightSpace weightProj_of_mem weightProj_of_mem_of_ne)

namespace NicholsAlgebra

open scoped YDNichols

/-! ### 1. Second Differential Component `ydSmashDiff2` (`R`-component) -/

section SmashDiffRight

variable {K G M₁ M₂ : Type*} [Field K] [Group G] [Fintype G]
variable [AddCommGroup M₁] [Module K M₁] [Module (MonoidAlgebra K G) M₁]
variable [IsScalarTower K (MonoidAlgebra K G) M₁]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₁] [YetterDrinfeldModule K G M₁]
variable [AddCommGroup M₂] [Module K M₂] [Module (MonoidAlgebra K G) M₂]
variable [IsScalarTower K (MonoidAlgebra K G) M₂]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₂] [YetterDrinfeldModule K G M₂]
variable [Module.Finite K (YDNicholsAlgebra K G M₁)]

private theorem ydCoinvRCoact_one :
    ydCoinvRCoact K G M₁ M₂ 1 = BraidedTensor.btmul 1 1 := by
  apply btEvalDualRight_inj
  intro a
  conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) a, map_sum, LinearMap.sum_apply]
  conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) a, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [btEvalDualRight_ydCoinvRCoact (weightProj_mem_weightSpace u a), IsYDAlgebra.smul_one,
    ydAdAct_apply, mul_one, ydRadfordProj_ydInlAlg, btEvalDualRight_btmul, YDDualHopf.toDual_one,
    Algebra.algebraMap_eq_smul_one]

omit [Fintype G] [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem btMapLin_ydRadfordProj_ydCoinvComul (r : YDNicholsAlgebra K G (M₁ × M₂)) :
    btMapLin (ydRadfordProj K G M₁ M₂) LinearMap.id (ydCoinvComul K G M₁ M₂ r) =
      ydCoinvComul K G M₁ M₂ r := by
  rw [ydCoinvComul_apply]
  induction ydComul K G (M₁ × M₂) r using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | btmul_case a b =>
    simp only [btMapLin_btmul, LinearMap.id_apply,
      ydRadfordProj_of_mem_ydCoinv (ydRadfordProj_mem_ydCoinv a)]

omit [Fintype G] [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem btMapLin_ydMulLeft_zero
    (z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂))) :
    btMapLin (ydMulLeft (0 : YDNicholsAlgebra K G (M₁ × M₂))) LinearMap.id z = 0 := by
  induction z using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
  | btmul_case a b =>
    rw [btMapLin_btmul, ydMulLeft_apply, zero_mul, BraidedTensor.zero_btmul]

omit [Fintype G] [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem btMapLin_ydMulLeft_sum (s : Finset ℕ) (F : ℕ → YDNicholsAlgebra K G (M₁ × M₂))
    (z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂))) :
    btMapLin (ydMulLeft (∑ j ∈ s, F j)) LinearMap.id z =
      ∑ j ∈ s, btMapLin (ydMulLeft (F j)) LinearMap.id z := by
  induction z using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, Finset.sum_add_distrib]
  | btmul_case a b =>
    simp only [btMapLin_btmul, LinearMap.id_apply, ydMulLeft_apply, yd_sum_mul,
      BraidedTensor.sum_btmul]

private noncomputable def ydCoinvBraidMul (a : YDNicholsAlgebra K G (M₁ × M₂)) :
    BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂)) →ₗ[K]
      BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂)) :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (r₁ r₂ : YDNicholsAlgebra K G (M₁ × M₂)) ↦
      ydCoinvBraid K G M₁ M₂ (BraidedTensor.btmul a r₁) * BraidedTensor.btmul 1 r₂)
    (fun _ _ _ ↦ by rw [BraidedTensor.btmul_add, map_add, add_mul])
    (fun _ _ _ ↦ by rw [BraidedTensor.btmul_smul, map_smul, smul_mul_assoc])
    (fun _ _ _ ↦ by rw [BraidedTensor.btmul_add, mul_add])
    (fun _ _ _ ↦ by rw [BraidedTensor.btmul_smul, mul_smul_comm])) ∘ₗ
    (BraidedTensor.toTensorEquiv K G _ _).toLinearMap

omit [Fintype G] [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem ydCoinvBraidMul_btmul (a r₁ r₂ : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydCoinvBraidMul a (BraidedTensor.btmul r₁ r₂) =
      ydCoinvBraid K G M₁ M₂ (BraidedTensor.btmul a r₁) * BraidedTensor.btmul 1 r₂ := rfl

omit [Fintype G] [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem ydCoinvBraidMul_zero
    (c : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂))) :
    ydCoinvBraidMul (0 : YDNicholsAlgebra K G (M₁ × M₂)) c = 0 := by
  induction c using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
  | btmul_case r₁ r₂ =>
    rw [ydCoinvBraidMul_btmul, BraidedTensor.zero_btmul, map_zero, zero_mul]

omit [Fintype G] [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem ydCoinvBraidMul_add (a₁ a₂ : YDNicholsAlgebra K G (M₁ × M₂))
    (c : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂))) :
    ydCoinvBraidMul (a₁ + a₂) c = ydCoinvBraidMul a₁ c + ydCoinvBraidMul a₂ c := by
  induction c using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, add_add_add_comm]
  | btmul_case r₁ r₂ =>
    rw [ydCoinvBraidMul_btmul, ydCoinvBraidMul_btmul, ydCoinvBraidMul_btmul,
      BraidedTensor.add_btmul, map_add, add_mul]

omit [Fintype G] [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem ydCoinvBraidMul_smul (k : K) (a : YDNicholsAlgebra K G (M₁ × M₂))
    (c : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂))) :
    ydCoinvBraidMul (k • a) c = k • ydCoinvBraidMul a c := by
  induction c using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => rw [map_add, map_add, smul_add, h₁, h₂]
  | btmul_case r₁ r₂ =>
    rw [ydCoinvBraidMul_btmul, ydCoinvBraidMul_btmul, BraidedTensor.smul_btmul, map_smul,
      smul_mul_assoc]

omit [Fintype G] [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem ydCoinvBraidMul_sum (s : Finset ℕ) (F : ℕ → YDNicholsAlgebra K G (M₁ × M₂))
    (c : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂))) :
    ydCoinvBraidMul (∑ j ∈ s, F j) c = ∑ j ∈ s, ydCoinvBraidMul (F j) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, ydCoinvBraidMul_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ydCoinvBraidMul_add, ih]

omit [Fintype G] [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem ydCoinvBraidMul_eq (a : YDNicholsAlgebra K G (M₁ × M₂))
    (c : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂))) :
    ydCoinvBraidMul a c =
      btmulMul (K := K) (G := G)
        (btMapLin (ydCoinvBraid K G M₁ M₂) LinearMap.id
          (btMapLin (btmulLeftLin K G a)
            (btmulLeftLin K G (1 : YDNicholsAlgebra K G (M₁ × M₂))) c)) := by
  induction c using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | btmul_case r₁ r₂ =>
    simp only [ydCoinvBraidMul_btmul, btMapLin_btmul, btmulLeftLin_apply, LinearMap.id_apply,
      btmulMul_btmul]

private theorem ydCoinvComul_mul_ydCoinvRAct {m : ℕ} {w : YDNicholsAlgebra K G (M₁ × M₂)}
    (hw : w ∈ ydCoinvBideg K G M₁ M₂ m 1) (f : YDDualHopf K G M₁)
    (r : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydCoinvComul K G M₁ M₂ (ydCoinvRAct K G M₁ M₂ w f * r) =
      btMapLin (ydMulLeft (ydCoinvRAct K G M₁ M₂ w f)) LinearMap.id (ydCoinvComul K G M₁ M₂ r) +
        ydCoinvBraidMul (ydCoinvRAct K G M₁ M₂ w f) (ydCoinvComul K G M₁ M₂ r) := by
  obtain ⟨N, _, hN⟩ := exists_ydDualDegSpace_sum (K := K) (G := G) (M₁ := M₁)
  conv_lhs => rw [hN f, map_sum, yd_sum_mul, map_sum]
  conv_rhs =>
    rw [hN f, map_sum, btMapLin_ydMulLeft_sum, ydCoinvBraidMul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjm : j ≤ m
  · rw [ydCoinvBraidMul_eq]
    exact ydCoinvComul_mul_of_mem_q_one
      ⟨ydCoinvRAct_mem_ydCoinv hw.1 _,
        ydCoinvRAct_mem_ydBidegSpace hw.2 (ydDualDegProj_mem j f) hjm⟩ r
  · rw [ydCoinvRAct_eq_zero_of_lt hw.2 (ydDualDegProj_mem j f) (by omega), zero_mul, map_zero,
      btMapLin_ydMulLeft_zero (ydCoinvComul K G M₁ M₂ r),
      ydCoinvBraidMul_zero (ydCoinvComul K G M₁ M₂ r), add_zero]

private theorem btMapLin_ydBidegProj_ydCoinvRCoact_mul_ydCoinvRAct {m : ℕ}
    {w : YDNicholsAlgebra K G (M₁ × M₂)} (hw : w ∈ ydCoinvBideg K G M₁ M₂ m 1)
    (f : YDDualHopf K G M₁) {r : YDNicholsAlgebra K G (M₁ × M₂)}
    (hr : r ∈ ydCoinv K G M₁ M₂) :
    btMapLin (ydBidegProj K G M₁ M₂ m 1) LinearMap.id
        (ydCoinvRCoact K G M₁ M₂ (ydCoinvRAct K G M₁ M₂ w f * r)) =
      ydCounit K G (M₁ × M₂) r •
        btMapLin (ydBidegProj K G M₁ M₂ m 1) LinearMap.id
          (ydCoinvRCoact K G M₁ M₂ (ydCoinvRAct K G M₁ M₂ w f)) := by
  obtain ⟨N, _, hN⟩ := exists_ydDualDegSpace_sum (K := K) (G := G) (M₁ := M₁)
  rw [hN f, map_sum, yd_sum_mul, map_sum, map_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjm : j ≤ m
  · exact btMapLin_ydBidegProj_ydCoinvRCoact_mul
      ⟨ydCoinvRAct_mem_ydCoinv hw.1 _,
        ydCoinvRAct_mem_ydBidegSpace hw.2 (ydDualDegProj_mem j f) hjm⟩ hr
  · rw [ydCoinvRAct_eq_zero_of_lt hw.2 (ydDualDegProj_mem j f) (by omega), zero_mul, map_zero,
      map_zero, smul_zero]

private noncomputable def d2Step (m : ℕ) (u : G) (fu : YDDualHopf K G M₁)
    (r₂ : (ydCoinv K G M₁ M₂).toSubmodule) :
    BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDDualHopf K G M₁) →ₗ[K]
      (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m) ⊗[K] YDSmashProd K G M₁ M₂ :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (s : YDNicholsAlgebra K G (M₁ × M₂)) (g : YDDualHopf K G M₁) ↦
      ((0 : Module.Dual K M₁), MonoidAlgebra.single u (1 : K) • ydReflProj K G M₁ M₂ m s) ⊗ₜ[K]
        YDSmashProd.smash (fu * g) r₂)
    (fun _ _ _ ↦ by
      rw [map_add, smul_add, ← TensorProduct.add_tmul]; congr 1
      exact Prod.ext (add_zero _).symm rfl)
    (fun c _ _ ↦ by
      rw [map_smul, single_one_smul_smul, TensorProduct.smul_tmul']; congr 1
      exact Prod.ext (smul_zero c).symm rfl)
    (fun _ _ _ ↦ by rw [mul_add, YDSmashProd.smash_add_left, TensorProduct.tmul_add])
    (fun _ _ _ ↦ by rw [mul_smul_comm, YDSmashProd.smash_smul_left, TensorProduct.tmul_smul])) ∘ₗ
    (BraidedTensor.toTensorEquiv K G _ _).toLinearMap

omit [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem d2Step_btmul (m : ℕ) (u : G) (fu : YDDualHopf K G M₁)
    (r₂ : (ydCoinv K G M₁ M₂).toSubmodule) (s : YDNicholsAlgebra K G (M₁ × M₂))
    (g : YDDualHopf K G M₁) :
    d2Step m u fu r₂ (BraidedTensor.btmul s g) =
      ((0 : Module.Dual K M₁), MonoidAlgebra.single u (1 : K) • ydReflProj K G M₁ M₂ m s) ⊗ₜ[K]
        YDSmashProd.smash (fu * g) r₂ := rfl

omit [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem d2Step_btMapLin_ydBidegProj (m : ℕ) (u : G) (fu : YDDualHopf K G M₁)
    (r₂ : (ydCoinv K G M₁ M₂).toSubmodule)
    (z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDDualHopf K G M₁)) :
    d2Step m u fu r₂ (btMapLin (ydBidegProj K G M₁ M₂ m 1) LinearMap.id z) =
      d2Step m u fu r₂ z := by
  induction z using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | btmul_case s g =>
    rw [btMapLin_btmul, LinearMap.id_apply, d2Step_btmul, d2Step_btmul, ydReflProj_ydBidegProj]

private noncomputable def d2Pair (m : ℕ) (u : G) (fu : YDDualHopf K G M₁) :
    BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂)) →ₗ[K]
      (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m) ⊗[K] YDSmashProd K G M₁ M₂ :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (r₁ r₂ : YDNicholsAlgebra K G (M₁ × M₂)) ↦
      d2Step m u fu ⟨ydRadfordProj K G M₁ M₂ r₂, ydRadfordProj_mem_ydCoinv r₂⟩
        (ydCoinvRCoact K G M₁ M₂ r₁))
    (fun _ _ _ ↦ by rw [map_add, map_add])
    (fun _ _ _ ↦ by rw [map_smul, map_smul])
    (fun r₁ r₂ r₂' ↦ by
      induction ydCoinvRCoact K G M₁ M₂ r₁ using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ =>
        rw [map_add (d2Step m u fu _), map_add (d2Step m u fu _), map_add (d2Step m u fu _),
          h₁, h₂, add_add_add_comm]
      | btmul_case s g =>
        have h : (⟨ydRadfordProj K G M₁ M₂ (r₂ + r₂'), ydRadfordProj_mem_ydCoinv _⟩ :
            (ydCoinv K G M₁ M₂).toSubmodule) =
            ⟨ydRadfordProj K G M₁ M₂ r₂, ydRadfordProj_mem_ydCoinv r₂⟩ +
              ⟨ydRadfordProj K G M₁ M₂ r₂', ydRadfordProj_mem_ydCoinv r₂'⟩ :=
          Subtype.ext (map_add _ r₂ r₂')
        rw [d2Step_btmul, d2Step_btmul, d2Step_btmul, h, YDSmashProd.smash_add_right,
          TensorProduct.tmul_add])
    (fun c r₁ r₂ ↦ by
      induction ydCoinvRCoact K G M₁ M₂ r₁ using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ =>
        rw [map_add (d2Step m u fu _), map_add (d2Step m u fu _), smul_add, h₁, h₂]
      | btmul_case s g =>
        have h : (⟨ydRadfordProj K G M₁ M₂ (c • r₂), ydRadfordProj_mem_ydCoinv _⟩ :
            (ydCoinv K G M₁ M₂).toSubmodule) =
            c • ⟨ydRadfordProj K G M₁ M₂ r₂, ydRadfordProj_mem_ydCoinv r₂⟩ :=
          Subtype.ext (map_smul _ c r₂)
        rw [d2Step_btmul, d2Step_btmul, h, YDSmashProd.smash_smul_right,
          TensorProduct.tmul_smul])) ∘ₗ
    (BraidedTensor.toTensorEquiv K G _ _).toLinearMap

private theorem d2Pair_btmul (m : ℕ) (u : G) (fu : YDDualHopf K G M₁)
    (r₁ r₂ : YDNicholsAlgebra K G (M₁ × M₂)) :
    d2Pair m u fu (BraidedTensor.btmul r₁ r₂) =
      d2Step m u fu ⟨ydRadfordProj K G M₁ M₂ r₂, ydRadfordProj_mem_ydCoinv r₂⟩
        (ydCoinvRCoact K G M₁ M₂ r₁) := rfl

private theorem d2Pair_add_fu (m : ℕ) (u : G) (f₁ f₂ : YDDualHopf K G M₁)
    (z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂))) :
    d2Pair m u (f₁ + f₂) z = d2Pair m u f₁ z + d2Pair m u f₂ z := by
  induction z using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, add_add_add_comm]
  | btmul_case r₁ r₂ =>
    rw [d2Pair_btmul, d2Pair_btmul, d2Pair_btmul]
    induction ydCoinvRCoact K G M₁ M₂ r₁ using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, add_add_add_comm]
    | btmul_case s g =>
      rw [d2Step_btmul, d2Step_btmul, d2Step_btmul, add_mul, YDSmashProd.smash_add_left,
        TensorProduct.tmul_add]

private theorem d2Pair_smul_fu (m : ℕ) (u : G) (c : K) (f : YDDualHopf K G M₁)
    (z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂))) :
    d2Pair m u (c • f) z = c • d2Pair m u f z := by
  induction z using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => rw [map_add, map_add, smul_add, h₁, h₂]
  | btmul_case r₁ r₂ =>
    rw [d2Pair_btmul, d2Pair_btmul]
    induction ydCoinvRCoact K G M₁ M₂ r₁ using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => rw [map_add, map_add, smul_add, h₁, h₂]
    | btmul_case s g =>
      rw [d2Step_btmul, d2Step_btmul, smul_mul_assoc, YDSmashProd.smash_smul_left,
        TensorProduct.tmul_smul]

private theorem d2Pair_zero_fu (m : ℕ) (u : G)
    (z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂))) :
    d2Pair m u 0 z = 0 := by
  have h := d2Pair_smul_fu m u (0 : K) 0 z
  simpa using h

private noncomputable def ydSmashDiff2 (m : ℕ) :
    YDSmashProd K G M₁ M₂ →ₗ[K]
      (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m) ⊗[K] YDSmashProd K G M₁ M₂ :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (f : YDDualHopf K G M₁) (r : (ydCoinv K G M₁ M₂).toSubmodule) ↦
      ∑ u : G, d2Pair m u (weightProj K G (YDDualHopf K G M₁) u f)
        (ydCoinvComul K G M₁ M₂ r.1))
    (fun _ _ _ ↦ by simp only [map_add, d2Pair_add_fu, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [map_smul, d2Pair_smul_fu, Finset.smul_sum])
    (fun _ _ _ ↦ by simp only [Submodule.coe_add, map_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [Submodule.coe_smul_of_tower, map_smul, Finset.smul_sum])) ∘ₗ
    (YDSmashProd.toTensorEquiv K G M₁ M₂).toLinearMap

private theorem ydSmashDiff2_smash (m : ℕ) (f : YDDualHopf K G M₁)
    (r : (ydCoinv K G M₁ M₂).toSubmodule) :
    ydSmashDiff2 m (YDSmashProd.smash f r) =
      ∑ u : G, d2Pair m u (weightProj K G (YDDualHopf K G M₁) u f)
        (ydCoinvComul K G M₁ M₂ r.1) := rfl

private theorem ydSmashDiff2_smash_of_mem_weightSpace (m : ℕ) {u : G} {f : YDDualHopf K G M₁}
    (hf : f ∈ weightSpace K G (YDDualHopf K G M₁) u) (r : (ydCoinv K G M₁ M₂).toSubmodule) :
    ydSmashDiff2 m (YDSmashProd.smash f r) = d2Pair m u f (ydCoinvComul K G M₁ M₂ r.1) := by
  rw [ydSmashDiff2_smash, Finset.sum_eq_single u]
  · rw [weightProj_of_mem hf]
  · intro g _ hgu; rw [weightProj_of_mem_of_ne hgu hf, d2Pair_zero_fu]
  · intro hu; exact absurd (Finset.mem_univ u) hu

private theorem ydSmashDiff2_one (m : ℕ) :
    ydSmashDiff2 (K := K) (G := G) (M₁ := M₁) (M₂ := M₂) m 1 = 0 := by
  change ydSmashDiff2 m (YDSmashProd.smash 1 ⟨1, (ydCoinv K G M₁ M₂).one_mem⟩) = 0
  rw [ydSmashDiff2_smash_of_mem_weightSpace m
    (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G)), ydCoinvComul_one, d2Pair_btmul,
    ydCoinvRCoact_one, d2Step_btmul, ydReflProj_one, smul_zero]
  exact TensorProduct.zero_tmul (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m) _

private theorem ydSmashDiff2_inl_mul (m : ℕ) (φ : Module.Dual K M₁)
    (a : YDSmashProd K G M₁ M₂) :
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G
      (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m)
    ydSmashDiff2 m (ydSmashEmbed K G M₁ M₂ m (φ, 0) * a) =
      braidStepAlg (ydSmashEmbed K G M₁ M₂ m) (φ, 0) (ydSmashDiff2 m a) := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G
    (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m)
  dsimp only
  have hhom : ∀ {x : G} {ψ : Module.Dual K M₁},
      ψ ∈ weightSpace K G (Module.Dual K M₁) x →
      ydSmashDiff2 m (ydSmashEmbed K G M₁ M₂ m (ψ, 0) * a) =
        braidStepAlg (ydSmashEmbed K G M₁ M₂ m) (ψ, 0) (ydSmashDiff2 m a) := by
    intro x ψ hψ
    have hψ_prod : ((ψ, (0 : YDReflectedFactor K G M₁ M₂ m)) :
        Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m) ∈
        weightSpace K G (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m) x :=
      mem_weightSpace_prod_iff.mpr ⟨hψ, Submodule.zero_mem _⟩
    have he_wt := ydDualEmbed₁_mem_weightSpace hψ
    induction a using YDSmashProd.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
    | smash_case f r =>
      rw [ydSmashEmbed_inl, YDSmashProd.smash_one_mul]
      conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) f, Finset.mul_sum,
        YDSmashProd.smash_sum_left, map_sum]
      rw [ydSmashDiff2_smash, map_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      set fu := weightProj K G (YDDualHopf K G M₁) u f
      have hfu : fu ∈ weightSpace K G (YDDualHopf K G M₁) u := weightProj_mem_weightSpace u f
      rw [ydSmashDiff2_smash_of_mem_weightSpace m (IsYDAlgebra.mul_mem_weightSpace he_wt hfu)]
      induction ydCoinvComul K G M₁ M₂ r.1 using BraidedTensor.inductionOn with
      | add_case _ _ ha hb => simp only [map_add, ha, hb]
      | btmul_case r₁ r₂ =>
        rw [d2Pair_btmul, d2Pair_btmul]
        induction ydCoinvRCoact K G M₁ M₂ r₁ using BraidedTensor.inductionOn with
        | add_case _ _ ha hb => simp only [map_add, ha, hb]
        | btmul_case s g =>
          rw [d2Step_btmul, d2Step_btmul, braidStepAlg_yd_tmul (ydSmashEmbed K G M₁ M₂ m) hψ_prod,
            ydSmashEmbed_inl, YDSmashProd.smash_one_mul, mul_assoc]
          congr 1; refine Prod.ext ?_ ?_
          · change (0 : Module.Dual K M₁) = MonoidAlgebra.single x (1 : K) • 0; rw [smul_zero]
          · change MonoidAlgebra.single (x * u) (1 : K) • _ =
              MonoidAlgebra.single x (1 : K) • (MonoidAlgebra.single u (1 : K) • _)
            rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul]
  conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) φ]
  conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) φ]
  have hpair : ∀ s : Finset G, (∑ x ∈ s, weightProj K G (Module.Dual K M₁) x φ,
      (0 : YDReflectedFactor K G M₁ M₂ m)) =
      ∑ x ∈ s, (weightProj K G (Module.Dual K M₁) x φ, (0 : YDReflectedFactor K G M₁ M₂ m)) :=
    fun s ↦ Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
  rw [hpair, map_sum, Finset.sum_mul, map_sum, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun x _ ↦ hhom (weightProj_mem_weightSpace x φ)

private noncomputable def rYDToSmash (m : ℕ) (r : (ydCoinv K G M₁ M₂).toSubmodule) :
    BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDDualHopf K G M₁) →ₗ[K]
      (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m) ⊗[K] YDSmashProd K G M₁ M₂ :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (s : YDNicholsAlgebra K G (M₁ × M₂)) (h : YDDualHopf K G M₁) ↦
      ((0 : Module.Dual K M₁), ydReflProj K G M₁ M₂ m s) ⊗ₜ[K] YDSmashProd.smash h r)
    (fun _ _ _ ↦ by
      rw [map_add, ← TensorProduct.add_tmul]; congr 1; exact Prod.ext (add_zero _).symm rfl)
    (fun c _ _ ↦ by
      rw [map_smul, TensorProduct.smul_tmul']; congr 1; exact Prod.ext (smul_zero c).symm rfl)
    (fun _ _ _ ↦ by rw [YDSmashProd.smash_add_left, TensorProduct.tmul_add])
    (fun _ _ _ ↦ by rw [YDSmashProd.smash_smul_left, TensorProduct.tmul_smul])) ∘ₗ
    (BraidedTensor.toTensorEquiv K G _ _).toLinearMap

omit [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem rYDToSmash_btmul (m : ℕ) (r : (ydCoinv K G M₁ M₂).toSubmodule)
    (s : YDNicholsAlgebra K G (M₁ × M₂)) (h : YDDualHopf K G M₁) :
    rYDToSmash m r (BraidedTensor.btmul s h) =
      ((0 : Module.Dual K M₁), ydReflProj K G M₁ M₂ m s) ⊗ₜ[K] YDSmashProd.smash h r := rfl

omit [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem rYDToSmash_add_r (m : ℕ) (r₁ r₂ : (ydCoinv K G M₁ M₂).toSubmodule)
    (y : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDDualHopf K G M₁)) :
    rYDToSmash m (r₁ + r₂) y = rYDToSmash m r₁ y + rYDToSmash m r₂ y := by
  induction y using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, add_add_add_comm]
  | btmul_case s g =>
    rw [rYDToSmash_btmul, rYDToSmash_btmul, rYDToSmash_btmul,
      YDSmashProd.smash_add_right, TensorProduct.tmul_add]

private noncomputable def d2TermB (m : ℕ) (z : G) (w₁ : YDNicholsAlgebra K G (M₁ × M₂))
    (c : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂))) :
    BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁) →ₗ[K]
      (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m) ⊗[K] YDSmashProd K G M₁ M₂ :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (f₁ f₂ : YDDualHopf K G M₁) ↦
      ∑ x₁ : G, d2Pair m (conjAct z x₁)
        (MonoidAlgebra.single z (1 : K) • weightProj K G (YDDualHopf K G M₁) x₁ f₁)
        (ydCoinvBraidMul (ydCoinvRAct K G M₁ M₂ w₁ f₂) c))
    (fun _ _ _ ↦ by simp only [map_add, smul_add, d2Pair_add_fu, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [map_smul, single_one_smul_smul, d2Pair_smul_fu, Finset.smul_sum])
    (fun _ _ _ ↦ by
      simp only [map_add (ydCoinvRAct K G M₁ M₂ w₁), ydCoinvBraidMul_add, map_add,
        Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [map_smul (ydCoinvRAct K G M₁ M₂ w₁), ydCoinvBraidMul_smul, map_smul,
        Finset.smul_sum])) ∘ₗ
    (BraidedTensor.toTensorEquiv K G _ _).toLinearMap

private theorem d2TermB_btmul (m : ℕ) (z : G) (w₁ : YDNicholsAlgebra K G (M₁ × M₂))
    (c : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂)))
    (f₁ f₂ : YDDualHopf K G M₁) :
    d2TermB m z w₁ c (BraidedTensor.btmul f₁ f₂) =
      ∑ x₁ : G, d2Pair m (conjAct z x₁)
        (MonoidAlgebra.single z (1 : K) • weightProj K G (YDDualHopf K G M₁) x₁ f₁)
        (ydCoinvBraidMul (ydCoinvRAct K G M₁ M₂ w₁ f₂) c) := rfl

private theorem d2TermB_add_c (m : ℕ) (z : G) (w₁ : YDNicholsAlgebra K G (M₁ × M₂))
    (c₁ c₂ : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂)))
    (y : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) :
    d2TermB m z w₁ (c₁ + c₂) y = d2TermB m z w₁ c₁ y + d2TermB m z w₁ c₂ y := by
  induction y using BraidedTensor.inductionOn with
  | add_case _ _ ha hb => rw [map_add, map_add, map_add, ha, hb, add_add_add_comm]
  | btmul_case f₁ f₂ =>
    simp only [d2TermB_btmul, map_add, Finset.sum_add_distrib]

private noncomputable def d2InrRhsStep (m : ℕ) (z u : G)
    (wR : (ydCoinv K G M₁ M₂).toSubmodule) (r₂ : YDNicholsAlgebra K G (M₁ × M₂))
    (v : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) :
    BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDDualHopf K G M₁) →ₗ[K]
      (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m) ⊗[K] YDSmashProd K G M₁ M₂ :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (s : YDNicholsAlgebra K G (M₁ × M₂)) (g : YDDualHopf K G M₁) ↦
      ((0 : Module.Dual K M₁),
        MonoidAlgebra.single (z * u) (1 : K) • ydReflProj K G M₁ M₂ m s) ⊗ₜ[K]
        YDSmashProd.smashStep z 1 wR
          ⟨ydRadfordProj K G M₁ M₂ r₂, ydRadfordProj_mem_ydCoinv r₂⟩
          (v * ydDualComul K G M₁ g))
    (fun _ _ _ ↦ by
      rw [map_add, smul_add, ← TensorProduct.add_tmul]; congr 1
      exact Prod.ext (add_zero _).symm rfl)
    (fun c _ _ ↦ by
      rw [map_smul, single_one_smul_smul, TensorProduct.smul_tmul']; congr 1
      exact Prod.ext (smul_zero c).symm rfl)
    (fun _ _ _ ↦ by rw [map_add, mul_add, map_add, TensorProduct.tmul_add])
    (fun _ _ _ ↦ by rw [map_smul, mul_smul_comm, map_smul, TensorProduct.tmul_smul])) ∘ₗ
    (BraidedTensor.toTensorEquiv K G _ _).toLinearMap

private theorem d2InrRhsStep_btmul (m : ℕ) (z u : G) (wR : (ydCoinv K G M₁ M₂).toSubmodule)
    (r₂ s : YDNicholsAlgebra K G (M₁ × M₂))
    (v : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) (g : YDDualHopf K G M₁) :
    d2InrRhsStep m z u wR r₂ v (BraidedTensor.btmul s g) =
      ((0 : Module.Dual K M₁),
        MonoidAlgebra.single (z * u) (1 : K) • ydReflProj K G M₁ M₂ m s) ⊗ₜ[K]
        YDSmashProd.smashStep z 1 wR
          ⟨ydRadfordProj K G M₁ M₂ r₂, ydRadfordProj_mem_ydCoinv r₂⟩
          (v * ydDualComul K G M₁ g) := rfl

private theorem d2InrRhsStep_add_v (m : ℕ) (z u : G) (wR : (ydCoinv K G M₁ M₂).toSubmodule)
    (r₂ : YDNicholsAlgebra K G (M₁ × M₂))
    (v₁ v₂ : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁))
    (y : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDDualHopf K G M₁)) :
    d2InrRhsStep m z u wR r₂ (v₁ + v₂) y =
      d2InrRhsStep m z u wR r₂ v₁ y + d2InrRhsStep m z u wR r₂ v₂ y := by
  induction y using BraidedTensor.inductionOn with
  | add_case _ _ ha hb => rw [map_add, map_add, map_add, ha, hb, add_add_add_comm]
  | btmul_case s g =>
    rw [d2InrRhsStep_btmul, d2InrRhsStep_btmul, d2InrRhsStep_btmul, add_mul, map_add,
      TensorProduct.tmul_add]

private theorem d2InrRhsStep_sum_v {ι : Type*} (m : ℕ) (z u : G)
    (wR : (ydCoinv K G M₁ M₂).toSubmodule) (r₂ : YDNicholsAlgebra K G (M₁ × M₂))
    (t : Finset ι) (F : ι → BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁))
    (y : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDDualHopf K G M₁)) :
    d2InrRhsStep m z u wR r₂ (∑ i ∈ t, F i) y =
      ∑ i ∈ t, d2InrRhsStep m z u wR r₂ (F i) y := by
  induction y using BraidedTensor.inductionOn with
  | add_case _ _ ha hb => simp only [map_add, ha, hb, Finset.sum_add_distrib]
  | btmul_case s g =>
    simp only [d2InrRhsStep_btmul, Finset.sum_mul, map_sum, TensorProduct.tmul_sum]

private theorem d2InrRhsStep_zero_v (m : ℕ) (z u : G) (wR : (ydCoinv K G M₁ M₂).toSubmodule)
    (r₂ : YDNicholsAlgebra K G (M₁ × M₂))
    (y : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDDualHopf K G M₁)) :
    d2InrRhsStep m z u wR r₂ 0 y = 0 := by
  induction y using BraidedTensor.inductionOn with
  | add_case _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | btmul_case s g => rw [d2InrRhsStep_btmul, zero_mul, map_zero, TensorProduct.tmul_zero]

private noncomputable def d2InrRhsPair (m : ℕ) (z u : G)
    (wR : (ydCoinv K G M₁ M₂).toSubmodule)
    (v : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) :
    BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂)) →ₗ[K]
      (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m) ⊗[K] YDSmashProd K G M₁ M₂ :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (r₁ r₂ : YDNicholsAlgebra K G (M₁ × M₂)) ↦
      d2InrRhsStep m z u wR r₂ v (ydCoinvRCoact K G M₁ M₂ r₁))
    (fun _ _ _ ↦ by rw [map_add, map_add])
    (fun _ _ _ ↦ by rw [map_smul, map_smul])
    (fun r₁ r₂ r₂' ↦ by
      induction ydCoinvRCoact K G M₁ M₂ r₁ using BraidedTensor.inductionOn with
      | add_case _ _ ha hb =>
        rw [map_add (d2InrRhsStep m z u wR _ v), map_add (d2InrRhsStep m z u wR _ v),
          map_add (d2InrRhsStep m z u wR _ v), ha, hb, add_add_add_comm]
      | btmul_case s g =>
        rw [d2InrRhsStep_btmul, d2InrRhsStep_btmul, d2InrRhsStep_btmul]
        induction v * ydDualComul K G M₁ g using BraidedTensor.inductionOn with
        | add_case _ _ ha hb =>
          rw [map_add (YDSmashProd.smashStep z 1 wR _), map_add (YDSmashProd.smashStep z 1 wR _),
            map_add (YDSmashProd.smashStep z 1 wR _), TensorProduct.tmul_add,
            TensorProduct.tmul_add, TensorProduct.tmul_add, ha, hb, add_add_add_comm]
        | btmul_case p₁ p₂ =>
          rw [YDSmashProd.smashStep_btmul, YDSmashProd.smashStep_btmul,
            YDSmashProd.smashStep_btmul]
          let hm := fun t ↦ (ydCoinv K G M₁ M₂).mul_mem (ydCoinvRAct_mem_ydCoinv wR.2 p₂)
            (ydRadfordProj_mem_ydCoinv t)
          have hsub : (⟨ydCoinvRAct K G M₁ M₂ wR.1 p₂ * ydRadfordProj K G M₁ M₂ (r₂ + r₂'),
              hm (r₂ + r₂')⟩ : (ydCoinv K G M₁ M₂).toSubmodule) =
              ⟨ydCoinvRAct K G M₁ M₂ wR.1 p₂ * ydRadfordProj K G M₁ M₂ r₂, hm r₂⟩ +
              ⟨ydCoinvRAct K G M₁ M₂ wR.1 p₂ * ydRadfordProj K G M₁ M₂ r₂', hm r₂'⟩ :=
            Subtype.ext (by
              change ydCoinvRAct K G M₁ M₂ wR.1 p₂ * ydRadfordProj K G M₁ M₂ (r₂ + r₂') =
                ydCoinvRAct K G M₁ M₂ wR.1 p₂ * ydRadfordProj K G M₁ M₂ r₂ +
                ydCoinvRAct K G M₁ M₂ wR.1 p₂ * ydRadfordProj K G M₁ M₂ r₂'
              rw [map_add, mul_add])
          rw [hsub, YDSmashProd.smash_add_right, TensorProduct.tmul_add])
    (fun k r₁ r₂ ↦ by
      induction ydCoinvRCoact K G M₁ M₂ r₁ using BraidedTensor.inductionOn with
      | add_case _ _ ha hb =>
        rw [map_add (d2InrRhsStep m z u wR _ v), map_add (d2InrRhsStep m z u wR _ v),
          smul_add, ha, hb]
      | btmul_case s g =>
        rw [d2InrRhsStep_btmul, d2InrRhsStep_btmul]
        induction v * ydDualComul K G M₁ g using BraidedTensor.inductionOn with
        | add_case _ _ ha hb =>
          rw [map_add (YDSmashProd.smashStep z 1 wR _), map_add (YDSmashProd.smashStep z 1 wR _),
            TensorProduct.tmul_add, TensorProduct.tmul_add, smul_add, ha, hb]
        | btmul_case p₁ p₂ =>
          rw [YDSmashProd.smashStep_btmul, YDSmashProd.smashStep_btmul]
          let hm := fun t ↦ (ydCoinv K G M₁ M₂).mul_mem (ydCoinvRAct_mem_ydCoinv wR.2 p₂)
            (ydRadfordProj_mem_ydCoinv t)
          have hsub : (⟨ydCoinvRAct K G M₁ M₂ wR.1 p₂ * ydRadfordProj K G M₁ M₂ (k • r₂),
              hm (k • r₂)⟩ : (ydCoinv K G M₁ M₂).toSubmodule) =
              k • ⟨ydCoinvRAct K G M₁ M₂ wR.1 p₂ * ydRadfordProj K G M₁ M₂ r₂, hm r₂⟩ :=
            Subtype.ext (by
              change ydCoinvRAct K G M₁ M₂ wR.1 p₂ * ydRadfordProj K G M₁ M₂ (k • r₂) =
                k • (ydCoinvRAct K G M₁ M₂ wR.1 p₂ * ydRadfordProj K G M₁ M₂ r₂)
              rw [map_smul, mul_smul_comm])
          rw [hsub, YDSmashProd.smash_smul_right, TensorProduct.tmul_smul])) ∘ₗ
    (BraidedTensor.toTensorEquiv K G _ _).toLinearMap

private theorem d2InrRhsPair_btmul (m : ℕ) (z u : G) (wR : (ydCoinv K G M₁ M₂).toSubmodule)
    (v : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁))
    (r₁ r₂ : YDNicholsAlgebra K G (M₁ × M₂)) :
    d2InrRhsPair m z u wR v (BraidedTensor.btmul r₁ r₂) =
      d2InrRhsStep m z u wR r₂ v (ydCoinvRCoact K G M₁ M₂ r₁) := rfl

private noncomputable def d2EvalMid (m : ℕ) (z u : G)
    (wR : (ydCoinv K G M₁ M₂).toSubmodule) (r₂ : YDNicholsAlgebra K G (M₁ × M₂))
    (v : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) :
    BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
        (BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) →ₗ[K]
      (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m) ⊗[K] YDSmashProd K G M₁ M₂ :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (s'' : YDNicholsAlgebra K G (M₁ × M₂))
        (q : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) ↦
      ((0 : Module.Dual K M₁),
        MonoidAlgebra.single (z * u) (1 : K) • ydReflProj K G M₁ M₂ m s'') ⊗ₜ[K]
        YDSmashProd.smashStep z 1 wR
          ⟨ydRadfordProj K G M₁ M₂ r₂, ydRadfordProj_mem_ydCoinv r₂⟩ (v * q))
    (fun _ _ _ ↦ by
      rw [map_add, smul_add, ← TensorProduct.add_tmul]; congr 1
      exact Prod.ext (add_zero _).symm rfl)
    (fun c _ _ ↦ by
      rw [map_smul, single_one_smul_smul, TensorProduct.smul_tmul']; congr 1
      exact Prod.ext (smul_zero c).symm rfl)
    (fun _ _ _ ↦ by rw [mul_add, map_add, TensorProduct.tmul_add])
    (fun _ _ _ ↦ by rw [mul_smul_comm, map_smul, TensorProduct.tmul_smul])) ∘ₗ
    (BraidedTensor.toTensorEquiv K G _ _).toLinearMap

private theorem d2EvalMid_btmul (m : ℕ) (z u : G) (wR : (ydCoinv K G M₁ M₂).toSubmodule)
    (r₂ s'' : YDNicholsAlgebra K G (M₁ × M₂))
    (v q : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) :
    d2EvalMid m z u wR r₂ v (BraidedTensor.btmul s'' q) =
      ((0 : Module.Dual K M₁),
        MonoidAlgebra.single (z * u) (1 : K) • ydReflProj K G M₁ M₂ m s'') ⊗ₜ[K]
        YDSmashProd.smashStep z 1 wR
          ⟨ydRadfordProj K G M₁ M₂ r₂, ydRadfordProj_mem_ydCoinv r₂⟩ (v * q) := rfl

private theorem ydSmashDiff2_inr_hA (m : ℕ) (u : G) (fu : YDDualHopf K G M₁)
    (w₀ : YDReflectedFactor K G M₁ M₂ m) (f₂ : YDDualHopf K G M₁)
    (c : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂))) :
    d2Pair m u fu
        (btMapLin (ydMulLeft (ydCoinvRAct K G M₁ M₂ w₀.toSubmodule.1 f₂)) LinearMap.id
          (btMapLin (ydRadfordProj K G M₁ M₂) LinearMap.id c)) =
      rYDToSmash m ⟨ydRadfordProj K G M₁ M₂
          (BraidedTensor.counitLeft (ydCounit K G (M₁ × M₂))
            (ydCounit_single_one_smul (K := K) (G := G)) c),
          ydRadfordProj_mem_ydCoinv _⟩
        (btMapLin
          ((ydActEquiv K G (YDNicholsAlgebra K G (M₁ × M₂)) u).toLinearMap ∘ₗ
            ydBidegProj K G M₁ M₂ m 1)
          (LinearMap.mulLeft K fu)
          (ydCoinvRCoact K G M₁ M₂ (ydCoinvRAct K G M₁ M₂ w₀.toSubmodule.1 f₂))) := by
  induction c using BraidedTensor.inductionOn with
  | add_case c₁ c₂ ha hb =>
    have hsub : (⟨ydRadfordProj K G M₁ M₂
          (BraidedTensor.counitLeft (ydCounit K G (M₁ × M₂))
            (ydCounit_single_one_smul (K := K) (G := G)) (c₁ + c₂)),
          ydRadfordProj_mem_ydCoinv _⟩ : (ydCoinv K G M₁ M₂).toSubmodule) =
        ⟨ydRadfordProj K G M₁ M₂
          (BraidedTensor.counitLeft (ydCounit K G (M₁ × M₂))
            (ydCounit_single_one_smul (K := K) (G := G)) c₁),
          ydRadfordProj_mem_ydCoinv _⟩ +
        ⟨ydRadfordProj K G M₁ M₂
          (BraidedTensor.counitLeft (ydCounit K G (M₁ × M₂))
            (ydCounit_single_one_smul (K := K) (G := G)) c₂),
          ydRadfordProj_mem_ydCoinv _⟩ :=
      Subtype.ext (by
        change ydRadfordProj K G M₁ M₂ (BraidedTensor.counitLeft _ _ (c₁ + c₂)) =
          ydRadfordProj K G M₁ M₂ (BraidedTensor.counitLeft _ _ c₁) +
          ydRadfordProj K G M₁ M₂ (BraidedTensor.counitLeft _ _ c₂)
        rw [map_add, map_add])
    rw [map_add (btMapLin _ _), map_add (btMapLin _ _), map_add (d2Pair m u fu),
      ha, hb, hsub, rYDToSmash_add_r]
  | btmul_case r₁ r₂ =>
    rw [btMapLin_btmul, btMapLin_btmul, LinearMap.id_apply, LinearMap.id_apply,
      ydMulLeft_apply, d2Pair_btmul, ← d2Step_btMapLin_ydBidegProj,
      btMapLin_ydBidegProj_ydCoinvRCoact_mul_ydCoinvRAct w₀.toSubmodule.2 f₂
        (ydRadfordProj_mem_ydCoinv r₁),
      map_smul, ydCounit_ydRadfordProj, BraidedTensor.counitLeft_btmul]
    induction ydCoinvRCoact K G M₁ M₂ (ydCoinvRAct K G M₁ M₂ w₀.toSubmodule.1 f₂)
        using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => rw [map_add, map_add, map_add, map_add, smul_add, h₁, h₂]
    | btmul_case s g =>
      rw [btMapLin_btmul, btMapLin_btmul, LinearMap.id_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, ydActEquiv_apply, LinearMap.mulLeft_apply,
        d2Step_btmul, rYDToSmash_btmul, ydReflProj_single_one_smul,
        ydReflProj_ydBidegProj, ← TensorProduct.tmul_smul]
      congr 2
      have hsub : (⟨ydRadfordProj K G M₁ M₂ (ydCounit K G (M₁ × M₂) r₁ • r₂),
            ydRadfordProj_mem_ydCoinv _⟩ : (ydCoinv K G M₁ M₂).toSubmodule) =
          ydCounit K G (M₁ × M₂) r₁ •
            ⟨ydRadfordProj K G M₁ M₂ r₂, ydRadfordProj_mem_ydCoinv r₂⟩ :=
        Subtype.ext (map_smul _ _ _)
      rw [hsub, YDSmashProd.smash_smul_right]

private theorem ydSmashDiff2_inr_split (m : ℕ) (z : G) (w₀ : YDReflectedFactor K G M₁ M₂ m)
    (r : (ydCoinv K G M₁ M₂).toSubmodule)
    (v : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) :
    ydSmashDiff2 m (YDSmashProd.smashStep z 1 ⟨w₀.toSubmodule.1, w₀.toSubmodule.2.1⟩ r v) =
      rYDToSmash m r (rYDMap K G M₁ M₂ m z w₀.toSubmodule.1 v) +
        d2TermB m z w₀.toSubmodule.1 (ydCoinvComul K G M₁ M₂ r.1) v := by
  induction v using BraidedTensor.inductionOn with
  | add_case _ _ ha hb => simp only [map_add, ha, hb, add_add_add_comm]
  | btmul_case f₁ f₂ =>
    rw [YDSmashProd.smashStep_btmul, one_mul]
    conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) f₁, Finset.smul_sum,
      YDSmashProd.smash_sum_left, map_sum]
    rw [rYDMap_btmul, map_sum, d2TermB_btmul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [ydSmashDiff2_smash_of_mem_weightSpace m
      (ydAct_mem_weightSpace z x₁ (weightProj_mem_weightSpace x₁ f₁))]
    change d2Pair m (conjAct z x₁) _
      (ydCoinvComul K G M₁ M₂ (ydCoinvRAct K G M₁ M₂ w₀.toSubmodule.1 f₂ * r.1)) = _
    rw [ydCoinvComul_mul_ydCoinvRAct w₀.toSubmodule.2 f₂ r.1, map_add]
    congr 1
    rw [← btMapLin_ydRadfordProj_ydCoinvComul r.1, ydSmashDiff2_inr_hA, counitLeft_ydCoinvComul]
    have hr_eq : (⟨ydRadfordProj K G M₁ M₂ r.1, ydRadfordProj_mem_ydCoinv r.1⟩ :
        (ydCoinv K G M₁ M₂).toSubmodule) = r := Subtype.ext (ydRadfordProj_of_mem_ydCoinv r.2)
    rw [hr_eq]

omit [Fintype G] [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem btmul_mul_btmul_one_left (a b c : YDNicholsAlgebra K G (M₁ × M₂)) :
    BraidedTensor.btmul (K := K) (G := G) a b * BraidedTensor.btmul 1 c =
      BraidedTensor.btmul a (b * c) := by
  rw [BraidedTensor.btmul_eq_inl_mul_inr, ← BraidedTensor.inr_apply, mul_assoc, ← map_mul,
    ← BraidedTensor.btmul_eq_inl_mul_inr]

private theorem d2TermB_midL_inner {m : ℕ} {z u x₁ x₂ : G} (hx12 : x₁ * x₂ = u)
    (wR : (ydCoinv K G M₁ M₂).toSubmodule)
    (f₁' : YDDualHopf K G M₁) {f₂' : YDDualHopf K G M₁}
    (hf₂' : f₂' ∈ weightSpace K G (YDDualHopf K G M₁) x₂)
    (h₂ : YDDualHopf K G M₁) (r₂ : YDNicholsAlgebra K G (M₁ × M₂))
    (t : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDDualHopf K G M₁)) :
    d2Step m (conjAct z x₁) (MonoidAlgebra.single z (1 : K) • f₁')
        ⟨ydCoinvRAct K G M₁ M₂ wR.1 (f₂' * h₂) * ydRadfordProj K G M₁ M₂ r₂,
          (ydCoinv K G M₁ M₂).mul_mem (ydCoinvRAct_mem_ydCoinv wR.2 _)
            (ydRadfordProj_mem_ydCoinv r₂)⟩
        (MonoidAlgebra.single (z * x₂) (1 : K) • t) =
      d2EvalMid m z u wR r₂ (BraidedTensor.btmul f₁' f₂')
        (btAssoc K G _ _ _ (BraidedTensor.btmul t h₂)) := by
  induction t using BraidedTensor.inductionOn with
  | add_case _ _ ha hb =>
    rw [smul_add, map_add (d2Step m _ _ _), BraidedTensor.add_btmul, map_add (btAssoc K G _ _ _),
      map_add (d2EvalMid m _ _ _ _ _), ha, hb]
  | btmul_case s'' h₁ =>
    rw [BraidedTensor.single_one_smul_btmul, d2Step_btmul, btAssoc_btmul, d2EvalMid_btmul,
      BraidedTensor.btmul_mul_btmul_of_mem_weightSpace hf₂', YDSmashProd.smashStep_btmul]
    congr 1
    · refine Prod.ext rfl ?_
      have hgrp : conjAct z x₁ * (z * x₂) = z * u := by rw [conjAct_apply, ← hx12]; group
      rw [ydReflProj_single_one_smul, ← mul_smul, MonoidAlgebra.single_mul_single, one_mul, hgrp]
    · congr 1
      rw [one_mul, IsYDAlgebra.smul_mul, ← mul_smul, MonoidAlgebra.single_mul_single, one_mul]

private theorem d2TermB_midL {m : ℕ} {z u x₁ x₂ : G} (hx12 : x₁ * x₂ = u)
    {w₀ : YDReflectedFactor K G M₁ M₂ m}
    (hwz : w₀.toSubmodule.1 ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) z)
    (f₁' : YDDualHopf K G M₁) {f₂' : YDDualHopf K G M₁}
    (hf₂' : f₂' ∈ weightSpace K G (YDDualHopf K G M₁) x₂)
    (r₂ : YDNicholsAlgebra K G (M₁ × M₂))
    (y : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDDualHopf K G M₁)) :
    d2Pair m (conjAct z x₁) (MonoidAlgebra.single z (1 : K) • f₁')
        (rCoactRActMap K G M₁ M₂ (ydCoinvRAct K G M₁ M₂ w₀.toSubmodule.1 f₂') y *
          BraidedTensor.btmul 1 r₂) =
      d2EvalMid m z u ⟨w₀.toSubmodule.1, (mem_ydCoinvBideg_iff.mp w₀.toSubmodule.2).1⟩ r₂
        (BraidedTensor.btmul f₁' f₂')
        (btAssoc K G _ _ _ (btMapLin (ydCoinvRCoact K G M₁ M₂) LinearMap.id y)) := by
  have hwf2_wt : ydCoinvRAct K G M₁ M₂ w₀.toSubmodule.1 f₂' ∈
      weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) (z * x₂) :=
    ydCoinvRAct_mem_weightSpace hwz hf₂'
  induction y using BraidedTensor.inductionOn with
  | add_case _ _ ha hb => simp only [map_add, add_mul, ha, hb]
  | btmul_case s' h₂ =>
    rw [rCoactRActMap_btmul, Finset.sum_eq_single (z * x₂)]
    · rw [weightProj_of_mem hwf2_wt, btmul_mul_btmul_one_left, d2Pair_btmul,
        ydCoinvRCoact_single_one_smul, btMapLin_btmul, LinearMap.id_apply]
      have hw0R : w₀.toSubmodule.1 ∈ ydCoinv K G M₁ M₂ :=
        (mem_ydCoinvBideg_iff.mp w₀.toSubmodule.2).1
      have hsub_r : (⟨ydRadfordProj K G M₁ M₂
          (ydCoinvRAct K G M₁ M₂ (ydCoinvRAct K G M₁ M₂ w₀.toSubmodule.1 f₂') h₂ * r₂),
          ydRadfordProj_mem_ydCoinv _⟩ : (ydCoinv K G M₁ M₂).toSubmodule) =
          ⟨ydCoinvRAct K G M₁ M₂ w₀.toSubmodule.1 (f₂' * h₂) *
            ydRadfordProj K G M₁ M₂ r₂,
            (ydCoinv K G M₁ M₂).mul_mem
              (ydCoinvRAct_mem_ydCoinv hw0R _)
              (ydRadfordProj_mem_ydCoinv r₂)⟩ := Subtype.ext (by
        dsimp only
        rw [ydRadfordProj_mul_of_mem_ydCoinv
          (ydCoinvRAct_mem_ydCoinv (ydCoinvRAct_mem_ydCoinv hw0R _) _),
          ydCoinvRAct_mul_right])
      rw [hsub_r]
      exact d2TermB_midL_inner hx12 ⟨w₀.toSubmodule.1, hw0R⟩ f₁' hf₂' h₂ r₂
        (ydCoinvRCoact K G M₁ M₂ s')
    · intro k _ hkz
      rw [weightProj_of_mem_of_ne hkz hwf2_wt, map_zero, LinearMap.zero_apply,
        BraidedTensor.btmul_zero]
    · intro hk; exact absurd (Finset.mem_univ (z * x₂)) hk

private theorem d2TermB_midR (m : ℕ) (z u : G) (wR : (ydCoinv K G M₁ M₂).toSubmodule)
    (r₂ : YDNicholsAlgebra K G (M₁ × M₂)) (f₁' f₂' : YDDualHopf K G M₁)
    (y : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDDualHopf K G M₁)) :
    d2EvalMid m z u wR r₂ (BraidedTensor.btmul f₁' f₂')
        (btMapLin LinearMap.id (ydDualComul K G M₁).toLinearMap y) =
      d2InrRhsStep m z u wR r₂ (BraidedTensor.btmul f₁' f₂') y := by
  induction y using BraidedTensor.inductionOn with
  | add_case _ _ ha hb => simp only [map_add, ha, hb]
  | btmul_case s g =>
    rw [btMapLin_btmul, LinearMap.id_apply, AlgHom.toLinearMap_apply, d2EvalMid_btmul,
      d2InrRhsStep_btmul]

private theorem d2TermB_weightProj_eq {m : ℕ} {z u : G} {w₀ : YDReflectedFactor K G M₁ M₂ m}
    (hwz : w₀.toSubmodule.1 ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) z)
    (v : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁))
    (c : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂))) :
    d2TermB m z w₀.toSubmodule.1 c (weightProj K G _ u v) =
      d2InrRhsPair m z u ⟨w₀.toSubmodule.1, (mem_ydCoinvBideg_iff.mp w₀.toSubmodule.2).1⟩
        (weightProj K G _ u v) c := by
  induction c using BraidedTensor.inductionOn with
  | add_case _ _ hc₁ hc₂ => rw [d2TermB_add_c, map_add, hc₁, hc₂]
  | btmul_case r₁ r₂ =>
    rw [d2InrRhsPair_btmul]
    induction v using BraidedTensor.inductionOn with
    | add_case _ _ hv₁ hv₂ =>
      rw [map_add, map_add, d2InrRhsStep_add_v, hv₁, hv₂]
    | btmul_case f₁ f₂ =>
      rw [← ydSum_weightProj (K := K) (G := G) f₁, BraidedTensor.sum_btmul, map_sum, map_sum,
        d2InrRhsStep_sum_v]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [← ydSum_weightProj (K := K) (G := G) f₂, BraidedTensor.btmul_sum, map_sum, map_sum,
        d2InrRhsStep_sum_v]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      set f₁' := weightProj K G (YDDualHopf K G M₁) x₁ f₁
      set f₂' := weightProj K G (YDDualHopf K G M₁) x₂ f₂
      have hf₁' : f₁' ∈ weightSpace K G (YDDualHopf K G M₁) x₁ := weightProj_mem_weightSpace x₁ f₁
      have hf₂' : f₂' ∈ weightSpace K G (YDDualHopf K G M₁) x₂ := weightProj_mem_weightSpace x₂ f₂
      have hf12 := BraidedTensor.btmul_mem_weightSpace hf₁' hf₂'
      by_cases hx12 : x₁ * x₂ = u
      · rw [weightProj_of_mem (hx12 ▸ hf12), d2TermB_btmul, Finset.sum_eq_single x₁]
        · rw [weightProj_of_mem hf₁', ydCoinvBraidMul_btmul, ydCoinvBraid_eq_rCoact_rAct,
            d2TermB_midL hx12 hwz f₁' hf₂' r₂, btAssoc_btMapLin_ydCoinvRCoact, d2TermB_midR]
        · intro x₁' _ hx1'; rw [weightProj_of_mem_of_ne hx1' hf₁', smul_zero, d2Pair_zero_fu]
        · intro hx; exact absurd (Finset.mem_univ x₁) hx
      · rw [weightProj_of_mem_of_ne (Ne.symm hx12) hf12, map_zero, d2InrRhsStep_zero_v]

private theorem ydSmashDiff2_inr_mul {m : ℕ}
    (hmax : ∀ k : ℕ, m < k → ydCoinvBideg K G M₁ M₂ k 1 = ⊥)
    (w : YDReflectedFactor K G M₁ M₂ m) (a : YDSmashProd K G M₁ M₂) :
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G
      (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m)
    ydSmashDiff2 m (ydSmashEmbed K G M₁ M₂ m (0, w) * a) =
      (0, w) ⊗ₜ[K] a +
        braidStepAlg (ydSmashEmbed K G M₁ M₂ m) (0, w) (ydSmashDiff2 m a) := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G
    (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m)
  dsimp only
  have hhom : ∀ {z : G} {w₀ : YDReflectedFactor K G M₁ M₂ m},
      w₀ ∈ weightSpace K G (YDReflectedFactor K G M₁ M₂ m) z →
      ydSmashDiff2 m (ydSmashEmbed K G M₁ M₂ m (0, w₀) * a) =
        (0, w₀) ⊗ₜ[K] a +
          braidStepAlg (ydSmashEmbed K G M₁ M₂ m) (0, w₀) (ydSmashDiff2 m a) := by
    intro z w₀ hw₀
    have hw_prod : ((0 : Module.Dual K M₁), w₀) ∈
        weightSpace K G (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m) z :=
      mem_weightSpace_prod_iff.mpr ⟨Submodule.zero_mem _, hw₀⟩
    have hwz := YDReflectedFactor.mem_weightSpace_iff.mp hw₀
    induction a using YDSmashProd.inductionOn with
    | add_case _ _ h₁ h₂ =>
      simp only [mul_add, map_add, TensorProduct.tmul_add, h₁, h₂, add_add_add_comm]
    | smash_case f r =>
      have hfu_case : ∀ {u : G} {fu : YDDualHopf K G M₁},
          fu ∈ weightSpace K G (YDDualHopf K G M₁) u →
          ydSmashDiff2 m (ydSmashEmbed K G M₁ M₂ m (0, w₀) * YDSmashProd.smash fu r) =
            (0, w₀) ⊗ₜ[K] YDSmashProd.smash fu r +
              braidStepAlg (ydSmashEmbed K G M₁ M₂ m) (0, w₀)
                (ydSmashDiff2 m (YDSmashProd.smash fu r)) := fun {u} {fu} hfu ↦ by
        rw [ydSmashEmbed_inr, YDSmashProd.smash_mul_smash_of_mem_weightSpace 1 fu hwz,
          ydSmashDiff2_smash_of_mem_weightSpace m hfu, ydSmashDiff2_inr_split,
          ydCoinv_rYD_max hmax w₀.toSubmodule.2 hwz fu, rYDToSmash_btmul, ydReflProj_self]
        congr 1
        have hBfinal : ∀ c : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
            (YDNicholsAlgebra K G (M₁ × M₂)),
            d2TermB m z w₀.toSubmodule.1 c (ydDualComul K G M₁ fu) =
              braidStepAlg (ydSmashEmbed K G M₁ M₂ m) (0, w₀) (d2Pair m u fu c) := fun c ↦ by
          rw [← weightProj_of_mem (ydDualComul_mem_weightSpace hfu), d2TermB_weightProj_eq hwz,
            weightProj_of_mem (ydDualComul_mem_weightSpace hfu)]
          induction c using BraidedTensor.inductionOn with
          | add_case _ _ hc₁ hc₂ => simp only [map_add, hc₁, hc₂]
          | btmul_case r₁ r₂ =>
            rw [d2InrRhsPair_btmul, d2Pair_btmul]
            induction ydCoinvRCoact K G M₁ M₂ r₁ using BraidedTensor.inductionOn with
            | add_case _ _ ha hb => simp only [map_add, ha, hb]
            | btmul_case s g =>
              rw [d2InrRhsStep_btmul, d2Step_btmul,
                braidStepAlg_yd_tmul (ydSmashEmbed K G M₁ M₂ m) hw_prod, ydSmashEmbed_inr,
                YDSmashProd.smash_mul_smash_of_mem_weightSpace 1 (fu * g) hwz,
                map_mul (ydDualComul K G M₁)]
              congr 1; refine Prod.ext ?_ ?_
              · change (0 : Module.Dual K M₁) = MonoidAlgebra.single z (1 : K) • 0; rw [smul_zero]
              · change MonoidAlgebra.single (z * u) (1 : K) • _ =
                  MonoidAlgebra.single z (1 : K) • (MonoidAlgebra.single u (1 : K) • _)
                rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul]
        exact hBfinal (ydCoinvComul K G M₁ M₂ r.1)
      conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) f, YDSmashProd.smash_sum_left,
        Finset.mul_sum, map_sum]
      conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) f, YDSmashProd.smash_sum_left,
        TensorProduct.tmul_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ hfu_case (weightProj_mem_weightSpace u f)
  conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) w]
  conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) w]
  have hpair : ∀ s : Finset G, ((0 : Module.Dual K M₁),
      ∑ z ∈ s, weightProj K G (YDReflectedFactor K G M₁ M₂ m) z w) =
      ∑ z ∈ s, ((0 : Module.Dual K M₁), weightProj K G (YDReflectedFactor K G M₁ M₂ m) z w) :=
    fun s ↦ Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
  rw [hpair, map_sum, Finset.sum_mul, map_sum, TensorProduct.sum_tmul, map_sum,
    LinearMap.sum_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ ↦ hhom (weightProj_mem_weightSpace z w)

variable (K G M₁ M₂) in
/-- Total braided left differential `D = D₁ + D₂ : H # R →ₗ[K] (M₁* × W_m) ⊗[K] (H # R)`. -/
noncomputable def ydSmashLeftDiff (m : ℕ) :
    YDSmashProd K G M₁ M₂ →ₗ[K]
      (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m) ⊗[K] YDSmashProd K G M₁ M₂ :=
  ydSmashDiff1 K G M₁ M₂ m + ydSmashDiff2 m

@[simp] theorem ydSmashLeftDiff_one (m : ℕ) :
    ydSmashLeftDiff K G M₁ M₂ m 1 = 0 := by
  change ydSmashDiff1 K G M₁ M₂ m 1 + ydSmashDiff2 m 1 = 0
  rw [ydSmashDiff1_one, ydSmashDiff2_one, add_zero]

theorem ydSmashLeftDiff_mul {m : ℕ}
    (hmax : ∀ k : ℕ, m < k → ydCoinvBideg K G M₁ M₂ k 1 = ⊥)
    (v : Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m) (a : YDSmashProd K G M₁ M₂) :
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G
      (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m)
    ydSmashLeftDiff K G M₁ M₂ m (ydSmashEmbed K G M₁ M₂ m v * a) =
      v ⊗ₜ[K] a +
        braidStepAlg (ydSmashEmbed K G M₁ M₂ m) v (ydSmashLeftDiff K G M₁ M₂ m a) := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G
    (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m)
  dsimp only
  rw [show v = (v.1, 0) + (0, v.2) from Prod.ext (add_zero v.1).symm (zero_add v.2).symm,
    map_add, add_mul, map_add, TensorProduct.add_tmul, map_add, LinearMap.add_apply]
  have h1 : ydSmashLeftDiff K G M₁ M₂ m (ydSmashEmbed K G M₁ M₂ m (v.1, 0) * a) =
      (v.1, 0) ⊗ₜ[K] a +
        braidStepAlg (ydSmashEmbed K G M₁ M₂ m) (v.1, 0) (ydSmashLeftDiff K G M₁ M₂ m a) := by
    change ydSmashDiff1 K G M₁ M₂ m _ + ydSmashDiff2 m _ =
      (v.1, 0) ⊗ₜ[K] a + braidStepAlg (ydSmashEmbed K G M₁ M₂ m) (v.1, 0)
        (ydSmashDiff1 K G M₁ M₂ m a + ydSmashDiff2 m a)
    rw [ydSmashDiff1_inl_mul, ydSmashDiff2_inl_mul, map_add]
    abel
  have h2 : ydSmashLeftDiff K G M₁ M₂ m (ydSmashEmbed K G M₁ M₂ m (0, v.2) * a) =
      (0, v.2) ⊗ₜ[K] a +
        braidStepAlg (ydSmashEmbed K G M₁ M₂ m) (0, v.2) (ydSmashLeftDiff K G M₁ M₂ m a) := by
    change ydSmashDiff1 K G M₁ M₂ m _ + ydSmashDiff2 m _ =
      (0, v.2) ⊗ₜ[K] a + braidStepAlg (ydSmashEmbed K G M₁ M₂ m) (0, v.2)
        (ydSmashDiff1 K G M₁ M₂ m a + ydSmashDiff2 m a)
    rw [ydSmashDiff1_inr_mul, ydSmashDiff2_inr_mul hmax, map_add]
    abel
  rw [h1, h2]
  abel

end SmashDiffRight

/-! ### 2. Radical Inclusion and Reflected Dimension Inequalities -/

section ReflectionBounds

variable {K G M₁ M₂ : Type*} [Field K] [Group G] [Fintype G]
variable [AddCommGroup M₁] [Module K M₁] [Module (MonoidAlgebra K G) M₁]
variable [IsScalarTower K (MonoidAlgebra K G) M₁]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₁] [YetterDrinfeldModule K G M₁]
variable [AddCommGroup M₂] [Module K M₂] [Module (MonoidAlgebra K G) M₂]
variable [IsScalarTower K (MonoidAlgebra K G) M₂]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₂] [YetterDrinfeldModule K G M₂]

private theorem ydSmashLift_weightProj_mem [Module.Finite K (YDNicholsAlgebra K G M₁)] (m : ℕ) :
    let V' := Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m
    let _ := prodBidegComoduleBase K (Module.Dual K M₁) (YDReflectedFactor K G M₁ M₂ m)
    let _ := tensorComodule K (Multiplicative (ℤ × ℤ)) V'
    ∀ u : TensorAlgebra K V',
      (∀ a b : ℤ, (a < 0 ∨ b < 0) →
        weightProj K (Multiplicative (ℤ × ℤ)) (TensorAlgebra K V')
          (Multiplicative.ofAdd (a, b)) u = 0) ∧
      (∀ p q : ℕ, TensorAlgebra.lift K (ydSmashEmbed K G M₁ M₂ m)
          (weightProj K (Multiplicative (ℤ × ℤ)) (TensorAlgebra K V')
            (Multiplicative.ofAdd ((p : ℤ), (q : ℤ))) u) ∈
        YDSmashProd.ydSmashBidegSpace K G M₁ M₂ m p q) := by
  intro V' _ _ u
  induction u using TensorAlgebra.induction with
  | algebraMap r =>
    have hr : algebraMap K (TensorAlgebra K V') r ∈
        weightSpace K (Multiplicative (ℤ × ℤ)) (TensorAlgebra K V')
          (Multiplicative.ofAdd ((0 : ℤ), (0 : ℤ))) := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r one_mem_weightSpace_tensor
    refine ⟨fun a b hab ↦ weightProj_of_mem_of_ne (fun heq ↦ ?_) hr, fun p q ↦ ?_⟩
    · have h' : a = 0 ∧ b = 0 := by simpa using congrArg Multiplicative.toAdd heq
      omega
    · by_cases hpq : p = 0 ∧ q = 0
      · rcases hpq with ⟨rfl, rfl⟩
        simp only [Nat.cast_zero]
        rw [weightProj_of_mem hr, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r (YDSmashProd.one_mem_ydSmashBidegSpace m)
      · rw [weightProj_of_mem_of_ne (fun heq ↦ hpq (by
            have h' := congrArg Multiplicative.toAdd heq
            simp only [toAdd_ofAdd, Prod.mk.injEq, Nat.cast_eq_zero] at h'
            exact h')) hr, map_zero]
        exact Submodule.zero_mem _
  | ι v =>
    have hsplit : v = (v.1, 0) + (0, v.2) := Prod.ext (add_zero v.1).symm (zero_add v.2).symm
    have h1 : TensorAlgebra.ι K (v.1, (0 : YDReflectedFactor K G M₁ M₂ m)) ∈
        weightSpace K (Multiplicative (ℤ × ℤ)) (TensorAlgebra K V')
          (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) := by
      let _ := constWeightComodule K (Multiplicative (ℤ × ℤ)) (Module.Dual K M₁)
        (Multiplicative.ofAdd (1, 0))
      let _ := constWeightComodule K (Multiplicative (ℤ × ℤ)) (YDReflectedFactor K G M₁ M₂ m)
        (Multiplicative.ofAdd (0, 1))
      exact ι_mem_weightSpace_tensor (mem_weightSpace_prod_iff.mpr
        ⟨mem_weightSpace_constWeight K _ _ _ v.1, Submodule.zero_mem _⟩)
    have h2 : TensorAlgebra.ι K ((0 : Module.Dual K M₁), v.2) ∈
        weightSpace K (Multiplicative (ℤ × ℤ)) (TensorAlgebra K V')
          (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))) := by
      let _ := constWeightComodule K (Multiplicative (ℤ × ℤ)) (Module.Dual K M₁)
        (Multiplicative.ofAdd (1, 0))
      let _ := constWeightComodule K (Multiplicative (ℤ × ℤ)) (YDReflectedFactor K G M₁ M₂ m)
        (Multiplicative.ofAdd (0, 1))
      exact ι_mem_weightSpace_tensor (mem_weightSpace_prod_iff.mpr
        ⟨Submodule.zero_mem _, mem_weightSpace_constWeight K _ _ _ v.2⟩)
    refine ⟨fun a b hab ↦ ?_, fun p q ↦ ?_⟩
    · rw [hsplit, map_add, map_add,
        weightProj_of_mem_of_ne (fun heq ↦ by
          have h' : a = 1 ∧ b = 0 := by simpa using congrArg Multiplicative.toAdd heq
          omega) h1,
        weightProj_of_mem_of_ne (fun heq ↦ by
          have h' : a = 0 ∧ b = 1 := by simpa using congrArg Multiplicative.toAdd heq
          omega) h2, add_zero]
    · rw [hsplit, map_add, map_add, map_add]
      refine Submodule.add_mem _ ?_ ?_
      · by_cases h10 : p = 1 ∧ q = 0
        · rcases h10 with ⟨rfl, rfl⟩
          simp only [Nat.cast_one, Nat.cast_zero]
          rw [weightProj_of_mem h1, TensorAlgebra.lift_ι_apply, ydSmashEmbed_inl]
          exact YDSmashProd.ydDualEmbed₁_smash_one_mem_ydSmashBidegSpace m v.1
        · rw [weightProj_of_mem_of_ne (fun heq ↦ h10 (by
              have h' := congrArg Multiplicative.toAdd heq
              simp only [toAdd_ofAdd, Prod.mk.injEq, Nat.cast_eq_one, Nat.cast_eq_zero] at h'
              exact h')) h1, map_zero]
          exact Submodule.zero_mem _
      · by_cases h01 : p = 0 ∧ q = 1
        · rcases h01 with ⟨rfl, rfl⟩
          simp only [Nat.cast_zero, Nat.cast_one]
          rw [weightProj_of_mem h2, TensorAlgebra.lift_ι_apply, ydSmashEmbed_inr]
          exact YDSmashProd.one_smash_mem_ydSmashBidegSpace_zero_one v.2.toSubmodule.2.2
        · rw [weightProj_of_mem_of_ne (fun heq ↦ h01 (by
              have h' := congrArg Multiplicative.toAdd heq
              simp only [toAdd_ofAdd, Prod.mk.injEq, Nat.cast_eq_zero, Nat.cast_eq_one] at h'
              exact h')) h2, map_zero]
          exact Submodule.zero_mem _
  | mul x y ihx ihy =>
    have hnn : ∀ {w : TensorAlgebra K V'},
        (∀ a b : ℤ, (a < 0 ∨ b < 0) →
          weightProj K (Multiplicative (ℤ × ℤ)) (TensorAlgebra K V')
            (Multiplicative.ofAdd (a, b)) w = 0) →
        ∀ c ∈ (weightDecomposition K (Multiplicative (ℤ × ℤ)) (TensorAlgebra K V') w).support,
          0 ≤ (Multiplicative.toAdd c).1 ∧ 0 ≤ (Multiplicative.toAdd c).2 := fun hw c hc ↦ by
      by_contra hlt; push Not at hlt
      exact Finsupp.mem_support_iff.mp hc (by
        rw [weightDecomposition_apply]
        have h' : (Multiplicative.toAdd c).1 < 0 ∨ (Multiplicative.toAdd c).2 < 0 := by
          by_cases h1 : 0 ≤ (Multiplicative.toAdd c).1
          · exact Or.inr (hlt h1)
          · exact Or.inl (lt_of_not_ge h1)
        simpa using hw _ _ h')
    refine ⟨fun a b hab ↦ ?_, fun p q ↦ ?_⟩
    · rw [← weightDecomposition_sum (R := K) (G := Multiplicative (ℤ × ℤ)) x,
        ← weightDecomposition_sum (R := K) (G := Multiplicative (ℤ × ℤ)) y,
        Finsupp.sum, Finsupp.sum, Finset.sum_mul, map_sum]
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [weightDecomposition_apply, weightDecomposition_apply]
      have hcn := hnn ihx.1 c hc
      have hdn := hnn ihy.1 d hd
      refine weightProj_of_mem_of_ne (fun heq ↦ ?_)
        (mul_mem_weightSpace_tensor (weightProj_mem_weightSpace c x)
          (weightProj_mem_weightSpace d y))
      have h1 := congrArg (fun z ↦ (Multiplicative.toAdd z).1) heq
      have h2 := congrArg (fun z ↦ (Multiplicative.toAdd z).2) heq
      simp only [toAdd_ofAdd, toAdd_mul, Prod.fst_add, Prod.snd_add] at h1 h2
      omega
    · rw [← weightDecomposition_sum (R := K) (G := Multiplicative (ℤ × ℤ)) x,
        ← weightDecomposition_sum (R := K) (G := Multiplicative (ℤ × ℤ)) y,
        Finsupp.sum, Finsupp.sum, Finset.sum_mul, map_sum, map_sum]
      refine Submodule.sum_mem _ fun c hc ↦ ?_
      rw [Finset.mul_sum, map_sum, map_sum]
      refine Submodule.sum_mem _ fun d hd ↦ ?_
      rw [weightDecomposition_apply, weightDecomposition_apply]
      have hcn := hnn ihx.1 c hc
      have hdn := hnn ihy.1 d hd
      obtain ⟨p₁, hp₁⟩ := Int.eq_ofNat_of_zero_le hcn.1
      obtain ⟨q₁, hq₁⟩ := Int.eq_ofNat_of_zero_le hcn.2
      obtain ⟨p₂, hp₂⟩ := Int.eq_ofNat_of_zero_le hdn.1
      obtain ⟨q₂, hq₂⟩ := Int.eq_ofNat_of_zero_le hdn.2
      have hceq : c = Multiplicative.ofAdd ((p₁ : ℤ), (q₁ : ℤ)) :=
        Multiplicative.toAdd.injective (Prod.ext (by simpa using hp₁) (by simpa using hq₁))
      have hdeq : d = Multiplicative.ofAdd ((p₂ : ℤ), (q₂ : ℤ)) :=
        Multiplicative.toAdd.injective (Prod.ext (by simpa using hp₂) (by simpa using hq₂))
      have hmul_wt := mul_mem_weightSpace_tensor (weightProj_mem_weightSpace c x)
        (weightProj_mem_weightSpace d y)
      by_cases hcd : c * d = Multiplicative.ofAdd ((p : ℤ), (q : ℤ))
      · rw [weightProj_of_mem (hcd ▸ hmul_wt), map_mul, hceq, hdeq]
        have hpq_eq : p₁ + p₂ = p ∧ q₁ + q₂ = q := by
          have h' := congrArg Multiplicative.toAdd hcd
          rw [hceq, hdeq] at h'
          simp only [toAdd_mul, toAdd_ofAdd, Prod.mk_add_mk, Prod.mk.injEq] at h'
          exact ⟨by omega, by omega⟩
        rw [← hpq_eq.1, ← hpq_eq.2]
        exact YDSmashProd.mul_mem_ydSmashBidegSpace (ihx.2 p₁ q₁) (ihy.2 p₂ q₂)
      · rw [weightProj_of_mem_of_ne (Ne.symm hcd) hmul_wt, map_zero]
        exact Submodule.zero_mem _
  | add x y ihx ihy =>
    refine ⟨fun a b hab ↦ by rw [map_add, ihx.1 a b hab, ihy.1 a b hab, add_zero],
      fun p q ↦ by rw [map_add, map_add]; exact Submodule.add_mem _ (ihx.2 p q) (ihy.2 p q)⟩

theorem ker_ydSmashLift_le_radical [Module.Finite K (YDNicholsAlgebra K G M₁)] {m : ℕ}
    (hmax : ∀ k : ℕ, m < k → ydCoinvBideg K G M₁ M₂ k 1 = ⊥) :
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G
      (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m)
    ∀ u : TensorAlgebra K (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m),
      TensorAlgebra.lift K (ydSmashEmbed K G M₁ M₂ m) u = 0 →
        u ∈ braidedNicholsRadical K (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m) := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G
    (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m)
  exact ker_lift_le_braidedNicholsRadical
    (YDSmashProd.ydSmashCounit K G M₁ M₂)
    (ydSmashEmbed K G M₁ M₂ m)
    (ydSmashLeftDiff K G M₁ M₂ m)
    (ydSmashCounit_ydSmashEmbed m)
    (ydSmashLeftDiff_one m)
    (ydSmashLeftDiff_mul hmax)

private noncomputable def rangeSurjOfKerLe {T A B : Type*}
    [Ring T] [Algebra K T] [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    (f : T →ₗ[K] A) (g : T →ₗ[K] B) (hker : ∀ t, f t = 0 → g t = 0) :
    LinearMap.range f →ₗ[K] B :=
  (Submodule.liftQ (LinearMap.ker f) g fun t ht ↦ hker t ht).comp
    f.quotKerEquivRange.symm.toLinearMap

private theorem rangeSurjOfKerLe_apply {T A B : Type*}
    [Ring T] [Algebra K T] [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    (f : T →ₗ[K] A) (g : T →ₗ[K] B) (hker : ∀ t, f t = 0 → g t = 0) (t : T) :
    rangeSurjOfKerLe f g hker ⟨f t, ⟨t, rfl⟩⟩ = g t := by
  change Submodule.liftQ (LinearMap.ker f) g (fun x hx ↦ hker x hx)
    (f.quotKerEquivRange.symm (f.rangeRestrict t)) = g t
  have hq : f.quotKerEquivRange.symm (f.rangeRestrict t) = Submodule.Quotient.mk t :=
    f.quotKerEquivRange.injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
  rw [hq]
  rfl

private noncomputable def ydReflectionSurj [Module.Finite K (YDNicholsAlgebra K G M₁)] {m : ℕ}
    (hmax : ∀ k : ℕ, m < k → ydCoinvBideg K G M₁ M₂ k 1 = ⊥) :
    LinearMap.range (TensorAlgebra.lift K (ydSmashEmbed K G M₁ M₂ m)).toLinearMap →ₗ[K]
      YDNicholsAlgebra K G (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m) :=
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G
    (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m)
  rangeSurjOfKerLe
    (TensorAlgebra.lift K (ydSmashEmbed K G M₁ M₂ m)).toLinearMap
    (BraidedNicholsAlgebra.mk K (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m)).toLinearMap
    (fun u hu ↦ BraidedNicholsAlgebra.mk_eq_zero_iff.mpr (ker_ydSmashLift_le_radical hmax u hu))

private theorem ydReflectionSurj_apply [Module.Finite K (YDNicholsAlgebra K G M₁)] {m : ℕ}
    (hmax : ∀ k : ℕ, m < k → ydCoinvBideg K G M₁ M₂ k 1 = ⊥)
    (u : TensorAlgebra K (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m)) :
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G
      (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m)
    ydReflectionSurj hmax ⟨TensorAlgebra.lift K (ydSmashEmbed K G M₁ M₂ m) u, ⟨u, rfl⟩⟩ =
      BraidedNicholsAlgebra.mk K (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m) u := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G
    (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m)
  exact rangeSurjOfKerLe_apply
    (TensorAlgebra.lift K (ydSmashEmbed K G M₁ M₂ m)).toLinearMap
    (BraidedNicholsAlgebra.mk K (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m)).toLinearMap
    (fun t ht ↦ BraidedNicholsAlgebra.mk_eq_zero_iff.mpr (ker_ydSmashLift_le_radical hmax t ht)) u

private theorem ydReflectionSurj_surjective [Module.Finite K (YDNicholsAlgebra K G M₁)] {m : ℕ}
    (hmax : ∀ k : ℕ, m < k → ydCoinvBideg K G M₁ M₂ k 1 = ⊥) :
    Function.Surjective (ydReflectionSurj (K := K) (G := G) (M₁ := M₁) (M₂ := M₂) hmax) := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G
    (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m)
  intro x
  obtain ⟨u, rfl⟩ := BraidedNicholsAlgebra.mk_surjective x
  exact ⟨⟨TensorAlgebra.lift K (ydSmashEmbed K G M₁ M₂ m) u, ⟨u, rfl⟩⟩,
    ydReflectionSurj_apply hmax u⟩

/-- The Weyl-reflected Nichols algebra `ℬ(M₁* × W_m)` is finite-dimensional whenever `ℬ(M₁ × M₂)`
is finite-dimensional and `∀ k > m, R_{(k, 1)} = ⊥`. -/
theorem finite_ydNicholsAlgebra_reflection
    [Module.Finite K (YDNicholsAlgebra K G (M₁ × M₂))] {m : ℕ}
    (hmax : ∀ k : ℕ, m < k → ydCoinvBideg K G M₁ M₂ k 1 = ⊥) :
    Module.Finite K (YDNicholsAlgebra K G (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m)) := by
  let _ : Module.Finite K (YDNicholsAlgebra K G M₁) := finite_ydNicholsAlgebra_left (M₂ := M₂)
  let _ : Module.Finite K (YDSmashProd K G M₁ M₂) := YDSmashProd.finite_ydSmashProd
  exact Module.Finite.of_surjective (ydReflectionSurj hmax) (ydReflectionSurj_surjective hmax)

/-- Total dimension bound `dim ℬ(M₁* × W_m) ≤ dim ℬ(M₁ × M₂)` under Weyl reflection. -/
theorem finrank_ydNicholsAlgebra_reflection_le
    [Module.Finite K (YDNicholsAlgebra K G (M₁ × M₂))] {m : ℕ}
    (hmax : ∀ k : ℕ, m < k → ydCoinvBideg K G M₁ M₂ k 1 = ⊥) :
    Module.finrank K
        (YDNicholsAlgebra K G (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m)) ≤
      Module.finrank K (YDNicholsAlgebra K G (M₁ × M₂)) := by
  let _ : Module.Finite K (YDNicholsAlgebra K G M₁) := finite_ydNicholsAlgebra_left (M₂ := M₂)
  let _ : Module.Finite K (YDSmashProd K G M₁ M₂) := YDSmashProd.finite_ydSmashProd
  calc
    Module.finrank K
        (YDNicholsAlgebra K G (Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m))
      ≤ Module.finrank K
          (LinearMap.range (TensorAlgebra.lift K (ydSmashEmbed K G M₁ M₂ m)).toLinearMap) :=
        LinearMap.finrank_le_finrank_of_surjective (ydReflectionSurj_surjective hmax)
    _ ≤ Module.finrank K (YDSmashProd K G M₁ M₂) := Submodule.finrank_le _
    _ = Module.finrank K (YDNicholsAlgebra K G (M₁ × M₂)) := YDSmashProd.finrank_ydSmashProd_eq

/-- Bidegree-wise dimension bound `dim ℬ(M₁* × W_m)_{(p, q)} ≤ dim (H # R)_{(p, q)}`. -/
theorem finrank_ydBidegSpace_reflection_le
    [Module.Finite K (YDNicholsAlgebra K G (M₁ × M₂))] {m : ℕ}
    (hmax : ∀ k : ℕ, m < k → ydCoinvBideg K G M₁ M₂ k 1 = ⊥) (p q : ℕ) :
    Module.finrank K
        (ydBidegSpace K G (Module.Dual K M₁) (YDReflectedFactor K G M₁ M₂ m) p q) ≤
      Module.finrank K (YDSmashProd.ydSmashBidegSpace K G M₁ M₂ m p q) := by
  let _ : Module.Finite K (YDNicholsAlgebra K G M₁) := finite_ydNicholsAlgebra_left (M₂ := M₂)
  let _ : Module.Finite K (YDSmashProd K G M₁ M₂) := YDSmashProd.finite_ydSmashProd
  let V' := Module.Dual K M₁ × YDReflectedFactor K G M₁ M₂ m
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V'
  let _ := prodBidegComoduleBase K (Module.Dual K M₁) (YDReflectedFactor K G M₁ M₂ m)
  let _ := tensorComodule K (Multiplicative (ℤ × ℤ)) V'
  let F := TensorAlgebra.lift K (ydSmashEmbed K G M₁ M₂ m)
  let S : Submodule K (YDSmashProd K G M₁ M₂) :=
    LinearMap.range F.toLinearMap ⊓ YDSmashProd.ydSmashBidegSpace K G M₁ M₂ m p q
  let π_pq : S →ₗ[K] ydBidegSpace K G (Module.Dual K M₁) (YDReflectedFactor K G M₁ M₂ m) p q :=
    { toFun := fun x ↦ ⟨ydBidegProj K G (Module.Dual K M₁) (YDReflectedFactor K G M₁ M₂ m) p q
        (ydReflectionSurj hmax ⟨x.1, x.2.1⟩), ydBidegProj_mem p q _⟩
      map_add' := fun x y ↦ Subtype.ext (by
        have h : (⟨(x + y).1, (x + y).2.1⟩ : LinearMap.range F.toLinearMap) =
            ⟨x.1, x.2.1⟩ + ⟨y.1, y.2.1⟩ := Subtype.ext rfl
        change ydBidegProj K G (Module.Dual K M₁) (YDReflectedFactor K G M₁ M₂ m) p q
          (ydReflectionSurj hmax ⟨(x + y).1, (x + y).2.1⟩) = _ + _
        rw [h, map_add, map_add])
      map_smul' := fun c x ↦ Subtype.ext (by
        have h : (⟨(c • x).1, (c • x).2.1⟩ : LinearMap.range F.toLinearMap) =
            c • ⟨x.1, x.2.1⟩ := Subtype.ext rfl
        change ydBidegProj K G (Module.Dual K M₁) (YDReflectedFactor K G M₁ M₂ m) p q
          (ydReflectionSurj hmax ⟨(c • x).1, (c • x).2.1⟩) = c • _
        rw [h, map_smul, map_smul]) }
  have hsurj : Function.Surjective π_pq := by
    intro y
    obtain ⟨u, hu⟩ := BraidedNicholsAlgebra.mk_surjective y.1
    set u' := weightProj K (Multiplicative (ℤ × ℤ)) (TensorAlgebra K V')
      (Multiplicative.ofAdd ((p : ℤ), (q : ℤ))) u
    have hmem : F u' ∈ S := ⟨⟨u', rfl⟩, (ydSmashLift_weightProj_mem m u).2 p q⟩
    refine ⟨⟨F u', hmem⟩, Subtype.ext ?_⟩
    change ydBidegProj K G (Module.Dual K M₁) (YDReflectedFactor K G M₁ M₂ m) p q
      (ydReflectionSurj hmax ⟨F u', ⟨u', rfl⟩⟩) = y.1
    rw [ydReflectionSurj_apply hmax u']
    have hmk : BraidedNicholsAlgebra.mk K V' u' =
        ydBidegProj K G (Module.Dual K M₁) (YDReflectedFactor K G M₁ M₂ m) p q
          (BraidedNicholsAlgebra.mk K V' u) :=
      mk_weightProj_nichols
        (isWeightPreservingBraiding_bideg (K := K) (G := G) (M₁ := Module.Dual K M₁)
          (M₂ := YDReflectedFactor K G M₁ M₂ m)) _ u
    rw [hmk, hu, ydBidegProj_of_mem y.2, ydBidegProj_of_mem y.2]
  calc
    Module.finrank K (ydBidegSpace K G (Module.Dual K M₁) (YDReflectedFactor K G M₁ M₂ m) p q)
      ≤ Module.finrank K S := LinearMap.finrank_le_finrank_of_surjective hsurj
    _ ≤ Module.finrank K (YDSmashProd.ydSmashBidegSpace K G M₁ M₂ m p q) :=
        Submodule.finrank_mono inf_le_right

end ReflectionBounds

end NicholsAlgebra
