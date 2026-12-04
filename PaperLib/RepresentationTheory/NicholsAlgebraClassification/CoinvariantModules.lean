module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.DualHopf

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Right `H`-Module Algebra and Comodule Structure on Coinvariants

Using the braided-opposite dual Hopf algebra `H = YDDualHopf K G M₁` from `DualHopf`, this file
constructs the right `H`-action `ydCoinvRAct` (`r ◂ f`) and right `H`-coaction `ydCoinvRCoact`
(`ρ'_R`) on `R = ydCoinv K G M₁ M₂ ⊆ ℬ(M₁ × M₂)`, proving:

- Right `H`-module algebra laws (`ydCoinvRAct_one`, `ydCoinvRAct_mul_right`,
  `ydCoinvRAct_mul_left`, `G`-equivariance, weight/bidegree/coinvariant preservation).
- Right `H`-comodule laws (`btEvalDualRight_ydCoinvRCoact`, `counitRight_ydCoinvRCoact`,
  `btAssoc_btMapLin_ydCoinvRCoact`, `G`-equivariance, weight/coinvariant preservation).
- Braiding compatibility (`ydCoinvBraid_eq_rCoact_rAct`) and right `H`-Yetter–Drinfeld
  compatibility on the maximal degree-`1` coinvariant component `W_m = R_{(m, 1)}`
  (`ydCoinv_rYD_max`).

## Source correspondence

- Heckenberger–Schneider, *Proc. London Math. Soc.* (3) 101 (2010), 623–654, §3–§4.
-/

public section

open scoped Quandles TensorProduct
open TauCeti.Comodule (weightSpace weightProj weightDecomposition weightDecomposition_sum
  weightDecomposition_apply weightProj_mem_weightSpace weightProj_of_mem weightProj_of_mem_of_ne)

namespace NicholsAlgebra

open scoped YDNichols

/-! ### 1. Left and Right Evaluation Maps on `BraidedTensor` -/

section BTEvalMaps

variable {K G A B : Type*} [Field K] [AddCommMonoid A] [Module K A]
variable [AddCommMonoid B] [Module K B]

variable (K G) in
/-- Left evaluation `φ ↦ (a ⊗ b ↦ φ a • b)` on `BraidedTensor K G A B`. -/
@[expose] noncomputable def btEvalLeft :
    Module.Dual K A →ₗ[K] BraidedTensor K G A B →ₗ[K] B where
  toFun φ := TensorProduct.lift (LinearMap.mk₂ K (fun (a : A) (b : B) ↦ φ a • b)
    (fun _ _ _ ↦ by rw [map_add, add_smul])
    (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, mul_smul])
    (fun _ _ _ ↦ smul_add _ _ _)
    (fun _ _ _ ↦ smul_comm _ _ _)) ∘ₗ (BraidedTensor.toTensorEquiv K G A B).toLinearMap
  map_add' φ₁ φ₂ := LinearMap.ext fun z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | btmul_case a b => simp [LinearMap.add_apply, add_smul]
  map_smul' c φ := LinearMap.ext fun z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | btmul_case a b => simp [LinearMap.smul_apply, smul_eq_mul, mul_smul]

@[simp] theorem btEvalLeft_btmul (φ : Module.Dual K A) (a : A) (b : B) :
    btEvalLeft K G φ (BraidedTensor.btmul a b) = φ a • b := rfl

variable [Group G] {M₁ : Type*} [AddCommGroup M₁] [Module K M₁]
variable [Module (MonoidAlgebra K G) M₁] [IsScalarTower K (MonoidAlgebra K G) M₁]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₁] [YetterDrinfeldModule K G M₁]

variable (K G M₁) in
/-- Right evaluation `u ↦ (a ⊗ f ↦ f.toDual u • a)` on `BraidedTensor K G A (YDDualHopf K G M₁)`. -/
@[expose] noncomputable def btEvalDualRight :
    YDNicholsAlgebra K G M₁ →ₗ[K]
      BraidedTensor K G A (YDDualHopf K G M₁) →ₗ[K] A where
  toFun u := TensorProduct.lift (LinearMap.mk₂ K
    (fun (a : A) (f : YDDualHopf K G M₁) ↦ f.toDual u • a)
    (fun _ _ _ ↦ smul_add _ _ _)
    (fun _ _ _ ↦ smul_comm _ _ _)
    (fun _ _ _ ↦ by rw [YDDualHopf.toDual_add, LinearMap.add_apply, add_smul])
    (fun _ _ _ ↦ by rw [YDDualHopf.toDual_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul])) ∘ₗ
    (BraidedTensor.toTensorEquiv K G A (YDDualHopf K G M₁)).toLinearMap
  map_add' u₁ u₂ := LinearMap.ext fun z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | btmul_case a f => simp [map_add, add_smul]
  map_smul' c u := LinearMap.ext fun z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | btmul_case a f => simp [map_smul, smul_eq_mul, mul_smul]

@[simp] theorem btEvalDualRight_btmul (u : YDNicholsAlgebra K G M₁) (a : A)
    (f : YDDualHopf K G M₁) :
    btEvalDualRight K G M₁ u (BraidedTensor.btmul a f) = f.toDual u • a := rfl

theorem btEvalDualRight_inj {z₁ z₂ : BraidedTensor K G A (YDDualHopf K G M₁)}
    (h : ∀ u : YDNicholsAlgebra K G M₁,
      btEvalDualRight K G M₁ u z₁ = btEvalDualRight K G M₁ u z₂) : z₁ = z₂ := by
  let _ : AddCommGroup A := Module.addCommMonoidToAddCommGroup K
  suffices h0 : ∀ z : BraidedTensor K G A (YDDualHopf K G M₁),
      (∀ u, btEvalDualRight K G M₁ u z = 0) → z = 0 by
    exact sub_eq_zero.mp (h0 (z₁ - z₂) fun u ↦ by rw [map_sub, h u, sub_self])
  intro z hz
  let bA := Module.Basis.ofVectorSpace K A
  obtain ⟨s, _, hsum⟩ := tensor_eq_sum_basis_evalDual bA
    ((BraidedTensor.toTensorEquiv K G A (YDDualHopf K G M₁)).toLinearMap z)
  have hcoord : ∀ i (u : YDNicholsAlgebra K G M₁)
      (w : BraidedTensor K G A (YDDualHopf K G M₁)),
      bA.coord i (btEvalDualRight K G M₁ u w) =
        (evalDual (bA.coord i)
          ((BraidedTensor.toTensorEquiv K G A (YDDualHopf K G M₁)).toLinearMap w)).toDual u := by
    intro i u w
    induction w using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, YDDualHopf.toDual_add, LinearMap.add_apply, h₁, h₂]
    | btmul_case a f =>
      simp [BraidedTensor.toTensorEquiv_apply, BraidedTensor.toTensor_btmul, evalDual_tmul,
        mul_comm]
  have hcoeff : ∀ i ∈ s, evalDual (bA.coord i)
      ((BraidedTensor.toTensorEquiv K G A (YDDualHopf K G M₁)).toLinearMap z) = 0 := fun i _ ↦ by
    ext u; rw [← hcoord i u z, hz u, map_zero, YDDualHopf.toDual_zero, LinearMap.zero_apply]
  have ht0 : (BraidedTensor.toTensorEquiv K G A (YDDualHopf K G M₁)).toLinearMap z = 0 := by
    rw [hsum]; exact Finset.sum_eq_zero fun i hi ↦ by rw [hcoeff i hi, TensorProduct.tmul_zero]
  exact (BraidedTensor.toTensorEquiv K G A (YDDualHopf K G M₁)).injective (by simpa using ht0)

variable [Fintype G]

variable (K G M₁) in
/-- Right pairing evaluation `(a, c) ↦ (r ⊗ w ↦ ydDualPair w a c • r)`. -/
@[expose] noncomputable def btEvalDualPair :
    YDNicholsAlgebra K G M₁ →ₗ[K] YDNicholsAlgebra K G M₁ →ₗ[K]
      BraidedTensor K G A (BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) →ₗ[K]
        A :=
  LinearMap.mk₂ K
    (fun a c ↦ TensorProduct.lift (LinearMap.mk₂ K
      (fun (r : A) (w : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) ↦
        ydDualPair K G M₁ w a c • r)
      (fun _ _ _ ↦ smul_add _ _ _)
      (fun _ _ _ ↦ smul_comm _ _ _)
      (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply, LinearMap.add_apply, add_smul])
      (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
        mul_smul])) ∘ₗ (BraidedTensor.toTensorEquiv K G A _).toLinearMap)
    (fun a₁ a₂ c ↦ LinearMap.ext fun z ↦ by
      induction z using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      | btmul_case r w => simp [map_add, LinearMap.add_apply, add_smul])
    (fun t a c ↦ LinearMap.ext fun z ↦ by
      induction z using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      | btmul_case r w => simp [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul])
    (fun a c₁ c₂ ↦ LinearMap.ext fun z ↦ by
      induction z using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      | btmul_case r w => simp [map_add, add_smul])
    (fun t a c ↦ LinearMap.ext fun z ↦ by
      induction z using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      | btmul_case r w => simp [map_smul, smul_eq_mul, mul_smul])

@[simp] theorem btEvalDualPair_btmul (a c : YDNicholsAlgebra K G M₁) (r : A)
    (w : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) :
    btEvalDualPair K G M₁ a c (BraidedTensor.btmul r w) = ydDualPair K G M₁ w a c • r := rfl

theorem btEvalDualPair_inj
    {z₁ z₂ : BraidedTensor K G A (BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁))}
    (h : ∀ a c : YDNicholsAlgebra K G M₁,
      btEvalDualPair K G M₁ a c z₁ = btEvalDualPair K G M₁ a c z₂) : z₁ = z₂ := by
  let _ : AddCommGroup A := Module.addCommMonoidToAddCommGroup K
  suffices h0 : ∀ z : BraidedTensor K G A
      (BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)),
      (∀ a c, btEvalDualPair K G M₁ a c z = 0) → z = 0 by
    exact sub_eq_zero.mp (h0 (z₁ - z₂) fun a c ↦ by rw [map_sub, h a c, sub_self])
  intro z hz
  let bA := Module.Basis.ofVectorSpace K A
  obtain ⟨s, _, hsum⟩ := tensor_eq_sum_basis_evalDual bA
    ((BraidedTensor.toTensorEquiv K G A _).toLinearMap z)
  have hcoord : ∀ i (a c : YDNicholsAlgebra K G M₁)
      (w : BraidedTensor K G A (BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁))),
      bA.coord i (btEvalDualPair K G M₁ a c w) =
        ydDualPair K G M₁
          (evalDual (bA.coord i) ((BraidedTensor.toTensorEquiv K G A _).toLinearMap w)) a c := by
    intro i a c w
    induction w using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | btmul_case r u =>
      simp [BraidedTensor.toTensorEquiv_apply, BraidedTensor.toTensor_btmul, evalDual_tmul,
        mul_comm]
  have hcoeff : ∀ i ∈ s, evalDual (bA.coord i)
      ((BraidedTensor.toTensorEquiv K G A _).toLinearMap z) = 0 := fun i _ ↦ by
    apply ydDualPair_inj; intro a c
    rw [← hcoord i a c z, hz a c, map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
  have ht0 : (BraidedTensor.toTensorEquiv K G A _).toLinearMap z = 0 := by
    rw [hsum]; exact Finset.sum_eq_zero fun i hi ↦ by rw [hcoeff i hi, TensorProduct.tmul_zero]
  exact (BraidedTensor.toTensorEquiv K G A _).injective (by simpa using ht0)

end BTEvalMaps

/-! ### 2. Right `H`-Action `ydCoinvRAct` on `ℬ(M₁ × M₂)` and `R` -/

section CoinvRightAction

variable {K G M₁ M₂ : Type*} [Field K] [Group G] [Fintype G]
variable [AddCommGroup M₁] [Module K M₁] [Module (MonoidAlgebra K G) M₁]
variable [IsScalarTower K (MonoidAlgebra K G) M₁]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₁] [YetterDrinfeldModule K G M₁]
variable [AddCommGroup M₂] [Module K M₂] [Module (MonoidAlgebra K G) M₂]
variable [IsScalarTower K (MonoidAlgebra K G) M₂]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₂] [YetterDrinfeldModule K G M₂]

variable (K G M₁ M₂) in
/-- Right `H`-action `r ◂ f := ∑_y btEvalLeft (y • f) (ydCoinvCoact (wt_y r))`. -/
@[expose] noncomputable def ydCoinvRAct :
    YDNicholsAlgebra K G (M₁ × M₂) →ₗ[K] YDDualHopf K G M₁ →ₗ[K]
      YDNicholsAlgebra K G (M₁ × M₂) :=
  LinearMap.mk₂ K
    (fun r f ↦ ∑ y : G, btEvalLeft K G (MonoidAlgebra.single y (1 : K) • f).toDual
      (ydCoinvCoact K G M₁ M₂ (weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) y r)))
    (fun _ _ _ ↦ by simp [map_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [map_smul, Finset.smul_sum])
    (fun _ _ _ ↦ by simp [smul_add, map_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [single_one_smul_smul, map_smul, Finset.smul_sum])

theorem ydCoinvRAct_apply (r : YDNicholsAlgebra K G (M₁ × M₂)) (f : YDDualHopf K G M₁) :
    ydCoinvRAct K G M₁ M₂ r f =
      ∑ y : G, btEvalLeft K G (MonoidAlgebra.single y (1 : K) • f).toDual
        (ydCoinvCoact K G M₁ M₂ (weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) y r)) := rfl

theorem ydCoinvRAct_of_mem_weightSpace {y : G} {r : YDNicholsAlgebra K G (M₁ × M₂)}
    (hr : r ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) y) (f : YDDualHopf K G M₁) :
    ydCoinvRAct K G M₁ M₂ r f =
      btEvalLeft K G (MonoidAlgebra.single y (1 : K) • f).toDual (ydCoinvCoact K G M₁ M₂ r) := by
  rw [ydCoinvRAct_apply, Finset.sum_eq_single y]
  · rw [weightProj_of_mem hr]
  · intro g _ hgy; rw [weightProj_of_mem_of_ne hgy hr, map_zero, map_zero]
  · intro hy; exact absurd (Finset.mem_univ y) hy

private theorem btEvalLeft_mem_weightSpace {w y : G} {g : YDDualHopf K G M₁}
    {z : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G (M₁ × M₂))}
    (hg : g ∈ weightSpace K G (YDDualHopf K G M₁) w) (hz : z ∈ weightSpace K G _ y) :
    btEvalLeft K G g.toDual z ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) (w * y) := by
  have hstep : ∀ z' : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G (M₁ × M₂)),
      btEvalLeft K G g.toDual (weightProj K G _ y z') ∈
        weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) (w * y) := fun z' ↦ by
    induction z' using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => rw [map_add, map_add]; exact Submodule.add_mem _ h₁ h₂
    | btmul_case a b =>
      rw [← ydSum_weightProj (K := K) (G := G) a, BraidedTensor.sum_btmul, map_sum, map_sum]
      refine Submodule.sum_mem _ fun u _ ↦ ?_
      rw [← ydSum_weightProj (K := K) (G := G) b, BraidedTensor.btmul_sum, map_sum, map_sum]
      refine Submodule.sum_mem _ fun v _ ↦ ?_
      have ha := weightProj_mem_weightSpace (R := K) (G := G) u a
      have hb := weightProj_mem_weightSpace (R := K) (G := G) v b
      have hab := BraidedTensor.btmul_mem_weightSpace ha hb
      by_cases huv : u * v = y
      · rw [weightProj_of_mem (huv ▸ hab), btEvalLeft_btmul]
        by_cases hu : u = w⁻¹
        · have hv : v = w * y := by rw [← huv, hu, mul_inv_cancel_left]
          exact Submodule.smul_mem _ _ (hv ▸ hb)
        · rw [YDDualHopf.toDual_eq_zero_of_ne_inv hg ha hu, zero_smul]
          exact Submodule.zero_mem _
      · rw [weightProj_of_mem_of_ne (Ne.symm huv) hab, map_zero]
        exact Submodule.zero_mem _
  rw [← weightProj_of_mem hz]
  exact hstep z

theorem ydCoinvRAct_mem_weightSpace {y x : G} {r : YDNicholsAlgebra K G (M₁ × M₂)}
    {f : YDDualHopf K G M₁} (hr : r ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) y)
    (hf : f ∈ weightSpace K G (YDDualHopf K G M₁) x) :
    ydCoinvRAct K G M₁ M₂ r f ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) (y * x) := by
  rw [ydCoinvRAct_of_mem_weightSpace hr]
  have hmem := btEvalLeft_mem_weightSpace (ydAct_mem_weightSpace y x hf)
    (ydCoinvCoact_mem_weightSpace hr)
  have hgrp : conjAct y x * y = y * x := by rw [conjAct_apply, inv_mul_cancel_right]
  rwa [hgrp] at hmem

theorem ydCoinvRAct_one (r : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydCoinvRAct K G M₁ M₂ r 1 = r := by
  have hstep : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G (M₁ × M₂)),
      btEvalLeft K G (1 : YDDualHopf K G M₁).toDual z =
        BraidedTensor.counitLeft (ydCounit K G M₁)
          (ydCounit_single_one_smul (K := K) (G := G)) z := fun z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | btmul_case a b => simp [BraidedTensor.counitLeft_btmul]
  rw [ydCoinvRAct_apply]
  have hterm : ∀ y : G,
      btEvalLeft K G (MonoidAlgebra.single y (1 : K) • (1 : YDDualHopf K G M₁)).toDual
        (ydCoinvCoact K G M₁ M₂ (weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) y r)) =
      weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) y r := fun y ↦ by
    rw [IsYDAlgebra.smul_one, hstep, counitLeft_ydCoinvCoact]
  simp_rw [hterm, ydSum_weightProj]

theorem ydCoinvRAct_mul_right (r : YDNicholsAlgebra K G (M₁ × M₂)) (f g : YDDualHopf K G M₁) :
    ydCoinvRAct K G M₁ M₂ (ydCoinvRAct K G M₁ M₂ r f) g =
      ydCoinvRAct K G M₁ M₂ r (f * g) := by
  have hhom : ∀ {y x : G} {r₀ : YDNicholsAlgebra K G (M₁ × M₂)} {f₀ : YDDualHopf K G M₁},
      r₀ ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) y →
      f₀ ∈ weightSpace K G (YDDualHopf K G M₁) x →
      ydCoinvRAct K G M₁ M₂ (ydCoinvRAct K G M₁ M₂ r₀ f₀) g =
        ydCoinvRAct K G M₁ M₂ r₀ (f₀ * g) := by
    intro y x r₀ f₀ hr₀ hf₀
    rw [ydCoinvRAct_of_mem_weightSpace (ydCoinvRAct_mem_weightSpace hr₀ hf₀),
      ydCoinvRAct_of_mem_weightSpace hr₀, ydCoinvRAct_of_mem_weightSpace hr₀]
    let eval2 (φ ψ : Module.Dual K (YDNicholsAlgebra K G M₁)) :
        BraidedTensor K G (YDNicholsAlgebra K G M₁)
          (BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G (M₁ × M₂))) →ₗ[K]
          YDNicholsAlgebra K G (M₁ × M₂) :=
      btEvalLeft K G ψ ∘ₗ btEvalLeft K G φ
    have hL : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G (M₁ × M₂)),
        btEvalLeft K G (MonoidAlgebra.single (y * x) (1 : K) • g).toDual
          (ydCoinvCoact K G M₁ M₂ (btEvalLeft K G (MonoidAlgebra.single y (1 : K) • f₀).toDual z)) =
        eval2 (MonoidAlgebra.single y (1 : K) • f₀).toDual
          (MonoidAlgebra.single (y * x) (1 : K) • g).toDual
          (btMapLin LinearMap.id (ydCoinvCoact K G M₁ M₂).toLinearMap z) := fun z ↦ by
      induction z using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      | btmul_case a b =>
        simp [eval2, btMapLin_btmul, LinearMap.id_apply, AlgHom.toLinearMap_apply]
    have hR : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G (M₁ × M₂)),
        eval2 (MonoidAlgebra.single y (1 : K) • f₀).toDual
          (MonoidAlgebra.single (y * x) (1 : K) • g).toDual
          (btAssoc K G _ _ _ (btMapLin (ydComul K G M₁).toLinearMap LinearMap.id z)) =
        btEvalLeft K G (MonoidAlgebra.single y (1 : K) • (f₀ * g)).toDual z := fun z ↦ by
      induction z using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      | btmul_case a b =>
        rw [btMapLin_btmul, LinearMap.id_apply, AlgHom.toLinearMap_apply, btEvalLeft_btmul,
          IsYDAlgebra.smul_mul, YDDualHopf.mul_toDual_of_mem_weightSpace
            (ydAct_mem_weightSpace y x hf₀)]
        have hconj : MonoidAlgebra.single (conjAct y x) (1 : K) •
            (MonoidAlgebra.single y (1 : K) • g) = MonoidAlgebra.single (y * x) (1 : K) • g := by
          rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul, conjAct_apply,
            inv_mul_cancel_right]
        rw [hconj]
        induction ydComul K G M₁ a using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ =>
          simp only [BraidedTensor.add_btmul, map_add, add_smul, h₁, h₂]
        | btmul_case a₁ a₂ =>
          dsimp only [eval2]
          rw [btAssoc_btmul, LinearMap.comp_apply, btEvalLeft_btmul, map_smul, btEvalLeft_btmul,
            btEval_btmul, smul_smul, mul_comm]
    rw [hL, ← btAssoc_btMapLin_ydCoinvCoact, hR]
  conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) r, map_sum, LinearMap.sum_apply, map_sum,
    LinearMap.sum_apply]
  conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) r, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) f, map_sum, map_sum, LinearMap.sum_apply]
  conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) f, Finset.sum_mul, map_sum]
  exact Finset.sum_congr rfl fun x _ ↦
    hhom (weightProj_mem_weightSpace y r) (weightProj_mem_weightSpace x f)

theorem ydCoinvRAct_single_one_smul (k : G) (r : YDNicholsAlgebra K G (M₁ × M₂))
    (f : YDDualHopf K G M₁) :
    MonoidAlgebra.single k (1 : K) • ydCoinvRAct K G M₁ M₂ r f =
      ydCoinvRAct K G M₁ M₂ (MonoidAlgebra.single k (1 : K) • r)
        (MonoidAlgebra.single k (1 : K) • f) := by
  have hsm : ∀ (h : YDDualHopf K G M₁)
      (z : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G (M₁ × M₂))),
      MonoidAlgebra.single k (1 : K) • btEvalLeft K G h.toDual z =
        btEvalLeft K G (MonoidAlgebra.single k (1 : K) • h).toDual
          (MonoidAlgebra.single k (1 : K) • z) := fun h z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]
    | btmul_case a b =>
      rw [btEvalLeft_btmul, BraidedTensor.single_one_smul_btmul, btEvalLeft_btmul,
        YDDualHopf.single_one_smul_apply, ← mul_smul, MonoidAlgebra.single_mul_single,
        inv_mul_cancel, one_mul, single_one_one_smul, single_one_smul_smul]
  conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) r, map_sum, LinearMap.sum_apply,
    Finset.smul_sum]
  conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) r, Finset.smul_sum, map_sum,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hy := weightProj_mem_weightSpace (R := K) (G := G) y r
  rw [ydCoinvRAct_of_mem_weightSpace hy,
    ydCoinvRAct_of_mem_weightSpace (ydAct_mem_weightSpace k y hy), hsm,
    ← ydCoinvCoact_single_one_smul, ← mul_smul, ← mul_smul, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, one_mul, conjAct_apply, inv_mul_cancel_right]

theorem ydCoinvRAct_mem_ydCoinv {r : YDNicholsAlgebra K G (M₁ × M₂)}
    (hr : r ∈ ydCoinv K G M₁ M₂) (f : YDDualHopf K G M₁) :
    ydCoinvRAct K G M₁ M₂ r f ∈ ydCoinv K G M₁ M₂ := by
  have hproj : ∀ (φ : Module.Dual K (YDNicholsAlgebra K G M₁))
      (z : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G (M₁ × M₂))),
      ydRadfordProj K G M₁ M₂ (btEvalLeft K G φ z) =
        btEvalLeft K G φ (btMapLin LinearMap.id (ydRadfordProj K G M₁ M₂) z) := fun φ z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | btmul_case a b => simp [btMapLin_btmul, LinearMap.id_apply]
  have h : ydRadfordProj K G M₁ M₂ (ydCoinvRAct K G M₁ M₂ r f) = ydCoinvRAct K G M₁ M₂ r f := by
    rw [ydCoinvRAct_apply, map_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hproj, btMapLin_ydRadfordProj_ydCoinvCoact (isYDSubmodule_ydCoinv.2 y hr)]
  rw [← h]
  exact ydRadfordProj_mem_ydCoinv _

private theorem btEvalLeft_ydBidegProj_eq {j k q : ℕ} {g : YDDualHopf K G M₁}
    (hg : g ∈ ydDualDegSpace K G M₁ j)
    {r : YDNicholsAlgebra K G (M₁ × M₂)} (hr : r ∈ ydBidegSpace K G M₁ M₂ k q) :
    btEvalLeft K G g.toDual (ydCoinvCoact K G M₁ M₂ r) =
      if j ≤ k then
        btEvalLeft K G g.toDual
          (btMapLin (ydDegProj K G M₁ j) (ydBidegProj K G M₁ M₂ (k - j) q)
            (ydCoinvCoact K G M₁ M₂ r))
      else 0 := by
  have hkill : ∀ (i : ℕ)
      (z : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G (M₁ × M₂))),
      i ≠ j →
      btEvalLeft K G g.toDual
        (btMapLin (ydDegProj K G M₁ i) (ydBidegProj K G M₁ M₂ (k - i) q) z) = 0 := by
    intro i z hij
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
    | btmul_case a b =>
      rw [btMapLin_btmul, btEvalLeft_btmul,
        mem_ydDualDegSpace_iff.mp hg i hij _ (ydDegProj_mem_ydDegSpace i a), zero_smul]
  conv_lhs => rw [ydCoinvCoact_bidegSpace_sum hr, map_sum]
  split_ifs with hjk
  · rw [Finset.sum_eq_single j]
    · intro i _ hij; exact hkill i _ hij
    · intro hj; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjk)) hj
  · refine Finset.sum_eq_zero fun i hi ↦ hkill i _ ?_
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); omega

theorem ydCoinvRAct_mem_ydBidegSpace {j k q : ℕ} {r : YDNicholsAlgebra K G (M₁ × M₂)}
    {f : YDDualHopf K G M₁} (hr : r ∈ ydBidegSpace K G M₁ M₂ k q)
    (hf : f ∈ ydDualDegSpace K G M₁ j) (hjk : j ≤ k) :
    ydCoinvRAct K G M₁ M₂ r f ∈ ydBidegSpace K G M₁ M₂ (k - j) q := by
  have hmem : ∀ (φ : Module.Dual K (YDNicholsAlgebra K G M₁))
      (z : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G (M₁ × M₂))),
      btEvalLeft K G φ (btMapLin (ydDegProj K G M₁ j) (ydBidegProj K G M₁ M₂ (k - j) q) z) ∈
        ydBidegSpace K G M₁ M₂ (k - j) q := fun φ z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => rw [map_add, map_add]; exact Submodule.add_mem _ h₁ h₂
    | btmul_case a b =>
      rw [btMapLin_btmul, btEvalLeft_btmul]
      exact Submodule.smul_mem _ _ (ydBidegProj_mem (k - j) q b)
  rw [ydCoinvRAct_apply]
  refine Submodule.sum_mem _ fun y _ ↦ ?_
  rw [btEvalLeft_ydBidegProj_eq ((isYDSubmodule_ydDualDegSpace j).1 y hf)
    (weightProj_mem_ydBidegSpace y hr)]
  simp only [hjk, ↓reduceIte]
  exact hmem _ _

theorem ydCoinvRAct_eq_zero_of_lt {j k q : ℕ} {r : YDNicholsAlgebra K G (M₁ × M₂)}
    {f : YDDualHopf K G M₁} (hr : r ∈ ydBidegSpace K G M₁ M₂ k q)
    (hf : f ∈ ydDualDegSpace K G M₁ j) (hkj : k < j) :
    ydCoinvRAct K G M₁ M₂ r f = 0 := by
  rw [ydCoinvRAct_apply]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  rw [btEvalLeft_ydBidegProj_eq ((isYDSubmodule_ydDualDegSpace j).1 y hf)
    (weightProj_mem_ydBidegSpace y hr)]
  have hnot : ¬ j ≤ k := by omega
  simp only [hnot, ↓reduceIte]

theorem ydCoinvRAct_one_left (g : YDDualHopf K G M₁) :
    ydCoinvRAct K G M₁ M₂ 1 g = ydDualCounit K G M₁ g • (1 : YDNicholsAlgebra K G (M₁ × M₂)) := by
  rw [ydCoinvRAct_of_mem_weightSpace (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G)),
    single_one_one_smul, map_one, BraidedTensor.one_def, btEvalLeft_btmul, ydDualCounit_apply]

variable (K G M₁ M₂) in
/-- Bilinear helper for `(r * s) ◂ g = ∑ (r ◂ (z • g₁)) * (wt_z s ◂ g₂)`. -/
@[expose] noncomputable def ydCoinvRActMulAux (r s : YDNicholsAlgebra K G (M₁ × M₂)) :
    BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁) →ₗ[K]
      YDNicholsAlgebra K G (M₁ × M₂) :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (g₁ g₂ : YDDualHopf K G M₁) ↦
      ∑ z : G, ydCoinvRAct K G M₁ M₂ r (MonoidAlgebra.single z (1 : K) • g₁) *
        ydCoinvRAct K G M₁ M₂ (weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) z s) g₂)
    (fun _ _ _ ↦ by simp [smul_add, map_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [single_one_smul_smul, map_smul, Finset.smul_sum])
    (fun _ _ _ ↦ by simp [map_add, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [map_smul, Finset.smul_sum])) ∘ₗ
    (BraidedTensor.toTensorEquiv K G _ _).toLinearMap

@[simp] theorem ydCoinvRActMulAux_btmul (r s : YDNicholsAlgebra K G (M₁ × M₂))
    (g₁ g₂ : YDDualHopf K G M₁) :
    ydCoinvRActMulAux K G M₁ M₂ r s (BraidedTensor.btmul g₁ g₂) =
      ∑ z : G, ydCoinvRAct K G M₁ M₂ r (MonoidAlgebra.single z (1 : K) • g₁) *
        ydCoinvRAct K G M₁ M₂ (weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) z s) g₂ := rfl

theorem ydCoinvRActMulAux_btmul_of_mem_weightSpace {z : G}
    {r s : YDNicholsAlgebra K G (M₁ × M₂)}
    (hs : s ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) z) (g₁ g₂ : YDDualHopf K G M₁) :
    ydCoinvRActMulAux K G M₁ M₂ r s (BraidedTensor.btmul g₁ g₂) =
      ydCoinvRAct K G M₁ M₂ r (MonoidAlgebra.single z (1 : K) • g₁) *
        ydCoinvRAct K G M₁ M₂ s g₂ := by
  rw [ydCoinvRActMulAux_btmul, Finset.sum_eq_single z]
  · rw [weightProj_of_mem hs]
  · intro g _ hgz; rw [weightProj_of_mem_of_ne hgz hs, map_zero, LinearMap.zero_apply, mul_zero]
  · intro hz; exact absurd (Finset.mem_univ z) hz

/-- Auxiliary bilinear evaluator on `H ⊗ H` for `ydCoinvRAct_mul_left`. -/
private noncomputable def ydCoinvRActMulRhs (y z : G)
    (z₁ z₂ : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G (M₁ × M₂))) :
    BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁) →ₗ[K]
      YDNicholsAlgebra K G (M₁ × M₂) :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (g₁ g₂ : YDDualHopf K G M₁) ↦
      btEvalLeft K G (MonoidAlgebra.single (y * z) (1 : K) • g₁).toDual z₁ *
        btEvalLeft K G (MonoidAlgebra.single z (1 : K) • g₂).toDual z₂)
    (fun _ _ _ ↦ by simp [smul_add, map_add, add_mul])
    (fun _ _ _ ↦ by simp [single_one_smul_smul, map_smul])
    (fun _ _ _ ↦ by simp [smul_add, map_add, mul_add])
    (fun _ _ _ ↦ by simp [single_one_smul_smul, map_smul])) ∘ₗ
    (BraidedTensor.toTensorEquiv K G _ _).toLinearMap

private theorem ydCoinvRActMulRhs_btmul (y z : G)
    (z₁ z₂ : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G (M₁ × M₂)))
    (g₁ g₂ : YDDualHopf K G M₁) :
    ydCoinvRActMulRhs y z z₁ z₂ (BraidedTensor.btmul g₁ g₂) =
      btEvalLeft K G (MonoidAlgebra.single (y * z) (1 : K) • g₁).toDual z₁ *
        btEvalLeft K G (MonoidAlgebra.single z (1 : K) • g₂).toDual z₂ := rfl

private theorem ydCoinvRActMulRhs_add_left (y z : G)
    (a b z₂ : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G (M₁ × M₂)))
    (w : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) :
    ydCoinvRActMulRhs y z (a + b) z₂ w =
      ydCoinvRActMulRhs y z a z₂ w + ydCoinvRActMulRhs y z b z₂ w := by
  induction w using BraidedTensor.inductionOn with
  | add_case _ _ ha hb => rw [map_add, map_add, map_add, ha, hb, add_add_add_comm]
  | btmul_case g₁ g₂ => simp only [ydCoinvRActMulRhs_btmul, map_add, add_mul]

private theorem ydCoinvRActMulRhs_zero_left (y z : G)
    (z₂ : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G (M₁ × M₂)))
    (w : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) :
    ydCoinvRActMulRhs y z 0 z₂ w = 0 := by
  induction w using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
  | btmul_case g₁ g₂ => rw [ydCoinvRActMulRhs_btmul, map_zero, zero_mul]

private theorem ydCoinvRActMulRhs_add_right (y z : G)
    (z₁ c d : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G (M₁ × M₂)))
    (w : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) :
    ydCoinvRActMulRhs y z z₁ (c + d) w =
      ydCoinvRActMulRhs y z z₁ c w + ydCoinvRActMulRhs y z z₁ d w := by
  induction w using BraidedTensor.inductionOn with
  | add_case _ _ ha hb => rw [map_add, map_add, map_add, ha, hb, add_add_add_comm]
  | btmul_case g₁ g₂ => simp only [ydCoinvRActMulRhs_btmul, map_add, mul_add]

private theorem ydCoinvRActMulRhs_sum_left (y z : G)
    (F : G → BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G (M₁ × M₂)))
    (z₂ : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G (M₁ × M₂)))
    (w : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) :
    ydCoinvRActMulRhs y z (∑ u : G, F u) z₂ w =
      ∑ u : G, ydCoinvRActMulRhs y z (F u) z₂ w := by
  induction w using BraidedTensor.inductionOn with
  | add_case _ _ ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (map_add _ _ _).symm
  | btmul_case g₁ g₂ => simp only [ydCoinvRActMulRhs_btmul, map_sum, yd_sum_mul]

theorem ydCoinvRAct_mul_left [Module.Finite K (YDNicholsAlgebra K G M₁)]
    (r s : YDNicholsAlgebra K G (M₁ × M₂)) (g : YDDualHopf K G M₁) :
    ydCoinvRAct K G M₁ M₂ (r * s) g =
      ydCoinvRActMulAux K G M₁ M₂ r s (ydDualComul K G M₁ g) := by
  have hhom : ∀ {y z : G} {r₀ s₀ : YDNicholsAlgebra K G (M₁ × M₂)},
      r₀ ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) y →
      s₀ ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) z →
      ydCoinvRAct K G M₁ M₂ (r₀ * s₀) g =
        ydCoinvRActMulAux K G M₁ M₂ r₀ s₀ (ydDualComul K G M₁ g) := by
    intro y z r₀ s₀ hr₀ hs₀
    rw [ydCoinvRAct_of_mem_weightSpace (IsYDAlgebra.mul_mem_weightSpace hr₀ hs₀), map_mul]
    have hrhs_eq : ∀ w, ydCoinvRActMulAux K G M₁ M₂ r₀ s₀ w =
        ydCoinvRActMulRhs y z (ydCoinvCoact K G M₁ M₂ r₀) (ydCoinvCoact K G M₁ M₂ s₀) w := by
      intro w
      induction w using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      | btmul_case g₁ g₂ =>
        rw [ydCoinvRActMulAux_btmul_of_mem_weightSpace hs₀, ydCoinvRAct_of_mem_weightSpace hr₀,
          ydCoinvRAct_of_mem_weightSpace hs₀, ← mul_smul, MonoidAlgebra.single_mul_single, one_mul,
          ydCoinvRActMulRhs_btmul]
    rw [hrhs_eq]
    have hcore : ∀ (z₁ z₂ : BraidedTensor K G (YDNicholsAlgebra K G M₁)
        (YDNicholsAlgebra K G (M₁ × M₂))),
        btEvalLeft K G (MonoidAlgebra.single (y * z) (1 : K) • g).toDual
          (weightProj K G _ y z₁ * z₂) =
        ydCoinvRActMulRhs y z (weightProj K G _ y z₁) z₂ (ydDualComul K G M₁ g) := by
      intro z₁ z₂
      induction z₁ using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ =>
        rw [map_add, add_mul, map_add, h₁, h₂, ydCoinvRActMulRhs_add_left]
      | btmul_case a b =>
        induction z₂ using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ =>
          rw [mul_add, map_add, h₁, h₂, ydCoinvRActMulRhs_add_right]
        | btmul_case c d =>
          conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) a, BraidedTensor.sum_btmul,
            map_sum, Finset.sum_mul, map_sum]
          conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) a, BraidedTensor.sum_btmul,
            map_sum, ydCoinvRActMulRhs_sum_left]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) b, BraidedTensor.btmul_sum,
            map_sum, Finset.sum_mul, map_sum]
          conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) b, BraidedTensor.btmul_sum,
            map_sum, ydCoinvRActMulRhs_sum_left]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          set au := weightProj K G (YDNicholsAlgebra K G M₁) u a
          set bv := weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) v b
          have hau : au ∈ weightSpace K G (YDNicholsAlgebra K G M₁) u :=
            weightProj_mem_weightSpace u a
          have hbv : bv ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) v :=
            weightProj_mem_weightSpace v b
          have hab := BraidedTensor.btmul_mem_weightSpace hau hbv
          by_cases huv : u * v = y
          · rw [weightProj_of_mem (huv ▸ hab),
              BraidedTensor.btmul_mul_btmul_of_mem_weightSpace hbv, btEvalLeft_btmul,
              ← ydDualPair_ydDualComul, ydDualComul_single_one_smul]
            have hw : ∀ w : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁),
                ydDualPair K G M₁ (MonoidAlgebra.single (y * z) (1 : K) • w) au
                  (MonoidAlgebra.single v (1 : K) • c) • (bv * d) =
                ydCoinvRActMulRhs y z (BraidedTensor.btmul au bv) (BraidedTensor.btmul c d) w := by
              intro w
              induction w using BraidedTensor.inductionOn with
              | add_case _ _ h₁ h₂ =>
                simp only [smul_add, map_add, LinearMap.add_apply, add_smul, h₁, h₂]
              | btmul_case g₁ g₂ =>
                conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) g₁, BraidedTensor.sum_btmul,
                  Finset.smul_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply,
                  Finset.sum_smul]
                conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) g₁, BraidedTensor.sum_btmul,
                  map_sum]
                refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
                set g₁' := weightProj K G (YDDualHopf K G M₁) x₁ g₁
                have hg₁' : g₁' ∈ weightSpace K G (YDDualHopf K G M₁) x₁ :=
                  weightProj_mem_weightSpace x₁ g₁
                have hyg₁ := ydAct_mem_weightSpace (y * z) x₁ hg₁'
                rw [ydCoinvRActMulRhs_btmul, BraidedTensor.single_one_smul_btmul,
                  ydDualPair_btmul_of_mem_weightSpace_left hyg₁, btEvalLeft_btmul,
                  btEvalLeft_btmul, smul_mul_smul_comm]
                by_cases hu : u = (conjAct (y * z) x₁)⁻¹
                · have hg2 :
                      (MonoidAlgebra.single (conjAct (y * z) x₁) (1 : K) •
                        (MonoidAlgebra.single (y * z) (1 : K) • g₂)).toDual
                          (MonoidAlgebra.single v (1 : K) • c) =
                      (MonoidAlgebra.single z (1 : K) • g₂).toDual c := by
                    rw [YDDualHopf.single_one_smul_apply, YDDualHopf.single_one_smul_apply,
                      YDDualHopf.single_one_smul_apply, ← mul_smul, ← mul_smul,
                      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
                      one_mul]
                    have hv_eq : v = u⁻¹ * y := by rw [← huv, inv_mul_cancel_left]
                    have hgrp : (y * z)⁻¹ * (conjAct (y * z) x₁)⁻¹ * v = z⁻¹ := by
                      rw [hv_eq, hu, inv_inv, conjAct_apply]; group
                    rw [hgrp]
                  rw [hg2]
                · rw [YDDualHopf.toDual_eq_zero_of_ne_inv hyg₁ hau hu, zero_mul, zero_smul,
                    zero_mul, zero_smul]
            exact hw (ydDualComul K G M₁ g)
          · rw [weightProj_of_mem_of_ne (Ne.symm huv) hab, zero_mul, map_zero,
              ydCoinvRActMulRhs_zero_left]
    rw [← weightProj_of_mem (ydCoinvCoact_mem_weightSpace hr₀)]
    exact hcore (ydCoinvCoact K G M₁ M₂ r₀) (ydCoinvCoact K G M₁ M₂ s₀)
  conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) r, ← ydSum_weightProj (K := K) (G := G) s,
    yd_sum_mul, map_sum, LinearMap.sum_apply]
  have haux_finL : ∀ (F : G → YDNicholsAlgebra K G (M₁ × M₂)) s₁ w,
      ydCoinvRActMulAux K G M₁ M₂ (∑ y : G, F y) s₁ w =
        ∑ y : G, ydCoinvRActMulAux K G M₁ M₂ (F y) s₁ w := fun F s₁ w ↦ by
    induction w using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, Finset.sum_add_distrib]
    | btmul_case g₁ g₂ =>
      simp only [ydCoinvRActMulAux_btmul, map_sum, LinearMap.sum_apply, yd_sum_mul]
      exact Finset.sum_comm
  have haux_finR : ∀ r₁ (F : G → YDNicholsAlgebra K G (M₁ × M₂)) w,
      ydCoinvRActMulAux K G M₁ M₂ r₁ (∑ z : G, F z) w =
        ∑ z : G, ydCoinvRActMulAux K G M₁ M₂ r₁ (F z) w := fun r₁ F w ↦ by
    induction w using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, Finset.sum_add_distrib]
    | btmul_case g₁ g₂ =>
      simp only [ydCoinvRActMulAux_btmul, map_sum, LinearMap.sum_apply, yd_mul_sum]
      exact Finset.sum_comm
  conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) r, haux_finL]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [yd_mul_sum, map_sum, LinearMap.sum_apply]
  conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) s, haux_finR]
  exact Finset.sum_congr rfl fun z _ ↦
    hhom (weightProj_mem_weightSpace y r) (weightProj_mem_weightSpace z s)

end CoinvRightAction

/-! ### 3. Right `H`-Coaction `ydCoinvRCoact`, Braiding, and Right `H`-YD Compatibility -/

section CoinvRightCoaction

variable {K G M₁ M₂ : Type*} [Field K] [Group G] [Fintype G]
variable [AddCommGroup M₁] [Module K M₁] [Module (MonoidAlgebra K G) M₁]
variable [IsScalarTower K (MonoidAlgebra K G) M₁]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₁] [YetterDrinfeldModule K G M₁]
variable [AddCommGroup M₂] [Module K M₂] [Module (MonoidAlgebra K G) M₂]
variable [IsScalarTower K (MonoidAlgebra K G) M₂]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₂] [YetterDrinfeldModule K G M₂]
variable [Module.Finite K (YDNicholsAlgebra K G M₁)]

private noncomputable def ydFinBasisB1 :
    Module.Basis (Fin (Module.finrank K (YDNicholsAlgebra K G M₁))) K
      (YDNicholsAlgebra K G M₁) :=
  let _ : Module.Free K (YDNicholsAlgebra K G M₁) :=
    @Module.Free.of_divisionRing K (YDNicholsAlgebra K G M₁) _
      (inferInstance : AddCommGroup (YDNicholsAlgebra K G M₁))
      (inferInstance : Module K (YDNicholsAlgebra K G M₁))
  Module.finBasis K (YDNicholsAlgebra K G M₁)

variable (K G M₁ M₂) in
/-- Right `H`-coaction `ρ'_R : B →ₗ[K] B ⊗_c H` dual to the left braided `B₁`-adjoint action. -/
noncomputable def ydCoinvRCoact :
    YDNicholsAlgebra K G (M₁ × M₂) →ₗ[K]
      BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDDualHopf K G M₁) :=
  let b := ydFinBasisB1 (K := K) (G := G) (M₁ := M₁)
  { toFun := fun s ↦
      ∑ i, ∑ u : G,
        BraidedTensor.btmul
          (ydAdAct K G M₁ M₂ (weightProj K G (YDNicholsAlgebra K G M₁) u (b i))
            (MonoidAlgebra.single u⁻¹ (1 : K) • s))
          (weightProj K G (YDDualHopf K G M₁) u⁻¹ ⟨b.coord i⟩)
    map_add' := fun _ _ ↦ by
      simp only [smul_add, map_add, BraidedTensor.add_btmul, Finset.sum_add_distrib]
    map_smul' := fun _ _ ↦ by
      simp only [single_one_smul_smul, map_smul, BraidedTensor.smul_btmul, RingHom.id_apply,
        Finset.smul_sum] }

theorem btEvalDualRight_ydCoinvRCoact {w : G} {a : YDNicholsAlgebra K G M₁}
    (ha : a ∈ weightSpace K G (YDNicholsAlgebra K G M₁) w)
    (s : YDNicholsAlgebra K G (M₁ × M₂)) :
    btEvalDualRight K G M₁ a (ydCoinvRCoact K G M₁ M₂ s) =
      ydAdAct K G M₁ M₂ a (MonoidAlgebra.single w⁻¹ (1 : K) • s) := by
  dsimp only [ydCoinvRCoact, LinearMap.coe_mk, AddHom.coe_mk]
  set b := ydFinBasisB1 (K := K) (G := G) (M₁ := M₁)
  simp only [map_sum, btEvalDualRight_btmul]
  have hinner : ∀ i,
      ∑ u : G, (weightProj K G (YDDualHopf K G M₁) u⁻¹ ⟨b.coord i⟩).toDual a •
        ydAdAct K G M₁ M₂ (weightProj K G (YDNicholsAlgebra K G M₁) u (b i))
          (MonoidAlgebra.single u⁻¹ (1 : K) • s) =
      b.coord i a • ydAdAct K G M₁ M₂ (weightProj K G (YDNicholsAlgebra K G M₁) w (b i))
        (MonoidAlgebra.single w⁻¹ (1 : K) • s) := fun i ↦ by
    rw [Finset.sum_eq_single w]
    · rw [YDDualHopf.toDual_weightProj, LinearMap.comp_apply, inv_inv, weightProj_of_mem ha]
    · intro u _ huw
      rw [YDDualHopf.toDual_weightProj, LinearMap.comp_apply, inv_inv,
        weightProj_of_mem_of_ne huw ha, map_zero, zero_smul]
    · intro hw; exact absurd (Finset.mem_univ w) hw
  have hterm : ∀ i,
      b.coord i a • ydAdAct K G M₁ M₂ (weightProj K G (YDNicholsAlgebra K G M₁) w (b i))
        (MonoidAlgebra.single w⁻¹ (1 : K) • s) =
      ydAdAct K G M₁ M₂ (weightProj K G (YDNicholsAlgebra K G M₁) w (b.coord i a • b i))
        (MonoidAlgebra.single w⁻¹ (1 : K) • s) := fun i ↦ by
    rw [map_smul (weightProj K G (YDNicholsAlgebra K G M₁) w),
      map_smul (ydAdAct K G M₁ M₂), LinearMap.smul_apply]
  simp_rw [hinner, hterm]
  rw [← LinearMap.sum_apply, ← map_sum (ydAdAct K G M₁ M₂),
    ← map_sum (weightProj K G (YDNicholsAlgebra K G M₁) w),
    show (∑ x, b.coord x a • b x) = a from b.sum_repr a, weightProj_of_mem ha]

omit [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem btEvalDualRight_single_one_smul (k : G) (a : YDNicholsAlgebra K G M₁)
    (z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDDualHopf K G M₁)) :
    btEvalDualRight K G M₁ a (MonoidAlgebra.single k (1 : K) • z) =
      MonoidAlgebra.single k (1 : K) •
        btEvalDualRight K G M₁ (MonoidAlgebra.single k⁻¹ (1 : K) • a) z := by
  induction z using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
  | btmul_case r f =>
    rw [BraidedTensor.single_one_smul_btmul, btEvalDualRight_btmul, btEvalDualRight_btmul,
      YDDualHopf.single_one_smul_apply, single_one_smul_smul]

theorem ydCoinvRCoact_single_one_smul (k : G) (s : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydCoinvRCoact K G M₁ M₂ (MonoidAlgebra.single k (1 : K) • s) =
      MonoidAlgebra.single k (1 : K) • ydCoinvRCoact K G M₁ M₂ s := by
  apply btEvalDualRight_inj
  intro a
  conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) a, map_sum, LinearMap.sum_apply]
  conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) a, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  set aw := weightProj K G (YDNicholsAlgebra K G M₁) w a
  have haw : aw ∈ weightSpace K G (YDNicholsAlgebra K G M₁) w := weightProj_mem_weightSpace w a
  rw [btEvalDualRight_ydCoinvRCoact haw, btEvalDualRight_single_one_smul,
    btEvalDualRight_ydCoinvRCoact (ydAct_mem_weightSpace k⁻¹ w haw),
    ydAdAct_single_one_smul, ← mul_smul, ← mul_smul, ← mul_smul, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
    mul_inv_cancel, single_one_one_smul]
  have hgrp : w⁻¹ * k = k * (conjAct k⁻¹ w)⁻¹ := by rw [conjAct_apply]; group
  rw [hgrp]

theorem ydCoinvRCoact_mem_weightSpace {z : G} {s : YDNicholsAlgebra K G (M₁ × M₂)}
    (hs : s ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) z) :
    ydCoinvRCoact K G M₁ M₂ s ∈
      weightSpace K G (BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
        (YDDualHopf K G M₁)) z := by
  dsimp only [ydCoinvRCoact, LinearMap.coe_mk, AddHom.coe_mk]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun u _ ↦ ?_
  have hL := ydAdAct_mem_weightSpace
    (weightProj_mem_weightSpace u (ydFinBasisB1 (K := K) (G := G) (M₁ := M₁) i))
    (ydAct_mem_weightSpace u⁻¹ z hs)
  have hR := weightProj_mem_weightSpace (R := K) (G := G) u⁻¹
    (⟨(ydFinBasisB1 (K := K) (G := G) (M₁ := M₁)).coord i⟩ : YDDualHopf K G M₁)
  have hgrp : u * conjAct u⁻¹ z * u⁻¹ = z := by rw [conjAct_apply]; group
  simpa [hgrp] using BraidedTensor.btmul_mem_weightSpace hL hR

theorem btMapLin_ydRadfordProj_ydCoinvRCoact (s : YDNicholsAlgebra K G (M₁ × M₂)) :
    btMapLin (ydRadfordProj K G M₁ M₂) LinearMap.id (ydCoinvRCoact K G M₁ M₂ s) =
      ydCoinvRCoact K G M₁ M₂ s := by
  dsimp only [ydCoinvRCoact, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [map_sum, btMapLin_btmul, LinearMap.id_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [ydRadfordProj_of_mem_ydCoinv (ydAdAct_mem_ydCoinv _ _)]

theorem btMapLin_ydBidegProj_ydCoinvRCoact_mul {k m : ℕ}
    {v r : YDNicholsAlgebra K G (M₁ × M₂)}
    (hv : v ∈ ydCoinvBideg K G M₁ M₂ k 1) (hr : r ∈ ydCoinv K G M₁ M₂) :
    btMapLin (ydBidegProj K G M₁ M₂ m 1) LinearMap.id (ydCoinvRCoact K G M₁ M₂ (v * r)) =
      ydCounit K G (M₁ × M₂) r •
        btMapLin (ydBidegProj K G M₁ M₂ m 1) LinearMap.id (ydCoinvRCoact K G M₁ M₂ v) := by
  have hev : ∀ (u : YDNicholsAlgebra K G M₁)
      (z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDDualHopf K G M₁)),
      btEvalDualRight K G M₁ u (btMapLin (ydBidegProj K G M₁ M₂ m 1) LinearMap.id z) =
        ydBidegProj K G M₁ M₂ m 1 (btEvalDualRight K G M₁ u z) := fun u z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | btmul_case a f => simp [btMapLin_btmul, LinearMap.id_apply]
  apply btEvalDualRight_inj
  intro a
  conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) a, map_sum, LinearMap.sum_apply]
  conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) a, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  set aw := weightProj K G (YDNicholsAlgebra K G M₁) w a
  have haw : aw ∈ weightSpace K G (YDNicholsAlgebra K G M₁) w := weightProj_mem_weightSpace w a
  rw [map_smul, hev, hev, btEvalDualRight_ydCoinvRCoact haw, btEvalDualRight_ydCoinvRCoact haw,
    IsYDAlgebra.smul_mul]
  set r' := MonoidAlgebra.single w⁻¹ (1 : K) • r
  have hr' : r' ∈ ydCoinv K G M₁ M₂ := isYDSubmodule_ydCoinv.1 w⁻¹ hr
  have hv' : MonoidAlgebra.single w⁻¹ (1 : K) • v ∈ ydBidegSpace K G M₁ M₂ k 1 :=
    ((isYDSubmodule_ydCoinvBideg k 1).1 w⁻¹ hv).2
  obtain ⟨sr, _, hsr⟩ := exists_finset_sum_ydBidegProj r'
  obtain ⟨sa, _, hsa⟩ := exists_finset_sum_ydDegProj aw
  have hterm : ∀ (p q : ℕ),
      ydBidegProj K G M₁ M₂ m 1
        (ydAdAct K G M₁ M₂ aw
          ((MonoidAlgebra.single w⁻¹ (1 : K) • v) * ydBidegProj K G M₁ M₂ p q r')) =
      if p = 0 ∧ q = 0 then
        ydCounit K G (M₁ × M₂) (ydBidegProj K G M₁ M₂ 0 0 r') •
          ydBidegProj K G M₁ M₂ m 1 (ydAdAct K G M₁ M₂ aw (MonoidAlgebra.single w⁻¹ (1 : K) • v))
      else 0 := fun p q ↦ by
    have hmem_r : ydBidegProj K G M₁ M₂ p q r' ∈ ydCoinvBideg K G M₁ M₂ p q :=
      ⟨ydBidegProj_mem_ydCoinv p q hr', ydBidegProj_mem p q r'⟩
    by_cases hq0 : q = 0
    · subst hq0
      by_cases hp0 : p = 0
      · subst hp0
        simp only [and_self, ↓reduceIte]
        conv_lhs => rw [ydCoinvBideg_zero_zero hmem_r]
        rw [mul_smul_comm, mul_one, map_smul, map_smul]
      · simp only [hp0, false_and, ↓reduceIte]
        rw [ydCoinvBideg_zero_right hp0, Submodule.mem_bot] at hmem_r
        rw [hmem_r, mul_zero, map_zero, map_zero]
    · simp only [hq0, and_false, ↓reduceIte]
      rw [hsa, map_sum, LinearMap.sum_apply, map_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hprod := ydAdAct_mem_ydBidegSpace (ydDegProj_mem_ydDegSpace j aw)
        (mul_mem_ydBidegSpace hv' hmem_r.2)
      exact ydBidegProj_of_mem_of_ne (fun h ↦ hq0 (by have := congrArg Prod.snd h; omega)) hprod
  conv_lhs => rw [hsr, yd_mul_sum, map_sum, map_sum]
  have hcr : ydCounit K G (M₁ × M₂) r' = ydCounit K G (M₁ × M₂) r := ydCounit_single_one_smul w⁻¹ r
  by_cases h00 : (0, 0) ∈ sr
  · have hc0 : ydCounit K G (M₁ × M₂) (ydBidegProj K G M₁ M₂ 0 0 r') =
        ydCounit K G (M₁ × M₂) r' := by
      conv_rhs => rw [hsr, map_sum]
      rw [Finset.sum_eq_single (0, 0)]
      · intro pq _ hpq
        exact ydCounit_eq_zero_of_mem_ydDegSpace (fun h ↦ hpq (Prod.ext (by omega) (by omega)))
          (ydBidegSpace_le_ydDegSpace pq.1 pq.2 (ydBidegProj_mem pq.1 pq.2 r'))
      · exact fun h ↦ absurd h00 h
    rw [Finset.sum_eq_single (0, 0)]
    · rw [hterm 0 0]; simp only [and_self, ↓reduceIte, hc0, hcr]
    · intro pq _ hpq
      rw [hterm pq.1 pq.2]
      have hnot : ¬ (pq.1 = 0 ∧ pq.2 = 0) := fun ⟨h1, h2⟩ ↦ hpq (Prod.ext h1 h2)
      simp only [hnot, ↓reduceIte]
    · intro h; exact absurd h00 h
  · have hzero : ydCounit K G (M₁ × M₂) r' = 0 := by
      rw [hsr, map_sum]
      refine Finset.sum_eq_zero fun pq hpq ↦ ydCounit_eq_zero_of_mem_ydDegSpace (fun h ↦ ?_)
        (ydBidegSpace_le_ydDegSpace pq.1 pq.2 (ydBidegProj_mem pq.1 pq.2 r'))
      exact h00 (by have : pq = (0, 0) := Prod.ext (by omega) (by omega); rwa [← this])
    rw [← hcr, hzero, zero_smul]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    rw [hterm pq.1 pq.2]
    have hnot : ¬ (pq.1 = 0 ∧ pq.2 = 0) :=
      fun ⟨h1, h2⟩ ↦ h00 (by have : pq = (0, 0) := Prod.ext h1 h2; rwa [← this])
    simp only [hnot, ↓reduceIte]

theorem counitRight_ydCoinvRCoact {r : YDNicholsAlgebra K G (M₁ × M₂)}
    (hr : r ∈ ydCoinv K G M₁ M₂) :
    BraidedTensor.counitRight (ydDualCounit K G M₁)
      (fun _ _ hg hb ↦ ydDualCounit_eq_zero_of_mem_weightSpace hg hb)
      (ydCoinvRCoact K G M₁ M₂ r) = r := by
  have hstep : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDDualHopf K G M₁),
      BraidedTensor.counitRight (ydDualCounit K G M₁)
        (fun _ _ hg hb ↦ ydDualCounit_eq_zero_of_mem_weightSpace hg hb) z =
      btEvalDualRight K G M₁ 1 z := fun z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | btmul_case s f => simp [BraidedTensor.counitRight_btmul, ydDualCounit_apply]
  rw [hstep, btEvalDualRight_ydCoinvRCoact (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G)),
    inv_one, single_one_one_smul, ydAdAct_apply, map_one, one_mul,
    ydRadfordProj_of_mem_ydCoinv hr]

theorem btAssoc_btMapLin_ydCoinvRCoact (s : YDNicholsAlgebra K G (M₁ × M₂)) :
    btAssoc K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDDualHopf K G M₁) (YDDualHopf K G M₁)
      (btMapLin (ydCoinvRCoact K G M₁ M₂) LinearMap.id (ydCoinvRCoact K G M₁ M₂ s)) =
    btMapLin LinearMap.id (ydDualComul K G M₁).toLinearMap (ydCoinvRCoact K G M₁ M₂ s) := by
  apply btEvalDualPair_inj
  intro a c
  conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) a, map_sum, LinearMap.sum_apply,
    LinearMap.sum_apply]
  conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) a, map_sum, LinearMap.sum_apply,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) c, map_sum, LinearMap.sum_apply]
  conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) c, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  set au := weightProj K G (YDNicholsAlgebra K G M₁) u a
  set cv := weightProj K G (YDNicholsAlgebra K G M₁) v c
  have hau : au ∈ weightSpace K G (YDNicholsAlgebra K G M₁) u := weightProj_mem_weightSpace u a
  have hcv : cv ∈ weightSpace K G (YDNicholsAlgebra K G M₁) v := weightProj_mem_weightSpace v c
  have hL : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDDualHopf K G M₁),
      btEvalDualPair K G M₁ au cv
        (btAssoc K G _ _ _ (btMapLin (ydCoinvRCoact K G M₁ M₂) LinearMap.id z)) =
      btEvalDualRight K G M₁ au
        (ydCoinvRCoact K G M₁ M₂
          (btEvalDualRight K G M₁ (MonoidAlgebra.single u (1 : K) • cv) z)) := fun z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | btmul_case r f₂ =>
      rw [btMapLin_btmul, LinearMap.id_apply, btEvalDualRight_btmul, map_smul, map_smul]
      induction ydCoinvRCoact K G M₁ M₂ r using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ =>
        simp only [BraidedTensor.add_btmul, map_add, smul_add, h₁, h₂]
      | btmul_case r' f₁ =>
        rw [btAssoc_btmul, btEvalDualPair_btmul, btEvalDualRight_btmul,
          ydDualPair_btmul_of_mem_weightSpace_arg f₁ f₂ hau, smul_smul, mul_comm]
  have hR : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDDualHopf K G M₁),
      btEvalDualPair K G M₁ au cv
        (btMapLin LinearMap.id (ydDualComul K G M₁).toLinearMap z) =
      btEvalDualRight K G M₁ (au * cv) z := fun z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | btmul_case r f =>
      rw [btMapLin_btmul, LinearMap.id_apply, AlgHom.toLinearMap_apply, btEvalDualPair_btmul,
        btEvalDualRight_btmul, ydDualPair_ydDualComul]
  rw [hL, hR, btEvalDualRight_ydCoinvRCoact (ydAct_mem_weightSpace u v hcv),
    btEvalDualRight_ydCoinvRCoact hau, ydAdAct_single_one_smul, ← mul_smul, ← mul_smul,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
    inv_mul_cancel, single_one_one_smul, ← ydAdAct_mul,
    btEvalDualRight_ydCoinvRCoact (IsYDAlgebra.mul_mem_weightSpace hau hcv)]
  have hgrp : u⁻¹ * (conjAct u v)⁻¹ = (u * v)⁻¹ := by rw [conjAct_apply]; group
  rw [hgrp]

variable (K G M₁ M₂) in
/-- Map `rCoactRActMap v : (s' ⊗ f) ↦ ∑_y (y • s') ⊗ (wt_y v ◂ f)`. -/
@[expose] noncomputable def rCoactRActMap (v : YDNicholsAlgebra K G (M₁ × M₂)) :
    BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDDualHopf K G M₁) →ₗ[K]
      BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂)) :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (s' : YDNicholsAlgebra K G (M₁ × M₂)) (f : YDDualHopf K G M₁) ↦
      ∑ y : G, BraidedTensor.btmul (MonoidAlgebra.single y (1 : K) • s')
        (ydCoinvRAct K G M₁ M₂ (weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) y v) f))
    (fun _ _ _ ↦ by simp [smul_add, BraidedTensor.add_btmul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [single_one_smul_smul, BraidedTensor.smul_btmul, Finset.smul_sum])
    (fun _ _ _ ↦ by simp [map_add, BraidedTensor.btmul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [map_smul, BraidedTensor.btmul_smul, Finset.smul_sum])) ∘ₗ
    (BraidedTensor.toTensorEquiv K G _ _).toLinearMap

omit [Module.Finite K (YDNicholsAlgebra K G M₁)] in
@[simp] theorem rCoactRActMap_btmul (v s' : YDNicholsAlgebra K G (M₁ × M₂))
    (f : YDDualHopf K G M₁) :
    rCoactRActMap K G M₁ M₂ v (BraidedTensor.btmul s' f) =
      ∑ y : G, BraidedTensor.btmul (MonoidAlgebra.single y (1 : K) • s')
        (ydCoinvRAct K G M₁ M₂ (weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) y v) f) := rfl

private noncomputable def rCoactRActHom (y : G) (v₀ : YDNicholsAlgebra K G (M₁ × M₂)) :
    BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDDualHopf K G M₁) →ₗ[K]
      BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂)) :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (s' : YDNicholsAlgebra K G (M₁ × M₂)) (f : YDDualHopf K G M₁) ↦
      BraidedTensor.btmul (MonoidAlgebra.single y (1 : K) • s')
        (btEvalLeft K G (MonoidAlgebra.single y (1 : K) • f).toDual (ydCoinvCoact K G M₁ M₂ v₀)))
    (fun _ _ _ ↦ by simp [smul_add, BraidedTensor.add_btmul])
    (fun _ _ _ ↦ by simp [single_one_smul_smul, BraidedTensor.smul_btmul])
    (fun _ _ _ ↦ by simp [smul_add, map_add, BraidedTensor.btmul_add])
    (fun _ _ _ ↦ by simp [single_one_smul_smul, map_smul, BraidedTensor.btmul_smul])) ∘ₗ
    (BraidedTensor.toTensorEquiv K G _ _).toLinearMap

omit [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem rCoactRActHom_btmul (y : G) (v₀ s' : YDNicholsAlgebra K G (M₁ × M₂))
    (f : YDDualHopf K G M₁) :
    rCoactRActHom y v₀ (BraidedTensor.btmul s' f) =
      BraidedTensor.btmul (MonoidAlgebra.single y (1 : K) • s')
        (btEvalLeft K G (MonoidAlgebra.single y (1 : K) • f).toDual
          (ydCoinvCoact K G M₁ M₂ v₀)) := rfl

private theorem ydCoinvBraid_rCoact_core (y : G) (s : YDNicholsAlgebra K G (M₁ × M₂))
    (z : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G (M₁ × M₂))) :
    btMapLin (ydRadfordProj K G M₁ M₂) LinearMap.id
      (btMapLin (ydInlAlg K G M₁ M₂).toLinearMap LinearMap.id (weightProj K G _ y z) *
        BraidedTensor.btmul s 1) =
    ∑ i, ∑ g : G, BraidedTensor.btmul (G := G)
      (MonoidAlgebra.single y (1 : K) •
        ydAdAct K G M₁ M₂
          (weightProj K G (YDNicholsAlgebra K G M₁) g (ydFinBasisB1 i))
          (MonoidAlgebra.single g⁻¹ (1 : K) • s))
      (btEvalLeft K G (MonoidAlgebra.single y (1 : K) •
        weightProj K G (YDDualHopf K G M₁) g⁻¹ ⟨ydFinBasisB1.coord i⟩).toDual
        (weightProj K G _ y z)) := by
  set b := ydFinBasisB1 (K := K) (G := G) (M₁ := M₁)
  induction z using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ =>
    simp only [map_add, add_mul, BraidedTensor.btmul_add, Finset.sum_add_distrib, h₁, h₂]
  | btmul_case u r =>
    conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) u, BraidedTensor.sum_btmul, map_sum,
      map_sum, Finset.sum_mul, map_sum]
    conv_rhs =>
      rw [← ydSum_weightProj (K := K) (G := G) u, BraidedTensor.sum_btmul, map_sum]
      simp only [map_sum, BraidedTensor.btmul_sum]
      arg 2; ext i; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) r, BraidedTensor.btmul_sum, map_sum,
      map_sum, Finset.sum_mul, map_sum]
    conv_rhs =>
      rw [← ydSum_weightProj (K := K) (G := G) r, BraidedTensor.btmul_sum, map_sum]
      simp only [map_sum, BraidedTensor.btmul_sum]
      arg 2; ext i; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    set uw := weightProj K G (YDNicholsAlgebra K G M₁) w u
    set rx := weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) x r
    have huw : uw ∈ weightSpace K G (YDNicholsAlgebra K G M₁) w := weightProj_mem_weightSpace w u
    have hrx : rx ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) x :=
      weightProj_mem_weightSpace x r
    have hab := BraidedTensor.btmul_mem_weightSpace huw hrx
    by_cases hwx : w * x = y
    · rw [weightProj_of_mem (hwx ▸ hab), btMapLin_btmul, LinearMap.id_apply,
        AlgHom.toLinearMap_apply, BraidedTensor.btmul_mul_btmul_of_mem_weightSpace hrx,
        mul_one, btMapLin_btmul, LinearMap.id_apply, ← ydAdAct_apply]
      let g₀ : G := conjAct y⁻¹ w
      have hgw : MonoidAlgebra.single y⁻¹ (1 : K) • uw ∈
          weightSpace K G (YDNicholsAlgebra K G M₁) g₀ := ydAct_mem_weightSpace y⁻¹ w huw
      have hinner : ∀ i,
          ∑ g : G, BraidedTensor.btmul (G := G)
            (MonoidAlgebra.single y (1 : K) •
              ydAdAct K G M₁ M₂ (weightProj K G (YDNicholsAlgebra K G M₁) g (b i))
                (MonoidAlgebra.single g⁻¹ (1 : K) • s))
            (btEvalLeft K G (MonoidAlgebra.single y (1 : K) •
              weightProj K G (YDDualHopf K G M₁) g⁻¹ ⟨b.coord i⟩).toDual
              (BraidedTensor.btmul uw rx)) =
          BraidedTensor.btmul (G := G)
            (MonoidAlgebra.single y (1 : K) •
              ydAdAct K G M₁ M₂
                (weightProj K G (YDNicholsAlgebra K G M₁) g₀
                  (b.coord i (MonoidAlgebra.single y⁻¹ (1 : K) • uw) • b i))
                (MonoidAlgebra.single g₀⁻¹ (1 : K) • s)) rx := fun i ↦ by
        rw [Finset.sum_eq_single g₀]
        · rw [btEvalLeft_btmul, YDDualHopf.single_one_smul_apply, YDDualHopf.toDual_weightProj,
            LinearMap.comp_apply, inv_inv, weightProj_of_mem hgw,
            map_smul (weightProj K G (YDNicholsAlgebra K G M₁) g₀),
            map_smul (ydAdAct K G M₁ M₂), LinearMap.smul_apply, single_one_smul_smul,
            BraidedTensor.smul_btmul, ← BraidedTensor.btmul_smul]
        · intro g _ hgg
          rw [btEvalLeft_btmul, YDDualHopf.single_one_smul_apply, YDDualHopf.toDual_weightProj,
            LinearMap.comp_apply, inv_inv, weightProj_of_mem_of_ne hgg hgw, map_zero,
            zero_smul, BraidedTensor.btmul_zero]
        · intro hg; exact absurd (Finset.mem_univ g₀) hg
      simp_rw [hinner]
      rw [← BraidedTensor.sum_btmul, ← Finset.smul_sum, ← LinearMap.sum_apply,
        ← map_sum (ydAdAct K G M₁ M₂), ← map_sum (weightProj K G (YDNicholsAlgebra K G M₁) g₀),
        show (∑ i, b.coord i (MonoidAlgebra.single y⁻¹ (1 : K) • uw) • b i) =
          MonoidAlgebra.single y⁻¹ (1 : K) • uw from b.sum_repr _,
        weightProj_of_mem hgw, ydAdAct_single_one_smul, ← mul_smul, ← mul_smul,
        MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
        mul_inv_cancel, single_one_one_smul]
      have hgrp : y * g₀⁻¹ = x := by
        dsimp only [g₀]; rw [conjAct_apply, ← hwx]; group
      rw [hgrp]
    · rw [weightProj_of_mem_of_ne (Ne.symm hwx) hab, map_zero, zero_mul, map_zero]
      symm
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [map_zero, BraidedTensor.btmul_zero]

theorem ydCoinvBraid_eq_rCoact_rAct (v s : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydCoinvBraid K G M₁ M₂ (BraidedTensor.btmul v s) =
      rCoactRActMap K G M₁ M₂ v (ydCoinvRCoact K G M₁ M₂ s) := by
  have hhom : ∀ {y : G} {v₀ : YDNicholsAlgebra K G (M₁ × M₂)},
      v₀ ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) y →
      ydCoinvBraid K G M₁ M₂ (BraidedTensor.btmul v₀ s) =
        rCoactRActMap K G M₁ M₂ v₀ (ydCoinvRCoact K G M₁ M₂ s) := by
    intro y v₀ hv₀
    rw [ydCoinvBraid_btmul]
    have hR : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDDualHopf K G M₁),
        rCoactRActMap K G M₁ M₂ v₀ z = rCoactRActHom y v₀ z := fun z ↦ by
      induction z using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
      | btmul_case s' f =>
        rw [rCoactRActMap_btmul, rCoactRActHom_btmul, Finset.sum_eq_single y]
        · rw [weightProj_of_mem hv₀, ydCoinvRAct_of_mem_weightSpace hv₀]
        · intro g _ hgy
          rw [weightProj_of_mem_of_ne hgy hv₀, map_zero, LinearMap.zero_apply,
            BraidedTensor.btmul_zero]
        · intro hy; exact absurd (Finset.mem_univ y) hy
    rw [hR]
    have hcore := ydCoinvBraid_rCoact_core (K := K) (G := G) (M₁ := M₁) (M₂ := M₂) y s
      (ydCoinvCoact K G M₁ M₂ v₀)
    rw [weightProj_of_mem (ydCoinvCoact_mem_weightSpace hv₀)] at hcore
    refine hcore.trans ?_
    symm
    dsimp only [ydCoinvRCoact, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [map_sum, rCoactRActHom_btmul]
  conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) v, BraidedTensor.sum_btmul, map_sum]
  have hsumR : ∀ (t : Finset G) (F : G → YDNicholsAlgebra K G (M₁ × M₂)) z,
      rCoactRActMap K G M₁ M₂ (∑ y ∈ t, F y) z =
        ∑ y ∈ t, rCoactRActMap K G M₁ M₂ (F y) z := fun t F z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, Finset.sum_add_distrib]
    | btmul_case s' f =>
      simp only [rCoactRActMap_btmul, map_sum, LinearMap.sum_apply, BraidedTensor.btmul_sum]
      exact Finset.sum_comm
  conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) v, hsumR]
  exact Finset.sum_congr rfl fun y _ ↦ hhom (weightProj_mem_weightSpace y v)

variable (K G M₁ M₂) in
/-- Right `H`-YD compatibility operator on `W_m`: for `w ∈ W_m ∩ B_z` and `f₁ ∈ H_{x₁}`,
sends `f₁ ⊗ f₂` to `∑ (conjAct z x₁ • proj_{W_m}((w ◂ f₂)^{(0)})) ⊗ ((z • f₁) * (w ◂ f₂)^{(1)})`. -/
@[expose] noncomputable def rYDMap (m : ℕ) (z : G) (w : YDNicholsAlgebra K G (M₁ × M₂)) :
    BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁) →ₗ[K]
      BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDDualHopf K G M₁) :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (f₁ f₂ : YDDualHopf K G M₁) ↦
      ∑ x₁ : G, btMapLin
        ((ydActEquiv K G (YDNicholsAlgebra K G (M₁ × M₂)) (conjAct z x₁)).toLinearMap ∘ₗ
          ydBidegProj K G M₁ M₂ m 1)
        (LinearMap.mulLeft K (MonoidAlgebra.single z (1 : K) •
          weightProj K G (YDDualHopf K G M₁) x₁ f₁))
        (ydCoinvRCoact K G M₁ M₂ (ydCoinvRAct K G M₁ M₂ w f₂)))
    (fun _ _ f₂ ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [map_add, smul_add]
      induction ydCoinvRCoact K G M₁ M₂ (ydCoinvRAct K G M₁ M₂ w f₂)
          using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂, add_add_add_comm]
      | btmul_case s' g' =>
        rw [btMapLin_btmul, btMapLin_btmul, btMapLin_btmul, LinearMap.mulLeft_apply,
          LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, add_mul, BraidedTensor.btmul_add])
    (fun _ _ f₂ ↦ by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [map_smul, single_one_smul_smul]
      induction ydCoinvRCoact K G M₁ M₂ (ydCoinvRAct K G M₁ M₂ w f₂)
          using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => rw [map_add, map_add, smul_add, h₁, h₂]
      | btmul_case s' g' =>
        rw [btMapLin_btmul, btMapLin_btmul, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply,
          smul_mul_assoc, BraidedTensor.btmul_smul])
    (fun _ _ _ ↦ by simp [map_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [map_smul, Finset.smul_sum])) ∘ₗ
    (BraidedTensor.toTensorEquiv K G _ _).toLinearMap

@[simp] theorem rYDMap_btmul (m : ℕ) (z : G) (w : YDNicholsAlgebra K G (M₁ × M₂))
    (f₁ f₂ : YDDualHopf K G M₁) :
    rYDMap K G M₁ M₂ m z w (BraidedTensor.btmul f₁ f₂) =
      ∑ x₁ : G, btMapLin
        ((ydActEquiv K G (YDNicholsAlgebra K G (M₁ × M₂)) (conjAct z x₁)).toLinearMap ∘ₗ
          ydBidegProj K G M₁ M₂ m 1)
        (LinearMap.mulLeft K (MonoidAlgebra.single z (1 : K) •
          weightProj K G (YDDualHopf K G M₁) x₁ f₁))
        (ydCoinvRCoact K G M₁ M₂ (ydCoinvRAct K G M₁ M₂ w f₂)) := rfl

/-- Inner bilinear slice of `rYDPairEval`. -/
private noncomputable def rYDPairEvalInner (m : ℕ) (z : G)
    (v : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁))
    (u₁ u₂ : YDNicholsAlgebra K G M₁) :
    BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G (M₁ × M₂)) →ₗ[K]
      YDNicholsAlgebra K G (M₁ × M₂) :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (b : YDNicholsAlgebra K G M₁) (r' : YDNicholsAlgebra K G (M₁ × M₂)) ↦
      ∑ a₂ : G, ydDualPair K G M₁ (MonoidAlgebra.single z (1 : K) • v) u₁
        (MonoidAlgebra.single a₂ (1 : K) • b) •
        ydBidegProj K G M₁ M₂ m 1
          (ydAdAct K G M₁ M₂ (weightProj K G (YDNicholsAlgebra K G M₁) a₂ u₂) r'))
    (fun _ _ _ ↦ by simp [smul_add, map_add, add_smul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [single_one_smul_smul, map_smul, smul_eq_mul, mul_smul, Finset.smul_sum])
    (fun _ _ _ ↦ by simp [map_add, smul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [map_smul (ydAdAct K G M₁ M₂ _), map_smul (ydBidegProj K G M₁ M₂ m 1), smul_comm])) ∘ₗ
    (BraidedTensor.toTensorEquiv K G _ _).toLinearMap

omit [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem rYDPairEvalInner_btmul (m : ℕ) (z : G)
    (v : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁))
    (u₁ u₂ b : YDNicholsAlgebra K G M₁) (r' : YDNicholsAlgebra K G (M₁ × M₂)) :
    rYDPairEvalInner m z v u₁ u₂ (BraidedTensor.btmul b r') =
      ∑ a₂ : G, ydDualPair K G M₁ (MonoidAlgebra.single z (1 : K) • v) u₁
        (MonoidAlgebra.single a₂ (1 : K) • b) •
        ydBidegProj K G M₁ M₂ m 1
          (ydAdAct K G M₁ M₂ (weightProj K G (YDNicholsAlgebra K G M₁) a₂ u₂) r') := rfl

private noncomputable def rYDPairEval (m : ℕ) (z : G)
    (v : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁))
    (p : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G (M₁ × M₂))) :
    BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁) →ₗ[K]
      YDNicholsAlgebra K G (M₁ × M₂) :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (u₁ u₂ : YDNicholsAlgebra K G M₁) ↦ rYDPairEvalInner m z v u₁ u₂ p)
    (fun _ _ _ ↦ by
      induction p using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_add_add_comm]
      | btmul_case b r' =>
        simp [rYDPairEvalInner_btmul, map_add, LinearMap.add_apply, add_smul,
          Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      induction p using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, smul_add]
      | btmul_case b r' =>
        simp [rYDPairEvalInner_btmul, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul,
          Finset.smul_sum])
    (fun _ _ _ ↦ by
      induction p using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_add_add_comm]
      | btmul_case b r' =>
        simp [rYDPairEvalInner_btmul, map_add, LinearMap.add_apply, smul_add,
          Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      induction p using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, smul_add]
      | btmul_case b r' =>
        simp only [rYDPairEvalInner_btmul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [map_smul (weightProj K G (YDNicholsAlgebra K G M₁) _), map_smul (ydAdAct K G M₁ M₂),
          LinearMap.smul_apply, map_smul (ydBidegProj K G M₁ M₂ m 1), smul_comm])) ∘ₗ
    (BraidedTensor.toTensorEquiv K G _ _).toLinearMap

omit [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem rYDPairEval_btmul_btmul (m : ℕ) (z : G)
    (v : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁))
    (b u₁ u₂ : YDNicholsAlgebra K G M₁) (r' : YDNicholsAlgebra K G (M₁ × M₂)) :
    rYDPairEval m z v (BraidedTensor.btmul b r') (BraidedTensor.btmul u₁ u₂) =
      ∑ a₂ : G, ydDualPair K G M₁ (MonoidAlgebra.single z (1 : K) • v) u₁
        (MonoidAlgebra.single a₂ (1 : K) • b) •
        ydBidegProj K G M₁ M₂ m 1
          (ydAdAct K G M₁ M₂ (weightProj K G (YDNicholsAlgebra K G M₁) a₂ u₂) r') := rfl

omit [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem rYDPairEval_add_p (m : ℕ) (z : G)
    (v : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁))
    (p₁ p₂ : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G (M₁ × M₂)))
    (q : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁)) :
    rYDPairEval m z v (p₁ + p₂) q = rYDPairEval m z v p₁ q + rYDPairEval m z v p₂ q := by
  induction q using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_add_add_comm]
  | btmul_case u₁ u₂ =>
    change rYDPairEvalInner m z v u₁ u₂ (p₁ + p₂) = _ + _
    exact map_add _ p₁ p₂

omit [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem rYDPairEval_add_v (m : ℕ) (z : G)
    (v₁ v₂ : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁))
    (p : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G (M₁ × M₂)))
    (q : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁)) :
    rYDPairEval m z (v₁ + v₂) p q = rYDPairEval m z v₁ p q + rYDPairEval m z v₂ p q := by
  induction q using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_add_add_comm]
  | btmul_case u₁ u₂ =>
    induction p using BraidedTensor.inductionOn with
    | add_case _ _ hc hd => simp only [rYDPairEval_add_p, hc, hd, add_add_add_comm]
    | btmul_case b r' =>
      simp only [rYDPairEval_btmul_btmul, smul_add, map_add, LinearMap.add_apply, add_smul,
        Finset.sum_add_distrib]

/-- Auxiliary left-hand evaluator for `ydCoinv_rYD_max`. -/
private noncomputable def rYDLhsEval (m : ℕ) (c : G) (h₁ : YDDualHopf K G M₁)
    (p : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDDualHopf K G M₁)) :
    BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁) →ₗ[K]
      YDNicholsAlgebra K G (M₁ × M₂) :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (u₁ u₂ : YDNicholsAlgebra K G M₁) ↦
      h₁.toDual u₁ • (MonoidAlgebra.single c (1 : K) •
        ydBidegProj K G M₁ M₂ m 1
          (btEvalDualRight K G M₁ (MonoidAlgebra.single c⁻¹ (1 : K) • u₂) p)))
    (fun _ _ _ ↦ by simp [map_add, add_smul])
    (fun _ _ _ ↦ by simp [map_smul, smul_eq_mul, mul_smul])
    (fun _ _ _ ↦ by simp [smul_add, map_add])
    (fun _ _ _ ↦ by
      rw [single_one_smul_smul, map_smul, LinearMap.smul_apply, map_smul, single_one_smul_smul,
        smul_comm])) ∘ₗ (BraidedTensor.toTensorEquiv K G _ _).toLinearMap

omit [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem rYDLhsEval_btmul (m : ℕ) (c : G) (h₁ : YDDualHopf K G M₁)
    (p : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDDualHopf K G M₁))
    (u₁ u₂ : YDNicholsAlgebra K G M₁) :
    rYDLhsEval m c h₁ p (BraidedTensor.btmul u₁ u₂) =
      h₁.toDual u₁ • (MonoidAlgebra.single c (1 : K) •
        ydBidegProj K G M₁ M₂ m 1
          (btEvalDualRight K G M₁ (MonoidAlgebra.single c⁻¹ (1 : K) • u₂) p)) := rfl

omit [Fintype G] [Module.Finite K (YDNicholsAlgebra K G M₁)] in
theorem ydBidegProj_single_one_smul (m n : ℕ) (c : G) (s : YDNicholsAlgebra K G (M₁ × M₂)) :
    MonoidAlgebra.single c (1 : K) • ydBidegProj K G M₁ M₂ m n s =
      ydBidegProj K G M₁ M₂ m n (MonoidAlgebra.single c (1 : K) • s) := by
  obtain ⟨ss, _, hss⟩ := exists_finset_sum_ydBidegProj s
  conv_lhs => rw [hss, map_sum, Finset.smul_sum]
  conv_rhs => rw [hss, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  by_cases hpq : pq = (m, n)
  · rw [hpq, ydBidegProj_of_mem (ydBidegProj_mem m n s),
      ydBidegProj_of_mem (single_one_smul_mem_ydBidegSpace c (ydBidegProj_mem m n s))]
  · rw [ydBidegProj_of_mem_of_ne (Ne.symm hpq) (ydBidegProj_mem pq.1 pq.2 s),
      ydBidegProj_of_mem_of_ne (Ne.symm hpq)
        (single_one_smul_mem_ydBidegSpace c (ydBidegProj_mem pq.1 pq.2 s)), smul_zero]

omit [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem rYD_lhs_eq {m : ℕ} {c : G} {h₁ : YDDualHopf K G M₁}
    (hh₁ : h₁ ∈ weightSpace K G (YDDualHopf K G M₁) c) (ua : YDNicholsAlgebra K G M₁)
    (p : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDDualHopf K G M₁)) :
    btEvalDualRight K G M₁ ua (btMapLin
      ((ydActEquiv K G (YDNicholsAlgebra K G (M₁ × M₂)) c).toLinearMap ∘ₗ
        ydBidegProj K G M₁ M₂ m 1) (LinearMap.mulLeft K h₁) p) =
    rYDLhsEval m c h₁ p (ydComul K G M₁ ua) := by
  induction p using BraidedTensor.inductionOn with
  | add_case _ _ hp₁ hp₂ =>
    rw [map_add, map_add, hp₁, hp₂]
    induction ydComul K G M₁ ua using BraidedTensor.inductionOn with
    | add_case _ _ ha hb => rw [map_add, map_add, map_add, add_add_add_comm, ha, hb]
    | btmul_case u₁ u₂ => simp [rYDLhsEval_btmul, map_add, smul_add]
  | btmul_case s' g' =>
    rw [btMapLin_btmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ydActEquiv_apply,
      LinearMap.mulLeft_apply, btEvalDualRight_btmul,
      YDDualHopf.mul_toDual_of_mem_weightSpace hh₁]
    induction ydComul K G M₁ ua using BraidedTensor.inductionOn with
    | add_case _ _ ha hb => simp only [map_add, add_smul, ha, hb]
    | btmul_case u₁ u₂ =>
      rw [btEval_btmul, rYDLhsEval_btmul, YDDualHopf.single_one_smul_apply c g' u₂,
        btEvalDualRight_btmul, map_smul (ydBidegProj K G M₁ M₂ m 1),
        single_one_smul_smul, mul_smul]

private theorem rYD_com_eq {m : ℕ} {z a x₁ : G} {w : YDNicholsAlgebra K G (M₁ × M₂)}
    (hwz : w ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) z)
    (f₁ f₂ : YDDualHopf K G M₁)
    (q : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁)) :
    rYDLhsEval m (conjAct z x₁)
      (MonoidAlgebra.single z (1 : K) • weightProj K G (YDDualHopf K G M₁) x₁ f₁)
      (ydCoinvRCoact K G M₁ M₂ (ydCoinvRAct K G M₁ M₂ w f₂)) (weightProj K G _ a q) =
    rYDPairEval m z
      (BraidedTensor.btmul (weightProj K G (YDDualHopf K G M₁) x₁ f₁) f₂)
      (ydCoinvCoact K G M₁ M₂ (MonoidAlgebra.single a⁻¹ (1 : K) • w)) (weightProj K G _ a q) := by
  set c := conjAct z x₁
  set h₁ := MonoidAlgebra.single z (1 : K) • weightProj K G (YDDualHopf K G M₁) x₁ f₁
  have hh₁ : h₁ ∈ weightSpace K G (YDDualHopf K G M₁) c :=
    ydAct_mem_weightSpace z x₁ (weightProj_mem_weightSpace x₁ f₁)
  set p₀ := ydCoinvCoact K G M₁ M₂ (MonoidAlgebra.single a⁻¹ (1 : K) • w)
  induction q using BraidedTensor.inductionOn with
  | add_case _ _ hq₁ hq₂ => simp only [map_add, hq₁, hq₂]
  | btmul_case u₁ u₂ =>
    rw [← ydSum_weightProj (K := K) (G := G) u₁, BraidedTensor.sum_btmul]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    rw [← ydSum_weightProj (K := K) (G := G) u₂, BraidedTensor.btmul_sum]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    have hu₁' := weightProj_mem_weightSpace (R := K) (G := G) a₁ u₁
    have hu₂' := weightProj_mem_weightSpace (R := K) (G := G) a₂ u₂
    have hab := BraidedTensor.btmul_mem_weightSpace hu₁' hu₂'
    by_cases ha12 : a₁ * a₂ = a
    · rw [weightProj_of_mem (ha12 ▸ hab), rYDLhsEval_btmul,
        btEvalDualRight_ydCoinvRCoact (ydAct_mem_weightSpace c⁻¹ a₂ hu₂'),
        ydBidegProj_single_one_smul, ydAdAct_single_one_smul, ← mul_smul, ← mul_smul,
        MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
        mul_inv_cancel, single_one_one_smul]
      by_cases ha1c : a₁ = c⁻¹
      · have hgrp : c * (conjAct c⁻¹ a₂)⁻¹ = a⁻¹ := by rw [conjAct_apply, ← ha12, ha1c]; group
        rw [hgrp, ydCoinvRAct_single_one_smul,
          ydCoinvRAct_of_mem_weightSpace (ydAct_mem_weightSpace a⁻¹ z hwz), ← mul_smul,
          MonoidAlgebra.single_mul_single, one_mul,
          show ydCoinvCoact K G M₁ M₂ (MonoidAlgebra.single a⁻¹ (1 : K) • w) = p₀ from rfl]
        induction p₀ using BraidedTensor.inductionOn with
        | add_case _ _ hc₁ hc₂ =>
          rw [rYDPairEval_add_p, map_add, map_add, map_add, smul_add, hc₁, hc₂]
        | btmul_case b r' =>
          rw [rYDPairEval_btmul_btmul, Finset.sum_eq_single a₂]
          · rw [weightProj_of_mem hu₂', btEvalLeft_btmul, map_smul, map_smul, smul_smul,
              BraidedTensor.single_one_smul_btmul, ydDualPair_btmul_of_mem_weightSpace_left hh₁]
            have hf2 : (MonoidAlgebra.single (conjAct a⁻¹ z * a⁻¹) (1 : K) • f₂).toDual b =
                YDDualHopf.toDual
                  (MonoidAlgebra.single c (1 : K) • (MonoidAlgebra.single z (1 : K) • f₂))
                  (MonoidAlgebra.single a₂ (1 : K) • b) := by
              have hgrp2 : (conjAct a⁻¹ z * a⁻¹)⁻¹ = z⁻¹ * c⁻¹ * a₂ := by
                rw [conjAct_apply, ← ha12, ha1c]; group
              rw [YDDualHopf.single_one_smul_apply, YDDualHopf.single_one_smul_apply,
                YDDualHopf.single_one_smul_apply, ← mul_smul, ← mul_smul,
                MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
                one_mul, one_mul, hgrp2]
            rw [hf2]
          · intro k _ hka
            rw [weightProj_of_mem_of_ne hka hu₂', map_zero, LinearMap.zero_apply, map_zero,
              smul_zero]
          · intro ha2; exact absurd (Finset.mem_univ a₂) ha2
      · rw [YDDualHopf.toDual_eq_zero_of_ne_inv hh₁ hu₁' ha1c, zero_smul]; symm
        induction p₀ using BraidedTensor.inductionOn with
        | add_case _ _ hc₁ hc₂ => rw [rYDPairEval_add_p, hc₁, hc₂, add_zero]
        | btmul_case b r' =>
          rw [rYDPairEval_btmul_btmul]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [BraidedTensor.single_one_smul_btmul, ydDualPair_btmul_of_mem_weightSpace_left hh₁,
            YDDualHopf.toDual_eq_zero_of_ne_inv hh₁ hu₁' ha1c, zero_mul, zero_smul]
    · rw [weightProj_of_mem_of_ne (Ne.symm ha12) hab, map_zero, map_zero]

omit [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem rYD_sum_x (m : ℕ) (z : G) (f₁ f₂ : YDDualHopf K G M₁)
    (p : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G (M₁ × M₂)))
    (q : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁)) :
    ∑ x₁ : G, rYDPairEval m z
        (BraidedTensor.btmul (weightProj K G (YDDualHopf K G M₁) x₁ f₁) f₂) p q =
      rYDPairEval m z (BraidedTensor.btmul f₁ f₂) p q := by
  induction q using BraidedTensor.inductionOn with
  | add_case _ _ hq₁ hq₂ => simp only [map_add, Finset.sum_add_distrib, hq₁, hq₂]
  | btmul_case u₁ u₂ =>
    induction p using BraidedTensor.inductionOn with
    | add_case _ _ hc₁ hc₂ => simp only [rYDPairEval_add_p, Finset.sum_add_distrib, hc₁, hc₂]
    | btmul_case b r' =>
      simp only [rYDPairEval_btmul_btmul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
      rw [← Finset.sum_smul, ← LinearMap.sum_apply, ← LinearMap.sum_apply, ← map_sum,
        ← Finset.smul_sum, ← BraidedTensor.sum_btmul, ydSum_weightProj]

private theorem rYD_final (m : ℕ) (z : G) (f : YDDualHopf K G M₁)
    (q : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁))
    (p : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G (M₁ × M₂))) :
    rYDPairEval m z (ydDualComul K G M₁ f) p q =
      btEvalLeft K G (MonoidAlgebra.single z (1 : K) • f).toDual
        (btMapLin LinearMap.id (ydBidegProj K G M₁ M₂ m 1 ∘ₗ ydRadfordProj K G M₁ M₂)
          (btMapLin LinearMap.id (ydInlAlg K G M₁ M₂).toLinearMap q * p)) := by
  induction q using BraidedTensor.inductionOn with
  | add_case _ _ hq₁ hq₂ => simp only [map_add, add_mul, hq₁, hq₂]
  | btmul_case u₁ u₂ =>
    induction p using BraidedTensor.inductionOn with
    | add_case _ _ hp₁ hp₂ => rw [rYDPairEval_add_p, mul_add, map_add, map_add, hp₁, hp₂]
    | btmul_case b r' =>
      rw [rYDPairEval_btmul_btmul]
      conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) u₂, BraidedTensor.btmul_sum,
        map_sum, Finset.sum_mul, map_sum, map_sum]
      refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
      have hu₂ := ydInlAlg_mem_weightSpace (M₂ := M₂) (weightProj_mem_weightSpace a₂ u₂)
      rw [btMapLin_btmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
        BraidedTensor.btmul_mul_btmul_of_mem_weightSpace hu₂, btMapLin_btmul, LinearMap.id_apply,
        LinearMap.comp_apply, btEvalLeft_btmul, ← ydAdAct_apply, ← ydDualComul_single_one_smul,
        ydDualPair_ydDualComul]

theorem ydCoinv_rYD_max {m : ℕ}
    (hmax : ∀ k : ℕ, m < k → ydCoinvBideg K G M₁ M₂ k 1 = ⊥)
    {z : G} {w : YDNicholsAlgebra K G (M₁ × M₂)}
    (hw : w ∈ ydCoinvBideg K G M₁ M₂ m 1)
    (hwz : w ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) z)
    (f : YDDualHopf K G M₁) :
    rYDMap K G M₁ M₂ m z w (ydDualComul K G M₁ f) = BraidedTensor.btmul w f := by
  apply btEvalDualRight_inj
  intro u
  conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) u, map_sum, LinearMap.sum_apply]
  conv_rhs => rw [← ydSum_weightProj (K := K) (G := G) u, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  set ua := weightProj K G (YDNicholsAlgebra K G M₁) a u
  have hua : ua ∈ weightSpace K G (YDNicholsAlgebra K G M₁) a := weightProj_mem_weightSpace a u
  have hcoact_max := congrArg (btEvalLeft K G (MonoidAlgebra.single z (1 : K) • f).toDual)
    (ydCoinvCoact_ydAdAct_max hmax hua ((isYDSubmodule_ydCoinvBideg m 1).1 a⁻¹ hw)
      (ydAct_mem_weightSpace a⁻¹ z hwz))
  have hrhs_max :
      btEvalLeft K G (MonoidAlgebra.single z (1 : K) • f).toDual
        (BraidedTensor.btmul (MonoidAlgebra.single (a * conjAct a⁻¹ z * a⁻¹) (1 : K) • ua)
          (MonoidAlgebra.single a (1 : K) • (MonoidAlgebra.single a⁻¹ (1 : K) • w))) =
      btEvalDualRight K G M₁ ua (BraidedTensor.btmul w f) := by
    have hg1 : a * conjAct a⁻¹ z * a⁻¹ = z := by rw [conjAct_apply]; group
    rw [btEvalLeft_btmul, btEvalDualRight_btmul, hg1, YDDualHopf.single_one_smul_apply, ← mul_smul,
      ← mul_smul, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
      inv_mul_cancel, mul_inv_cancel, single_one_one_smul, single_one_one_smul]
  rw [hrhs_max] at hcoact_max; rw [← hcoact_max]
  set p₀ := ydCoinvCoact K G M₁ M₂ (MonoidAlgebra.single a⁻¹ (1 : K) • w)
  have hstep : ∀ (v : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)),
      btEvalDualRight K G M₁ ua (rYDMap K G M₁ M₂ m z w v) =
      rYDPairEval m z v p₀ (ydComul K G M₁ ua) := by
    intro v
    induction v using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, rYDPairEval_add_v]
    | btmul_case f₁ f₂ =>
      rw [rYDMap_btmul, map_sum]
      refine (Finset.sum_congr rfl fun x₁ _ ↦ ?_).trans (rYD_sum_x m z f₁ f₂ p₀ _)
      rw [rYD_lhs_eq (ydAct_mem_weightSpace z x₁ (weightProj_mem_weightSpace x₁ f₁)),
        ← weightProj_of_mem (ydComul_mem_weightSpace hua)]
      exact rYD_com_eq hwz f₁ f₂ (ydComul K G M₁ ua)
  rw [hstep (ydDualComul K G M₁ f)]
  exact rYD_final m z f (ydComul K G M₁ ua) p₀

end CoinvRightCoaction

end NicholsAlgebra
