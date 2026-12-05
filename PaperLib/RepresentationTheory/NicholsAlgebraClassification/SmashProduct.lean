module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.CoinvariantModules

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Group

/-!
# Braided Smash Product `H # R` and Reflected Bidegree Grading

Using the right `H`-module algebra structure on `R = ydCoinv K G M₁ M₂` from
`CoinvariantModules` (where `H = YDDualHopf K G M₁`), this file constructs the braided smash
product algebra `YDSmashProd K G M₁ M₂` (`H # R`) and establishes its basic algebraic and
graded-dimension properties:

1. **Vector space and algebra structure**: `YDSmashProd K G M₁ M₂`, pure smash tensors
   `YDSmashProd.smash f r`, associative unital multiplication (`Ring`, `Algebra K`), and
   counit `ydSmashCounit : YDSmashProd K G M₁ M₂ →ₐ[K] K`.
2. **Dimension**: `finite_ydSmashProd` and
   `finrank_ydSmashProd_eq : finrank K (H # R) = finrank K ℬ(M₁ × M₂)`.
3. **Reflected `ℕ²`-grading**: for any `m : ℕ`, `ydSmashBidegProj m p q` and
   `ydSmashBidegSpace m p q`, satisfying multiplicativity
   `mul_mem_ydSmashBidegSpace` and the exact dimension formula
   `finrank_ydSmashBidegSpace_eq_sum`.

## Source correspondence

- Heckenberger–Schneider, *Proc. London Math. Soc.* (3) 101 (2010), 623–654, §3–§4.
-/

public section

open scoped Quandles TensorProduct
open TauCeti.Comodule (weightSpace weightProj weightProj_mem_weightSpace weightProj_of_mem
  weightProj_of_mem_of_ne)

namespace NicholsAlgebra

open scoped YDNichols

/-! ### 1. Underlying Vector Space of `YDSmashProd` -/

/-- Braided smash product `H # R` (`H = YDDualHopf K G M₁`, `R = ydCoinv K G M₁ M₂`). -/
@[ext]
structure YDSmashProd (K G M₁ M₂ : Type*)
    [Field K] [Group G]
    [AddCommGroup M₁] [Module K M₁] [Module (MonoidAlgebra K G) M₁]
    [IsScalarTower K (MonoidAlgebra K G) M₁]
    [TauCeti.Comodule K (MonoidAlgebra K G) M₁] [YetterDrinfeldModule K G M₁]
    [AddCommGroup M₂] [Module K M₂] [Module (MonoidAlgebra K G) M₂]
    [IsScalarTower K (MonoidAlgebra K G) M₂]
    [TauCeti.Comodule K (MonoidAlgebra K G) M₂] [YetterDrinfeldModule K G M₂] where
  /-- Underlying tensor in `H ⊗[K] R`. -/
  toTensor : YDDualHopf K G M₁ ⊗[K] (ydCoinv K G M₁ M₂).toSubmodule

namespace YDSmashProd

section LinearStructure

variable {K G M₁ M₂ : Type*} [Field K] [Group G]
variable [AddCommGroup M₁] [Module K M₁] [Module (MonoidAlgebra K G) M₁]
variable [IsScalarTower K (MonoidAlgebra K G) M₁]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₁] [YetterDrinfeldModule K G M₁]
variable [AddCommGroup M₂] [Module K M₂] [Module (MonoidAlgebra K G) M₂]
variable [IsScalarTower K (MonoidAlgebra K G) M₂]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₂] [YetterDrinfeldModule K G M₂]

noncomputable instance instAddCommMonoid :
    AddCommMonoid (YDSmashProd K G M₁ M₂) where
  add x y := ⟨x.toTensor + y.toTensor⟩
  add_assoc x y z := by ext; exact add_assoc _ _ _
  zero := ⟨0⟩
  zero_add x := by ext; exact zero_add _
  add_zero x := by ext; exact add_zero _
  nsmul n x := ⟨n • x.toTensor⟩
  nsmul_zero x := by ext; exact zero_nsmul _
  nsmul_succ n x := by ext; exact succ_nsmul _ _
  add_comm x y := by ext; exact add_comm _ _

noncomputable instance instModule : Module K (YDSmashProd K G M₁ M₂) where
  smul r x := ⟨r • x.toTensor⟩
  one_smul x := by ext; exact one_smul _ _
  mul_smul r s x := by ext; exact mul_smul _ _ _
  smul_zero r := by ext; exact smul_zero _
  smul_add r x y := by ext; exact smul_add _ _ _
  add_smul r s x := by ext; exact add_smul _ _ _
  zero_smul x := by ext; exact zero_smul _ _

noncomputable instance instAddCommGroup :
    AddCommGroup (YDSmashProd K G M₁ M₂) :=
  Module.addCommMonoidToAddCommGroup K

@[simp] theorem toTensor_zero : (0 : YDSmashProd K G M₁ M₂).toTensor = 0 := rfl

@[simp] theorem toTensor_add (x y : YDSmashProd K G M₁ M₂) :
    (x + y).toTensor = x.toTensor + y.toTensor := rfl

@[simp] theorem toTensor_smul (c : K) (x : YDSmashProd K G M₁ M₂) :
    (c • x).toTensor = c • x.toTensor := rfl

variable (K G M₁ M₂) in
/-- Canonical `K`-linear equivalence `YDSmashProd K G M₁ M₂ ≃ₗ[K] H ⊗[K] R`. -/
@[expose] noncomputable def toTensorEquiv :
    YDSmashProd K G M₁ M₂ ≃ₗ[K]
      YDDualHopf K G M₁ ⊗[K] (ydCoinv K G M₁ M₂).toSubmodule where
  toFun := toTensor
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem toTensorEquiv_apply (x : YDSmashProd K G M₁ M₂) :
    toTensorEquiv K G M₁ M₂ x = x.toTensor := rfl

@[simp] theorem toTensorEquiv_symm_apply
    (t : YDDualHopf K G M₁ ⊗[K] (ydCoinv K G M₁ M₂).toSubmodule) :
    (toTensorEquiv K G M₁ M₂).symm t = ⟨t⟩ := rfl

@[simp] theorem toTensor_sum {ι : Type*} (s : Finset ι) (f : ι → YDSmashProd K G M₁ M₂) :
    (∑ i ∈ s, f i).toTensor = ∑ i ∈ s, (f i).toTensor :=
  map_sum (toTensorEquiv K G M₁ M₂) f s

/-- Pure tensor `f # r` in `YDSmashProd K G M₁ M₂`. -/
@[expose] noncomputable def smash (f : YDDualHopf K G M₁)
    (r : (ydCoinv K G M₁ M₂).toSubmodule) : YDSmashProd K G M₁ M₂ :=
  ⟨f ⊗ₜ[K] r⟩

@[simp] theorem toTensor_smash (f : YDDualHopf K G M₁)
    (r : (ydCoinv K G M₁ M₂).toSubmodule) :
    (smash f r).toTensor = f ⊗ₜ[K] r := rfl

@[simp] theorem smash_zero_left (r : (ydCoinv K G M₁ M₂).toSubmodule) :
    smash (0 : YDDualHopf K G M₁) r = 0 := by ext; simp

@[simp] theorem smash_zero_right (f : YDDualHopf K G M₁) :
    smash f (0 : (ydCoinv K G M₁ M₂).toSubmodule) = 0 := by ext; simp

theorem smash_add_left (f₁ f₂ : YDDualHopf K G M₁) (r : (ydCoinv K G M₁ M₂).toSubmodule) :
    smash (f₁ + f₂) r = smash f₁ r + smash f₂ r := by ext; simp [TensorProduct.add_tmul]

theorem smash_add_right (f : YDDualHopf K G M₁)
    (r₁ r₂ : (ydCoinv K G M₁ M₂).toSubmodule) :
    smash f (r₁ + r₂) = smash f r₁ + smash f r₂ := by ext; simp [TensorProduct.tmul_add]

theorem smash_smul_left (c : K) (f : YDDualHopf K G M₁)
    (r : (ydCoinv K G M₁ M₂).toSubmodule) :
    smash (c • f) r = c • smash f r := by ext; simp [TensorProduct.smul_tmul']

theorem smash_smul_right (c : K) (f : YDDualHopf K G M₁)
    (r : (ydCoinv K G M₁ M₂).toSubmodule) :
    smash f (c • r) = c • smash f r := by ext; simp [TensorProduct.tmul_smul]

theorem smash_sum_left {ι : Type*} (s : Finset ι) (f : ι → YDDualHopf K G M₁)
    (r : (ydCoinv K G M₁ M₂).toSubmodule) :
    smash (∑ i ∈ s, f i) r = ∑ i ∈ s, smash (f i) r := by ext; simp [TensorProduct.sum_tmul]

theorem smash_sum_right {ι : Type*} (f : YDDualHopf K G M₁) (s : Finset ι)
    (r : ι → (ydCoinv K G M₁ M₂).toSubmodule) :
    smash f (∑ i ∈ s, r i) = ∑ i ∈ s, smash f (r i) := by ext; simp [TensorProduct.tmul_sum]

/-- Induction principle on `YDSmashProd K G M₁ M₂` by pure smash tensors and sums. -/
theorem inductionOn {P : YDSmashProd K G M₁ M₂ → Prop} (x : YDSmashProd K G M₁ M₂)
    (smash_case : ∀ f r, P (smash f r))
    (add_case : ∀ u v, P u → P v → P (u + v)) : P x := by
  rcases x with ⟨t⟩
  induction t using TensorProduct.inductionOn with
  | tmul f r => exact smash_case f r
  | add u v hu hv => exact add_case ⟨u⟩ ⟨v⟩ hu hv

/-- Extensionality for `K`-linear maps out of `YDSmashProd K G M₁ M₂`. -/
theorem linearMap_ext {N : Type*} [AddCommMonoid N] [Module K N]
    {φ ψ : YDSmashProd K G M₁ M₂ →ₗ[K] N}
    (h : ∀ f r, φ (smash f r) = ψ (smash f r)) : φ = ψ := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using inductionOn with
  | smash_case f r => exact h f r
  | add_case _ _ hu hv => rw [map_add, map_add, hu, hv]

end LinearStructure

/-! ### 2. Smash Product Multiplication, Ring/Algebra Instances, and Counit -/

section AlgebraStructure

variable {K G M₁ M₂ : Type*} [Field K] [Group G] [Fintype G]
variable [AddCommGroup M₁] [Module K M₁] [Module (MonoidAlgebra K G) M₁]
variable [IsScalarTower K (MonoidAlgebra K G) M₁]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₁] [YetterDrinfeldModule K G M₁]
variable [AddCommGroup M₂] [Module K M₂] [Module (MonoidAlgebra K G) M₂]
variable [IsScalarTower K (MonoidAlgebra K G) M₂]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₂] [YetterDrinfeldModule K G M₂]

/-- Smash multiplication step `(g₁ ⊗ g₂) ↦ (f * (y • g₁)) # ((r ◂ g₂) * s)`. -/
@[expose] noncomputable def smashStep (y : G) (f : YDDualHopf K G M₁)
    (r s : (ydCoinv K G M₁ M₂).toSubmodule) :
    BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁) →ₗ[K]
      YDSmashProd K G M₁ M₂ :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (g₁ g₂ : YDDualHopf K G M₁) ↦
      smash (f * (MonoidAlgebra.single y (1 : K) • g₁))
        ⟨ydCoinvRAct K G M₁ M₂ r.1 g₂ * s.1,
          (ydCoinv K G M₁ M₂).mul_mem (ydCoinvRAct_mem_ydCoinv r.2 g₂) s.2⟩)
    (fun _ _ _ ↦ by simp [smul_add, mul_add, smash_add_left])
    (fun _ _ _ ↦ by simp [single_one_smul_smul, smash_smul_left])
    (fun g₁ g₂ g₂' ↦ by
      rw [← smash_add_right]; congr 1; ext
      simp only [Submodule.coe_add, map_add, add_mul])
    (fun c g₁ g₂ ↦ by
      rw [← smash_smul_right]; congr 1; ext
      simp only [Submodule.coe_smul_of_tower, map_smul, smul_mul_assoc])) ∘ₗ
    (BraidedTensor.toTensorEquiv K G _ _).toLinearMap

@[simp] theorem smashStep_btmul (y : G) (f : YDDualHopf K G M₁)
    (r s : (ydCoinv K G M₁ M₂).toSubmodule) (g₁ g₂ : YDDualHopf K G M₁) :
    smashStep y f r s (BraidedTensor.btmul g₁ g₂) =
      smash (f * (MonoidAlgebra.single y (1 : K) • g₁))
        ⟨ydCoinvRAct K G M₁ M₂ r.1 g₂ * s.1,
          (ydCoinv K G M₁ M₂).mul_mem (ydCoinvRAct_mem_ydCoinv r.2 g₂) s.2⟩ := rfl

private theorem smashStep_add_f (y : G) (f₁ f₂ : YDDualHopf K G M₁)
    (r s : (ydCoinv K G M₁ M₂).toSubmodule)
    (w : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) :
    smashStep y (f₁ + f₂) r s w = smashStep y f₁ r s w + smashStep y f₂ r s w := by
  induction w using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_add_add_comm]
  | btmul_case g₁ g₂ => simp [smashStep_btmul, add_mul, smash_add_left]

private theorem smashStep_smul_f (y : G) (c : K) (f : YDDualHopf K G M₁)
    (r s : (ydCoinv K G M₁ M₂).toSubmodule)
    (w : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) :
    smashStep y (c • f) r s w = c • smashStep y f r s w := by
  induction w using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]
  | btmul_case g₁ g₂ => simp [smashStep_btmul, smash_smul_left]

private theorem smashStep_add_r (y : G) (f : YDDualHopf K G M₁)
    (r₁ r₂ s : (ydCoinv K G M₁ M₂).toSubmodule)
    (w : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) :
    smashStep y f (r₁ + r₂) s w = smashStep y f r₁ s w + smashStep y f r₂ s w := by
  induction w using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_add_add_comm]
  | btmul_case g₁ g₂ =>
    rw [smashStep_btmul, smashStep_btmul, smashStep_btmul, ← smash_add_right]
    congr 1; ext
    simp only [Submodule.coe_add, map_add, LinearMap.add_apply, add_mul]

private theorem smashStep_smul_r (y : G) (c : K) (f : YDDualHopf K G M₁)
    (r s : (ydCoinv K G M₁ M₂).toSubmodule)
    (w : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) :
    smashStep y f (c • r) s w = c • smashStep y f r s w := by
  induction w using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]
  | btmul_case g₁ g₂ =>
    rw [smashStep_btmul, smashStep_btmul, ← smash_smul_right]
    congr 1; ext
    simp only [Submodule.coe_smul_of_tower, map_smul, LinearMap.smul_apply, smul_mul_assoc]

private theorem smashStep_add_s (y : G) (f : YDDualHopf K G M₁)
    (r s₁ s₂ : (ydCoinv K G M₁ M₂).toSubmodule)
    (w : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) :
    smashStep y f r (s₁ + s₂) w = smashStep y f r s₁ w + smashStep y f r s₂ w := by
  induction w using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_add_add_comm]
  | btmul_case g₁ g₂ =>
    rw [smashStep_btmul, smashStep_btmul, smashStep_btmul, ← smash_add_right]
    congr 1; ext
    simp only [Submodule.coe_add, mul_add]

private theorem smashStep_smul_s (y : G) (c : K) (f : YDDualHopf K G M₁)
    (r s : (ydCoinv K G M₁ M₂).toSubmodule)
    (w : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) :
    smashStep y f r (c • s) w = c • smashStep y f r s w := by
  induction w using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]
  | btmul_case g₁ g₂ =>
    rw [smashStep_btmul, smashStep_btmul, ← smash_smul_right]
    congr 1; ext
    simp only [Submodule.coe_smul_of_tower, mul_smul_comm]

private theorem smashStep_zero_r (y : G) (f : YDDualHopf K G M₁)
    (s : (ydCoinv K G M₁ M₂).toSubmodule)
    (w : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) :
    smashStep y f 0 s w = 0 := by
  induction w using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
  | btmul_case g₁ g₂ =>
    rw [smashStep_btmul]
    have hz : (⟨ydCoinvRAct K G M₁ M₂ (0 : (ydCoinv K G M₁ M₂).toSubmodule).1 g₂ * s.1,
        (ydCoinv K G M₁ M₂).mul_mem
          (ydCoinvRAct_mem_ydCoinv (ydCoinv K G M₁ M₂).zero_mem g₂) s.2⟩ :
        (ydCoinv K G M₁ M₂).toSubmodule) = 0 := Subtype.ext (by simp)
    rw [hz, smash_zero_right]

variable [Module.Finite K (YDNicholsAlgebra K G M₁)]

/-- Right multiplication slice for `YDSmashProd`. -/
@[expose] noncomputable def mulRight (f : YDDualHopf K G M₁)
    (r : (ydCoinv K G M₁ M₂).toSubmodule) :
    YDSmashProd K G M₁ M₂ →ₗ[K] YDSmashProd K G M₁ M₂ :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (g : YDDualHopf K G M₁) (s : (ydCoinv K G M₁ M₂).toSubmodule) ↦
      ∑ y : G, smashStep y f
        ⟨weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) y r.1,
          isYDSubmodule_ydCoinv.2 y r.2⟩ s (ydDualComul K G M₁ g))
    (fun _ _ _ ↦ by simp [map_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [map_smul, Finset.smul_sum])
    (fun _ _ _ ↦ by simp [smashStep_add_s, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [smashStep_smul_s, Finset.smul_sum])) ∘ₗ
    (toTensorEquiv K G M₁ M₂).toLinearMap

@[simp] theorem mulRight_smash (f g : YDDualHopf K G M₁)
    (r s : (ydCoinv K G M₁ M₂).toSubmodule) :
    mulRight f r (smash g s) =
      ∑ y : G, smashStep y f
        ⟨weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) y r.1,
          isYDSubmodule_ydCoinv.2 y r.2⟩ s (ydDualComul K G M₁ g) := rfl

/-- Bilinear multiplication on `YDSmashProd K G M₁ M₂`. -/
@[expose] noncomputable def mulLin :
    YDSmashProd K G M₁ M₂ →ₗ[K]
      YDSmashProd K G M₁ M₂ →ₗ[K] YDSmashProd K G M₁ M₂ :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (f : YDDualHopf K G M₁) (r : (ydCoinv K G M₁ M₂).toSubmodule) ↦ mulRight f r)
    (fun _ _ _ ↦ linearMap_ext fun _ _ ↦ by
      simp [mulRight_smash, smashStep_add_f, Finset.sum_add_distrib])
    (fun _ _ _ ↦ linearMap_ext fun _ _ ↦ by
      simp [mulRight_smash, smashStep_smul_f, Finset.smul_sum])
    (fun f r₁ r₂ ↦ linearMap_ext fun g s ↦ by
      simp only [LinearMap.add_apply, mulRight_smash, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← smashStep_add_r]
      have h : (⟨weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) y (r₁ + r₂).1,
          isYDSubmodule_ydCoinv.2 y (r₁ + r₂).2⟩ : (ydCoinv K G M₁ M₂).toSubmodule) =
          ⟨weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) y r₁.1,
            isYDSubmodule_ydCoinv.2 y r₁.2⟩ +
          ⟨weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) y r₂.1,
            isYDSubmodule_ydCoinv.2 y r₂.2⟩ :=
        Subtype.ext (map_add (weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) y) r₁.1 r₂.1)
      rw [h])
    (fun c f r ↦ linearMap_ext fun g s ↦ by
      simp only [LinearMap.smul_apply, mulRight_smash, Finset.smul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← smashStep_smul_r]
      have h : (⟨weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) y (c • r).1,
          isYDSubmodule_ydCoinv.2 y (c • r).2⟩ : (ydCoinv K G M₁ M₂).toSubmodule) =
          c • ⟨weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) y r.1,
            isYDSubmodule_ydCoinv.2 y r.2⟩ :=
        Subtype.ext (map_smul (weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) y) c r.1)
      rw [h])) ∘ₗ
    (toTensorEquiv K G M₁ M₂).toLinearMap

@[simp] theorem mulLin_smash_smash (f g : YDDualHopf K G M₁)
    (r s : (ydCoinv K G M₁ M₂).toSubmodule) :
    mulLin (smash f r) (smash g s) =
      ∑ y : G, smashStep y f
        ⟨weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) y r.1,
          isYDSubmodule_ydCoinv.2 y r.2⟩ s (ydDualComul K G M₁ g) := rfl

private theorem mulLin_smash_smash_of_mem_weightSpace {y : G} (f g : YDDualHopf K G M₁)
    {r : (ydCoinv K G M₁ M₂).toSubmodule}
    (hr : r.1 ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) y)
    (s : (ydCoinv K G M₁ M₂).toSubmodule) :
    mulLin (smash f r) (smash g s) = smashStep y f r s (ydDualComul K G M₁ g) := by
  rw [mulLin_smash_smash, Finset.sum_eq_single y]
  · have h : (⟨weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) y r.1,
        isYDSubmodule_ydCoinv.2 y r.2⟩ : (ydCoinv K G M₁ M₂).toSubmodule) = r :=
      Subtype.ext (weightProj_of_mem hr)
    rw [h]
  · intro u _ huy
    have hz : (⟨weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) u r.1,
        isYDSubmodule_ydCoinv.2 u r.2⟩ : (ydCoinv K G M₁ M₂).toSubmodule) = 0 :=
      Subtype.ext (weightProj_of_mem_of_ne huy hr)
    rw [hz, smashStep_zero_r]
  · intro hy; exact absurd (Finset.mem_univ y) hy

private theorem mulLin_smash_one_left (f g : YDDualHopf K G M₁)
    (s : (ydCoinv K G M₁ M₂).toSubmodule) :
    mulLin (smash f ⟨1, (ydCoinv K G M₁ M₂).one_mem⟩) (smash g s) = smash (f * g) s := by
  rw [mulLin_smash_smash_of_mem_weightSpace f g
    (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G))]
  have hstep : ∀ w : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁),
      smashStep (1 : G) f ⟨1, (ydCoinv K G M₁ M₂).one_mem⟩ s w =
        smash (f * BraidedTensor.counitRight (ydDualCounit K G M₁)
          (fun _ _ hg hb ↦ ydDualCounit_eq_zero_of_mem_weightSpace hg hb) w) s := fun w ↦ by
    induction w using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, mul_add, smash_add_left, h₁, h₂]
    | btmul_case g₁ g₂ =>
      rw [smashStep_btmul, single_one_one_smul, BraidedTensor.counitRight_btmul, mul_smul_comm,
        smash_smul_left, ← smash_smul_right]
      congr 1; ext
      change ydCoinvRAct K G M₁ M₂ 1 g₂ * s.1 = ydDualCounit K G M₁ g₂ • s.1
      rw [ydCoinvRAct_one_left, smul_mul_assoc, one_mul]
  rw [hstep, counitRight_ydDualComul]

/-- Single `x₂`-summand of `assocEvalInner`. -/
private noncomputable def assocEvalSlice (y z x₂ : G) (f g₁ g₂ h₁ : YDDualHopf K G M₁)
    (r s t : (ydCoinv K G M₁ M₂).toSubmodule) :
    BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁) →ₗ[K]
      YDSmashProd K G M₁ M₂ :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (h₂₁ h₂₂ : YDDualHopf K G M₁) ↦
      smash (f * (MonoidAlgebra.single y (1 : K) • g₁) *
          (MonoidAlgebra.single (y * x₂ * z) (1 : K) • h₁))
        ⟨(ydCoinvRAct K G M₁ M₂ r.1
            (weightProj K G (YDDualHopf K G M₁) x₂ g₂ *
              (MonoidAlgebra.single z (1 : K) • h₂₁)) *
          ydCoinvRAct K G M₁ M₂ s.1 h₂₂) * t.1,
          (ydCoinv K G M₁ M₂).mul_mem
            ((ydCoinv K G M₁ M₂).mul_mem (ydCoinvRAct_mem_ydCoinv r.2 _)
              (ydCoinvRAct_mem_ydCoinv s.2 _)) t.2⟩)
    (fun _ _ _ ↦ by
      rw [← smash_add_right]; congr 1; ext
      simp only [Submodule.coe_add, smul_add, mul_add, map_add, add_mul])
    (fun _ _ _ ↦ by
      rw [← smash_smul_right]; congr 1; ext
      simp only [Submodule.coe_smul_of_tower, single_one_smul_smul, mul_smul_comm, map_smul,
        smul_mul_assoc])
    (fun _ _ _ ↦ by
      rw [← smash_add_right]; congr 1; ext
      simp only [Submodule.coe_add, map_add, mul_add, add_mul])
    (fun _ _ _ ↦ by
      rw [← smash_smul_right]; congr 1; ext
      simp only [Submodule.coe_smul_of_tower, map_smul, mul_smul_comm, smul_mul_assoc])) ∘ₗ
    (BraidedTensor.toTensorEquiv K G _ _).toLinearMap

omit [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem assocEvalSlice_btmul (y z x₂ : G)
    (f g₁ g₂ h₁ h₂₁ h₂₂ : YDDualHopf K G M₁)
    (r s t : (ydCoinv K G M₁ M₂).toSubmodule) :
    assocEvalSlice y z x₂ f g₁ g₂ h₁ r s t (BraidedTensor.btmul h₂₁ h₂₂) =
      smash (f * (MonoidAlgebra.single y (1 : K) • g₁) *
          (MonoidAlgebra.single (y * x₂ * z) (1 : K) • h₁))
        ⟨(ydCoinvRAct K G M₁ M₂ r.1
            (weightProj K G (YDDualHopf K G M₁) x₂ g₂ *
              (MonoidAlgebra.single z (1 : K) • h₂₁)) *
          ydCoinvRAct K G M₁ M₂ s.1 h₂₂) * t.1,
          (ydCoinv K G M₁ M₂).mul_mem
            ((ydCoinv K G M₁ M₂).mul_mem (ydCoinvRAct_mem_ydCoinv r.2 _)
              (ydCoinvRAct_mem_ydCoinv s.2 _)) t.2⟩ := rfl

/-- Inner bilinear slice for proving associativity of `YDSmashProd`. -/
private noncomputable def assocEvalInner (y z : G) (f g₁ g₂ : YDDualHopf K G M₁)
    (r s t : (ydCoinv K G M₁ M₂).toSubmodule) :
    BraidedTensor K G (YDDualHopf K G M₁)
        (BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) →ₗ[K]
      YDSmashProd K G M₁ M₂ :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (h₁ : YDDualHopf K G M₁)
        (v : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) ↦
      ∑ x₂ : G, assocEvalSlice y z x₂ f g₁ g₂ h₁ r s t v)
    (fun h₁ h₁' v ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      induction v using BraidedTensor.inductionOn with
      | add_case _ _ ha hb =>
        rw [map_add, map_add, map_add, ha, hb, add_add_add_comm]
      | btmul_case h₂₁ h₂₂ =>
        rw [assocEvalSlice_btmul, assocEvalSlice_btmul, assocEvalSlice_btmul, smul_add, mul_add,
          smash_add_left])
    (fun c h₁ v ↦ by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      induction v using BraidedTensor.inductionOn with
      | add_case _ _ ha hb => rw [map_add, map_add, ha, hb, smul_add]
      | btmul_case h₂₁ h₂₂ =>
        rw [assocEvalSlice_btmul, assocEvalSlice_btmul, single_one_smul_smul, mul_smul_comm c,
          smash_smul_left])
    (fun _ _ _ ↦ by simp [map_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [map_smul, Finset.smul_sum])) ∘ₗ
    (BraidedTensor.toTensorEquiv K G _ _).toLinearMap

omit [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem assocEvalInner_btmul (y z : G)
    (f g₁ g₂ h₁ h₂₁ h₂₂ : YDDualHopf K G M₁)
    (r s t : (ydCoinv K G M₁ M₂).toSubmodule) :
    assocEvalInner y z f g₁ g₂ r s t
        (BraidedTensor.btmul h₁ (BraidedTensor.btmul h₂₁ h₂₂)) =
      ∑ x₂ : G, assocEvalSlice y z x₂ f g₁ g₂ h₁ r s t
        (BraidedTensor.btmul h₂₁ h₂₂) := rfl

/-- Trilinear evaluator identifying associativity sides via `btAssoc_btMapLin_ydDualComul`. -/
private noncomputable def assocEval (y z : G) (f : YDDualHopf K G M₁)
    (r s t : (ydCoinv K G M₁ M₂).toSubmodule) :
    BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁) →ₗ[K]
      BraidedTensor K G (YDDualHopf K G M₁)
          (BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) →ₗ[K]
        YDSmashProd K G M₁ M₂ :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (g₁ g₂ : YDDualHopf K G M₁) ↦ assocEvalInner y z f g₁ g₂ r s t)
    (fun _ _ _ ↦ LinearMap.ext fun w ↦ by
      induction w using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ =>
        simp only [map_add, LinearMap.add_apply, h₁, h₂]
      | btmul_case h₁ v =>
        induction v using BraidedTensor.inductionOn with
        | add_case _ _ hv₁ hv₂ =>
          simp only [BraidedTensor.btmul_add, map_add, LinearMap.add_apply, hv₁, hv₂]
        | btmul_case h₂₁ h₂₂ =>
          simp only [LinearMap.add_apply, assocEvalInner_btmul, assocEvalSlice_btmul,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
          rw [smul_add, mul_add, add_mul, smash_add_left])
    (fun c _ _ ↦ LinearMap.ext fun w ↦ by
      induction w using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [map_add, LinearMap.smul_apply, h₁, h₂]
      | btmul_case h₁ v =>
        induction v using BraidedTensor.inductionOn with
        | add_case _ _ hv₁ hv₂ =>
          simp only [BraidedTensor.btmul_add, map_add, LinearMap.smul_apply, hv₁, hv₂]
        | btmul_case h₂₁ h₂₂ =>
          simp only [LinearMap.smul_apply, assocEvalInner_btmul, assocEvalSlice_btmul,
            Finset.smul_sum]
          refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
          rw [single_one_smul_smul, mul_smul_comm c, smul_mul_assoc c, smash_smul_left])
    (fun _ _ _ ↦ LinearMap.ext fun w ↦ by
      induction w using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ =>
        simp only [map_add, LinearMap.add_apply, h₁, h₂]
      | btmul_case h₁ v =>
        induction v using BraidedTensor.inductionOn with
        | add_case _ _ hv₁ hv₂ =>
          simp only [BraidedTensor.btmul_add, map_add, LinearMap.add_apply, hv₁, hv₂]
        | btmul_case h₂₁ h₂₂ =>
          simp only [LinearMap.add_apply, assocEvalInner_btmul, assocEvalSlice_btmul,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
          rw [← smash_add_right]; congr 1; ext
          simp only [Submodule.coe_add, map_add, add_mul])
    (fun _ _ _ ↦ LinearMap.ext fun w ↦ by
      induction w using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [map_add, LinearMap.smul_apply, h₁, h₂]
      | btmul_case h₁ v =>
        induction v using BraidedTensor.inductionOn with
        | add_case _ _ hv₁ hv₂ =>
          simp only [BraidedTensor.btmul_add, map_add, LinearMap.smul_apply, hv₁, hv₂]
        | btmul_case h₂₁ h₂₂ =>
          simp only [LinearMap.smul_apply, assocEvalInner_btmul, assocEvalSlice_btmul,
            Finset.smul_sum]
          refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
          rw [← smash_smul_right]; congr 1; ext
          simp only [Submodule.coe_smul_of_tower, map_smul, smul_mul_assoc])) ∘ₗ
    (BraidedTensor.toTensorEquiv K G _ _).toLinearMap

omit [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem assocEval_btmul (y z : G) (f g₁ g₂ h₁ h₂₁ h₂₂ : YDDualHopf K G M₁)
    (r s t : (ydCoinv K G M₁ M₂).toSubmodule) :
    assocEval y z f r s t (BraidedTensor.btmul g₁ g₂)
        (BraidedTensor.btmul h₁ (BraidedTensor.btmul h₂₁ h₂₂)) =
      ∑ x₂ : G, assocEvalSlice y z x₂ f g₁ g₂ h₁ r s t
        (BraidedTensor.btmul h₂₁ h₂₂) := rfl

omit [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem ydCoinvRActMulAux_mem_ydCoinv {r s : YDNicholsAlgebra K G (M₁ × M₂)}
    (hr : r ∈ ydCoinv K G M₁ M₂) (hs : s ∈ ydCoinv K G M₁ M₂)
    (w : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) :
    ydCoinvRActMulAux K G M₁ M₂ r s w ∈ ydCoinv K G M₁ M₂ := by
  induction w using BraidedTensor.inductionOn with
  | add_case _ _ ha hb => rw [map_add]; exact (ydCoinv K G M₁ M₂).add_mem ha hb
  | btmul_case g₁ g₂ =>
    rw [ydCoinvRActMulAux_btmul]
    exact (ydCoinv K G M₁ M₂).sum_mem fun z _ ↦
      (ydCoinv K G M₁ M₂).mul_mem (ydCoinvRAct_mem_ydCoinv hr _)
        (ydCoinvRAct_mem_ydCoinv (isYDSubmodule_ydCoinv.2 z hs) _)

private theorem mulLin_assoc_hom_L {y z : G} (f h : YDDualHopf K G M₁)
    {r s : (ydCoinv K G M₁ M₂).toSubmodule} (t : (ydCoinv K G M₁ M₂).toSubmodule)
    (hr : r.1 ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) y)
    (hs : s.1 ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) z)
    (w₁ : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) :
    mulLin (smashStep y f r s w₁) (smash h t) =
      assocEval y z f r s t w₁
        (btMapLin LinearMap.id (ydDualComul K G M₁).toLinearMap (ydDualComul K G M₁ h)) := by
  induction w₁ using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | btmul_case g₁ g₂ =>
    conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) g₂, BraidedTensor.btmul_sum,
      map_sum, map_sum, LinearMap.sum_apply]
    have hstep : ∀ w₂ : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁),
        ∑ x₂ : G, smashStep (y * x₂ * z) (f * (MonoidAlgebra.single y (1 : K) • g₁))
          ⟨ydCoinvRAct K G M₁ M₂ r.1 (weightProj K G (YDDualHopf K G M₁) x₂ g₂) * s.1,
            (ydCoinv K G M₁ M₂).mul_mem (ydCoinvRAct_mem_ydCoinv r.2 _) s.2⟩ t w₂ =
        assocEval y z f r s t (BraidedTensor.btmul g₁ g₂)
          (btMapLin LinearMap.id (ydDualComul K G M₁).toLinearMap w₂) := fun w₂ ↦ by
      induction w₂ using BraidedTensor.inductionOn with
      | add_case _ _ ha hb => simp only [map_add, Finset.sum_add_distrib, ha, hb]
      | btmul_case h₁ h₂ =>
        rw [btMapLin_btmul, LinearMap.id_apply, AlgHom.toLinearMap_apply]
        have hmul : ∀ u : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁),
            ∑ x₂ : G, smash (f * (MonoidAlgebra.single y (1 : K) • g₁) *
                (MonoidAlgebra.single (y * x₂ * z) (1 : K) • h₁))
              ⟨ydCoinvRActMulAux K G M₁ M₂
                  (ydCoinvRAct K G M₁ M₂ r.1
                    (weightProj K G (YDDualHopf K G M₁) x₂ g₂)) s.1 u * t.1,
                (ydCoinv K G M₁ M₂).mul_mem
                  (ydCoinvRActMulAux_mem_ydCoinv (ydCoinvRAct_mem_ydCoinv r.2 _) s.2 u) t.2⟩ =
            assocEval y z f r s t (BraidedTensor.btmul g₁ g₂) (BraidedTensor.btmul h₁ u) :=
          fun u ↦ by
            induction u using BraidedTensor.inductionOn with
            | add_case _ _ ha hb =>
              rw [BraidedTensor.btmul_add, map_add, ← ha, ← hb, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
              rw [← smash_add_right]; congr 1; ext
              simp only [Submodule.coe_add, map_add, add_mul]
            | btmul_case h₂₁ h₂₂ =>
              rw [assocEval_btmul]
              refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
              rw [assocEvalSlice_btmul]
              congr 1; ext
              change ydCoinvRActMulAux K G M₁ M₂ _ s.1
                (BraidedTensor.btmul h₂₁ h₂₂) * t.1 = _
              rw [ydCoinvRActMulAux_btmul_of_mem_weightSpace hs, ydCoinvRAct_mul_right]
        rw [← hmul (ydDualComul K G M₁ h₂)]
        refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
        rw [smashStep_btmul]; congr 1; ext
        change ydCoinvRAct K G M₁ M₂ (_ * s.1) h₂ * t.1 = _
        rw [ydCoinvRAct_mul_left]
    have hterm : ∀ x₂ : G,
        mulLin (smashStep y f r s
          (BraidedTensor.btmul g₁ (weightProj K G (YDDualHopf K G M₁) x₂ g₂))) (smash h t) =
        smashStep (y * x₂ * z) (f * (MonoidAlgebra.single y (1 : K) • g₁))
          ⟨ydCoinvRAct K G M₁ M₂ r.1 (weightProj K G (YDDualHopf K G M₁) x₂ g₂) * s.1,
            (ydCoinv K G M₁ M₂).mul_mem (ydCoinvRAct_mem_ydCoinv r.2 _) s.2⟩ t
          (ydDualComul K G M₁ h) := fun x₂ ↦ by
      rw [smashStep_btmul]
      exact mulLin_smash_smash_of_mem_weightSpace _ h
        (IsYDAlgebra.mul_mem_weightSpace
          (ydCoinvRAct_mem_weightSpace hr (weightProj_mem_weightSpace x₂ g₂)) hs) t
    simp_rw [hterm]
    exact hstep (ydDualComul K G M₁ h)

private theorem mulLin_assoc_hom_R {y z : G} (f g : YDDualHopf K G M₁)
    {r s : (ydCoinv K G M₁ M₂).toSubmodule} (t : (ydCoinv K G M₁ M₂).toSubmodule)
    (hr : r.1 ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) y)
    (w₂ : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)) :
    mulLin (smash f r) (smashStep z g s t w₂) =
      assocEval y z f r s t (ydDualComul K G M₁ g)
        (btAssoc K G _ _ _
          (btMapLin (ydDualComul K G M₁).toLinearMap LinearMap.id w₂)) := by
  induction w₂ using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | btmul_case h₁ h₂ =>
    rw [smashStep_btmul, mulLin_smash_smash_of_mem_weightSpace f _ hr,
      map_mul, ydDualComul_single_one_smul, btMapLin_btmul, LinearMap.id_apply,
      AlgHom.toLinearMap_apply]
    have hcore : ∀ (u₁ u₂ : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)),
        smashStep y f r
          ⟨ydCoinvRAct K G M₁ M₂ s.1 h₂ * t.1,
            (ydCoinv K G M₁ M₂).mul_mem (ydCoinvRAct_mem_ydCoinv s.2 h₂) t.2⟩
          (u₁ * (MonoidAlgebra.single z (1 : K) • u₂)) =
        assocEval y z f r s t u₁ (btAssoc K G _ _ _ (BraidedTensor.btmul u₂ h₂)) := by
      intro u₁ u₂
      induction u₁ using BraidedTensor.inductionOn with
      | add_case _ _ ha hb => simp only [add_mul, map_add, LinearMap.add_apply, ha, hb]
      | btmul_case g₁ g₂ =>
        induction u₂ using BraidedTensor.inductionOn with
        | add_case _ _ ha hb =>
          simp only [smul_add, mul_add, BraidedTensor.add_btmul, map_add, ha, hb]
        | btmul_case h₁₁ h₁₂ =>
          rw [btAssoc_btmul, assocEval_btmul, BraidedTensor.single_one_smul_btmul]
          conv_lhs => rw [← ydSum_weightProj (K := K) (G := G) g₂, BraidedTensor.btmul_sum,
            Finset.sum_mul, map_sum]
          refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
          rw [BraidedTensor.btmul_mul_btmul_of_mem_weightSpace
              (weightProj_mem_weightSpace x₂ g₂),
            smashStep_btmul, assocEvalSlice_btmul]
          have hL : f * (MonoidAlgebra.single y (1 : K) •
              (g₁ * (MonoidAlgebra.single x₂ (1 : K) •
                (MonoidAlgebra.single z (1 : K) • h₁₁)))) =
              f * (MonoidAlgebra.single y (1 : K) • g₁) *
                (MonoidAlgebra.single (y * x₂ * z) (1 : K) • h₁₁) := by
            rw [IsYDAlgebra.smul_mul, ← mul_assoc]
            congr 1
            rw [← mul_smul, ← mul_smul, MonoidAlgebra.single_mul_single,
              MonoidAlgebra.single_mul_single, one_mul, one_mul, mul_assoc]
          have hR : (⟨ydCoinvRAct K G M₁ M₂ r.1
              (weightProj K G (YDDualHopf K G M₁) x₂ g₂ *
                (MonoidAlgebra.single z (1 : K) • h₁₂)) *
              (ydCoinvRAct K G M₁ M₂ s.1 h₂ * t.1),
              (ydCoinv K G M₁ M₂).mul_mem (ydCoinvRAct_mem_ydCoinv r.2 _)
                ((ydCoinv K G M₁ M₂).mul_mem (ydCoinvRAct_mem_ydCoinv s.2 h₂) t.2)⟩ :
              (ydCoinv K G M₁ M₂).toSubmodule) =
            ⟨(ydCoinvRAct K G M₁ M₂ r.1
              (weightProj K G (YDDualHopf K G M₁) x₂ g₂ *
                (MonoidAlgebra.single z (1 : K) • h₁₂)) *
              ydCoinvRAct K G M₁ M₂ s.1 h₂) * t.1,
              (ydCoinv K G M₁ M₂).mul_mem
                ((ydCoinv K G M₁ M₂).mul_mem (ydCoinvRAct_mem_ydCoinv r.2 _)
                  (ydCoinvRAct_mem_ydCoinv s.2 _)) t.2⟩ :=
            Subtype.ext (mul_assoc _ _ _).symm
          rw [hL, hR]
    exact hcore (ydDualComul K G M₁ g) (ydDualComul K G M₁ h₁)

private theorem mulLin_assoc_hom {y z : G} (f g h : YDDualHopf K G M₁)
    {r s : (ydCoinv K G M₁ M₂).toSubmodule} (t : (ydCoinv K G M₁ M₂).toSubmodule)
    (hr : r.1 ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) y)
    (hs : s.1 ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) z) :
    mulLin (mulLin (smash f r) (smash g s)) (smash h t) =
      mulLin (smash f r) (mulLin (smash g s) (smash h t)) := by
  rw [mulLin_smash_smash_of_mem_weightSpace f g hr,
    mulLin_smash_smash_of_mem_weightSpace g h hs,
    mulLin_assoc_hom_L f h t hr hs, mulLin_assoc_hom_R f g t hr, btAssoc_btMapLin_ydDualComul]

noncomputable instance instRing : Ring (YDSmashProd K G M₁ M₂) where
  __ := instAddCommGroup
  mul x y := mulLin x y
  one := smash 1 ⟨1, (ydCoinv K G M₁ M₂).one_mem⟩
  left_distrib x y z := map_add (mulLin x) y z
  right_distrib x y z := by
    change mulLin (x + y) z = mulLin x z + mulLin y z
    rw [map_add, LinearMap.add_apply]
  zero_mul x := by
    change mulLin 0 x = 0
    rw [map_zero, LinearMap.zero_apply]
  mul_zero x := map_zero (mulLin x)
  one_mul x := by
    change mulLin (smash 1 ⟨1, (ydCoinv K G M₁ M₂).one_mem⟩) x = x
    induction x using inductionOn with
    | add_case _ _ hu hv => rw [map_add, hu, hv]
    | smash_case g s => exact (mulLin_smash_one_left 1 g s).trans (by rw [one_mul])
  mul_one x := by
    change mulLin x (smash 1 ⟨1, (ydCoinv K G M₁ M₂).one_mem⟩) = x
    induction x using inductionOn with
    | add_case _ _ hu hv => rw [map_add, LinearMap.add_apply, hu, hv]
    | smash_case f r =>
      rw [mulLin_smash_smash, map_one, BraidedTensor.one_def]
      have hterm : ∀ y : G,
          smashStep y f
            ⟨weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) y r.1,
              isYDSubmodule_ydCoinv.2 y r.2⟩
            ⟨1, (ydCoinv K G M₁ M₂).one_mem⟩ (BraidedTensor.btmul 1 1) =
          smash f ⟨weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) y r.1,
              isYDSubmodule_ydCoinv.2 y r.2⟩ := fun y ↦ by
        rw [smashStep_btmul, IsYDAlgebra.smul_one, mul_one]
        congr 1; ext; change ydCoinvRAct K G M₁ M₂ _ 1 * 1 = _
        rw [ydCoinvRAct_one, mul_one]
      simp_rw [hterm, ← smash_sum_right]
      congr 1; ext; rw [Submodule.coe_sum]; exact ydSum_weightProj r.1
  mul_assoc x y z := by
    change mulLin (mulLin x y) z = mulLin x (mulLin y z)
    induction x using inductionOn with
    | add_case _ _ hx₁ hx₂ =>
      simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
    | smash_case f r =>
      induction y using inductionOn with
      | add_case _ _ hy₁ hy₂ =>
        simp only [map_add, LinearMap.add_apply, hy₁, hy₂]
      | smash_case g s =>
        induction z using inductionOn with
        | add_case _ _ hz₁ hz₂ =>
          simp only [map_add, hz₁, hz₂]
        | smash_case h t =>
          have hr_sum : r =
              ∑ y : G, ⟨weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) y r.1,
                isYDSubmodule_ydCoinv.2 y r.2⟩ := by
            ext; rw [Submodule.coe_sum]; exact (ydSum_weightProj r.1).symm
          have hs_sum : s =
              ∑ z : G, ⟨weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) z s.1,
                isYDSubmodule_ydCoinv.2 z s.2⟩ := by
            ext; rw [Submodule.coe_sum]; exact (ydSum_weightProj s.1).symm
          conv_lhs => rw [hr_sum, smash_sum_right, map_sum, LinearMap.sum_apply, map_sum,
            LinearMap.sum_apply]
          conv_rhs => rw [hr_sum, smash_sum_right, map_sum, LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          conv_lhs => rw [hs_sum, smash_sum_right, map_sum, map_sum, LinearMap.sum_apply]
          conv_rhs => rw [hs_sum, smash_sum_right, map_sum, LinearMap.sum_apply, map_sum]
          exact Finset.sum_congr rfl fun z _ ↦
            mulLin_assoc_hom f g h t (weightProj_mem_weightSpace y r.1)
              (weightProj_mem_weightSpace z s.1)

noncomputable instance instAlgebra : Algebra K (YDSmashProd K G M₁ M₂) :=
  Algebra.ofModule
    (fun c x y ↦ by
      change mulLin (c • x) y = c • mulLin x y; rw [map_smul, LinearMap.smul_apply])
    (fun c x y ↦ by change mulLin x (c • y) = c • mulLin x y; rw [map_smul])

theorem one_def_eq :
    (1 : YDSmashProd K G M₁ M₂) = smash 1 ⟨1, (ydCoinv K G M₁ M₂).one_mem⟩ := rfl

theorem smash_mul_smash (f g : YDDualHopf K G M₁)
    (r s : (ydCoinv K G M₁ M₂).toSubmodule) :
    smash f r * smash g s =
      ∑ y : G, smashStep y f
        ⟨weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) y r.1,
          isYDSubmodule_ydCoinv.2 y r.2⟩ s (ydDualComul K G M₁ g) := rfl

theorem smash_mul_smash_of_mem_weightSpace {y : G} (f g : YDDualHopf K G M₁)
    {r : (ydCoinv K G M₁ M₂).toSubmodule}
    (hr : r.1 ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) y)
    (s : (ydCoinv K G M₁ M₂).toSubmodule) :
    smash f r * smash g s = smashStep y f r s (ydDualComul K G M₁ g) :=
  mulLin_smash_smash_of_mem_weightSpace f g hr s

theorem smash_one_mul (f g : YDDualHopf K G M₁) (s : (ydCoinv K G M₁ M₂).toSubmodule) :
    smash f ⟨1, (ydCoinv K G M₁ M₂).one_mem⟩ * smash g s = smash (f * g) s :=
  mulLin_smash_one_left f g s

theorem smash_mul_one_smash (f : YDDualHopf K G M₁)
    (r s : (ydCoinv K G M₁ M₂).toSubmodule) :
    smash f r * smash 1 s =
      smash f ⟨r.1 * s.1, (ydCoinv K G M₁ M₂).mul_mem r.2 s.2⟩ := by
  rw [smash_mul_smash, map_one, BraidedTensor.one_def]
  have hterm : ∀ y : G,
      smashStep y f
        ⟨weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) y r.1,
          isYDSubmodule_ydCoinv.2 y r.2⟩ s (BraidedTensor.btmul 1 1) =
      smash f ⟨weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) y r.1 * s.1,
        (ydCoinv K G M₁ M₂).mul_mem (isYDSubmodule_ydCoinv.2 y r.2) s.2⟩ := fun y ↦ by
    rw [smashStep_btmul, IsYDAlgebra.smul_one, mul_one]
    congr 1; ext; change ydCoinvRAct K G M₁ M₂ _ 1 * s.1 = _
    rw [ydCoinvRAct_one]
  simp_rw [hterm, ← smash_sum_right]
  congr 1; ext; rw [Submodule.coe_sum, ← yd_sum_mul, ydSum_weightProj]

theorem ydCounit_ydCoinvRAct {r : YDNicholsAlgebra K G (M₁ × M₂)}
    (hr : r ∈ ydCoinv K G M₁ M₂) (g : YDDualHopf K G M₁) :
    ydCounit K G (M₁ × M₂) (ydCoinvRAct K G M₁ M₂ r g) =
      ydCounit K G (M₁ × M₂) r * ydDualCounit K G M₁ g := by
  obtain ⟨s, _, hrs⟩ := exists_finset_sum_ydBidegProj r
  conv_lhs => rw [hrs, map_sum, LinearMap.sum_apply, map_sum]
  conv_rhs => rw [hrs, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  set rpq := ydBidegProj K G M₁ M₂ pq.1 pq.2 r
  have hrpq_c : rpq ∈ ydCoinv K G M₁ M₂ := ydBidegProj_mem_ydCoinv pq.1 pq.2 hr
  have hrpq_b : rpq ∈ ydBidegSpace K G M₁ M₂ pq.1 pq.2 := ydBidegProj_mem pq.1 pq.2 r
  by_cases hq : pq.2 = 0
  · by_cases hk : pq.1 = 0
    · have h00 : rpq ∈ ydCoinvBideg K G M₁ M₂ 0 0 :=
        ⟨hrpq_c, by rwa [hk, hq] at hrpq_b⟩
      have heq := ydCoinvBideg_zero_zero h00
      conv_lhs => rw [heq, map_smul, LinearMap.smul_apply, ydCoinvRAct_one_left, map_smul,
        map_smul, map_one, smul_eq_mul, smul_eq_mul, mul_one]
    · have hk0 : rpq ∈ ydCoinvBideg K G M₁ M₂ pq.1 0 :=
        ⟨hrpq_c, by rwa [hq] at hrpq_b⟩
      rw [ydCoinvBideg_zero_right hk, Submodule.mem_bot] at hk0
      rw [hk0, map_zero, LinearMap.zero_apply, map_zero, zero_mul]
  · obtain ⟨N, _, hgN⟩ := exists_ydDualDegSpace_sum (K := K) (G := G) (M₁ := M₁)
    have hdeg_r : rpq ∈ ydDegSpace K G (M₁ × M₂) (pq.1 + pq.2) :=
      ydBidegSpace_le_ydDegSpace pq.1 pq.2 hrpq_b
    rw [ydCounit_eq_zero_of_mem_ydDegSpace (by omega) hdeg_r, zero_mul]
    rw [hgN g, map_sum, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hgj : ydDualDegProj K G M₁ j g ∈ ydDualDegSpace K G M₁ j := ydDualDegProj_mem j g
    by_cases hjk : j ≤ pq.1
    · exact ydCounit_eq_zero_of_mem_ydDegSpace (by omega)
        (ydBidegSpace_le_ydDegSpace (pq.1 - j) pq.2 (ydCoinvRAct_mem_ydBidegSpace hrpq_b hgj hjk))
    · rw [ydCoinvRAct_eq_zero_of_lt hrpq_b hgj (by omega), map_zero]

private noncomputable def ydSmashCounitLin : YDSmashProd K G M₁ M₂ →ₗ[K] K :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (f : YDDualHopf K G M₁) (r : (ydCoinv K G M₁ M₂).toSubmodule) ↦
      ydDualCounit K G M₁ f * ydCounit K G (M₁ × M₂) r.1)
    (fun _ _ _ ↦ by rw [map_add, add_mul])
    (fun _ _ _ ↦ by rw [map_smul, smul_eq_mul, mul_assoc]; rfl)
    (fun _ _ _ ↦ by rw [Submodule.coe_add, map_add, mul_add])
    (fun _ _ _ ↦ by
      rw [Submodule.coe_smul_of_tower, map_smul, smul_eq_mul, mul_left_comm]; rfl)) ∘ₗ
    (toTensorEquiv K G M₁ M₂).toLinearMap

omit [Module.Finite K (YDNicholsAlgebra K G M₁)] in
private theorem ydSmashCounitLin_smash (f : YDDualHopf K G M₁)
    (r : (ydCoinv K G M₁ M₂).toSubmodule) :
    ydSmashCounitLin (K := K) (G := G) (M₁ := M₁) (M₂ := M₂) (smash f r) =
      ydDualCounit K G M₁ f * ydCounit K G (M₁ × M₂) r.1 := rfl

variable (K G M₁ M₂) in
/-- Counit `YDSmashProd K G M₁ M₂ →ₐ[K] K`, sending `f # r ↦ ε_H(f) * ε(r)`. -/
noncomputable def ydSmashCounit : YDSmashProd K G M₁ M₂ →ₐ[K] K :=
  AlgHom.ofLinearMap (ydSmashCounitLin (K := K) (G := G) (M₁ := M₁) (M₂ := M₂))
    (by change ydDualCounit K G M₁ 1 * ydCounit K G (M₁ × M₂) 1 = 1; simp)
    (fun x y ↦ by
      induction x using inductionOn with
      | add_case _ _ hx₁ hx₂ => simp only [add_mul, map_add, hx₁, hx₂]
      | smash_case f r =>
        induction y using inductionOn with
        | add_case _ _ hy₁ hy₂ => simp only [mul_add, map_add, hy₁, hy₂]
        | smash_case g s =>
          rw [smash_mul_smash, map_sum]
          have hstep : ∀ (y : G) (u : (ydCoinv K G M₁ M₂).toSubmodule)
              (w : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁)),
              ydSmashCounitLin (K := K) (G := G) (M₁ := M₁) (M₂ := M₂)
                  (smashStep y f u s w) =
              ydDualCounit K G M₁ f * ydCounit K G (M₁ × M₂) u.1 *
                ydCounit K G (M₁ × M₂) s.1 *
                ydDualCounit K G M₁ (BraidedTensor.counitRight (ydDualCounit K G M₁)
                  (fun _ _ hg hb ↦ ydDualCounit_eq_zero_of_mem_weightSpace hg hb) w) := by
            intro y u w
            induction w using BraidedTensor.inductionOn with
            | add_case _ _ ha hb => simp only [map_add, mul_add, ha, hb]
            | btmul_case g₁ g₂ =>
              rw [smashStep_btmul, ydSmashCounitLin_smash, map_mul,
                ydDualCounit_single_one_smul, map_mul, ydCounit_ydCoinvRAct u.2 g₂,
                BraidedTensor.counitRight_btmul, map_smul, smul_eq_mul]
              ring
          simp_rw [hstep, counitRight_ydDualComul, ← Finset.sum_mul, ← Finset.mul_sum,
            ← map_sum, ydSum_weightProj, ydSmashCounitLin_smash]
          ring)

@[simp] theorem ydSmashCounit_smash (f : YDDualHopf K G M₁)
    (r : (ydCoinv K G M₁ M₂).toSubmodule) :
    ydSmashCounit K G M₁ M₂ (smash f r) =
      ydDualCounit K G M₁ f * ydCounit K G (M₁ × M₂) r.1 := by
  exact ydSmashCounitLin_smash f r

end AlgebraStructure

/-! ### 3. Total Dimension and Reflected `ℕ²`-Grading on `YDSmashProd` -/

section SmashDimension

variable {K G M₁ M₂ : Type*} [Field K] [Group G]
variable [AddCommGroup M₁] [Module K M₁] [Module (MonoidAlgebra K G) M₁]
variable [IsScalarTower K (MonoidAlgebra K G) M₁]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₁] [YetterDrinfeldModule K G M₁]
variable [AddCommGroup M₂] [Module K M₂] [Module (MonoidAlgebra K G) M₂]
variable [IsScalarTower K (MonoidAlgebra K G) M₂]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₂] [YetterDrinfeldModule K G M₂]

private noncomputable def ydFinBasisB1 [Module.Finite K (YDNicholsAlgebra K G M₁)] :
    Module.Basis (Fin (Module.finrank K (YDNicholsAlgebra K G M₁))) K
      (YDNicholsAlgebra K G M₁) :=
  let _ : Module.Free K (YDNicholsAlgebra K G M₁) :=
    @Module.Free.of_divisionRing K (YDNicholsAlgebra K G M₁) _
      (inferInstance : AddCommGroup (YDNicholsAlgebra K G M₁))
      (inferInstance : Module K (YDNicholsAlgebra K G M₁))
  Module.finBasis K (YDNicholsAlgebra K G M₁)

private theorem finite_ydDualHopf [Module.Finite K (YDNicholsAlgebra K G M₁)] :
    Module.Finite K (YDDualHopf K G M₁) := by
  let b := ydFinBasisB1 (K := K) (G := G) (M₁ := M₁)
  let _ : Module.Finite K (Module.Dual K (YDNicholsAlgebra K G M₁)) :=
    Module.Finite.of_basis b.dualBasis
  exact Module.Finite.equiv (YDDualHopf.toDualEquiv K G M₁).symm

theorem finite_ydSmashProd [Module.Finite K (YDNicholsAlgebra K G (M₁ × M₂))] :
    Module.Finite K (YDSmashProd K G M₁ M₂) := by
  let _ : Module.Finite K (YDNicholsAlgebra K G M₁) := finite_ydNicholsAlgebra_left (M₂ := M₂)
  let _ : Module.Finite K (YDDualHopf K G M₁) := finite_ydDualHopf
  let _ : Module.Finite K (ydCoinv K G M₁ M₂).toSubmodule := finite_ydCoinv
  exact Module.Finite.equiv (toTensorEquiv K G M₁ M₂).symm

theorem finrank_ydSmashProd_eq [Module.Finite K (YDNicholsAlgebra K G (M₁ × M₂))] :
    Module.finrank K (YDSmashProd K G M₁ M₂) =
      Module.finrank K (YDNicholsAlgebra K G (M₁ × M₂)) := by
  let _ : Module.Finite K (YDNicholsAlgebra K G M₁) := finite_ydNicholsAlgebra_left (M₂ := M₂)
  let b := ydFinBasisB1 (K := K) (G := G) (M₁ := M₁)
  let _ : Module.Finite K (YDDualHopf K G M₁) := finite_ydDualHopf
  let _ : Module.Finite K (ydCoinv K G M₁ M₂).toSubmodule := finite_ydCoinv
  rw [(toTensorEquiv K G M₁ M₂).finrank_eq, finrank_tensorProduct_of_finite,
    (YDDualHopf.toDualEquiv K G M₁).finrank_eq, Module.finrank_eq_card_basis b.dualBasis,
    Fintype.card_fin,
    finrank_eq_finrank_ydCoinv_mul_finrank (K := K) (G := G) (M₁ := M₁) (M₂ := M₂),
    mul_comm]

end SmashDimension

section ReflectedGrading

variable {K G M₁ M₂ : Type*} [Field K] [Group G] [Fintype G]
variable [AddCommGroup M₁] [Module K M₁] [Module (MonoidAlgebra K G) M₁]
variable [IsScalarTower K (MonoidAlgebra K G) M₁]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₁] [YetterDrinfeldModule K G M₁]
variable [AddCommGroup M₂] [Module K M₂] [Module (MonoidAlgebra K G) M₂]
variable [IsScalarTower K (MonoidAlgebra K G) M₂]
variable [TauCeti.Comodule K (MonoidAlgebra K G) M₂] [YetterDrinfeldModule K G M₂]

variable (K G M₁ M₂) in
/-- Reflected bidegree `(p, q)` projection on `YDSmashProd K G M₁ M₂` for `m : ℕ`. -/
@[expose] noncomputable def ydSmashBidegProj (m p q : ℕ) :
    YDSmashProd K G M₁ M₂ →ₗ[K] YDSmashProd K G M₁ M₂ :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun (f : YDDualHopf K G M₁) (r : (ydCoinv K G M₁ M₂).toSubmodule) ↦
      ∑ k ∈ (Finset.range (m * q + 1)).filter (fun k ↦ m * q - k ≤ p),
        smash (ydDualDegProj K G M₁ (p - (m * q - k)) f)
          ⟨ydBidegProj K G M₁ M₂ k q r.1, ydBidegProj_mem_ydCoinv k q r.2⟩)
    (fun _ _ _ ↦ by simp [map_add, smash_add_left, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [map_smul, smash_smul_left, Finset.smul_sum])
    (fun _ _ _ ↦ by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← smash_add_right]; congr 1; ext; exact map_add _ _ _)
    (fun c _ _ ↦ by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← smash_smul_right]; congr 1; ext; exact map_smul _ c _)) ∘ₗ
    (toTensorEquiv K G M₁ M₂).toLinearMap

@[simp] theorem ydSmashBidegProj_smash (m p q : ℕ) (f : YDDualHopf K G M₁)
    (r : (ydCoinv K G M₁ M₂).toSubmodule) :
    ydSmashBidegProj K G M₁ M₂ m p q (smash f r) =
      ∑ k ∈ (Finset.range (m * q + 1)).filter (fun k ↦ m * q - k ≤ p),
        smash (ydDualDegProj K G M₁ (p - (m * q - k)) f)
          ⟨ydBidegProj K G M₁ M₂ k q r.1, ydBidegProj_mem_ydCoinv k q r.2⟩ := rfl

variable (K G M₁ M₂) in
/-- Reflected bidegree `(p, q)` subspace of `YDSmashProd K G M₁ M₂` for parameter `m : ℕ`. -/
@[expose] noncomputable def ydSmashBidegSpace (m p q : ℕ) :
    Submodule K (YDSmashProd K G M₁ M₂) :=
  LinearMap.range (ydSmashBidegProj K G M₁ M₂ m p q)

theorem ydSmashBidegProj_mem (m p q : ℕ) (x : YDSmashProd K G M₁ M₂) :
    ydSmashBidegProj K G M₁ M₂ m p q x ∈ ydSmashBidegSpace K G M₁ M₂ m p q :=
  ⟨x, rfl⟩

theorem ydSmashBidegProj_smash_of_mem {m p q j k : ℕ} {f : YDDualHopf K G M₁}
    {r : (ydCoinv K G M₁ M₂).toSubmodule}
    (hf : f ∈ ydDualDegSpace K G M₁ j) (hr : r.1 ∈ ydBidegSpace K G M₁ M₂ k q)
    (hkm : k ≤ m * q) (hp : j + (m * q - k) = p) :
    ydSmashBidegProj K G M₁ M₂ m p q (smash f r) = smash f r := by
  rw [ydSmashBidegProj_smash, Finset.sum_eq_single k]
  · have hsub : p - (m * q - k) = j := by omega
    rw [hsub, ydDualDegProj_of_mem hf]
    congr 1; ext; exact ydBidegProj_of_mem hr
  · intro k' _ hkk
    have hz : (⟨ydBidegProj K G M₁ M₂ k' q r.1, ydBidegProj_mem_ydCoinv k' q r.2⟩ :
        (ydCoinv K G M₁ M₂).toSubmodule) = 0 :=
      Subtype.ext (ydBidegProj_of_mem_of_ne (fun h ↦ hkk (congrArg Prod.fst h)) hr)
    rw [hz, smash_zero_right]
  · intro hk
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩) hk

theorem smash_mem_ydSmashBidegSpace {m p q j k : ℕ} {f : YDDualHopf K G M₁}
    {r : (ydCoinv K G M₁ M₂).toSubmodule}
    (hf : f ∈ ydDualDegSpace K G M₁ j) (hr : r.1 ∈ ydBidegSpace K G M₁ M₂ k q)
    (hkm : k ≤ m * q) (hp : j + (m * q - k) = p) :
    smash f r ∈ ydSmashBidegSpace K G M₁ M₂ m p q :=
  ⟨smash f r, ydSmashBidegProj_smash_of_mem hf hr hkm hp⟩

theorem ydSmashBidegProj_of_mem {m p q : ℕ} {x : YDSmashProd K G M₁ M₂}
    (hx : x ∈ ydSmashBidegSpace K G M₁ M₂ m p q) :
    ydSmashBidegProj K G M₁ M₂ m p q x = x := by
  rcases hx with ⟨y, rfl⟩
  induction y using inductionOn with
  | add_case _ _ hu hv => simp only [map_add, hu, hv]
  | smash_case f r =>
    rw [ydSmashBidegProj_smash, map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_filter.mp hk
    have hkm : k ≤ m * q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk'.1)
    exact ydSmashBidegProj_smash_of_mem (ydDualDegProj_mem _ f) (ydBidegProj_mem k q r.1)
      hkm (by omega)

theorem ydSmashBidegProj_of_mem_of_ne {m p₁ q₁ p₂ q₂ : ℕ}
    (hne : (p₁, q₁) ≠ (p₂, q₂)) {x : YDSmashProd K G M₁ M₂}
    (hx : x ∈ ydSmashBidegSpace K G M₁ M₂ m p₂ q₂) :
    ydSmashBidegProj K G M₁ M₂ m p₁ q₁ x = 0 := by
  rcases hx with ⟨y, rfl⟩
  induction y using inductionOn with
  | add_case _ _ hu hv => simp only [map_add, hu, hv, add_zero]
  | smash_case f r =>
    rw [ydSmashBidegProj_smash, map_sum]
    refine Finset.sum_eq_zero fun k₂ hk₂ ↦ ?_
    have hk₂' := Finset.mem_filter.mp hk₂
    rw [ydSmashBidegProj_smash]
    refine Finset.sum_eq_zero fun k₁ hk₁ ↦ ?_
    have hk₁' := Finset.mem_filter.mp hk₁
    by_cases hkq : (k₁, q₁) = (k₂, q₂)
    · have hk_eq : k₁ = k₂ := congrArg Prod.fst hkq
      have hq_eq : q₁ = q₂ := congrArg Prod.snd hkq
      subst hk_eq; subst hq_eq
      have hp_ne : p₁ - (m * q₁ - k₁) ≠ p₂ - (m * q₁ - k₁) := by
        intro hsub; apply hne
        exact Prod.ext (by omega) rfl
      rw [ydDualDegProj_of_mem_of_ne hp_ne (ydDualDegProj_mem _ f), smash_zero_left]
    · have hz : (⟨ydBidegProj K G M₁ M₂ k₁ q₁ (ydBidegProj K G M₁ M₂ k₂ q₂ r.1),
          ydBidegProj_mem_ydCoinv k₁ q₁ (ydBidegProj_mem_ydCoinv k₂ q₂ r.2)⟩ :
          (ydCoinv K G M₁ M₂).toSubmodule) = 0 :=
        Subtype.ext (ydBidegProj_of_mem_of_ne hkq (ydBidegProj_mem k₂ q₂ r.1))
      rw [hz, smash_zero_right]

theorem one_mem_ydSmashBidegSpace [Module.Finite K (YDNicholsAlgebra K G M₁)] (m : ℕ) :
    (1 : YDSmashProd K G M₁ M₂) ∈ ydSmashBidegSpace K G M₁ M₂ m 0 0 := by
  rw [one_def_eq]
  exact smash_mem_ydSmashBidegSpace (j := 0) (k := 0) one_mem_ydDualDegSpace
    one_mem_ydBidegSpace (by omega) (by omega)

theorem ydDualEmbed₁_smash_one_mem_ydSmashBidegSpace (m : ℕ) (φ : Module.Dual K M₁) :
    smash (ydDualEmbed₁ K G M₁ φ) ⟨1, (ydCoinv K G M₁ M₂).one_mem⟩ ∈
      ydSmashBidegSpace K G M₁ M₂ m 1 0 :=
  smash_mem_ydSmashBidegSpace (j := 1) (k := 0) (ydDualEmbed₁_mem_ydDualDegSpace φ)
    one_mem_ydBidegSpace (by omega) (by omega)

theorem one_smash_mem_ydSmashBidegSpace_zero_one {m : ℕ}
    {w : (ydCoinv K G M₁ M₂).toSubmodule} (hw : w.1 ∈ ydBidegSpace K G M₁ M₂ m 1) :
    smash 1 w ∈ ydSmashBidegSpace K G M₁ M₂ m 0 1 :=
  smash_mem_ydSmashBidegSpace (j := 0) (k := m) one_mem_ydDualDegSpace hw (by omega) (by omega)

theorem mul_mem_ydSmashBidegSpace [Module.Finite K (YDNicholsAlgebra K G M₁)]
    {m p₁ q₁ p₂ q₂ : ℕ} {x y : YDSmashProd K G M₁ M₂}
    (hx : x ∈ ydSmashBidegSpace K G M₁ M₂ m p₁ q₁)
    (hy : y ∈ ydSmashBidegSpace K G M₁ M₂ m p₂ q₂) :
    x * y ∈ ydSmashBidegSpace K G M₁ M₂ m (p₁ + p₂) (q₁ + q₂) := by
  have hpure : ∀ {j₁ k₁ j₂ k₂ : ℕ} {f g : YDDualHopf K G M₁}
      {r s : (ydCoinv K G M₁ M₂).toSubmodule},
      f ∈ ydDualDegSpace K G M₁ j₁ → r.1 ∈ ydBidegSpace K G M₁ M₂ k₁ q₁ →
      k₁ ≤ m * q₁ → j₁ + (m * q₁ - k₁) = p₁ →
      g ∈ ydDualDegSpace K G M₁ j₂ → s.1 ∈ ydBidegSpace K G M₁ M₂ k₂ q₂ →
      k₂ ≤ m * q₂ → j₂ + (m * q₂ - k₂) = p₂ →
      smash f r * smash g s ∈ ydSmashBidegSpace K G M₁ M₂ m (p₁ + p₂) (q₁ + q₂) := by
    intro j₁ k₁ j₂ k₂ f g r s hf hr hk₁ hp₁ hg hs hk₂ hp₂
    rw [smash_mul_smash]
    refine Submodule.sum_mem _ fun u _ ↦ ?_
    rw [ydDualComul_degSpace_sum hg, map_sum]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    have hij₂ : i ≤ j₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hstep : ∀ w : BraidedTensor K G (YDDualHopf K G M₁) (YDDualHopf K G M₁),
        smashStep u f
          ⟨weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) u r.1,
            isYDSubmodule_ydCoinv.2 u r.2⟩ s
          (btMapLin (ydDualDegProj K G M₁ i) (ydDualDegProj K G M₁ (j₂ - i)) w) ∈
        ydSmashBidegSpace K G M₁ M₂ m (p₁ + p₂) (q₁ + q₂) := fun w ↦ by
      induction w using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => rw [map_add, map_add]; exact Submodule.add_mem _ h₁ h₂
      | btmul_case g₁ g₂ =>
        rw [btMapLin_btmul, smashStep_btmul]
        have hru : weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) u r.1 ∈
            ydBidegSpace K G M₁ M₂ k₁ q₁ := weightProj_mem_ydBidegSpace u hr
        have hg₂_mem := ydDualDegProj_mem (j₂ - i) g₂
        by_cases hle : j₂ - i ≤ k₁
        · refine smash_mem_ydSmashBidegSpace
            (mul_mem_ydDualDegSpace hf
              ((isYDSubmodule_ydDualDegSpace i).1 u (ydDualDegProj_mem i g₁)))
            (mul_mem_ydBidegSpace (ydCoinvRAct_mem_ydBidegSpace hru hg₂_mem hle) hs) ?_ ?_
          · rw [mul_add]; omega
          · rw [mul_add]; omega
        · have hz : (⟨ydCoinvRAct K G M₁ M₂
              (weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) u r.1)
              (ydDualDegProj K G M₁ (j₂ - i) g₂) * s.1,
              (ydCoinv K G M₁ M₂).mul_mem (ydCoinvRAct_mem_ydCoinv
                (isYDSubmodule_ydCoinv.2 u r.2) _) s.2⟩ :
              (ydCoinv K G M₁ M₂).toSubmodule) = 0 :=
            Subtype.ext (show ydCoinvRAct K G M₁ M₂
                (weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) u r.1)
                (ydDualDegProj K G M₁ (j₂ - i) g₂) * s.1 = 0 by
              rw [ydCoinvRAct_eq_zero_of_lt hru hg₂_mem (by omega), zero_mul])
          rw [hz, smash_zero_right]
          exact Submodule.zero_mem _
    exact hstep _
  rcases hx with ⟨x₀, rfl⟩
  rcases hy with ⟨y₀, rfl⟩
  induction x₀ using inductionOn with
  | add_case _ _ hx₁ hx₂ => rw [map_add, add_mul]; exact Submodule.add_mem _ hx₁ hx₂
  | smash_case f r =>
    induction y₀ using inductionOn with
    | add_case _ _ hy₁ hy₂ => rw [map_add, mul_add]; exact Submodule.add_mem _ hy₁ hy₂
    | smash_case g s =>
      rw [ydSmashBidegProj_smash, ydSmashBidegProj_smash, Finset.sum_mul]
      refine Submodule.sum_mem _ fun k₁ hk₁ ↦ ?_
      rw [Finset.mul_sum]
      refine Submodule.sum_mem _ fun k₂ hk₂ ↦ ?_
      have h1 := Finset.mem_filter.mp hk₁
      have h2 := Finset.mem_filter.mp hk₂
      have hk₁m : k₁ ≤ m * q₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1.1)
      have hk₂m : k₂ ≤ m * q₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp h2.1)
      exact hpure (ydDualDegProj_mem _ f) (ydBidegProj_mem k₁ q₁ r.1) hk₁m (by omega)
        (ydDualDegProj_mem _ g) (ydBidegProj_mem k₂ q₂ s.1) hk₂m (by omega)

variable (K G M₁ M₂) in
/-- Graded decomposition of `ydSmashBidegSpace K G M₁ M₂ m p q` into tensor products of
homogeneous dual and coinvariant components. -/
noncomputable def ydSmashBidegEquiv (m p q : ℕ) :
    (∀ k : (Finset.range (m * q + 1)).filter (fun k ↦ m * q - k ≤ p),
      ydDualDegSpace K G M₁ (p - (m * q - k.1)) ⊗[K] ydCoinvBideg K G M₁ M₂ k.1 q) ≃ₗ[K]
      ydSmashBidegSpace K G M₁ M₂ m p q := by
  let S := (Finset.range (m * q + 1)).filter (fun k ↦ m * q - k ≤ p)
  let termMap (k : S) :
      ydDualDegSpace K G M₁ (p - (m * q - k.1)) ⊗[K] ydCoinvBideg K G M₁ M₂ k.1 q →ₗ[K]
        ydSmashBidegSpace K G M₁ M₂ m p q :=
    TensorProduct.lift (LinearMap.mk₂ K
      (fun f r ↦ ⟨smash f.1 ⟨r.1, r.2.1⟩,
        have hk := Finset.mem_filter.mp k.2
        have hkm : k.1 ≤ m * q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk.1)
        smash_mem_ydSmashBidegSpace f.2 r.2.2 hkm (by omega)⟩)
      (fun f₁ f₂ r ↦ Subtype.ext (smash_add_left f₁.1 f₂.1 ⟨r.1, r.2.1⟩))
      (fun c f r ↦ Subtype.ext (smash_smul_left c f.1 ⟨r.1, r.2.1⟩))
      (fun f r₁ r₂ ↦
        Subtype.ext (smash_add_right f.1 ⟨r₁.1, r₁.2.1⟩ ⟨r₂.1, r₂.2.1⟩))
      (fun c f r ↦ Subtype.ext (smash_smul_right c f.1 ⟨r.1, r.2.1⟩)))
  let toF : (∀ k : S, ydDualDegSpace K G M₁ (p - (m * q - k.1)) ⊗[K]
      ydCoinvBideg K G M₁ M₂ k.1 q) →ₗ[K] ydSmashBidegSpace K G M₁ M₂ m p q :=
    { toFun := fun v ↦ ∑ k : S, termMap k (v k)
      map_add' := fun _ _ ↦ by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [map_smul, Finset.smul_sum] }
  let projComp (k : S) : YDSmashProd K G M₁ M₂ →ₗ[K]
      ydDualDegSpace K G M₁ (p - (m * q - k.1)) ⊗[K] ydCoinvBideg K G M₁ M₂ k.1 q :=
    TensorProduct.lift (LinearMap.mk₂ K
      (fun (f : YDDualHopf K G M₁) (r : (ydCoinv K G M₁ M₂).toSubmodule) ↦
        (⟨ydDualDegProj K G M₁ (p - (m * q - k.1)) f, ydDualDegProj_mem _ f⟩ :
          ydDualDegSpace K G M₁ (p - (m * q - k.1))) ⊗ₜ[K]
        (⟨ydBidegProj K G M₁ M₂ k.1 q r.1,
          ⟨ydBidegProj_mem_ydCoinv k.1 q r.2, ydBidegProj_mem k.1 q r.1⟩⟩ :
          ydCoinvBideg K G M₁ M₂ k.1 q))
      (fun f₁ f₂ _ ↦ by
        have h : (⟨ydDualDegProj K G M₁ (p - (m * q - k.1)) (f₁ + f₂),
            ydDualDegProj_mem _ (f₁ + f₂)⟩ :
            ydDualDegSpace K G M₁ (p - (m * q - k.1))) =
          ⟨ydDualDegProj K G M₁ (p - (m * q - k.1)) f₁, ydDualDegProj_mem _ f₁⟩ +
          ⟨ydDualDegProj K G M₁ (p - (m * q - k.1)) f₂, ydDualDegProj_mem _ f₂⟩ :=
          Subtype.ext (map_add _ f₁ f₂)
        rw [h, TensorProduct.add_tmul])
      (fun c f _ ↦ by
        have h : (⟨ydDualDegProj K G M₁ (p - (m * q - k.1)) (c • f),
            ydDualDegProj_mem _ (c • f)⟩ :
            ydDualDegSpace K G M₁ (p - (m * q - k.1))) =
          c • ⟨ydDualDegProj K G M₁ (p - (m * q - k.1)) f, ydDualDegProj_mem _ f⟩ :=
          Subtype.ext (map_smul _ c f)
        rw [h, TensorProduct.smul_tmul'])
      (fun _ r₁ r₂ ↦ by
        have h : (⟨ydBidegProj K G M₁ M₂ k.1 q (r₁ + r₂).1,
            ⟨ydBidegProj_mem_ydCoinv k.1 q (r₁ + r₂).2,
              ydBidegProj_mem k.1 q (r₁ + r₂).1⟩⟩ :
            ydCoinvBideg K G M₁ M₂ k.1 q) =
          ⟨ydBidegProj K G M₁ M₂ k.1 q r₁.1,
            ⟨ydBidegProj_mem_ydCoinv k.1 q r₁.2, ydBidegProj_mem k.1 q r₁.1⟩⟩ +
          ⟨ydBidegProj K G M₁ M₂ k.1 q r₂.1,
            ⟨ydBidegProj_mem_ydCoinv k.1 q r₂.2, ydBidegProj_mem k.1 q r₂.1⟩⟩ :=
          Subtype.ext (map_add _ r₁.1 r₂.1)
        rw [h, TensorProduct.tmul_add])
      (fun c _ r ↦ by
        have h : (⟨ydBidegProj K G M₁ M₂ k.1 q (c • r).1,
            ⟨ydBidegProj_mem_ydCoinv k.1 q (c • r).2,
              ydBidegProj_mem k.1 q (c • r).1⟩⟩ :
            ydCoinvBideg K G M₁ M₂ k.1 q) =
          c • ⟨ydBidegProj K G M₁ M₂ k.1 q r.1,
            ⟨ydBidegProj_mem_ydCoinv k.1 q r.2, ydBidegProj_mem k.1 q r.1⟩⟩ :=
          Subtype.ext (map_smul _ c r.1)
        rw [h, TensorProduct.tmul_smul])) ∘ₗ
      (toTensorEquiv K G M₁ M₂).toLinearMap
  let invF : ydSmashBidegSpace K G M₁ M₂ m p q →ₗ[K]
      (∀ k : S, ydDualDegSpace K G M₁ (p - (m * q - k.1)) ⊗[K]
        ydCoinvBideg K G M₁ M₂ k.1 q) :=
    { toFun := fun x k ↦ projComp k x.1
      map_add' := fun _ _ ↦ by ext k; exact map_add (projComp k) _ _
      map_smul' := fun c _ ↦ by ext k; exact map_smul (projComp k) c _ }
  refine LinearEquiv.ofLinearMap toF invF (LinearMap.ext fun x ↦ Subtype.ext ?_)
    (LinearMap.ext fun v ↦ ?_)
  · change (∑ k : S, termMap k (projComp k x.1)).1 = x.1
    conv_rhs => rw [← ydSmashBidegProj_of_mem x.2]
    rcases x with ⟨y, hy⟩
    dsimp only
    clear hy
    induction y using inductionOn with
    | add_case _ _ hu hv =>
      simp only [map_add, Submodule.coe_sum, Submodule.coe_add,
        Finset.sum_add_distrib] at hu hv ⊢
      rw [hu, hv]
    | smash_case f r =>
      rw [Submodule.coe_sum, ydSmashBidegProj_smash, ← Finset.sum_attach S]
      rfl
  · classical
    ext k
    change projComp k (∑ j : S, termMap j (v j)).1 = v k
    rw [Submodule.coe_sum, map_sum, Finset.sum_eq_single k]
    · induction v k using TensorProduct.inductionOn with
      | add u₁ u₂ h₁ h₂ => simp only [map_add, Submodule.coe_add, h₁, h₂]
      | tmul f r =>
        change (⟨ydDualDegProj K G M₁ (p - (m * q - k.1)) f.1, _⟩ :
            ydDualDegSpace K G M₁ (p - (m * q - k.1))) ⊗ₜ[K]
          (⟨ydBidegProj K G M₁ M₂ k.1 q r.1, _⟩ : ydCoinvBideg K G M₁ M₂ k.1 q) =
          f ⊗ₜ[K] r
        congr 1
        · exact Subtype.ext (ydDualDegProj_of_mem f.2)
        · exact Subtype.ext (ydBidegProj_of_mem r.2.2)
    · intro j _ hjk
      induction v j using TensorProduct.inductionOn with
      | add u₁ u₂ h₁ h₂ => simp only [map_add, Submodule.coe_add, h₁, h₂, add_zero]
      | tmul f r =>
        change (⟨ydDualDegProj K G M₁ (p - (m * q - k.1)) f.1, _⟩ :
            ydDualDegSpace K G M₁ (p - (m * q - k.1))) ⊗ₜ[K]
          (⟨ydBidegProj K G M₁ M₂ k.1 q r.1, _⟩ : ydCoinvBideg K G M₁ M₂ k.1 q) = 0
        have hne : (k.1, q) ≠ (j.1, q) := fun h ↦ hjk (Subtype.ext (congrArg Prod.fst h).symm)
        have hz : (⟨ydBidegProj K G M₁ M₂ k.1 q r.1,
            ⟨ydBidegProj_mem_ydCoinv k.1 q r.2.1, ydBidegProj_mem k.1 q r.1⟩⟩ :
            ydCoinvBideg K G M₁ M₂ k.1 q) = 0 :=
          Subtype.ext (ydBidegProj_of_mem_of_ne hne r.2.2)
        rw [hz, TensorProduct.tmul_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk

theorem finrank_ydSmashBidegSpace_eq_sum
    [Module.Finite K (YDNicholsAlgebra K G (M₁ × M₂))] (m p q : ℕ) :
    Module.finrank K (ydSmashBidegSpace K G M₁ M₂ m p q) =
      ∑ k ∈ (Finset.range (m * q + 1)).filter (fun k ↦ m * q - k ≤ p),
        Module.finrank K (ydDegSpace K G M₁ (p - (m * q - k))) *
          Module.finrank K (ydCoinvBideg K G M₁ M₂ k q) := by
  let _ : Module.Finite K (YDNicholsAlgebra K G M₁) := finite_ydNicholsAlgebra_left (M₂ := M₂)
  let _ : Module.Finite K (YDDualHopf K G M₁) := finite_ydDualHopf
  let S := (Finset.range (m * q + 1)).filter (fun k ↦ m * q - k ≤ p)
  let _ : ∀ k : ℕ, Module.Finite K (ydCoinvBideg K G M₁ M₂ k q) := fun k ↦
    Module.Finite.of_surjective
      (LinearMap.codRestrict (ydCoinvBideg K G M₁ M₂ k q)
        (ydBidegProj K G M₁ M₂ k q ∘ₗ ydRadfordProj K G M₁ M₂)
        (fun x ↦ ⟨ydBidegProj_mem_ydCoinv k q (ydRadfordProj_mem_ydCoinv x),
          ydBidegProj_mem k q _⟩))
      (fun r ↦ ⟨r.1, Subtype.ext (by
        change ydBidegProj K G M₁ M₂ k q (ydRadfordProj K G M₁ M₂ r.1) = r.1
        rw [ydRadfordProj_of_mem_ydCoinv r.2.1, ydBidegProj_of_mem r.2.2])⟩)
  let _ : ∀ j : ℕ, Module.Finite K (ydDualDegSpace K G M₁ j) := fun j ↦
    Module.Finite.of_surjective
      (LinearMap.codRestrict (ydDualDegSpace K G M₁ j) (ydDualDegProj K G M₁ j)
        (fun f ↦ ydDualDegProj_mem j f))
      (fun f ↦ ⟨f.1, Subtype.ext (ydDualDegProj_of_mem f.2)⟩)
  let _ : ∀ k : S, Module.Free K
      (ydDualDegSpace K G M₁ (p - (m * q - k.1)) ⊗[K]
        ydCoinvBideg K G M₁ M₂ k.1 q) := fun k ↦ by
    let _ : AddCommGroup (ydDualDegSpace K G M₁ (p - (m * q - k.1)) ⊗[K]
        ydCoinvBideg K G M₁ M₂ k.1 q) := Module.addCommMonoidToAddCommGroup K
    exact Module.Free.of_divisionRing K _
  rw [← (ydSmashBidegEquiv K G M₁ M₂ m p q).finrank_eq, Module.finrank_pi_fintype,
    ← Finset.sum_attach S]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [finrank_tensorProduct_of_finite, finrank_ydDualDegSpace_eq]

end ReflectedGrading

end YDSmashProd

end NicholsAlgebra
