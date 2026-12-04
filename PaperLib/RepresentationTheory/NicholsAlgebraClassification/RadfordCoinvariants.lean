module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.BraidedHopf
public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.TranspositionBound

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Radford Coinvariants and Biproduct Decomposition

For a product `M₁ × M₂` of group Yetter–Drinfeld modules over a field `K` and group `G`, this file
develops the Radford biproduct decomposition of `B = ℬ(M₁ × M₂)` relative to the Hopf projection
`π₁ : B →ₐ[K] B₁ = ℬ(M₁)` and section `ι₁ : B₁ →ₐ[K] B`:

1. **Abstract `BraidedTensor` helpers** for reassociation, weight preservation, and weight-sum
   bilinearity.
2. **Projection and section** (`ydInlAlg`, `ydFstAlg`) and their exact bidegree compatibility.
3. **Right `B₁`-coaction** `ydRightCoact`, **coinvariants subalgebra** `ydCoinv` (`R`),
   bidegree pieces `ydCoinvBideg`, and **Radford projection** `ydRadfordProj` (`Π`), yielding the
   linear equivalence `ydRadfordEquiv : R ⊗[K] B₁ ≃ₗ[K] B` and `finrank` factorization.

## Main declarations

- `NicholsAlgebra.btMapLin_mem_weightSpace`, `NicholsAlgebra.btmulMul_mem_weightSpace`,
  `NicholsAlgebra.sum_weightProj_add`, `NicholsAlgebra.sum_weightProj_smul`.
- `NicholsAlgebra.ydInlAlg`, `NicholsAlgebra.ydFstAlg`, `NicholsAlgebra.ydRightCoact`.
- `NicholsAlgebra.ydCoinv`, `NicholsAlgebra.ydCoinvBideg`, `NicholsAlgebra.ydRadfordProj`,
  `NicholsAlgebra.ydRadfordEquiv`, `NicholsAlgebra.finrank_eq_finrank_ydCoinv_mul_finrank`.

## Source correspondence

- Heckenberger–Schneider, *Proc. London Math. Soc.* (3) 101 (2010), 623–654, §3.
-/

@[expose] public section

open scoped Quandles TensorProduct
open TauCeti.Comodule (weightSpace weightProj weightDecomposition weightDecomposition_sum
  weightDecomposition_apply weightProj_mem_weightSpace weightProj_of_mem weightProj_of_mem_of_ne
  mem_weightSpace)

namespace NicholsAlgebra

open scoped YDNichols

/-! ### 1. Abstract `BraidedTensor` Helpers -/

section AbstractBraidedHelpers

variable {K G : Type*} [Field K] [Group G]

omit [Group G] in
theorem btAssoc_symm_btMapLin_btAssoc_gen {A B C D : Type*}
    [AddCommMonoid A] [Module K A] [AddCommMonoid B] [Module K B]
    [AddCommMonoid C] [Module K C] [AddCommMonoid D] [Module K D]
    (a : A) (b : B) (c : C) (d : D) :
    (btAssoc K G A B (BraidedTensor K G C D)).symm
      (btMapLin LinearMap.id (btAssoc K G B C D).toLinearMap
        (BraidedTensor.btmul a (BraidedTensor.btmul (BraidedTensor.btmul b c) d))) =
      BraidedTensor.btmul (BraidedTensor.btmul a b) (BraidedTensor.btmul c d) := rfl

omit [Group G] in
theorem btAssoc_btMapLin_id_right_gen {A B C D : Type*}
    [AddCommMonoid A] [Module K A] [AddCommMonoid B] [Module K B]
    [AddCommMonoid C] [Module K C] [AddCommMonoid D] [Module K D]
    (f : C →ₗ[K] D) (z : BraidedTensor K G (BraidedTensor K G A B) C) :
    btAssoc K G A B D (btMapLin LinearMap.id f z) =
      btMapLin LinearMap.id (btMapLin LinearMap.id f) (btAssoc K G A B C z) := by
  induction z using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | btmul_case u c =>
    induction u using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [BraidedTensor.add_btmul, map_add, h₁, h₂]
    | btmul_case _ _ => rfl

omit [Group G] in
theorem btAssoc_symm_btMapLin_gen {A A' B B' C C' : Type*}
    [AddCommMonoid A] [Module K A] [AddCommMonoid A'] [Module K A']
    [AddCommMonoid B] [Module K B] [AddCommMonoid B'] [Module K B']
    [AddCommMonoid C] [Module K C] [AddCommMonoid C'] [Module K C']
    (f : A →ₗ[K] A') (g : B →ₗ[K] B') (h : C →ₗ[K] C')
    (z : BraidedTensor K G A (BraidedTensor K G B C)) :
    (btAssoc K G A' B' C').symm (btMapLin f (btMapLin g h) z) =
      btMapLin (btMapLin f g) h ((btAssoc K G A B C).symm z) := by
  induction z using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | btmul_case a u =>
    induction u using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [BraidedTensor.btmul_add, map_add, h₁, h₂]
    | btmul_case _ _ => rfl

private theorem ydRadfordProj_coact_step {A B : Type*} [Ring A] [Algebra K A]
    [Module (MonoidAlgebra K G) A] [IsScalarTower K (MonoidAlgebra K G) A]
    [TauCeti.Comodule K (MonoidAlgebra K G) A] [YetterDrinfeldModule K G A] [IsYDAlgebra K G A]
    [Ring B] [Algebra K B] [Module (MonoidAlgebra K G) B]
    [IsScalarTower K (MonoidAlgebra K G) B] [TauCeti.Comodule K (MonoidAlgebra K G) B]
    [YetterDrinfeldModule K G B] [IsYDAlgebra K G B]
    (ι : B →ₐ[K] A)
    (hι_act : ∀ (g : G) (u : B),
      ι (MonoidAlgebra.single g (1 : K) • u) = MonoidAlgebra.single g (1 : K) • ι u)
    (S : B →ₗ[K] B)
    (hS_wt : ∀ (g : G) {u : B}, u ∈ weightSpace K G B g → S u ∈ weightSpace K G B g)
    (b₀ : A) (b₃ : B) (z : BraidedTensor K G B B) :
    btmulMul (K := K) (G := G)
      (btMapLin LinearMap.id
        (btMapLin ι.toLinearMap LinearMap.id ∘ₗ btSwap (K := K) (G := G) ∘ₗ btMapLin S S)
        ((btAssoc K G A B (BraidedTensor K G B B)).symm.toLinearMap
          (btMapLin LinearMap.id (btAssoc K G B B B).toLinearMap
            (BraidedTensor.btmul b₀ (BraidedTensor.btmul z b₃))))) =
      TensorProduct.lift (LinearMap.mk₂ K
        (fun (y : B) (r : MonoidAlgebra K G) ↦ BraidedTensor.btmul (b₀ * (r • ι (S b₃))) y)
        (fun y₁ y₂ r ↦ BraidedTensor.btmul_add _ y₁ y₂)
        (fun c y r ↦ BraidedTensor.btmul_smul c _ y)
        (fun y r₁ r₂ ↦ by rw [add_smul, mul_add, BraidedTensor.add_btmul])
        (fun c y r ↦ by rw [smul_assoc, mul_smul_comm, BraidedTensor.smul_btmul]))
        (((btmulMul (K := K) (G := G) ∘ₗ btMapLin LinearMap.id S).rTensor (MonoidAlgebra K G))
          (TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K G) z)) := by
  induction z using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ =>
    simp only [BraidedTensor.add_btmul, BraidedTensor.btmul_add, map_add, h₁, h₂]
  | btmul_case b₁ b₂ =>
    rw [← weightDecomposition_sum (R := K) (G := G) b₁,
      ← weightDecomposition_sum (R := K) (G := G) b₂, Finsupp.sum, Finsupp.sum,
      BraidedTensor.sum_btmul_sum, BraidedTensor.sum_btmul, BraidedTensor.btmul_sum]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [BraidedTensor.sum_btmul, BraidedTensor.btmul_sum]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [weightDecomposition_apply, weightDecomposition_apply]
    have hb₁ := weightProj_mem_weightSpace (R := K) (G := G) l b₁
    have hb₂ := weightProj_mem_weightSpace (R := K) (G := G) k b₂
    have hS₂ := hS_wt k hb₂
    rw [LinearEquiv.coe_toLinearMap, btAssoc_symm_btMapLin_btAssoc_gen, btMapLin_btmul,
      LinearMap.id_apply, LinearMap.comp_apply, LinearMap.comp_apply, btMapLin_btmul,
      btSwap_btmul_of_mem_weightSpace hS₂, btMapLin_btmul, LinearMap.id_apply,
      AlgHom.toLinearMap_apply, hι_act, btmulMul_btmul,
      BraidedTensor.btmul_mul_btmul_of_mem_weightSpace hb₁, ← mul_smul,
      MonoidAlgebra.single_mul_single, one_mul,
      mem_weightSpace.mp (BraidedTensor.btmul_mem_weightSpace hb₁ hb₂), LinearMap.rTensor_tmul,
      LinearMap.comp_apply, btMapLin_btmul, btmulMul_btmul, LinearMap.id_apply,
      TensorProduct.lift.tmul, LinearMap.mk₂_apply]

theorem btMapLin_mem_weightSpace {A A' B B' : Type*}
    [AddCommMonoid A] [Module K A] [TauCeti.Comodule K (MonoidAlgebra K G) A]
    [AddCommMonoid A'] [Module K A'] [TauCeti.Comodule K (MonoidAlgebra K G) A']
    [AddCommMonoid B] [Module K B] [TauCeti.Comodule K (MonoidAlgebra K G) B]
    [AddCommMonoid B'] [Module K B'] [TauCeti.Comodule K (MonoidAlgebra K G) B']
    {f : A →ₗ[K] A'} {g : B →ₗ[K] B'}
    (hf : ∀ k {a}, a ∈ weightSpace K G A k → f a ∈ weightSpace K G A' k)
    (hg : ∀ k {b}, b ∈ weightSpace K G B k → g b ∈ weightSpace K G B' k)
    {x : G} {z : BraidedTensor K G A B}
    (hz : z ∈ weightSpace K G (BraidedTensor K G A B) x) :
    btMapLin f g z ∈ weightSpace K G (BraidedTensor K G A' B') x := by
  have hlin : ∀ w : BraidedTensor K G A B,
      TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K G) (btMapLin f g w) =
      ((btMapLin f g).rTensor (MonoidAlgebra K G))
        (TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K G) w) := fun w ↦ by
    induction w using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | btmul_case a b =>
      rw [← weightDecomposition_sum (R := K) (G := G) a,
        ← weightDecomposition_sum (R := K) (G := G) b, Finsupp.sum, Finsupp.sum,
        BraidedTensor.sum_btmul_sum]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [weightDecomposition_apply, weightDecomposition_apply]
      have ha := weightProj_mem_weightSpace (R := K) (G := G) l a
      have hb := weightProj_mem_weightSpace (R := K) (G := G) k b
      rw [btMapLin_btmul,
        mem_weightSpace.mp (BraidedTensor.btmul_mem_weightSpace (hf l ha) (hg k hb)),
        mem_weightSpace.mp (BraidedTensor.btmul_mem_weightSpace ha hb),
        LinearMap.rTensor_tmul, btMapLin_btmul]
  rw [mem_weightSpace, hlin, mem_weightSpace.mp hz, LinearMap.rTensor_tmul]

theorem btmulMul_mem_weightSpace {A : Type*} [Ring A] [Algebra K A]
    [Module (MonoidAlgebra K G) A] [IsScalarTower K (MonoidAlgebra K G) A]
    [TauCeti.Comodule K (MonoidAlgebra K G) A] [YetterDrinfeldModule K G A] [IsYDAlgebra K G A]
    {x : G} {z : BraidedTensor K G A A}
    (hz : z ∈ weightSpace K G (BraidedTensor K G A A) x) :
    btmulMul (K := K) (G := G) z ∈ weightSpace K G A x := by
  have hlin : ∀ w : BraidedTensor K G A A,
      TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K G) (btmulMul (K := K) (G := G) w) =
      ((btmulMul (K := K) (G := G)).rTensor (MonoidAlgebra K G))
        (TauCeti.Comodule.coact (R := K) (C := MonoidAlgebra K G) w) := fun w ↦ by
    induction w using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | btmul_case a b =>
      rw [← weightDecomposition_sum (R := K) (G := G) a,
        ← weightDecomposition_sum (R := K) (G := G) b, Finsupp.sum, Finsupp.sum,
        BraidedTensor.sum_btmul_sum]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [weightDecomposition_apply, weightDecomposition_apply]
      have ha := weightProj_mem_weightSpace (R := K) (G := G) l a
      have hb := weightProj_mem_weightSpace (R := K) (G := G) k b
      rw [btmulMul_btmul, mem_weightSpace.mp (IsYDAlgebra.mul_mem_weightSpace ha hb),
        mem_weightSpace.mp (BraidedTensor.btmul_mem_weightSpace ha hb),
        LinearMap.rTensor_tmul, btmulMul_btmul]
  rw [mem_weightSpace, hlin, mem_weightSpace.mp hz, LinearMap.rTensor_tmul]

omit [Group G] in
theorem sum_weightProj_add {A M : Type*} [AddCommMonoid A] [Module K A]
    [TauCeti.Comodule K (MonoidAlgebra K G) A] [AddCommMonoid M] [Module K M]
    (F : G → A →ₗ[K] M) (a₁ a₂ : A) :
    (∑ k ∈ (weightDecomposition K G A (a₁ + a₂)).support, F k (weightProj K G A k (a₁ + a₂))) =
      (∑ k ∈ (weightDecomposition K G A a₁).support, F k (weightProj K G A k a₁)) +
        ∑ k ∈ (weightDecomposition K G A a₂).support, F k (weightProj K G A k a₂) := by
  classical
  let s := (weightDecomposition K G A a₁).support ∪ (weightDecomposition K G A a₂).support
  have hsub : ∀ x : A, (weightDecomposition K G A x).support ⊆ s →
      ∑ k ∈ (weightDecomposition K G A x).support, F k (weightProj K G A k x) =
      ∑ k ∈ s, F k (weightProj K G A k x) := fun x hxs ↦
    Finset.sum_subset hxs fun k _ hkx ↦ by
      have h0 : weightProj K G A k x = 0 := by
        rw [← weightDecomposition_apply]; exact Finsupp.notMem_support_iff.mp hkx
      rw [h0, map_zero]
  have h12 : (weightDecomposition K G A (a₁ + a₂)).support ⊆ s := by
    rw [map_add]; exact Finsupp.support_add
  rw [hsub (a₁ + a₂) h12, hsub a₁ Finset.subset_union_left, hsub a₂ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_add, map_add]

omit [Group G] in
theorem sum_weightProj_smul {A M : Type*} [AddCommMonoid A] [Module K A]
    [TauCeti.Comodule K (MonoidAlgebra K G) A] [AddCommMonoid M] [Module K M]
    (F : G → A →ₗ[K] M) (c : K) (a : A) :
    (∑ k ∈ (weightDecomposition K G A (c • a)).support, F k (weightProj K G A k (c • a))) =
      c • ∑ k ∈ (weightDecomposition K G A a).support, F k (weightProj K G A k a) := by
  classical
  have hsub : (weightDecomposition K G A (c • a)).support ⊆
      (weightDecomposition K G A a).support := by
    rw [map_smul]; exact Finsupp.support_smul
  rw [Finset.sum_subset hsub (fun k _ hkx ↦ by
    have h0 : weightProj K G A k (c • a) = 0 := by
      rw [← weightDecomposition_apply]; exact Finsupp.notMem_support_iff.mp hkx
    rw [h0, map_zero]), Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, map_smul]

end AbstractBraidedHelpers

/-! ### 2. Projection, Section, Right Coaction, Coinvariants, and Radford Decomposition -/

section RadfordCoinvariants

variable {K G M₁ M₂ : Type*} [Field K] [Group G]
variable [AddCommGroup M₁] [Module K M₁] [Module (MonoidAlgebra K G) M₁]
variable [IsScalarTower K (MonoidAlgebra K G) M₁] [TauCeti.Comodule K (MonoidAlgebra K G) M₁]
variable [YetterDrinfeldModule K G M₁]
variable [AddCommGroup M₂] [Module K M₂] [Module (MonoidAlgebra K G) M₂]
variable [IsScalarTower K (MonoidAlgebra K G) M₂] [TauCeti.Comodule K (MonoidAlgebra K G) M₂]
variable [YetterDrinfeldModule K G M₂]

variable (K G M₁ M₂) in
/-- Canonical Hopf inclusion `ι₁ : ℬ(M₁) →ₐ[K] ℬ(M₁ × M₂)`. -/
noncomputable def ydInlAlg :
    YDNicholsAlgebra K G M₁ →ₐ[K] YDNicholsAlgebra K G (M₁ × M₂) :=
  ydNicholsMap (LinearMap.inl K M₁ M₂)
    (fun _ _ ↦ by simp [Prod.smul_mk])
    (fun _ _ hx ↦ mem_weightSpace_prod_iff.mpr ⟨hx, Submodule.zero_mem _⟩)

variable (K G M₁ M₂) in
/-- Canonical Hopf projection `π₁ : ℬ(M₁ × M₂) →ₐ[K] ℬ(M₁)`. -/
noncomputable def ydFstAlg :
    YDNicholsAlgebra K G (M₁ × M₂) →ₐ[K] YDNicholsAlgebra K G M₁ :=
  ydNicholsMap (LinearMap.fst K M₁ M₂)
    (fun _ _ ↦ rfl)
    (fun _ _ hv ↦ (mem_weightSpace_prod_iff.mp hv).1)

@[simp] theorem ydInlAlg_ι (x : M₁) :
    ydInlAlg K G M₁ M₂ (ydι K G M₁ x) = ydι K G (M₁ × M₂) (x, 0) :=
  ydNicholsMap_ι _ _ _ x

@[simp] theorem ydFstAlg_ι (v : M₁ × M₂) :
    ydFstAlg K G M₁ M₂ (ydι K G (M₁ × M₂) v) = ydι K G M₁ v.1 :=
  ydNicholsMap_ι _ _ _ v

theorem ydFstAlg_comp_ydInlAlg :
    (ydFstAlg K G M₁ M₂).comp (ydInlAlg K G M₁ M₂) = AlgHom.id K (YDNicholsAlgebra K G M₁) := by
  apply yd_algHom_ext_ι
  intro x
  simp

@[simp] theorem ydFstAlg_ydInlAlg (u : YDNicholsAlgebra K G M₁) :
    ydFstAlg K G M₁ M₂ (ydInlAlg K G M₁ M₂ u) = u :=
  AlgHom.congr_fun (ydFstAlg_comp_ydInlAlg (K := K) (G := G) (M₁ := M₁) (M₂ := M₂)) u

theorem ydInlAlg_injective : Function.Injective (ydInlAlg K G M₁ M₂) :=
  Function.LeftInverse.injective (ydFstAlg_ydInlAlg (K := K) (G := G) (M₁ := M₁) (M₂ := M₂))

theorem ydInlAlg_single_one_smul (g : G) (u : YDNicholsAlgebra K G M₁) :
    ydInlAlg K G M₁ M₂ (MonoidAlgebra.single g (1 : K) • u) =
      MonoidAlgebra.single g (1 : K) • ydInlAlg K G M₁ M₂ u :=
  ydNicholsMap_single_one_smul _ _ _ g u

theorem ydFstAlg_single_one_smul (g : G) (b : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydFstAlg K G M₁ M₂ (MonoidAlgebra.single g (1 : K) • b) =
      MonoidAlgebra.single g (1 : K) • ydFstAlg K G M₁ M₂ b :=
  ydNicholsMap_single_one_smul _ _ _ g b

theorem ydInlAlg_mem_weightSpace {g : G} {u : YDNicholsAlgebra K G M₁}
    (hu : u ∈ weightSpace K G (YDNicholsAlgebra K G M₁) g) :
    ydInlAlg K G M₁ M₂ u ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) g :=
  ydNicholsMap_mem_weightSpace _ _ _ g hu

theorem ydFstAlg_mem_weightSpace {g : G} {b : YDNicholsAlgebra K G (M₁ × M₂)}
    (hb : b ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) g) :
    ydFstAlg K G M₁ M₂ b ∈ weightSpace K G (YDNicholsAlgebra K G M₁) g :=
  ydNicholsMap_mem_weightSpace _ _ _ g hb

@[simp] theorem ydCounit_ydInlAlg (u : YDNicholsAlgebra K G M₁) :
    ydCounit K G (M₁ × M₂) (ydInlAlg K G M₁ M₂ u) = ydCounit K G M₁ u :=
  ydCounit_ydNicholsMap _ _ _ u

@[simp] theorem ydCounit_ydFstAlg (b : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydCounit K G M₁ (ydFstAlg K G M₁ M₂ b) = ydCounit K G (M₁ × M₂) b :=
  ydCounit_ydNicholsMap _ _ _ b

theorem ydComul_ydInlAlg (u : YDNicholsAlgebra K G M₁) :
    ydComul K G (M₁ × M₂) (ydInlAlg K G M₁ M₂ u) =
      btMapLin (ydInlAlg K G M₁ M₂).toLinearMap (ydInlAlg K G M₁ M₂).toLinearMap
        (ydComul K G M₁ u) := by
  have h := (AlgHom.congr_fun (ydComul_ydNicholsMap (K := K) (G := G)
    (LinearMap.inl K M₁ M₂) (fun _ _ ↦ by simp [Prod.smul_mk, smul_zero])
    (fun _ _ hv ↦ mem_weightSpace_prod_iff.mpr ⟨hv, Submodule.zero_mem _⟩)) u).symm
  rw [AlgHom.comp_apply, AlgHom.comp_apply] at h
  dsimp only [ydInlAlg]
  rw [h]
  induction ydComul K G M₁ u using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | btmul_case a c => rw [BraidedTensor.map_btmul, btMapLin_btmul]; rfl

theorem ydComul_ydFstAlg (b : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydComul K G M₁ (ydFstAlg K G M₁ M₂ b) =
      btMapLin (ydFstAlg K G M₁ M₂).toLinearMap (ydFstAlg K G M₁ M₂).toLinearMap
        (ydComul K G (M₁ × M₂) b) := by
  have h := (AlgHom.congr_fun (ydComul_ydNicholsMap (K := K) (G := G)
    (LinearMap.fst K M₁ M₂) (fun _ _ ↦ rfl)
    (fun _ _ hv ↦ (mem_weightSpace_prod_iff.mp hv).1)) b).symm
  rw [AlgHom.comp_apply, AlgHom.comp_apply] at h
  dsimp only [ydFstAlg]
  rw [h]
  induction ydComul K G (M₁ × M₂) b using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | btmul_case a c => rw [BraidedTensor.map_btmul, btMapLin_btmul]; rfl

theorem ydAntipode_ydInlAlg (u : YDNicholsAlgebra K G M₁) :
    ydAntipode K G (M₁ × M₂) (ydInlAlg K G M₁ M₂ u) =
      ydInlAlg K G M₁ M₂ (ydAntipode K G M₁ u) :=
  (ydAntipode_ydNicholsMap _ _ _ u).symm

theorem ydAntipode_ydFstAlg (b : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydAntipode K G M₁ (ydFstAlg K G M₁ M₂ b) =
      ydFstAlg K G M₁ M₂ (ydAntipode K G (M₁ × M₂) b) :=
  (ydAntipode_ydNicholsMap _ _ _ b).symm

/-- Simultaneous bidegree compatibility of `ydFstAlg` and `ydInlAlg`. -/
private theorem ydFstAlg_bideg_compat (b : YDNicholsAlgebra K G (M₁ × M₂)) :
    ∀ p q : ℕ,
      (q ≠ 0 → ydFstAlg K G M₁ M₂ (ydBidegProj K G M₁ M₂ p q b) = 0) ∧
      ydInlAlg K G M₁ M₂ (ydFstAlg K G M₁ M₂ (ydBidegProj K G M₁ M₂ p 0 b)) =
        ydBidegProj K G M₁ M₂ p 0 b ∧
      ydFstAlg K G M₁ M₂ (ydBidegProj K G M₁ M₂ p 0 b) ∈ ydDegSpace K G M₁ p := by
  let P (x : YDNicholsAlgebra K G (M₁ × M₂)) : Prop :=
    ∀ p q : ℕ,
      (q ≠ 0 → ydFstAlg K G M₁ M₂ (ydBidegProj K G M₁ M₂ p q x) = 0) ∧
      ydInlAlg K G M₁ M₂ (ydFstAlg K G M₁ M₂ (ydBidegProj K G M₁ M₂ p 0 x)) =
        ydBidegProj K G M₁ M₂ p 0 x ∧
      ydFstAlg K G M₁ M₂ (ydBidegProj K G M₁ M₂ p 0 x) ∈ ydDegSpace K G M₁ p
  let T : Subalgebra K (YDNicholsAlgebra K G (M₁ × M₂)) :=
    { carrier := {x | P x}
      mul_mem' := fun {x y} hx hy p q ↦ by
        obtain ⟨sx, _, hxs⟩ := exists_finset_sum_ydBidegProj x
        obtain ⟨sy, _, hys⟩ := exists_finset_sum_ydBidegProj y
        have hxy : x * y = ∑ pq₁ ∈ sx, ∑ pq₂ ∈ sy,
            ydBidegProj K G M₁ M₂ pq₁.1 pq₁.2 x * ydBidegProj K G M₁ M₂ pq₂.1 pq₂.2 y := by
          conv_lhs => rw [hxs, yd_sum_mul]
          refine Finset.sum_congr rfl fun pq₁ _ ↦ ?_
          conv_lhs => rw [hys, yd_mul_sum]
        have hproj : ∀ p' q' : ℕ, ydBidegProj K G M₁ M₂ p' q' (x * y) =
            ∑ pq₁ ∈ sx, ∑ pq₂ ∈ sy, ydBidegProj K G M₁ M₂ p' q'
              (ydBidegProj K G M₁ M₂ pq₁.1 pq₁.2 x * ydBidegProj K G M₁ M₂ pq₂.1 pq₂.2 y) := by
          intro p' q'; rw [hxy, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ map_sum _ _ _
        refine ⟨fun hq ↦ ?_, ?_, ?_⟩
        · rw [hproj p q, map_sum]
          refine Finset.sum_eq_zero fun pq₁ _ ↦ ?_
          rw [map_sum]
          refine Finset.sum_eq_zero fun pq₂ _ ↦ ?_
          have hmem := mul_mem_ydBidegSpace (ydBidegProj_mem pq₁.1 pq₁.2 x)
            (ydBidegProj_mem pq₂.1 pq₂.2 y)
          by_cases hdeg : (pq₁.1 + pq₂.1, pq₁.2 + pq₂.2) = (p, q)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hdeg
            rw [ydBidegProj_of_mem hmem, map_mul]
            have hqsum : pq₁.2 + pq₂.2 = pq₁.2 + pq₂.2 := rfl
            by_cases h1 : pq₁.2 ≠ 0
            · rw [(hx pq₁.1 pq₁.2).1 h1, zero_mul]
            · have h2 : pq₂.2 ≠ 0 := by omega
              rw [(hy pq₂.1 pq₂.2).1 h2, mul_zero]
          · rw [ydBidegProj_of_mem_of_ne (Ne.symm hdeg) hmem, map_zero]
        · rw [hproj p 0, map_sum, map_sum]
          refine Finset.sum_congr rfl fun pq₁ _ ↦ ?_
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun pq₂ _ ↦ ?_
          have hmem := mul_mem_ydBidegSpace (ydBidegProj_mem pq₁.1 pq₁.2 x)
            (ydBidegProj_mem pq₂.1 pq₂.2 y)
          by_cases hdeg : (pq₁.1 + pq₂.1, pq₁.2 + pq₂.2) = (p, 0)
          · obtain ⟨rfl, hqsum⟩ := Prod.mk.inj hdeg
            have hq1 : pq₁.2 = 0 := by omega
            have hq2 : pq₂.2 = 0 := by omega
            rw [← hqsum, ydBidegProj_of_mem hmem, map_mul, map_mul, hq1, hq2,
              (hx pq₁.1 0).2.1, (hy pq₂.1 0).2.1]
          · rw [ydBidegProj_of_mem_of_ne (Ne.symm hdeg) hmem, map_zero, map_zero]
        · rw [hproj p 0, map_sum]
          refine Submodule.sum_mem _ fun pq₁ _ ↦ ?_
          rw [map_sum]
          refine Submodule.sum_mem _ fun pq₂ _ ↦ ?_
          have hmem := mul_mem_ydBidegSpace (ydBidegProj_mem pq₁.1 pq₁.2 x)
            (ydBidegProj_mem pq₂.1 pq₂.2 y)
          by_cases hdeg : (pq₁.1 + pq₂.1, pq₁.2 + pq₂.2) = (p, 0)
          · obtain ⟨rfl, hqsum⟩ := Prod.mk.inj hdeg
            have hq1 : pq₁.2 = 0 := by omega
            have hq2 : pq₂.2 = 0 := by omega
            rw [← hqsum, ydBidegProj_of_mem hmem, map_mul, hq1, hq2]
            exact mul_mem_ydDegSpace (hx pq₁.1 0).2.2 (hy pq₂.1 0).2.2
          · rw [ydBidegProj_of_mem_of_ne (Ne.symm hdeg) hmem, map_zero]
            exact Submodule.zero_mem _
      one_mem' := fun p q ↦ by
        have h1 : (1 : YDNicholsAlgebra K G (M₁ × M₂)) ∈ ydBidegSpace K G M₁ M₂ 0 0 :=
          one_mem_ydBidegSpace
        refine ⟨fun hq ↦ ?_, ?_, ?_⟩
        · rw [ydBidegProj_of_mem_of_ne (fun h ↦ hq (congrArg Prod.snd h)) h1, map_zero]
        · by_cases hp : p = 0
          · subst hp; rw [ydBidegProj_of_mem h1, map_one, map_one]
          · rw [ydBidegProj_of_mem_of_ne (fun h ↦ hp (congrArg Prod.fst h)) h1, map_zero, map_zero]
        · by_cases hp : p = 0
          · subst hp; rw [ydBidegProj_of_mem h1, map_one]; exact one_mem_ydDegSpace
          · rw [ydBidegProj_of_mem_of_ne (fun h ↦ hp (congrArg Prod.fst h)) h1, map_zero]
            exact Submodule.zero_mem _
      add_mem' := fun {x y} hx hy p q ↦
        ⟨fun hq ↦ by rw [map_add, map_add, (hx p q).1 hq, (hy p q).1 hq, add_zero],
         by rw [map_add, map_add, map_add, (hx p 0).2.1, (hy p 0).2.1],
         by rw [map_add, map_add]; exact Submodule.add_mem _ (hx p 0).2.2 (hy p 0).2.2⟩
      zero_mem' := fun p q ↦ ⟨fun _ ↦ by simp, by simp, by simp⟩
      algebraMap_mem' := fun c p q ↦ by
        have hc : algebraMap K (YDNicholsAlgebra K G (M₁ × M₂)) c ∈ ydBidegSpace K G M₁ M₂ 0 0 := by
          rw [Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ c one_mem_ydBidegSpace
        refine ⟨fun hq ↦ ?_, ?_, ?_⟩
        · rw [ydBidegProj_of_mem_of_ne (fun h ↦ hq (congrArg Prod.snd h)) hc, map_zero]
        · by_cases hp : p = 0
          · subst hp; rw [ydBidegProj_of_mem hc, AlgHom.commutes, AlgHom.commutes]
          · rw [ydBidegProj_of_mem_of_ne (fun h ↦ hp (congrArg Prod.fst h)) hc, map_zero, map_zero]
        · by_cases hp : p = 0
          · subst hp; rw [ydBidegProj_of_mem hc, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
            exact Submodule.smul_mem _ c one_mem_ydDegSpace
          · rw [ydBidegProj_of_mem_of_ne (fun h ↦ hp (congrArg Prod.fst h)) hc, map_zero]
            exact Submodule.zero_mem _ }
  have hgen : ∀ v : M₁ × M₂, ydι K G (M₁ × M₂) v ∈ T := fun v ↦ by
    have hsplit : v = (v.1, (0 : M₂)) + ((0 : M₁), v.2) := by ext <;> simp
    rw [hsplit, map_add]
    refine T.add_mem ?_ ?_
    · intro p q
      have h1 := ydι_inl_mem_ydBidegSpace (K := K) (G := G) (M₂ := M₂) v.1
      refine ⟨fun hq ↦ ?_, ?_, ?_⟩
      · rw [ydBidegProj_of_mem_of_ne (fun h ↦ hq (congrArg Prod.snd h)) h1, map_zero]
      · by_cases hp : p = 1
        · subst hp; rw [ydBidegProj_of_mem h1, ydFstAlg_ι, ydInlAlg_ι]
        · rw [ydBidegProj_of_mem_of_ne (fun h ↦ hp (congrArg Prod.fst h)) h1, map_zero, map_zero]
      · by_cases hp : p = 1
        · subst hp; rw [ydBidegProj_of_mem h1, ydFstAlg_ι]; exact ydι_mem_ydDegSpace v.1
        · rw [ydBidegProj_of_mem_of_ne (fun h ↦ hp (congrArg Prod.fst h)) h1, map_zero]
          exact Submodule.zero_mem _
    · intro p q
      have h2 := ydι_inr_mem_ydBidegSpace (K := K) (G := G) (M₁ := M₁) v.2
      refine ⟨fun _ ↦ ?_, ?_, ?_⟩
      · by_cases hpq : (p, q) = (0, 1)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq
          rw [ydBidegProj_of_mem h2, ydFstAlg_ι, map_zero]
        · rw [ydBidegProj_of_mem_of_ne hpq h2, map_zero]
      · rw [ydBidegProj_of_mem_of_ne (fun h ↦ by cases congrArg Prod.snd h) h2, map_zero, map_zero]
      · rw [ydBidegProj_of_mem_of_ne (fun h ↦ by cases congrArg Prod.snd h) h2, map_zero]
        exact Submodule.zero_mem _
  obtain ⟨u, rfl⟩ := ydMk_surjective b
  induction u using TensorAlgebra.induction with
  | algebraMap c =>
    rw [AlgHom.commutes]
    exact T.algebraMap_mem c
  | ι v =>
    rw [ydMk_ι]
    exact hgen v
  | mul a b ha hb =>
    rw [map_mul]
    exact T.mul_mem ha hb
  | add a b ha hb =>
    rw [map_add]
    exact T.add_mem ha hb

theorem ydFstAlg_eq_zero_of_mem_ydBidegSpace {p q : ℕ} (hq : q ≠ 0)
    {b : YDNicholsAlgebra K G (M₁ × M₂)} (hb : b ∈ ydBidegSpace K G M₁ M₂ p q) :
    ydFstAlg K G M₁ M₂ b = 0 := by
  rw [← ydBidegProj_of_mem hb]
  exact (ydFstAlg_bideg_compat b p q).1 hq

theorem ydInlAlg_ydFstAlg_of_mem_ydBidegSpace_zero {p : ℕ}
    {b : YDNicholsAlgebra K G (M₁ × M₂)} (hb : b ∈ ydBidegSpace K G M₁ M₂ p 0) :
    ydInlAlg K G M₁ M₂ (ydFstAlg K G M₁ M₂ b) = b := by
  rw [← ydBidegProj_of_mem hb]
  exact (ydFstAlg_bideg_compat b p 0).2.1

theorem ydFstAlg_mem_ydDegSpace {p q : ℕ} {b : YDNicholsAlgebra K G (M₁ × M₂)}
    (hb : b ∈ ydBidegSpace K G M₁ M₂ p q) :
    ydFstAlg K G M₁ M₂ b ∈ ydDegSpace K G M₁ p := by
  by_cases hq : q = 0
  · subst hq
    rw [← ydBidegProj_of_mem hb]
    exact (ydFstAlg_bideg_compat b p 0).2.2
  · rw [ydFstAlg_eq_zero_of_mem_ydBidegSpace hq hb]
    exact Submodule.zero_mem _

theorem ydInlAlg_mem_ydBidegSpace {p : ℕ} {u : YDNicholsAlgebra K G M₁}
    (hu : u ∈ ydDegSpace K G M₁ p) :
    ydInlAlg K G M₁ M₂ u ∈ ydBidegSpace K G M₁ M₂ p 0 := by
  let S : Subalgebra K (YDNicholsAlgebra K G M₁) :=
    { carrier := {x | ∀ n : ℕ,
        ydInlAlg K G M₁ M₂ (ydDegProj K G M₁ n x) ∈ ydBidegSpace K G M₁ M₂ n 0}
      mul_mem' := fun {x y} hx hy n ↦ by
        obtain ⟨sx, _, hxs⟩ := exists_finset_sum_ydDegProj x
        obtain ⟨sy, _, hys⟩ := exists_finset_sum_ydDegProj y
        have hxy : x * y = ∑ i ∈ sx, ∑ j ∈ sy, ydDegProj K G M₁ i x * ydDegProj K G M₁ j y := by
          conv_lhs => rw [hxs, yd_sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          conv_lhs => rw [hys, yd_mul_sum]
        rw [hxy, map_sum, map_sum]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [map_sum, map_sum]
        refine Submodule.sum_mem _ fun j _ ↦ ?_
        have hmem := mul_mem_ydDegSpace
          (ydDegProj_mem_ydDegSpace i x) (ydDegProj_mem_ydDegSpace j y)
        by_cases hij : i + j = n
        · rw [← hij, ydDegProj_of_mem hmem, map_mul]
          simpa using mul_mem_ydBidegSpace (hx i) (hy j)
        · rw [ydDegProj_of_mem_of_ne (Ne.symm hij) hmem, map_zero]
          exact Submodule.zero_mem _
      one_mem' := fun n ↦ by
        by_cases hn : n = 0
        · subst hn; rw [ydDegProj_of_mem one_mem_ydDegSpace, map_one]; exact one_mem_ydBidegSpace
        · rw [ydDegProj_of_mem_of_ne hn one_mem_ydDegSpace, map_zero]; exact Submodule.zero_mem _
      add_mem' := fun {x y} hx hy n ↦ by
        rw [map_add, map_add]; exact Submodule.add_mem _ (hx n) (hy n)
      zero_mem' := fun n ↦ by simp
      algebraMap_mem' := fun c n ↦ by
        have hc : algebraMap K (YDNicholsAlgebra K G M₁) c ∈ ydDegSpace K G M₁ 0 := by
          rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ c one_mem_ydDegSpace
        by_cases hn : n = 0
        · subst hn; rw [ydDegProj_of_mem hc, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ c one_mem_ydBidegSpace
        · rw [ydDegProj_of_mem_of_ne hn hc, map_zero]; exact Submodule.zero_mem _ }
  have hgen : ∀ x : M₁, ydι K G M₁ x ∈ S := fun x n ↦ by
    by_cases hn : n = 1
    · subst hn; rw [ydDegProj_of_mem (ydι_mem_ydDegSpace x), ydInlAlg_ι]
      exact ydι_inl_mem_ydBidegSpace x
    · rw [ydDegProj_of_mem_of_ne hn (ydι_mem_ydDegSpace x), map_zero]; exact Submodule.zero_mem _
  have hall : ∀ x : YDNicholsAlgebra K G M₁, x ∈ S := fun x ↦ by
    obtain ⟨w, rfl⟩ := ydMk_surjective x
    induction w using TensorAlgebra.induction with
    | algebraMap c => rw [AlgHom.commutes]; exact S.algebraMap_mem c
    | ι v => rw [ydMk_ι]; exact hgen v
    | mul a b ha hb => rw [map_mul]; exact S.mul_mem ha hb
    | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
  rw [← ydDegProj_of_mem hu]
  exact hall u p

/-! ### 3. Right `B₁`-Coaction, Coinvariants, and Radford Projection -/

variable (K G M₁ M₂) in
/-- Right `B₁`-coaction `ρ₁ = (id ⊗ π₁) ∘ Δ : ℬ(M₁ × M₂) →ₐ[K] ℬ(M₁ × M₂) ⊗_c ℬ(M₁)`. -/
noncomputable def ydRightCoact :
    YDNicholsAlgebra K G (M₁ × M₂) →ₐ[K]
      BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G M₁) :=
  (BraidedTensor.map (AlgHom.id K _) (ydFstAlg K G M₁ M₂)
    (fun _ _ ↦ by simp) (fun _ _ hb ↦ ydFstAlg_mem_weightSpace hb)).comp (ydComul K G (M₁ × M₂))

theorem ydRightCoact_apply (b : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydRightCoact K G M₁ M₂ b =
      btMapLin LinearMap.id (ydFstAlg K G M₁ M₂).toLinearMap (ydComul K G (M₁ × M₂) b) := by
  dsimp only [ydRightCoact]
  rw [AlgHom.comp_apply]
  induction ydComul K G (M₁ × M₂) b using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | btmul_case a c =>
    rw [BraidedTensor.map_btmul, AlgHom.id_apply, btMapLin_btmul, LinearMap.id_apply,
      AlgHom.toLinearMap_apply]

@[simp] theorem ydRightCoact_ι_inl (x : M₁) :
    ydRightCoact K G M₁ M₂ (ydι K G (M₁ × M₂) (x, 0)) =
      BraidedTensor.btmul (ydι K G (M₁ × M₂) (x, 0)) 1 +
        BraidedTensor.btmul 1 (ydι K G M₁ x) := by
  rw [ydRightCoact_apply, ydComul_ι, map_add, btMapLin_btmul, btMapLin_btmul, LinearMap.id_apply,
    LinearMap.id_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_one, ydFstAlg_ι]

@[simp] theorem ydRightCoact_ι_inr (y : M₂) :
    ydRightCoact K G M₁ M₂ (ydι K G (M₁ × M₂) (0, y)) =
      BraidedTensor.btmul (ydι K G (M₁ × M₂) (0, y)) 1 := by
  rw [ydRightCoact_apply, ydComul_ι, map_add, btMapLin_btmul, btMapLin_btmul, LinearMap.id_apply,
    LinearMap.id_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_one, ydFstAlg_ι,
    map_zero, BraidedTensor.btmul_zero, add_zero]

theorem ydRightCoact_ydInlAlg (u : YDNicholsAlgebra K G M₁) :
    ydRightCoact K G M₁ M₂ (ydInlAlg K G M₁ M₂ u) =
      btMapLin (ydInlAlg K G M₁ M₂).toLinearMap LinearMap.id (ydComul K G M₁ u) := by
  rw [ydRightCoact_apply, ydComul_ydInlAlg]
  induction ydComul K G M₁ u using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | btmul_case a c => simp [ydFstAlg_ydInlAlg]

theorem ydRightCoact_single_one_smul (g : G) (b : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydRightCoact K G M₁ M₂ (MonoidAlgebra.single g (1 : K) • b) =
      MonoidAlgebra.single g (1 : K) • ydRightCoact K G M₁ M₂ b := by
  rw [ydRightCoact_apply, ydRightCoact_apply, ydComul_single_one_smul]
  induction ydComul K G (M₁ × M₂) b using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
  | btmul_case a c =>
    rw [BraidedTensor.single_one_smul_btmul, btMapLin_btmul, btMapLin_btmul,
      BraidedTensor.single_one_smul_btmul, LinearMap.id_apply, LinearMap.id_apply,
      AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, ydFstAlg_single_one_smul]

theorem ydRightCoact_mem_weightSpace {g : G} {b : YDNicholsAlgebra K G (M₁ × M₂)}
    (hb : b ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) g) :
    ydRightCoact K G M₁ M₂ b ∈
      weightSpace K G (BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
        (YDNicholsAlgebra K G M₁)) g := by
  rw [ydRightCoact_apply]
  exact btMapLin_mem_weightSpace (fun _ _ ha ↦ ha) (fun _ _ hc ↦ ydFstAlg_mem_weightSpace hc)
    (ydComul_mem_weightSpace hb)

theorem counitRight_ydRightCoact (b : YDNicholsAlgebra K G (M₁ × M₂)) :
    BraidedTensor.counitRight (ydCounit K G M₁)
      (fun _ _ hg hb ↦ ydCounit_eq_zero_of_mem_weightSpace hg hb)
      (ydRightCoact K G M₁ M₂ b) = b := by
  rw [ydRightCoact_apply]
  have hstep : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
        (YDNicholsAlgebra K G (M₁ × M₂)),
      BraidedTensor.counitRight (ydCounit K G M₁)
      (fun _ _ hg hb ↦ ydCounit_eq_zero_of_mem_weightSpace hg hb)
        (btMapLin LinearMap.id (ydFstAlg K G M₁ M₂).toLinearMap z) =
      BraidedTensor.counitRight (ydCounit K G (M₁ × M₂))
        (fun _ _ hg hb ↦ ydCounit_eq_zero_of_mem_weightSpace hg hb) z := fun z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | btmul_case a c => simp [ydCounit_ydFstAlg]
  rw [hstep, counitRight_ydComul]

theorem btAssoc_btMapLin_ydRightCoact (b : YDNicholsAlgebra K G (M₁ × M₂)) :
    btAssoc K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G M₁)
        (YDNicholsAlgebra K G M₁)
      (btMapLin (ydRightCoact K G M₁ M₂).toLinearMap LinearMap.id (ydRightCoact K G M₁ M₂ b)) =
      btMapLin LinearMap.id (ydComul K G M₁).toLinearMap (ydRightCoact K G M₁ M₂ b) := by
  have hL : btAssoc K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G M₁)
        (YDNicholsAlgebra K G M₁)
      (btMapLin (ydRightCoact K G M₁ M₂).toLinearMap LinearMap.id (ydRightCoact K G M₁ M₂ b)) =
      btMapLin LinearMap.id
        (btMapLin (ydFstAlg K G M₁ M₂).toLinearMap (ydFstAlg K G M₁ M₂).toLinearMap)
        (btAssoc K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂))
          (YDNicholsAlgebra K G (M₁ × M₂))
          (btMapLin (ydComul K G (M₁ × M₂)).toLinearMap LinearMap.id
            (ydComul K G (M₁ × M₂) b))) := by
    rw [ydRightCoact_apply]
    have hstep : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
          (YDNicholsAlgebra K G (M₁ × M₂)),
        btAssoc K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G M₁)
            (YDNicholsAlgebra K G M₁)
          (btMapLin (ydRightCoact K G M₁ M₂).toLinearMap LinearMap.id
            (btMapLin LinearMap.id (ydFstAlg K G M₁ M₂).toLinearMap z)) =
        btMapLin LinearMap.id
          (btMapLin (ydFstAlg K G M₁ M₂).toLinearMap (ydFstAlg K G M₁ M₂).toLinearMap)
          (btAssoc K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G (M₁ × M₂))
            (YDNicholsAlgebra K G (M₁ × M₂))
            (btMapLin (ydComul K G (M₁ × M₂)).toLinearMap LinearMap.id z)) := fun z ↦ by
      induction z using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      | btmul_case a c =>
        simp only [btMapLin_btmul, LinearMap.id_apply, AlgHom.toLinearMap_apply, ydRightCoact_apply]
        induction ydComul K G (M₁ × M₂) a using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ =>
          simp only [BraidedTensor.add_btmul, map_add, h₁, h₂]
        | btmul_case a₁ a₂ => simp
    exact hstep (ydComul K G (M₁ × M₂) b)
  rw [hL, btAssoc_btMapLin_ydComul, ydRightCoact_apply]
  have hR : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
        (YDNicholsAlgebra K G (M₁ × M₂)),
      btMapLin LinearMap.id
        (btMapLin (ydFstAlg K G M₁ M₂).toLinearMap (ydFstAlg K G M₁ M₂).toLinearMap)
        (btMapLin LinearMap.id (ydComul K G (M₁ × M₂)).toLinearMap z) =
      btMapLin LinearMap.id (ydComul K G M₁).toLinearMap
        (btMapLin LinearMap.id (ydFstAlg K G M₁ M₂).toLinearMap z) := fun z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | btmul_case a c =>
      simp only [btMapLin_btmul, LinearMap.id_apply, AlgHom.toLinearMap_apply, ydComul_ydFstAlg]
  exact hR (ydComul K G (M₁ × M₂) b)

theorem ydRightCoact_bidegSpace_sum {p q : ℕ} {b : YDNicholsAlgebra K G (M₁ × M₂)}
    (hb : b ∈ ydBidegSpace K G M₁ M₂ p q) :
    ydRightCoact K G M₁ M₂ b =
      ∑ p₁ ∈ Finset.range (p + 1),
        btMapLin (ydBidegProj K G M₁ M₂ p₁ q) (ydDegProj K G M₁ (p - p₁))
          (ydRightCoact K G M₁ M₂ b) := by
  have h1 : ydRightCoact K G M₁ M₂ b =
      ∑ p₁ ∈ Finset.range (p + 1),
        btMapLin LinearMap.id (ydFstAlg K G M₁ M₂).toLinearMap
          (bidegComp K G M₁ M₂ p₁ q (p - p₁) 0 (ydComul K G (M₁ × M₂) b)) := by
    rw [ydRightCoact_apply]
    conv_lhs => rw [ydComul_bidegSpace_sum hb, map_sum]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [map_sum, Finset.sum_eq_single q]
    · rw [Nat.sub_self]
    · intro q₁ hq₁ hne
      have hq2 : q - q₁ ≠ 0 := by have := Finset.mem_range.mp hq₁; omega
      have hzero : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
            (YDNicholsAlgebra K G (M₁ × M₂)),
          btMapLin LinearMap.id (ydFstAlg K G M₁ M₂).toLinearMap
            (bidegComp K G M₁ M₂ p₁ q₁ (p - p₁) (q - q₁) z) = 0 := fun z ↦ by
        induction z using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
        | btmul_case a c =>
          rw [bidegComp_btmul, btMapLin_btmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
            ydFstAlg_eq_zero_of_mem_ydBidegSpace hq2 (ydBidegProj_mem _ _ c),
            BraidedTensor.btmul_zero]
      exact hzero _
    · intro hq; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self q)) hq
  have hproj : ∀ p₁ ∈ Finset.range (p + 1),
      btMapLin (ydBidegProj K G M₁ M₂ p₁ q) (ydDegProj K G M₁ (p - p₁))
        (ydRightCoact K G M₁ M₂ b) =
      btMapLin LinearMap.id (ydFstAlg K G M₁ M₂).toLinearMap
        (bidegComp K G M₁ M₂ p₁ q (p - p₁) 0 (ydComul K G (M₁ × M₂) b)) := by
    intro p₁ hp₁
    rw [h1, map_sum, Finset.sum_eq_single p₁]
    · have hstep : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
            (YDNicholsAlgebra K G (M₁ × M₂)),
          btMapLin (ydBidegProj K G M₁ M₂ p₁ q) (ydDegProj K G M₁ (p - p₁))
            (btMapLin LinearMap.id (ydFstAlg K G M₁ M₂).toLinearMap
              (bidegComp K G M₁ M₂ p₁ q (p - p₁) 0 z)) =
          btMapLin LinearMap.id (ydFstAlg K G M₁ M₂).toLinearMap
            (bidegComp K G M₁ M₂ p₁ q (p - p₁) 0 z) := fun z ↦ by
        induction z using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
        | btmul_case a c =>
          simp only [bidegComp_btmul, btMapLin_btmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
            ydBidegProj_of_mem (ydBidegProj_mem p₁ q a),
            ydDegProj_of_mem (ydFstAlg_mem_ydDegSpace (ydBidegProj_mem (p - p₁) 0 c))]
      exact hstep _
    · intro p₂ _ hne
      have hzero : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
            (YDNicholsAlgebra K G (M₁ × M₂)),
          btMapLin (ydBidegProj K G M₁ M₂ p₁ q) (ydDegProj K G M₁ (p - p₁))
            (btMapLin LinearMap.id (ydFstAlg K G M₁ M₂).toLinearMap
              (bidegComp K G M₁ M₂ p₂ q (p - p₂) 0 z)) = 0 := fun z ↦ by
        induction z using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
        | btmul_case a c =>
          rw [bidegComp_btmul, btMapLin_btmul, btMapLin_btmul, LinearMap.id_apply,
            ydBidegProj_of_mem_of_ne (fun h ↦ hne (congrArg Prod.fst h).symm)
              (ydBidegProj_mem p₂ q a),
            BraidedTensor.zero_btmul]
      exact hzero _
    · intro h; exact absurd hp₁ h
  conv_rhs => rw [Finset.sum_congr rfl fun p₁ hp₁ ↦ hproj p₁ hp₁]
  exact h1

variable (K G M₁ M₂) in
/-- Subalgebra `R = B^{co B₁}` of right `B₁`-coinvariants in `ℬ(M₁ × M₂)`. -/
noncomputable def ydCoinv : Subalgebra K (YDNicholsAlgebra K G (M₁ × M₂)) where
  carrier := {r | ydRightCoact K G M₁ M₂ r = BraidedTensor.btmul r 1}
  mul_mem' := fun {r s} hr hs ↦ by
    change ydRightCoact K G M₁ M₂ (r * s) = BraidedTensor.btmul (r * s) 1
    rw [map_mul, hr, hs,
      BraidedTensor.btmul_mul_btmul_of_mem_weightSpace
        (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G)),
      single_one_one_smul, one_mul]
  one_mem' := by change ydRightCoact K G M₁ M₂ 1 = BraidedTensor.btmul 1 1; rw [map_one]; rfl
  add_mem' := fun {r s} hr hs ↦ by
    change ydRightCoact K G M₁ M₂ (r + s) = BraidedTensor.btmul (r + s) 1
    rw [map_add, hr, hs, BraidedTensor.add_btmul]
  zero_mem' := by change ydRightCoact K G M₁ M₂ 0 = BraidedTensor.btmul 0 1; simp
  algebraMap_mem' := fun c ↦ by
    change ydRightCoact K G M₁ M₂ (algebraMap K _ c) = BraidedTensor.btmul (algebraMap K _ c) 1
    rw [AlgHom.commutes, BraidedTensor.algebraMap_apply]

@[simp] theorem mem_ydCoinv_iff {r : YDNicholsAlgebra K G (M₁ × M₂)} :
    r ∈ ydCoinv K G M₁ M₂ ↔ ydRightCoact K G M₁ M₂ r = BraidedTensor.btmul r 1 :=
  Iff.rfl

theorem ydι_inr_mem_ydCoinv (y : M₂) :
    ydι K G (M₁ × M₂) (0, y) ∈ ydCoinv K G M₁ M₂ := by
  rw [mem_ydCoinv_iff, ydRightCoact_ι_inr]

theorem isYDSubmodule_ydCoinv :
    IsYDSubmodule K G (ydCoinv K G M₁ M₂).toSubmodule := by
  constructor
  · intro g r hr
    change ydRightCoact K G M₁ M₂ (MonoidAlgebra.single g (1 : K) • r) = _
    rw [ydRightCoact_single_one_smul, mem_ydCoinv_iff.mp hr, BraidedTensor.single_one_smul_btmul,
      IsYDAlgebra.smul_one]
  · intro g r hr
    change ydRightCoact K G M₁ M₂ (weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) g r) = _
    have hsum : ydRightCoact K G M₁ M₂ r =
        ∑ k ∈ (weightDecomposition K G (YDNicholsAlgebra K G (M₁ × M₂)) r).support,
          ydRightCoact K G M₁ M₂ (weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) k r) := by
      conv_lhs =>
        rw [← weightDecomposition_sum (R := K) (G := G) r, Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [weightDecomposition_apply]
    have hproj : weightProj K G
        (BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G M₁)) g
        (ydRightCoact K G M₁ M₂ r) =
        ydRightCoact K G M₁ M₂ (weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) g r) := by
      rw [hsum, map_sum]
      by_cases hg : g ∈ (weightDecomposition K G (YDNicholsAlgebra K G (M₁ × M₂)) r).support
      · rw [Finset.sum_eq_single g]
        · exact weightProj_of_mem (ydRightCoact_mem_weightSpace
            (weightProj_mem_weightSpace (R := K) (G := G) g r))
        · intro k _ hkg
          exact weightProj_of_mem_of_ne (Ne.symm hkg) (ydRightCoact_mem_weightSpace
            (weightProj_mem_weightSpace (R := K) (G := G) k r))
        · intro h; exact absurd hg h
      · have h0 : weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) g r = 0 := by
          rw [← weightDecomposition_apply]; exact Finsupp.notMem_support_iff.mp hg
        rw [h0, map_zero]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkg : k ≠ g := fun h ↦ hg (h ▸ hk)
        exact weightProj_of_mem_of_ne (Ne.symm hkg) (ydRightCoact_mem_weightSpace
          (weightProj_mem_weightSpace (R := K) (G := G) k r))
    have hrhs : weightProj K G
        (BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G M₁)) g
        (BraidedTensor.btmul r (1 : YDNicholsAlgebra K G M₁)) =
        BraidedTensor.btmul (weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) g r) 1 := by
      conv_lhs =>
        rw [← weightDecomposition_sum (R := K) (G := G) r, Finsupp.sum,
          BraidedTensor.sum_btmul, map_sum]
      by_cases hg : g ∈ (weightDecomposition K G (YDNicholsAlgebra K G (M₁ × M₂)) r).support
      · rw [Finset.sum_eq_single g]
        · rw [weightDecomposition_apply]
          have hmem : BraidedTensor.btmul (weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) g r)
              (1 : YDNicholsAlgebra K G M₁) ∈ weightSpace K G
                (BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G M₁))
                g := by
            simpa using BraidedTensor.btmul_mem_weightSpace
              (weightProj_mem_weightSpace (R := K) (G := G) g r)
              (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G))
          exact weightProj_of_mem hmem
        · intro k _ hkg
          rw [weightDecomposition_apply]
          have hmem : BraidedTensor.btmul (weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) k r)
              (1 : YDNicholsAlgebra K G M₁) ∈ weightSpace K G
                (BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G M₁))
                k := by
            simpa using BraidedTensor.btmul_mem_weightSpace
              (weightProj_mem_weightSpace (R := K) (G := G) k r)
              (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G))
          exact weightProj_of_mem_of_ne (Ne.symm hkg) hmem
        · intro h; exact absurd hg h
      · have h0 : weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) g r = 0 := by
          rw [← weightDecomposition_apply]; exact Finsupp.notMem_support_iff.mp hg
        rw [h0, BraidedTensor.zero_btmul]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkg : k ≠ g := fun h ↦ hg (h ▸ hk)
        rw [weightDecomposition_apply]
        have hmem : BraidedTensor.btmul (weightProj K G (YDNicholsAlgebra K G (M₁ × M₂)) k r)
            (1 : YDNicholsAlgebra K G M₁) ∈ weightSpace K G
              (BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G M₁))
              k := by
          simpa using BraidedTensor.btmul_mem_weightSpace
            (weightProj_mem_weightSpace (R := K) (G := G) k r)
            (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G))
        exact weightProj_of_mem_of_ne (Ne.symm hkg) hmem
    rw [← hproj, mem_ydCoinv_iff.mp hr, hrhs]

theorem ydBidegProj_mem_ydCoinv (p q : ℕ) {r : YDNicholsAlgebra K G (M₁ × M₂)}
    (hr : r ∈ ydCoinv K G M₁ M₂) :
    ydBidegProj K G M₁ M₂ p q r ∈ ydCoinv K G M₁ M₂ := by
  rw [mem_ydCoinv_iff, ydRightCoact_bidegSpace_sum (ydBidegProj_mem p q r)]
  obtain ⟨s, hs0, hsum⟩ := exists_finset_sum_ydBidegProj r
  have hcomp : ∀ (p₁ p₂ : ℕ),
      btMapLin (ydBidegProj K G M₁ M₂ p₁ q) (ydDegProj K G M₁ p₂)
        (ydRightCoact K G M₁ M₂ (ydBidegProj K G M₁ M₂ (p₁ + p₂) q r)) =
      btMapLin (ydBidegProj K G M₁ M₂ p₁ q) (ydDegProj K G M₁ p₂)
        (ydRightCoact K G M₁ M₂ r) := by
    intro p₁ p₂
    conv_rhs => rw [hsum, map_sum, map_sum]
    have hkill : ∀ pq ∈ s, pq ≠ (p₁ + p₂, q) →
        btMapLin (ydBidegProj K G M₁ M₂ p₁ q) (ydDegProj K G M₁ p₂)
          (ydRightCoact K G M₁ M₂ (ydBidegProj K G M₁ M₂ pq.1 pq.2 r)) = 0 := by
      intro pq _ hne
      rw [ydRightCoact_bidegSpace_sum (ydBidegProj_mem pq.1 pq.2 r), map_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi' : i ≤ pq.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hstep : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
            (YDNicholsAlgebra K G M₁),
          btMapLin (ydBidegProj K G M₁ M₂ p₁ q) (ydDegProj K G M₁ p₂)
            (btMapLin (ydBidegProj K G M₁ M₂ i pq.2) (ydDegProj K G M₁ (pq.1 - i)) z) = 0 :=
        fun z ↦ by
          induction z using BraidedTensor.inductionOn with
          | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
          | btmul_case a u =>
            rw [btMapLin_btmul, btMapLin_btmul]
            by_cases h1 : (p₁, q) = (i, pq.2)
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
              have h2 : p₂ ≠ pq.1 - p₁ := fun h ↦ hne (Prod.ext (by omega) rfl)
              rw [ydDegProj_of_mem_of_ne h2 (ydDegProj_mem_ydDegSpace _ u),
                BraidedTensor.btmul_zero]
            · rw [ydBidegProj_of_mem_of_ne h1 (ydBidegProj_mem i pq.2 a),
                BraidedTensor.zero_btmul]
      exact hstep _
    by_cases hmem : (p₁ + p₂, q) ∈ s
    · rw [Finset.sum_eq_single (p₁ + p₂, q) hkill (fun h ↦ absurd hmem h)]
    · rw [hs0 _ hmem, map_zero, map_zero]
      exact (Finset.sum_eq_zero fun pq hpq ↦ hkill pq hpq (fun h ↦ hmem (h ▸ hpq))).symm
  rw [Finset.sum_eq_single p]
  · have h0 := hcomp p 0
    simp only [add_zero] at h0
    rw [Nat.sub_self, h0, mem_ydCoinv_iff.mp hr, btMapLin_btmul,
      ydDegProj_of_mem one_mem_ydDegSpace]
  · intro p₁ hp₁ hne
    have hp1 : p₁ ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp₁)
    have hadd : p₁ + (p - p₁) = p := by omega
    have hc := hcomp p₁ (p - p₁)
    rw [hadd] at hc
    rw [hc, mem_ydCoinv_iff.mp hr, btMapLin_btmul,
      ydDegProj_of_mem_of_ne (by omega : p - p₁ ≠ 0) one_mem_ydDegSpace,
      BraidedTensor.btmul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self p)) h

variable (K G M₁ M₂) in
/-- Homogeneous `(k, q)`-bidegree piece `R_{(k, q)} = R ∩ B_{(k, q)}` of the coinvariants. -/
noncomputable def ydCoinvBideg (k q : ℕ) : Submodule K (YDNicholsAlgebra K G (M₁ × M₂)) :=
  (ydCoinv K G M₁ M₂).toSubmodule ⊓ ydBidegSpace K G M₁ M₂ k q

@[simp] theorem mem_ydCoinvBideg_iff {k q : ℕ} {r : YDNicholsAlgebra K G (M₁ × M₂)} :
    r ∈ ydCoinvBideg K G M₁ M₂ k q ↔ r ∈ ydCoinv K G M₁ M₂ ∧ r ∈ ydBidegSpace K G M₁ M₂ k q :=
  Iff.rfl

theorem isYDSubmodule_ydCoinvBideg (k q : ℕ) :
    IsYDSubmodule K G (ydCoinvBideg K G M₁ M₂ k q) := by
  constructor
  · intro g r hr
    exact ⟨isYDSubmodule_ydCoinv.1 g hr.1, single_one_smul_mem_ydBidegSpace g hr.2⟩
  · intro g r hr
    exact ⟨isYDSubmodule_ydCoinv.2 g hr.1, weightProj_mem_ydBidegSpace g hr.2⟩

variable (K G M₁ M₂) in
/-- Radford projection `Π(b) = ∑ b_{(0)} * ι₁(S(b_{(1)})) : ℬ(M₁ × M₂) →ₗ[K] ℬ(M₁ × M₂)`. -/
noncomputable def ydRadfordProj :
    YDNicholsAlgebra K G (M₁ × M₂) →ₗ[K] YDNicholsAlgebra K G (M₁ × M₂) :=
  btmulMul (K := K) (G := G) ∘ₗ
    btMapLin LinearMap.id ((ydInlAlg K G M₁ M₂).toLinearMap ∘ₗ ydAntipode K G M₁) ∘ₗ
    (ydRightCoact K G M₁ M₂).toLinearMap

theorem ydRadfordProj_apply (b : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydRadfordProj K G M₁ M₂ b =
      btmulMul (K := K) (G := G)
        (btMapLin LinearMap.id ((ydInlAlg K G M₁ M₂).toLinearMap ∘ₗ ydAntipode K G M₁)
          (ydRightCoact K G M₁ M₂ b)) := rfl

@[simp] theorem ydRadfordProj_of_mem_ydCoinv {r : YDNicholsAlgebra K G (M₁ × M₂)}
    (hr : r ∈ ydCoinv K G M₁ M₂) :
    ydRadfordProj K G M₁ M₂ r = r := by
  rw [ydRadfordProj_apply, mem_ydCoinv_iff.mp hr, btMapLin_btmul, LinearMap.id_apply,
    LinearMap.comp_apply, ydAntipode_one, AlgHom.toLinearMap_apply, map_one, btmulMul_btmul,
    mul_one]

theorem ydRadfordProj_one : ydRadfordProj K G M₁ M₂ 1 = 1 :=
  ydRadfordProj_of_mem_ydCoinv (ydCoinv K G M₁ M₂).one_mem

theorem ydRadfordProj_mul_ydInlAlg (b : YDNicholsAlgebra K G (M₁ × M₂))
    (u : YDNicholsAlgebra K G M₁) :
    ydRadfordProj K G M₁ M₂ (b * ydInlAlg K G M₁ M₂ u) =
      ydCounit K G M₁ u • ydRadfordProj K G M₁ M₂ b := by
  rw [ydRadfordProj_apply, ydRadfordProj_apply, map_mul, ydRightCoact_ydInlAlg]
  have hstep : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G M₁),
      btmulMul (K := K) (G := G)
        (btMapLin LinearMap.id ((ydInlAlg K G M₁ M₂).toLinearMap ∘ₗ ydAntipode K G M₁)
          (z * btMapLin (ydInlAlg K G M₁ M₂).toLinearMap LinearMap.id (ydComul K G M₁ u))) =
      ydCounit K G M₁ u • btmulMul (K := K) (G := G)
        (btMapLin LinearMap.id ((ydInlAlg K G M₁ M₂).toLinearMap ∘ₗ ydAntipode K G M₁) z) := by
    intro z
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [add_mul, map_add, smul_add, h₁, h₂]
    | btmul_case b₀ b₁ =>
      rw [← weightDecomposition_sum (R := K) (G := G) b₁, Finsupp.sum, BraidedTensor.btmul_sum,
        Finset.sum_mul, map_sum, map_sum, map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [weightDecomposition_apply]
      have hb₁ := weightProj_mem_weightSpace (R := K) (G := G) h b₁
      have hinner : ∀ w : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁),
          btmulMul (K := K) (G := G)
            (btMapLin LinearMap.id ((ydInlAlg K G M₁ M₂).toLinearMap ∘ₗ ydAntipode K G M₁)
              (BraidedTensor.btmul b₀ (weightProj K G (YDNicholsAlgebra K G M₁) h b₁) *
                btMapLin (ydInlAlg K G M₁ M₂).toLinearMap LinearMap.id w)) =
          b₀ * (MonoidAlgebra.single h (1 : K) • ydInlAlg K G M₁ M₂
            (btmulMul (K := K) (G := G) (btMapLin LinearMap.id (ydAntipode K G M₁) w))) *
            ydInlAlg K G M₁ M₂ (ydAntipode K G M₁
              (weightProj K G (YDNicholsAlgebra K G M₁) h b₁)) := fun w ↦ by
        induction w using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ =>
          simp only [map_add, mul_add, add_mul, smul_add, h₁, h₂]
        | btmul_case u₁ u₂ =>
          rw [btMapLin_btmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
            BraidedTensor.btmul_mul_btmul_of_mem_weightSpace hb₁, btMapLin_btmul,
            LinearMap.id_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
            ydAntipode_mul_of_mem_weightSpace hb₁ u₂, map_mul, btmulMul_btmul,
            btMapLin_btmul, LinearMap.id_apply, btmulMul_btmul, map_mul,
            ydAntipode_single_one_smul, ydInlAlg_single_one_smul, IsYDAlgebra.smul_mul,
            ← mul_assoc, mul_assoc b₀]
      rw [hinner (ydComul K G M₁ u), ← ydConvAlg_apply]
      have hr := LinearMap.congr_fun (ydAntipode_conv_right (K := K) (G := G) (V := M₁)) u
      rw [hr, ydUnitCounitAlg_apply, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_comm,
        IsYDAlgebra.smul_one, mul_smul_comm, mul_one, smul_mul_assoc, btMapLin_btmul,
        LinearMap.id_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, btmulMul_btmul]
  exact hstep (ydRightCoact K G M₁ M₂ b)

@[simp] theorem ydRadfordProj_ydInlAlg (u : YDNicholsAlgebra K G M₁) :
    ydRadfordProj K G M₁ M₂ (ydInlAlg K G M₁ M₂ u) =
      algebraMap K (YDNicholsAlgebra K G (M₁ × M₂)) (ydCounit K G M₁ u) := by
  have h := ydRadfordProj_mul_ydInlAlg (K := K) (G := G) (M₁ := M₁) (M₂ := M₂) 1 u
  rwa [one_mul, ydRadfordProj_one, ← Algebra.algebraMap_eq_smul_one] at h

theorem ydRadfordProj_mul_of_mem_ydCoinv {r : YDNicholsAlgebra K G (M₁ × M₂)}
    (hr : r ∈ ydCoinv K G M₁ M₂) (b : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydRadfordProj K G M₁ M₂ (r * b) = r * ydRadfordProj K G M₁ M₂ b := by
  rw [ydRadfordProj_apply, ydRadfordProj_apply, map_mul, mem_ydCoinv_iff.mp hr]
  have hstep : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G M₁),
      btmulMul (K := K) (G := G)
        (btMapLin LinearMap.id ((ydInlAlg K G M₁ M₂).toLinearMap ∘ₗ ydAntipode K G M₁)
          (BraidedTensor.btmul r 1 * z)) =
      r * btmulMul (K := K) (G := G)
        (btMapLin LinearMap.id ((ydInlAlg K G M₁ M₂).toLinearMap ∘ₗ ydAntipode K G M₁) z) := by
    intro z
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
    | btmul_case b₀ b₁ =>
      rw [BraidedTensor.btmul_mul_btmul_of_mem_weightSpace
        (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G)),
        single_one_one_smul, one_mul, btMapLin_btmul, btMapLin_btmul, LinearMap.id_apply,
        LinearMap.id_apply, btmulMul_btmul, btmulMul_btmul, mul_assoc]
  exact hstep (ydRightCoact K G M₁ M₂ b)

private theorem ydRadfordProj_mem_ydCoinv_h4 (b : YDNicholsAlgebra K G (M₁ × M₂)) :
    btMapLin LinearMap.id
      (btAssoc K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁)
        (YDNicholsAlgebra K G M₁)).symm.toLinearMap
      (btAssoc K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G M₁)
        (BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁))
        (btMapLin (ydRightCoact K G M₁ M₂).toLinearMap (ydComul K G M₁).toLinearMap
          (ydRightCoact K G M₁ M₂ b))) =
      btMapLin LinearMap.id (btMapLin (ydComul K G M₁).toLinearMap LinearMap.id)
        (btMapLin LinearMap.id (ydComul K G M₁).toLinearMap (ydRightCoact K G M₁ M₂ b)) := by
  have hsplit : btMapLin (G := G) (ydRightCoact K G M₁ M₂).toLinearMap
      (ydComul K G M₁).toLinearMap (ydRightCoact K G M₁ M₂ b) =
      btMapLin (G := G) LinearMap.id (ydComul K G M₁).toLinearMap
        (btMapLin (G := G) (ydRightCoact K G M₁ M₂).toLinearMap LinearMap.id
          (ydRightCoact K G M₁ M₂ b)) := by
    simpa using LinearMap.congr_fun
      (btMapLin_comp (G := G) LinearMap.id (ydComul K G M₁).toLinearMap
        (ydRightCoact K G M₁ M₂).toLinearMap LinearMap.id) (ydRightCoact K G M₁ M₂ b)
  rw [hsplit, btAssoc_btMapLin_id_right_gen, btAssoc_btMapLin_ydRightCoact b]
  have hstep : ∀ u : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
        (YDNicholsAlgebra K G M₁),
      btMapLin LinearMap.id
          (btAssoc K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁)
            (YDNicholsAlgebra K G M₁)).symm.toLinearMap
          (btMapLin LinearMap.id (btMapLin LinearMap.id (ydComul K G M₁).toLinearMap)
            (btMapLin LinearMap.id (ydComul K G M₁).toLinearMap u)) =
        btMapLin LinearMap.id (btMapLin (ydComul K G M₁).toLinearMap LinearMap.id)
          (btMapLin LinearMap.id (ydComul K G M₁).toLinearMap u) := fun u ↦ by
    induction u using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | btmul_case b₀ y =>
      rw [btMapLin_btmul, btMapLin_btmul, btMapLin_btmul, btMapLin_btmul, LinearMap.id_apply,
        LinearMap.id_apply, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
        AlgHom.toLinearMap_apply]
      congr 1
      exact (btAssoc K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁)
        (YDNicholsAlgebra K G M₁)).symm_apply_eq.mpr (btAssoc_btMapLin_ydComul y).symm
  exact hstep (ydRightCoact K G M₁ M₂ b)

private theorem ydRadfordProj_mem_ydCoinv_step
    (Δ : YDNicholsAlgebra K G M₁ →ₗ[K]
      BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁))
    (hε : ∀ y, BraidedTensor.counitLeft (ydCounit K G M₁)
      (ydCounit_single_one_smul (K := K) (G := G)) (Δ y) = y)
    (F : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
      (BraidedTensor K G
        (BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁))
        (YDNicholsAlgebra K G M₁)) →ₗ[K]
      BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G M₁))
    (hF : ∀ (b₀ : YDNicholsAlgebra K G (M₁ × M₂)) (c b₃ : YDNicholsAlgebra K G M₁),
      F (BraidedTensor.btmul b₀ (BraidedTensor.btmul (Δ c) b₃)) =
        ydCounit K G M₁ c •
          BraidedTensor.btmul (b₀ * ydInlAlg K G M₁ M₂ (ydAntipode K G M₁ b₃)) 1)
    (u : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G M₁)) :
    F (btMapLin LinearMap.id (btMapLin Δ LinearMap.id) (btMapLin LinearMap.id Δ u)) =
      BraidedTensor.btmul (btmulMul (btMapLin LinearMap.id
        ((ydInlAlg K G M₁ M₂).toLinearMap ∘ₗ ydAntipode K G M₁) u)) 1 := by
  have hmid : ∀ (b₀ : YDNicholsAlgebra K G (M₁ × M₂))
      (w : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁)),
      F (BraidedTensor.btmul b₀ (btMapLin Δ LinearMap.id w)) =
        BraidedTensor.btmul (b₀ * ydInlAlg K G M₁ M₂ (ydAntipode K G M₁
          (BraidedTensor.counitLeft (ydCounit K G M₁)
            (ydCounit_single_one_smul (K := K) (G := G)) w))) 1 := fun b₀ w ↦ by
    induction w using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ =>
      rw [LinearMap.map_add, BraidedTensor.btmul_add, LinearMap.map_add, h₁, h₂,
        map_add (BraidedTensor.counitLeft _ _), LinearMap.map_add, map_add, mul_add,
        BraidedTensor.add_btmul]
    | btmul_case c b₃ =>
      rw [btMapLin_btmul, LinearMap.id_apply, hF, BraidedTensor.counitLeft_btmul,
        LinearMap.map_smul, map_smul, mul_smul_comm, BraidedTensor.smul_btmul]
  induction u using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ =>
    rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, LinearMap.map_add,
      LinearMap.map_add, BraidedTensor.add_btmul, h₁, h₂]
  | btmul_case b₀ y =>
    rw [btMapLin_btmul, btMapLin_btmul, LinearMap.id_apply, LinearMap.id_apply, hmid, hε,
      btMapLin_btmul, btmulMul_btmul, LinearMap.id_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply]

private theorem ydRadfordProj_mem_ydCoinv_hlhs (b : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydRightCoact K G M₁ M₂ (ydRadfordProj K G M₁ M₂ b) =
      btmulMul (K := K) (G := G) (btMapLin LinearMap.id
        (btMapLin (ydInlAlg K G M₁ M₂).toLinearMap LinearMap.id ∘ₗ btSwap (K := K) (G := G) ∘ₗ
          btMapLin (ydAntipode K G M₁) (ydAntipode K G M₁))
        (btMapLin (ydRightCoact K G M₁ M₂).toLinearMap (ydComul K G M₁).toLinearMap
          (ydRightCoact K G M₁ M₂ b))) := by
  rw [ydRadfordProj_apply]
  have hstep : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
        (YDNicholsAlgebra K G M₁),
      ydRightCoact K G M₁ M₂ (btmulMul (btMapLin LinearMap.id
        ((ydInlAlg K G M₁ M₂).toLinearMap ∘ₗ ydAntipode K G M₁) z)) =
      btmulMul (K := K) (G := G) (btMapLin LinearMap.id
        (btMapLin (ydInlAlg K G M₁ M₂).toLinearMap LinearMap.id ∘ₗ btSwap (K := K) (G := G) ∘ₗ
          btMapLin (ydAntipode K G M₁) (ydAntipode K G M₁))
        (btMapLin (ydRightCoact K G M₁ M₂).toLinearMap (ydComul K G M₁).toLinearMap z)) :=
    fun z ↦ by
      induction z using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      | btmul_case a u =>
        simp only [btMapLin_btmul, LinearMap.id_apply, LinearMap.comp_apply,
          AlgHom.toLinearMap_apply, btmulMul_btmul, map_mul, ydRightCoact_ydInlAlg,
          ydComul_ydAntipode]
  exact hstep (ydRightCoact K G M₁ M₂ b)

private noncomputable def ydRadfordPsi :
    BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
      (BraidedTensor K G
        (BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁))
        (YDNicholsAlgebra K G M₁)) →ₗ[K]
      BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G M₁) :=
  btmulMul (K := K) (G := G) ∘ₗ
    btMapLin LinearMap.id
      (btMapLin (ydInlAlg K G M₁ M₂).toLinearMap LinearMap.id ∘ₗ btSwap (K := K) (G := G) ∘ₗ
        btMapLin (ydAntipode K G M₁) (ydAntipode K G M₁)) ∘ₗ
    (btAssoc K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G M₁)
      (BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁))).symm.toLinearMap ∘ₗ
    btMapLin LinearMap.id
      (btAssoc K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁)
        (YDNicholsAlgebra K G M₁)).toLinearMap

private theorem ydRadfordPsi_btmul_ydComul
    (b₀ : YDNicholsAlgebra K G (M₁ × M₂)) (c b₃ : YDNicholsAlgebra K G M₁) :
    ydRadfordPsi (K := K) (G := G) (M₁ := M₁) (M₂ := M₂)
        (BraidedTensor.btmul b₀ (BraidedTensor.btmul ((ydComul K G M₁).toLinearMap c) b₃)) =
      ydCounit K G M₁ c •
        BraidedTensor.btmul (b₀ * ydInlAlg K G M₁ M₂ (ydAntipode K G M₁ b₃)) 1 := by
  rw [← weightDecomposition_sum (R := K) (G := G) c, Finsupp.sum, map_sum,
    BraidedTensor.sum_btmul, BraidedTensor.btmul_sum, map_sum, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [weightDecomposition_apply]
  have hcg := weightProj_mem_weightSpace (R := K) (G := G) g c
  dsimp only [ydRadfordPsi]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, ydRadfordProj_coact_step (ydInlAlg K G M₁ M₂)
      (fun k u ↦ ydInlAlg_single_one_smul k u) (ydAntipode K G M₁)
      (fun _ _ h ↦ ydAntipode_mem_weightSpace h),
    mem_weightSpace.mp (ydComul_mem_weightSpace hcg), LinearMap.rTensor_tmul,
    TensorProduct.lift.tmul, LinearMap.mk₂_apply, LinearMap.comp_apply, ← ydConvAlg_apply]
  have hr := LinearMap.congr_fun (ydAntipode_conv_right (K := K) (G := G) (V := M₁))
    (weightProj K G (YDNicholsAlgebra K G M₁) g c)
  rw [hr, ydUnitCounitAlg_apply]
  by_cases hg : g = 1
  · subst hg
    rw [single_one_one_smul, Algebra.algebraMap_eq_smul_one, BraidedTensor.btmul_smul]
  · rw [ydCounit_eq_zero_of_mem_weightSpace hg hcg, map_zero, BraidedTensor.btmul_zero, zero_smul]

omit [Group G] in
private theorem btMapLin_id_symm_cancel {A C D : Type*} [AddCommMonoid A] [Module K A]
    [AddCommMonoid C] [Module K C] [AddCommMonoid D] [Module K D]
    (e : C ≃ₗ[K] D) (z : BraidedTensor K G A D) :
    btMapLin (K := K) (G := G) LinearMap.id e.toLinearMap
      (btMapLin (K := K) (G := G) LinearMap.id e.symm.toLinearMap z) = z := by
  induction z using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | btmul_case a d => simp

private theorem ydRadfordPsi_undo (w : BraidedTensor K G
    (BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G M₁))
    (BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁))) :
    ydRadfordPsi (K := K) (G := G) (M₁ := M₁) (M₂ := M₂)
      (btMapLin LinearMap.id
        (btAssoc K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁)
          (YDNicholsAlgebra K G M₁)).symm.toLinearMap
        (btAssoc K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G M₁)
          (BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁)) w)) =
    btmulMul (K := K) (G := G) (btMapLin LinearMap.id
      (btMapLin (ydInlAlg K G M₁ M₂).toLinearMap LinearMap.id ∘ₗ btSwap (K := K) (G := G) ∘ₗ
        btMapLin (ydAntipode K G M₁) (ydAntipode K G M₁)) w) := by
  dsimp only [ydRadfordPsi]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    btMapLin_id_symm_cancel, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

theorem ydRadfordProj_mem_ydCoinv (b : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydRadfordProj K G M₁ M₂ b ∈ ydCoinv K G M₁ M₂ := by
  rw [mem_ydCoinv_iff]
  exact (ydRadfordProj_mem_ydCoinv_hlhs b).trans
    ((ydRadfordPsi_undo _).symm.trans
      ((congrArg (ydRadfordPsi (K := K) (G := G) (M₁ := M₁) (M₂ := M₂))
        (ydRadfordProj_mem_ydCoinv_h4 b)).trans
        ((ydRadfordProj_mem_ydCoinv_step (ydComul K G M₁).toLinearMap counitLeft_ydComul
          (ydRadfordPsi (K := K) (G := G) (M₁ := M₁) (M₂ := M₂)) ydRadfordPsi_btmul_ydComul
          (ydRightCoact K G M₁ M₂ b)).trans (by rw [ydRadfordProj_apply]))))

theorem ydRadfordProj_reconstruct (b : YDNicholsAlgebra K G (M₁ × M₂)) :
    btmulMul (K := K) (G := G)
      (btMapLin (ydRadfordProj K G M₁ M₂) (ydInlAlg K G M₁ M₂).toLinearMap
        (ydRightCoact K G M₁ M₂ b)) = b := by
  let F : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
      (BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁)) →ₗ[K]
      YDNicholsAlgebra K G (M₁ × M₂) :=
    btmulMul (K := K) (G := G) ∘ₗ
      btMapLin LinearMap.id
        ((ydInlAlg K G M₁ M₂).toLinearMap ∘ₗ btmulMul (K := K) (G := G) ∘ₗ
          btMapLin (ydAntipode K G M₁) LinearMap.id)
  have h1 : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G M₁),
      btmulMul (K := K) (G := G)
        (btMapLin (ydRadfordProj K G M₁ M₂) (ydInlAlg K G M₁ M₂).toLinearMap z) =
      F (btAssoc K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G M₁)
          (YDNicholsAlgebra K G M₁)
        (btMapLin (ydRightCoact K G M₁ M₂).toLinearMap LinearMap.id z)) := fun z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | btmul_case a u =>
      simp only [btMapLin_btmul, LinearMap.id_apply, AlgHom.toLinearMap_apply, btmulMul_btmul,
        ydRadfordProj_apply]
      induction ydRightCoact K G M₁ M₂ a using BraidedTensor.inductionOn with
      | add_case _ _ h₁ h₂ =>
        simp only [BraidedTensor.add_btmul, map_add, add_mul, h₁, h₂]
      | btmul_case a₀ a₁ =>
        simp [F, mul_assoc]
  rw [h1, btAssoc_btMapLin_ydRightCoact]
  have h2 : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G M₁),
      F (btMapLin LinearMap.id (ydComul K G M₁).toLinearMap z) =
        BraidedTensor.counitRight (ydCounit K G M₁)
          (fun _ _ hg hb ↦ ydCounit_eq_zero_of_mem_weightSpace hg hb) z := fun z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    | btmul_case a u =>
      dsimp only [F]
      rw [btMapLin_btmul, LinearMap.id_apply, AlgHom.toLinearMap_apply, LinearMap.comp_apply,
        btMapLin_btmul, LinearMap.id_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        ← ydConvAlg_apply]
      have hl := LinearMap.congr_fun (ydAntipode_conv_left (K := K) (G := G) (V := M₁)) u
      rw [hl, ydUnitCounitAlg_apply, AlgHom.toLinearMap_apply, AlgHom.commutes,
        Algebra.algebraMap_eq_smul_one, btmulMul_btmul, mul_smul_comm, mul_one,
        BraidedTensor.counitRight_btmul]
  rw [h2, counitRight_ydRightCoact]

theorem ydRadfordProj_mul_right (a b : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydRadfordProj K G M₁ M₂ (a * b) =
      ydRadfordProj K G M₁ M₂ (a * ydRadfordProj K G M₁ M₂ b) := by
  conv_lhs => rw [← ydRadfordProj_reconstruct b]
  have hstep : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G M₁),
      ydRadfordProj K G M₁ M₂ (a * btmulMul (K := K) (G := G)
        (btMapLin (ydRadfordProj K G M₁ M₂) (ydInlAlg K G M₁ M₂).toLinearMap z)) =
      ydRadfordProj K G M₁ M₂ (a * ydRadfordProj K G M₁ M₂
        (BraidedTensor.counitRight (ydCounit K G M₁)
          (fun _ _ hg hb ↦ ydCounit_eq_zero_of_mem_weightSpace hg hb) z)) := fun z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
    | btmul_case b₀ b₁ =>
      rw [btMapLin_btmul, AlgHom.toLinearMap_apply, btmulMul_btmul, ← mul_assoc,
        ydRadfordProj_mul_ydInlAlg, BraidedTensor.counitRight_btmul, map_smul, mul_smul_comm,
        map_smul]
  rw [hstep, counitRight_ydRightCoact]

theorem ydRadfordProj_single_one_smul (g : G) (b : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydRadfordProj K G M₁ M₂ (MonoidAlgebra.single g (1 : K) • b) =
      MonoidAlgebra.single g (1 : K) • ydRadfordProj K G M₁ M₂ b := by
  rw [ydRadfordProj_apply, ydRadfordProj_apply, ydRightCoact_single_one_smul]
  induction ydRightCoact K G M₁ M₂ b using BraidedTensor.inductionOn with
  | add_case _ _ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
  | btmul_case a u =>
    rw [BraidedTensor.single_one_smul_btmul, btMapLin_btmul, btMapLin_btmul, LinearMap.id_apply,
      LinearMap.id_apply, LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, btmulMul_btmul, btmulMul_btmul, ydAntipode_single_one_smul,
      ydInlAlg_single_one_smul, IsYDAlgebra.smul_mul]

theorem ydRadfordProj_mem_weightSpace {g : G} {b : YDNicholsAlgebra K G (M₁ × M₂)}
    (hb : b ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) g) :
    ydRadfordProj K G M₁ M₂ b ∈ weightSpace K G (YDNicholsAlgebra K G (M₁ × M₂)) g := by
  rw [ydRadfordProj_apply]
  exact btmulMul_mem_weightSpace (btMapLin_mem_weightSpace (fun _ _ ha ↦ ha)
    (fun _ _ hu ↦ ydInlAlg_mem_weightSpace (M₂ := M₂) (ydAntipode_mem_weightSpace hu))
    (ydRightCoact_mem_weightSpace hb))

theorem ydRadfordProj_mem_ydBidegSpace {p q : ℕ} {b : YDNicholsAlgebra K G (M₁ × M₂)}
    (hb : b ∈ ydBidegSpace K G M₁ M₂ p q) :
    ydRadfordProj K G M₁ M₂ b ∈ ydBidegSpace K G M₁ M₂ p q := by
  rw [ydRadfordProj_apply, ydRightCoact_bidegSpace_sum hb, map_sum, map_sum]
  refine Submodule.sum_mem _ fun p₁ hp₁ ↦ ?_
  have hp1 : p₁ ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp₁)
  have hstep : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂)) (YDNicholsAlgebra K G M₁),
      btmulMul (K := K) (G := G)
        (btMapLin LinearMap.id ((ydInlAlg K G M₁ M₂).toLinearMap ∘ₗ ydAntipode K G M₁)
          (btMapLin (ydBidegProj K G M₁ M₂ p₁ q) (ydDegProj K G M₁ (p - p₁)) z)) ∈
        ydBidegSpace K G M₁ M₂ p q := fun z ↦ by
    induction z using BraidedTensor.inductionOn with
    | add_case _ _ h₁ h₂ => simp only [map_add]; exact Submodule.add_mem _ h₁ h₂
    | btmul_case a u =>
      rw [btMapLin_btmul, btMapLin_btmul, LinearMap.id_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, btmulMul_btmul]
      have hm := mul_mem_ydBidegSpace (ydBidegProj_mem p₁ q a)
        (ydInlAlg_mem_ydBidegSpace (M₂ := M₂)
          (ydAntipode_mem_ydDegSpace (ydDegProj_mem_ydDegSpace (p - p₁) u)))
      have hp' : p₁ + (p - p₁) = p := by omega
      rwa [hp', add_zero] at hm
  exact hstep (ydRightCoact K G M₁ M₂ b)

@[simp] theorem ydCounit_ydRadfordProj (b : YDNicholsAlgebra K G (M₁ × M₂)) :
    ydCounit K G (M₁ × M₂) (ydRadfordProj K G M₁ M₂ b) = ydCounit K G (M₁ × M₂) b := by
  have h0 : ydRadfordProj K G M₁ M₂ (ydDegProj K G (M₁ × M₂) 0 b) =
      ydDegProj K G (M₁ × M₂) 0 b := by
    rw [ydDegProj_zero_eq_counit]
    exact ydRadfordProj_of_mem_ydCoinv ((ydCoinv K G M₁ M₂).algebraMap_mem _)
  obtain ⟨s, _, hsum⟩ := exists_finset_sum_ydBidegProj b
  conv_lhs => rw [hsum, map_sum, map_sum]
  conv_rhs => rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun pq _ ↦ ?_
  by_cases h00 : pq = (0, 0)
  · rw [h00]
    have hmem : ydBidegProj K G M₁ M₂ 0 0 b ∈ ydDegSpace K G (M₁ × M₂) 0 :=
      ydBidegSpace_le_ydDegSpace 0 0 (ydBidegProj_mem 0 0 b)
    rw [← ydDegProj_of_mem hmem, ydDegProj_zero_eq_counit,
      ydRadfordProj_of_mem_ydCoinv ((ydCoinv K G M₁ M₂).algebraMap_mem _)]
  · have hne : pq.1 + pq.2 ≠ 0 := by intro h; exact h00 (Prod.ext (by omega) (by omega))
    have h1 := ydBidegSpace_le_ydDegSpace pq.1 pq.2 (ydBidegProj_mem pq.1 pq.2 b)
    have h2 := ydBidegSpace_le_ydDegSpace pq.1 pq.2
      (ydRadfordProj_mem_ydBidegSpace (ydBidegProj_mem pq.1 pq.2 b))
    rw [ydCounit_eq_zero_of_mem_ydDegSpace hne h1, ydCounit_eq_zero_of_mem_ydDegSpace hne h2]

variable (K G M₁ M₂) in
/-- Radford tensor equivalence `R ⊗[K] ℬ(M₁) ≃ₗ[K] ℬ(M₁ × M₂)` sending `r ⊗ₜ u ↦ r * ι₁(u)`. -/
noncomputable def ydRadfordEquiv :
    (ydCoinv K G M₁ M₂).toSubmodule ⊗[K] YDNicholsAlgebra K G M₁ ≃ₗ[K]
      YDNicholsAlgebra K G (M₁ × M₂) :=
  LinearEquiv.ofLinearMap
    (TensorProduct.lift (LinearMap.mk₂ K
      (fun (r : (ydCoinv K G M₁ M₂).toSubmodule) (u : YDNicholsAlgebra K G M₁) ↦
        r.1 * ydInlAlg K G M₁ M₂ u)
      (fun r₁ r₂ u ↦ add_mul r₁.1 r₂.1 _)
      (fun c r u ↦ smul_mul_assoc c r.1 _)
      (fun r u₁ u₂ ↦ by rw [map_add, mul_add])
      (fun c r u ↦ by rw [map_smul, mul_smul_comm])))
    (((LinearMap.codRestrict (ydCoinv K G M₁ M₂).toSubmodule (ydRadfordProj K G M₁ M₂)
        ydRadfordProj_mem_ydCoinv).rTensor (YDNicholsAlgebra K G M₁)) ∘ₗ
      (BraidedTensor.toTensorEquiv K G (YDNicholsAlgebra K G (M₁ × M₂))
        (YDNicholsAlgebra K G M₁)).toLinearMap ∘ₗ
      (ydRightCoact K G M₁ M₂).toLinearMap)
    (LinearMap.ext fun b ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply]
      have hstep : ∀ z : BraidedTensor K G (YDNicholsAlgebra K G (M₁ × M₂))
            (YDNicholsAlgebra K G M₁),
          TensorProduct.lift (LinearMap.mk₂ K
            (fun (r : (ydCoinv K G M₁ M₂).toSubmodule) (u : YDNicholsAlgebra K G M₁) ↦
              r.1 * ydInlAlg K G M₁ M₂ u)
            (fun r₁ r₂ u ↦ add_mul r₁.1 r₂.1 _)
            (fun c r u ↦ smul_mul_assoc c r.1 _)
            (fun r u₁ u₂ ↦ by rw [map_add, mul_add])
            (fun c r u ↦ by rw [map_smul, mul_smul_comm]))
            (((LinearMap.codRestrict (ydCoinv K G M₁ M₂).toSubmodule (ydRadfordProj K G M₁ M₂)
              ydRadfordProj_mem_ydCoinv).rTensor (YDNicholsAlgebra K G M₁))
              ((BraidedTensor.toTensorEquiv K G _ _).toLinearMap z)) =
          btmulMul (K := K) (G := G) (btMapLin (ydRadfordProj K G M₁ M₂)
            (ydInlAlg K G M₁ M₂).toLinearMap z) := fun z ↦ by
        induction z using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
        | btmul_case a u => simp
      rw [hstep, ydRadfordProj_reconstruct])
    (TensorProduct.ext' fun r u ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply, AlgHom.toLinearMap_apply, map_mul, mem_ydCoinv_iff.mp r.2,
        ydRightCoact_ydInlAlg]
      have hstep : ∀ w : BraidedTensor K G (YDNicholsAlgebra K G M₁) (YDNicholsAlgebra K G M₁),
          ((LinearMap.codRestrict (ydCoinv K G M₁ M₂).toSubmodule (ydRadfordProj K G M₁ M₂)
              ydRadfordProj_mem_ydCoinv).rTensor (YDNicholsAlgebra K G M₁))
            ((BraidedTensor.toTensorEquiv K G _ _).toLinearMap
              (BraidedTensor.btmul r.1 1 *
                btMapLin (ydInlAlg K G M₁ M₂).toLinearMap LinearMap.id w)) =
          r ⊗ₜ[K] BraidedTensor.counitLeft (ydCounit K G M₁)
            (ydCounit_single_one_smul (K := K) (G := G)) w := fun w ↦ by
        induction w using BraidedTensor.inductionOn with
        | add_case _ _ h₁ h₂ => simp only [map_add, mul_add, TensorProduct.tmul_add, h₁, h₂]
        | btmul_case u₁ u₂ =>
          rw [btMapLin_btmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
            BraidedTensor.btmul_mul_btmul_of_mem_weightSpace
              (IsYDAlgebra.one_mem_weightSpace (K := K) (G := G)),
            single_one_one_smul, one_mul]
          change (LinearMap.codRestrict _ (ydRadfordProj K G M₁ M₂) ydRadfordProj_mem_ydCoinv)
              (r.1 * ydInlAlg K G M₁ M₂ u₁) ⊗ₜ[K] u₂ = _
          have hval : LinearMap.codRestrict (ydCoinv K G M₁ M₂).toSubmodule
              (ydRadfordProj K G M₁ M₂) ydRadfordProj_mem_ydCoinv
              (r.1 * ydInlAlg K G M₁ M₂ u₁) = ydCounit K G M₁ u₁ • r := by
            ext; simp [ydRadfordProj_mul_ydInlAlg, ydRadfordProj_of_mem_ydCoinv r.2]
          rw [hval, TensorProduct.smul_tmul, BraidedTensor.counitLeft_btmul]
      rw [hstep, counitLeft_ydComul])

@[simp] theorem ydRadfordEquiv_tmul (r : (ydCoinv K G M₁ M₂).toSubmodule)
    (u : YDNicholsAlgebra K G M₁) :
    ydRadfordEquiv K G M₁ M₂ (r ⊗ₜ[K] u) = r.1 * ydInlAlg K G M₁ M₂ u := by
  simp [ydRadfordEquiv]

theorem finrank_tensorProduct_of_finite {M N : Type*}
    [AddCommMonoid M] [Module K M] [Module.Finite K M]
    [AddCommMonoid N] [Module K N] [Module.Finite K N] :
    Module.finrank K (M ⊗[K] N) = Module.finrank K M * Module.finrank K N := by
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup K
  let _ : AddCommGroup N := Module.addCommMonoidToAddCommGroup K
  rw [Module.finrank_eq_card_basis ((Module.finBasis K M).tensorProduct (Module.finBasis K N)),
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem finite_ydNicholsAlgebra_left [Module.Finite K (YDNicholsAlgebra K G (M₁ × M₂))] :
    Module.Finite K (YDNicholsAlgebra K G M₁) :=
  Module.Finite.of_surjective (ydFstAlg K G M₁ M₂).toLinearMap
    (Function.RightInverse.surjective
      (ydFstAlg_ydInlAlg (K := K) (G := G) (M₁ := M₁) (M₂ := M₂)))

theorem finite_ydCoinv [Module.Finite K (YDNicholsAlgebra K G (M₁ × M₂))] :
    Module.Finite K (ydCoinv K G M₁ M₂).toSubmodule :=
  Module.Finite.of_surjective
    (LinearMap.codRestrict (ydCoinv K G M₁ M₂).toSubmodule (ydRadfordProj K G M₁ M₂)
      ydRadfordProj_mem_ydCoinv)
    (fun r ↦ ⟨r.1, Subtype.ext (ydRadfordProj_of_mem_ydCoinv r.2)⟩)

theorem finrank_eq_finrank_ydCoinv_mul_finrank
    [Module.Finite K (YDNicholsAlgebra K G (M₁ × M₂))] :
    Module.finrank K (YDNicholsAlgebra K G (M₁ × M₂)) =
      Module.finrank K (ydCoinv K G M₁ M₂).toSubmodule *
        Module.finrank K (YDNicholsAlgebra K G M₁) := by
  let _ : Module.Finite K (YDNicholsAlgebra K G M₁) := finite_ydNicholsAlgebra_left (M₂ := M₂)
  let _ : Module.Finite K (ydCoinv K G M₁ M₂).toSubmodule := finite_ydCoinv
  rw [← (ydRadfordEquiv K G M₁ M₂).finrank_eq, finrank_tensorProduct_of_finite]

end RadfordCoinvariants

end NicholsAlgebra
