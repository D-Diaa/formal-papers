/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenCharacter
public import PaperLib.CategoryTheory.ModularTensorExtension.SoEvenLaurent
public import TauCeti.Algebra.Lie.HighestWeight.Casimir

/-!
# General Casimir Decomposition and Classical $\mathfrak{so}_{2r}$ Split Casimir Operator

Develops the general Casimir and 2-body split Casimir operators for finite-dimensional Lie algebras
with a nondegenerate invariant bilinear form, together with the invariant form proportionality,
parameter-normalized derivative operators, and root-space splitting for minuscule
$\mathfrak{so}_{2r}$ modules:

* `casimirEnd`, `tensorLieHom`, `splitCasimirOp`, `casimirEnd_comm`, `casimirEnd_tensorLieHom`:
  general Casimir endomorphism, tensor representation, 2-body split Casimir operator on
  `V₁ ⊗[𝕜] V₂`, centrality, and 2-body tensor decomposition.
* `soEvenInvFormScale`, `invForm_soEvenWeightDual`, `casimirScalar_soEvenWeightDual`: nonzero
  proportionality constant relating `TauCeti.invForm` on `soEvenWeightDual` to `soEvenInner4`.
* `soEvenCasimirEnd`, `soEvenSplitCasimirOp`, `classicalCasimirOp`,
  `soEvenCasimirEnd_kroneckerLieHom`: rescaled Killing Casimir and split Casimir operators on
  coordinate spaces and tensor words.
* `normalizedEntryDeriv`, `piDerivOp`, `thetaDerivOp`: parameter-normalized coordinate derivative
  operators relative to a general scalar parameter curve `γ : ℝ → ℂ`, specialized to `qZeta`.
* `splitZero`, `splitPos`, `splitNeg`, `splitZero_eq_piDerivOp`, `comm_opE_two_smul_splitPos`:
  Cartan, positive-root, and negative-root decomposition of `soEvenSplitCasimirOp` on minuscule
  pairs and Chevalley raising commutator.
-/

public section

open scoped BigOperators TensorProduct
open CategoryTheory MonoidalCategory BraidedCategory

namespace PaperLib.CategoryTheory.ModularTensorExtension

/-! ### Local Unfolding Helpers -/

private lemma soEvenInner4_eq' {r : ℕ} (w u : Fin r → ℤ) :
    soEvenInner4 w u = ∑ a : Fin r, w a * u a := rfl

private lemma soEvenCartanPair_eq' (r : ℕ) (w : SoEvenWt r) (i : Fin r) :
    soEvenCartanPair r w i =
      if h : i.1 + 1 < r then (w.1 i - w.1 ⟨i.1 + 1, h⟩) / 2
      else if 2 ≤ r then (w.1 ⟨r - 2, by omega⟩ + w.1 ⟨r - 1, by omega⟩) / 2
      else 0 := rfl

private lemma soEvenSimpleRootVec_eq' (r : ℕ) (i a : Fin r) :
    soEvenSimpleRootVec r i a =
      if i.1 + 1 < r then (if a.1 = i.1 then 2 else 0) - (if a.1 = i.1 + 1 then 2 else 0)
      else (if a.1 = r - 2 then 2 else 0) + (if a.1 = r - 1 then 2 else 0) := rfl

private lemma opE_eq_c {r : ℕ} (M : MinusculeRep r) (i : Fin r) :
    M.opE i = partialStepOp (M.eStep i) := rfl

private lemma lm_sum_comp {𝕜 ι V W U : Type*} [Semiring 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
    [AddCommGroup U] [Module 𝕜 U]
    (s : Finset ι) (f : ι → W →ₗ[𝕜] U) (g : V →ₗ[𝕜] W) :
    (∑ i ∈ s, f i) ∘ₗ g = ∑ i ∈ s, (f i ∘ₗ g) := by
  ext v; simp [LinearMap.sum_apply]

private lemma lm_comp_sum {𝕜 ι V W U : Type*} [Semiring 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
    [AddCommGroup U] [Module 𝕜 U]
    (s : Finset ι) (f : W →ₗ[𝕜] U) (g : ι → V →ₗ[𝕜] W) :
    f ∘ₗ (∑ i ∈ s, g i) = ∑ i ∈ s, (f ∘ₗ g i) := by
  ext v; simp [LinearMap.sum_apply, map_sum]

/-! ### General Casimir and Split Casimir Operators -/

section LieCasimir

attribute [local instance 100] LieRing.ofAssociativeRing

section GeneralCasimir

variable {𝕜 𝔤 : Type*} [Field 𝕜] [LieRing 𝔤] [LieAlgebra 𝕜 𝔤]

lemma dualBasis_dualBasis
    {B : LinearMap.BilinForm 𝕜 𝔤} (hB_nd : B.Nondegenerate) (hB_symm : B.IsSymm)
    {ι : Type*} [DecidableEq ι] [Finite ι] (bs : Module.Basis ι 𝕜 𝔤) :
    B.dualBasis hB_nd (B.dualBasis hB_nd bs) = bs :=
  LinearMap.BilinForm.dualBasis_dualBasis hB_nd hB_symm bs

lemma sum_apply_dualBasis_swap
    {B : LinearMap.BilinForm 𝕜 𝔤} (hB_nd : B.Nondegenerate) (hB_symm : B.IsSymm)
    {W : Type*} [AddCommGroup W] [Module 𝕜 W] (f : 𝔤 →ₗ[𝕜] 𝔤 →ₗ[𝕜] W)
    {ι : Type*} [DecidableEq ι] [Fintype ι] (bs : Module.Basis ι 𝕜 𝔤) :
    ∑ k, f (bs k) (B.dualBasis hB_nd bs k) =
      ∑ k, f (B.dualBasis hB_nd bs k) (bs k) := by
  have h := f.sum_apply_dualBasis_eq hB_nd bs (B.dualBasis hB_nd bs)
  change ∑ k, f (bs k) (B.dualBasis hB_nd bs k) =
    ∑ k, f (B.dualBasis hB_nd bs k) (B.dualBasis hB_nd (B.dualBasis hB_nd bs) k) at h
  rwa [dualBasis_dualBasis hB_nd hB_symm bs] at h

lemma killingDualBasis_killingDualBasis [LieAlgebra.IsKilling 𝕜 𝔤]
    {ι : Type*} [DecidableEq ι] [Finite ι] (bs : Module.Basis ι 𝕜 𝔤) :
    TauCeti.killingDualBasis (TauCeti.killingDualBasis bs) = bs :=
  dualBasis_dualBasis (LieAlgebra.IsKilling.killingForm_nondegenerate 𝕜 𝔤)
    (LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm 𝕜 𝔤 𝔤)) bs

lemma sum_apply_killingDualBasis_swap [LieAlgebra.IsKilling 𝕜 𝔤]
    {W : Type*} [AddCommGroup W] [Module 𝕜 W] (f : 𝔤 →ₗ[𝕜] 𝔤 →ₗ[𝕜] W)
    {ι : Type*} [DecidableEq ι] [Fintype ι] (bs : Module.Basis ι 𝕜 𝔤) :
    ∑ k, f (bs k) (TauCeti.killingDualBasis bs k) =
      ∑ k, f (TauCeti.killingDualBasis bs k) (bs k) :=
  sum_apply_dualBasis_swap (LieAlgebra.IsKilling.killingForm_nondegenerate 𝕜 𝔤)
    (LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm 𝕜 𝔤 𝔤)) f bs

/-- Tensor product Lie algebra representation `x ↦ ρ₁(x) ⊗ id + id ⊗ ρ₂(x)` on `V₁ ⊗[𝕜] V₂`. -/
@[expose] noncomputable def tensorLieHom
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module 𝕜 V₁] [AddCommGroup V₂] [Module 𝕜 V₂]
    (ρ₁ : 𝔤 →ₗ⁅𝕜⁆ Module.End 𝕜 V₁) (ρ₂ : 𝔤 →ₗ⁅𝕜⁆ Module.End 𝕜 V₂) :
    𝔤 →ₗ⁅𝕜⁆ Module.End 𝕜 (V₁ ⊗[𝕜] V₂) where
  toFun x := TensorProduct.map (ρ₁ x) LinearMap.id + TensorProduct.map LinearMap.id (ρ₂ x)
  map_add' x y := by
    simp only [map_add, TensorProduct.map_add_left, TensorProduct.map_add_right]; abel
  map_smul' c x := by
    simp only [map_smul, TensorProduct.map_smul_left, TensorProduct.map_smul_right,
      RingHom.id_apply, smul_add]
  map_lie' {x y} := by
    have hcomp : ∀ (A₁ B₁ : Module.End 𝕜 V₁) (A₂ B₂ : Module.End 𝕜 V₂),
        TensorProduct.map A₁ A₂ * TensorProduct.map B₁ B₂ =
          TensorProduct.map (A₁ * B₁) (A₂ * B₂) := fun A₁ B₁ A₂ B₂ ↦ by
      ext v₁ v₂; simp [mul_apply_eq_comp]
    have hsubL : ∀ (A B : Module.End 𝕜 V₁) (C : Module.End 𝕜 V₂),
        TensorProduct.map (A - B) C = TensorProduct.map A C - TensorProduct.map B C :=
      fun A B C ↦ by ext v₁ v₂; simp [TensorProduct.sub_tmul]
    have hsubR : ∀ (C : Module.End 𝕜 V₁) (A B : Module.End 𝕜 V₂),
        TensorProduct.map C (A - B) = TensorProduct.map C A - TensorProduct.map C B :=
      fun C A B ↦ by ext v₁ v₂; simp [TensorProduct.tmul_sub]
    have hidL1 : ∀ A : Module.End 𝕜 V₁, A * LinearMap.id = A := fun _ ↦ rfl
    have hidR1 : ∀ A : Module.End 𝕜 V₁, LinearMap.id * A = A := fun _ ↦ rfl
    have hidL2 : ∀ A : Module.End 𝕜 V₂, A * LinearMap.id = A := fun _ ↦ rfl
    have hidR2 : ∀ A : Module.End 𝕜 V₂, LinearMap.id * A = A := fun _ ↦ rfl
    simp only [LieHom.map_lie, Ring.lie_def, mul_add, add_mul, hcomp, hsubL, hsubR,
      hidL1, hidR1, hidL2, hidR2]; abel

section FiniteDim

variable [FiniteDimensional 𝕜 𝔤]

/-- Quadratic Casimir endomorphism `∑_k ρ(b_k) ∘ₗ ρ(b^k)` associated to a nondegenerate
bilinear form `B` on `𝔤` and a Lie algebra representation `ρ : 𝔤 →ₗ⁅𝕜⁆ Module.End 𝕜 V`. -/
@[expose] noncomputable def casimirEnd
    {B : LinearMap.BilinForm 𝕜 𝔤} (hB : B.Nondegenerate)
    {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (ρ : 𝔤 →ₗ⁅𝕜⁆ Module.End 𝕜 V) : Module.End 𝕜 V :=
  let bs := Module.finBasis 𝕜 𝔤
  ∑ k, ρ (bs k) ∘ₗ ρ (B.dualBasis hB bs k)

/-- Basis independence of `casimirEnd`. -/
theorem casimirEnd_eq_sum_basis
    {B : LinearMap.BilinForm 𝕜 𝔤} (hB : B.Nondegenerate)
    {V : Type*} [AddCommGroup V] [Module 𝕜 V] (ρ : 𝔤 →ₗ⁅𝕜⁆ Module.End 𝕜 V)
    {ι : Type*} [DecidableEq ι] [Fintype ι] (bs : Module.Basis ι 𝕜 𝔤) :
    casimirEnd hB ρ = ∑ k, ρ (bs k) ∘ₗ ρ (B.dualBasis hB bs k) := by
  let f : 𝔤 →ₗ[𝕜] 𝔤 →ₗ[𝕜] Module.End 𝕜 V :=
    LinearMap.mk₂ 𝕜 (fun x y ↦ ρ x ∘ₗ ρ y)
      (fun x₁ x₂ y ↦ by rw [map_add, LinearMap.add_comp])
      (fun c x y ↦ by rw [map_smul, LinearMap.smul_comp])
      (fun x y₁ y₂ ↦ by rw [map_add, LinearMap.comp_add])
      (fun c x y ↦ by rw [map_smul, LinearMap.comp_smul])
  exact f.sum_apply_dualBasis_eq hB (Module.finBasis 𝕜 𝔤) bs

@[simp] lemma casimirEnd_zero
    {B : LinearMap.BilinForm 𝕜 𝔤} (hB : B.Nondegenerate)
    {V : Type*} [AddCommGroup V] [Module 𝕜 V] :
    casimirEnd hB (0 : 𝔤 →ₗ⁅𝕜⁆ Module.End 𝕜 V) = 0 := by
  simp [casimirEnd]

/-- Centrality of `casimirEnd` for any `ad`-invariant nondegenerate bilinear form `B`. -/
theorem casimirEnd_comm
    {B : LinearMap.BilinForm 𝕜 𝔤} (hB : B.Nondegenerate)
    (hB_inv : ∀ x y z : 𝔤, B ⁅x, y⁆ z + B y ⁅x, z⁆ = 0)
    {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (ρ : 𝔤 →ₗ⁅𝕜⁆ Module.End 𝕜 V) (x : 𝔤) :
    casimirEnd hB ρ ∘ₗ ρ x = ρ x ∘ₗ casimirEnd hB ρ := by
  let bs := Module.finBasis 𝕜 𝔤
  let ys := B.dualBasis hB bs
  let f : 𝔤 →ₗ[𝕜] 𝔤 →ₗ[𝕜] Module.End 𝕜 V :=
    LinearMap.mk₂ 𝕜 (fun u v ↦ ρ u ∘ₗ ρ v)
      (fun u₁ u₂ v ↦ by rw [map_add, LinearMap.add_comp])
      (fun c u v ↦ by rw [map_smul, LinearMap.smul_comp])
      (fun u v₁ v₂ ↦ by rw [map_add, LinearMap.comp_add])
      (fun c u v ↦ by rw [map_smul, LinearMap.comp_smul])
  let adx : 𝔤 →ₗ[𝕜] 𝔤 := LieAlgebra.ad 𝕜 𝔤 x
  have hadj : LinearMap.IsAdjointPair B B (⇑(-adx)) (⇑adx) := fun y z ↦ by
    change B (-⁅x, y⁆) z = B y ⁅x, z⁆
    rw [map_neg, LinearMap.neg_apply, neg_eq_iff_eq_neg]
    exact eq_neg_of_add_eq_zero_left (hB_inv x y z)
  have hinv := f.sum_apply_dualBasis_of_isAdjointPair hB bs hadj
  change ∑ k, ρ ⁅x, bs k⁆ ∘ₗ ρ (ys k) = ∑ k, ρ (bs k) ∘ₗ ρ (-⁅x, ys k⁆) at hinv
  have hinv' : ∑ k, ρ ⁅x, bs k⁆ ∘ₗ ρ (ys k) + ∑ k, ρ (bs k) ∘ₗ ρ ⁅x, ys k⁆ = 0 := by
    rw [hinv]; simp only [map_neg, LinearMap.comp_neg, Finset.sum_neg_distrib, neg_add_cancel]
  have hsum : ∑ k, (ρ (bs k) ∘ₗ ρ (ys k) ∘ₗ ρ x - ρ x ∘ₗ (ρ (bs k) ∘ₗ ρ (ys k))) = 0 := by
    have hterm : ∀ k, ρ (bs k) ∘ₗ ρ (ys k) ∘ₗ ρ x - ρ x ∘ₗ (ρ (bs k) ∘ₗ ρ (ys k)) =
        -(ρ ⁅x, bs k⁆ ∘ₗ ρ (ys k) + ρ (bs k) ∘ₗ ρ ⁅x, ys k⁆) := fun k ↦ by
      rw [ρ.map_lie x (bs k), ρ.map_lie x (ys k)]
      change ρ (bs k) ∘ₗ ρ (ys k) ∘ₗ ρ x - ρ x ∘ₗ (ρ (bs k) ∘ₗ ρ (ys k)) =
        -((ρ x ∘ₗ ρ (bs k) - ρ (bs k) ∘ₗ ρ x) ∘ₗ ρ (ys k) +
          ρ (bs k) ∘ₗ (ρ x ∘ₗ ρ (ys k) - ρ (ys k) ∘ₗ ρ x))
      rw [LinearMap.sub_comp, LinearMap.comp_sub]
      simp only [LinearMap.comp_assoc]; abel
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_neg_distrib,
      Finset.sum_add_distrib, hinv', neg_zero]
  apply sub_eq_zero.mp
  rw [casimirEnd, lm_sum_comp, lm_comp_sum, ← Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hsum
  dsimp only [bs, ys]; simp only [LinearMap.comp_assoc]

/-- 2-body split Casimir operator `∑_k ρ₁(b_k) ⊗ ρ₂(b^k)` on `V₁ ⊗[𝕜] V₂`. -/
@[expose] noncomputable def splitCasimirOp
    {B : LinearMap.BilinForm 𝕜 𝔤} (hB : B.Nondegenerate)
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module 𝕜 V₁] [AddCommGroup V₂] [Module 𝕜 V₂]
    (ρ₁ : 𝔤 →ₗ⁅𝕜⁆ Module.End 𝕜 V₁) (ρ₂ : 𝔤 →ₗ⁅𝕜⁆ Module.End 𝕜 V₂) :
    Module.End 𝕜 (V₁ ⊗[𝕜] V₂) :=
  let bs := Module.finBasis 𝕜 𝔤
  ∑ k, TensorProduct.map (ρ₁ (bs k)) (ρ₂ (B.dualBasis hB bs k))

private lemma tensorProduct_map_sum_left {α V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module 𝕜 V₁] [AddCommGroup V₂] [Module 𝕜 V₂]
    (s : Finset α) (g : α → Module.End 𝕜 V₁) (h : Module.End 𝕜 V₂) :
    TensorProduct.map (∑ a ∈ s, g a) h = ∑ a ∈ s, TensorProduct.map (g a) h := by
  ext v₁ v₂; simp [TensorProduct.sum_tmul, LinearMap.sum_apply]

private lemma tensorProduct_map_sum_right {α V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module 𝕜 V₁] [AddCommGroup V₂] [Module 𝕜 V₂]
    (s : Finset α) (g : Module.End 𝕜 V₁) (h : α → Module.End 𝕜 V₂) :
    TensorProduct.map g (∑ a ∈ s, h a) = ∑ a ∈ s, TensorProduct.map g (h a) := by
  ext v₁ v₂; simp [TensorProduct.tmul_sum, LinearMap.sum_apply]

/-- 2-body tensor decomposition of `casimirEnd` on `tensorLieHom ρ₁ ρ₂`. -/
theorem casimirEnd_tensorLieHom
    {B : LinearMap.BilinForm 𝕜 𝔤} (hB_nd : B.Nondegenerate) (hB_symm : B.IsSymm)
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module 𝕜 V₁] [AddCommGroup V₂] [Module 𝕜 V₂]
    (ρ₁ : 𝔤 →ₗ⁅𝕜⁆ Module.End 𝕜 V₁) (ρ₂ : 𝔤 →ₗ⁅𝕜⁆ Module.End 𝕜 V₂) :
    casimirEnd hB_nd (tensorLieHom ρ₁ ρ₂) =
      TensorProduct.map (casimirEnd hB_nd ρ₁) LinearMap.id +
        TensorProduct.map LinearMap.id (casimirEnd hB_nd ρ₂) +
        (2 : 𝕜) • splitCasimirOp hB_nd ρ₁ ρ₂ := by
  let bs := Module.finBasis 𝕜 𝔤
  let ys := B.dualBasis hB_nd bs
  let f : 𝔤 →ₗ[𝕜] 𝔤 →ₗ[𝕜] Module.End 𝕜 (V₁ ⊗[𝕜] V₂) :=
    LinearMap.mk₂ 𝕜 (fun x y ↦ TensorProduct.map (ρ₁ x) (ρ₂ y))
      (fun x₁ x₂ y ↦ by rw [map_add, TensorProduct.map_add_left])
      (fun c x y ↦ by rw [map_smul, TensorProduct.map_smul_left])
      (fun x y₁ y₂ ↦ by rw [map_add, TensorProduct.map_add_right])
      (fun c x y ↦ by rw [map_smul, TensorProduct.map_smul_right])
  have hswap : ∑ k, TensorProduct.map (ρ₁ (ys k)) (ρ₂ (bs k)) =
      ∑ k, TensorProduct.map (ρ₁ (bs k)) (ρ₂ (ys k)) :=
    (sum_apply_dualBasis_swap hB_nd hB_symm f bs).symm
  have hterm : ∀ k, (tensorLieHom ρ₁ ρ₂ (bs k)) ∘ₗ (tensorLieHom ρ₁ ρ₂ (ys k)) =
      TensorProduct.map (ρ₁ (bs k) ∘ₗ ρ₁ (ys k)) LinearMap.id +
      TensorProduct.map LinearMap.id (ρ₂ (bs k) ∘ₗ ρ₂ (ys k)) +
      TensorProduct.map (ρ₁ (bs k)) (ρ₂ (ys k)) + TensorProduct.map (ρ₁ (ys k)) (ρ₂ (bs k)) := by
    intro k
    change (TensorProduct.map (ρ₁ (bs k)) LinearMap.id +
        TensorProduct.map LinearMap.id (ρ₂ (bs k))) ∘ₗ
      (TensorProduct.map (ρ₁ (ys k)) LinearMap.id +
        TensorProduct.map LinearMap.id (ρ₂ (ys k))) = _
    rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add,
      ← TensorProduct.map_comp, ← TensorProduct.map_comp, ← TensorProduct.map_comp,
      ← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id,
      LinearMap.id_comp, LinearMap.comp_id, LinearMap.id_comp, LinearMap.id_comp]
    abel
  simp only [casimirEnd, splitCasimirOp]
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← tensorProduct_map_sum_left, ← tensorProduct_map_sum_right, hswap,
    two_smul]
  abel

end FiniteDim

end GeneralCasimir

section CoordinateCasimir

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]

/-- `tensorLieHom` conjugated by `tensorPiEquiv` equals `kroneckerLieHom`. -/
lemma tensorPiEquiv_conj_tensorLieHom
    {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (ρ₁ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ (ι₁ → ℂ)) (ρ₂ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ (ι₂ → ℂ)) (x : 𝔤) :
    tensorPiEquiv.toLinearMap ∘ₗ tensorLieHom ρ₁ ρ₂ x ∘ₗ tensorPiEquiv.symm.toLinearMap =
      kroneckerLieHom ρ₁ ρ₂ x := by
  classical
  have hkr : kroneckerLieHom ρ₁ ρ₂ x =
      kroneckerMap (ρ₁ x) LinearMap.id + kroneckerMap LinearMap.id (ρ₂ x) := rfl
  rw [hkr]
  apply (Pi.basisFun ℂ (ι₁ × ι₂)).ext; rintro ⟨a, b⟩; funext ⟨a', b'⟩
  simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    tensorPiEquiv_symm_single, tensorLieHom, LieHom.coe_mk, LinearMap.add_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, map_add, tensorPiEquiv_tmul_apply,
    kroneckerMap_single_apply, Pi.add_apply]

variable [FiniteDimensional ℂ 𝔤]

/-- Conjugation of `casimirEnd` on `tensorLieHom` by `tensorPiEquiv` equals
`casimirEnd` on `kroneckerLieHom`. -/
lemma casimirEnd_kroneckerLieHom_eq_conj
    {B : LinearMap.BilinForm ℂ 𝔤} (hB : B.Nondegenerate)
    {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (ρ₁ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ (ι₁ → ℂ)) (ρ₂ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ (ι₂ → ℂ)) :
    casimirEnd hB (kroneckerLieHom ρ₁ ρ₂) =
      tensorPiEquiv.toLinearMap ∘ₗ casimirEnd hB (tensorLieHom ρ₁ ρ₂) ∘ₗ
        tensorPiEquiv.symm.toLinearMap := by
  simp only [casimirEnd, lm_sum_comp, lm_comp_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← tensorPiEquiv_conj_tensorLieHom ρ₁ ρ₂ (Module.finBasis ℂ 𝔤 k),
    ← tensorPiEquiv_conj_tensorLieHom ρ₁ ρ₂ (B.dualBasis hB (Module.finBasis ℂ 𝔤) k)]
  simp only [LinearMap.comp_assoc]; congr 2
  rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
    show tensorPiEquiv.symm.toLinearMap ∘ₗ tensorPiEquiv.toLinearMap = LinearMap.id from by
      ext v; simp,
    LinearMap.id_comp]

/-- Coordinate-space 2-body tensor decomposition of `casimirEnd` on `kroneckerLieHom`. -/
theorem casimirEnd_kroneckerLieHom
    {B : LinearMap.BilinForm ℂ 𝔤} (hB_nd : B.Nondegenerate) (hB_symm : B.IsSymm)
    {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (ρ₁ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ (ι₁ → ℂ)) (ρ₂ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ (ι₂ → ℂ)) :
    casimirEnd hB_nd (kroneckerLieHom ρ₁ ρ₂) =
      kroneckerMap (casimirEnd hB_nd ρ₁) LinearMap.id +
        kroneckerMap LinearMap.id (casimirEnd hB_nd ρ₂) +
        (2 : ℂ) • (tensorPiEquiv.toLinearMap ∘ₗ splitCasimirOp hB_nd ρ₁ ρ₂ ∘ₗ
          tensorPiEquiv.symm.toLinearMap) := by
  rw [casimirEnd_kroneckerLieHom_eq_conj, casimirEnd_tensorLieHom hB_nd hB_symm]
  simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul]
  rfl

end CoordinateCasimir

/-! ### Invariant Form Proportionality and Casimir Scalar on `SoEvenWt r` -/

/-- Proportionality constant `c₀ = ⟨α₀, α₀⟩_inv / 8` between `TauCeti.invForm` on
`soEvenWeightDual` and `soEvenInner4`. -/
@[expose] noncomputable def soEvenInvFormScale (r : ℕ) (hr : 4 ≤ r) : ℂ :=
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  TauCeti.invForm (H := typeDCartan r)
    (soEvenWeightDual r (soEvenSimpleRoot r ⟨0, by omega⟩))
    (soEvenWeightDual r (soEvenSimpleRoot r ⟨0, by omega⟩)) / 8

lemma soEvenInvFormScale_ne_zero (r : ℕ) (hr : 4 ≤ r) : soEvenInvFormScale r hr ≠ 0 := by
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  let b := typeDBasis r hr
  let r0 : (typeDCartan r).root := b.baseSupportEquiv ⟨0, by omega⟩
  have hroot : (r0.1 : Module.Dual ℂ (typeDCartan r)) =
      soEvenWeightDual r (soEvenSimpleRoot r ⟨0, by omega⟩) := by
    rw [soEvenWeightDual_simpleRoot hr ⟨0, by omega⟩]
    exact LieAlgebra.Basis.coe_baseSupportEquiv_apply b ⟨0, by omega⟩
  have hne : TauCeti.invForm (H := typeDCartan r)
      (soEvenWeightDual r (soEvenSimpleRoot r ⟨0, by omega⟩))
      (soEvenWeightDual r (soEvenSimpleRoot r ⟨0, by omega⟩)) ≠ 0 := by
    rw [← hroot]
    exact TauCeti.invForm_self_ne_zero (H := typeDCartan r) ((typeDCartan r).isNonZero_coe_root r0)
  exact div_ne_zero hne (by norm_num)

private lemma soEvenCartanMat_adj_chain {r : ℕ} (hr : 4 ≤ r) {k : ℕ} (hk : k + 1 < r - 1) :
    soEvenCartanMat r ⟨k, by omega⟩ ⟨k + 1, by omega⟩ = -1 := by
  change soEvenCartanPair r (soEvenSimpleRoot r ⟨k + 1, by omega⟩) ⟨k, by omega⟩ = -1
  rw [soEvenCartanPair_eq']
  have hlt : k + 1 < r := by omega
  have hlt2 : k + 1 + 1 < r := by omega
  have h2 : k ≠ k + 1 + 1 := by omega
  simp [hlt, hlt2, soEvenSimpleRootVec_eq', h2]

private lemma soEvenCartanMat_adj_fork {r : ℕ} (hr : 4 ≤ r) :
    soEvenCartanMat r ⟨r - 3, by omega⟩ ⟨r - 1, by omega⟩ = -1 := by
  change soEvenCartanPair r (soEvenSimpleRoot r ⟨r - 1, by omega⟩) ⟨r - 3, by omega⟩ = -1
  rw [soEvenCartanPair_eq']
  have hlt : r - 3 + 1 < r := by omega
  simp only [hlt, ↓reduceDIte, soEvenSimpleRoot_val, soEvenSimpleRootVec_eq']
  have hnot : ¬ (r - 1 + 1 < r) := by omega
  simp only [hnot, ↓reduceIte]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    ite_eq_right (by omega)]
  norm_num

private lemma invForm_simpleRoot_eq_of_adj {r : ℕ} (hr : 4 ≤ r)
    [LieAlgebra.IsKilling ℂ (typeDLie r)] [(typeDCartan r).IsCartanSubalgebra]
    {i j : Fin r} (hadj : soEvenCartanMat r i j = -1) :
    TauCeti.invForm (H := typeDCartan r)
      (soEvenWeightDual r (soEvenSimpleRoot r i))
      (soEvenWeightDual r (soEvenSimpleRoot r i)) =
    TauCeti.invForm (H := typeDCartan r)
      (soEvenWeightDual r (soEvenSimpleRoot r j))
      (soEvenWeightDual r (soEvenSimpleRoot r j)) := by
  let _ := (typeDBasis r hr).isTriangularizable
  let b := typeDBasis r hr
  let P := LieAlgebra.IsKilling.rootSystem (typeDCartan r)
  have hcor : ∀ a c : Fin r,
      (soEvenCartanMat r a c : ℂ) *
        TauCeti.invForm (H := typeDCartan r)
          (soEvenWeightDual r (soEvenSimpleRoot r a))
          (soEvenWeightDual r (soEvenSimpleRoot r a)) =
      2 * TauCeti.invForm (H := typeDCartan r)
        (soEvenWeightDual r (soEvenSimpleRoot r c))
        (soEvenWeightDual r (soEvenSimpleRoot r a)) := fun a c ↦ by
    have h := TauCeti.invForm_coroot (H := typeDCartan r)
      (soEvenWeightDual r (soEvenSimpleRoot r c)) (b.baseSupportEquiv a)
    have hroot : P.root (b.baseSupportEquiv a) = soEvenWeightDual r (soEvenSimpleRoot r a) := by
      rw [LieAlgebra.IsKilling.rootSystem_root_apply, LieAlgebra.Basis.coe_baseSupportEquiv_apply,
        soEvenWeightDual_simpleRoot hr a]
    have hcoroot : P.coroot (b.baseSupportEquiv a) = b.h' a := by
      rw [LieAlgebra.IsKilling.rootSystem_coroot_apply, LieAlgebra.Basis.coroot_eq_h']
    rwa [hroot, hcoroot, soEvenWeightDual_apply_h' hr] at h
  have h1 := hcor i j
  have h2 := hcor j i
  have hji : soEvenCartanMat r j i = -1 := (soEvenCartanMat_symm r j i).trans hadj
  rw [hadj] at h1; rw [hji] at h2
  have hsymm := (TauCeti.invForm_isSymm (H := typeDCartan r)).eq
    (soEvenWeightDual r (soEvenSimpleRoot r j)) (soEvenWeightDual r (soEvenSimpleRoot r i))
  push_cast at h1 h2
  linear_combination -h1 + h2 - 2 * hsymm

private lemma invForm_simpleRoot_self {r : ℕ} (hr : 4 ≤ r)
    [LieAlgebra.IsKilling ℂ (typeDLie r)] [(typeDCartan r).IsCartanSubalgebra] (i : Fin r) :
    TauCeti.invForm (H := typeDCartan r)
      (soEvenWeightDual r (soEvenSimpleRoot r i))
      (soEvenWeightDual r (soEvenSimpleRoot r i)) = 8 * soEvenInvFormScale r hr := by
  have hscale : 8 * soEvenInvFormScale r hr =
      TauCeti.invForm (H := typeDCartan r)
        (soEvenWeightDual r (soEvenSimpleRoot r ⟨0, by omega⟩))
        (soEvenWeightDual r (soEvenSimpleRoot r ⟨0, by omega⟩)) := by
    simp only [soEvenInvFormScale]; ring
  rw [hscale]
  have hchain : ∀ k : ℕ, (hk : k < r - 1) →
      TauCeti.invForm (H := typeDCartan r)
        (soEvenWeightDual r (soEvenSimpleRoot r ⟨k, by omega⟩))
        (soEvenWeightDual r (soEvenSimpleRoot r ⟨k, by omega⟩)) =
      TauCeti.invForm (H := typeDCartan r)
        (soEvenWeightDual r (soEvenSimpleRoot r ⟨0, by omega⟩))
        (soEvenWeightDual r (soEvenSimpleRoot r ⟨0, by omega⟩)) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      exact (invForm_simpleRoot_eq_of_adj hr
        (soEvenCartanMat_adj_chain hr (k := k) hk)).symm.trans (ih (by omega))
  by_cases hi : i.1 < r - 1
  · exact hchain i.1 hi
  · rw [show i = ⟨r - 1, by omega⟩ from Fin.ext (by simp; omega)]
    exact (invForm_simpleRoot_eq_of_adj hr (soEvenCartanMat_adj_fork hr)).symm.trans
      (hchain (r - 3) (by omega))

/-- `TauCeti.invForm` on `soEvenWeightDual` is proportional to `soEvenInner4` with factor
`soEvenInvFormScale r hr`. -/
theorem invForm_soEvenWeightDual {r : ℕ} (hr : 4 ≤ r)
    [LieAlgebra.IsKilling ℂ (typeDLie r)] [(typeDCartan r).IsCartanSubalgebra]
    (w u : SoEvenWt r) :
    TauCeti.invForm (H := typeDCartan r) (soEvenWeightDual r w) (soEvenWeightDual r u) =
      soEvenInvFormScale r hr * (soEvenInner4 w.1 u.1 : ℂ) := by
  let _ := (typeDBasis r hr).isTriangularizable
  let b := typeDBasis r hr
  let P := LieAlgebra.IsKilling.rootSystem (typeDCartan r)
  let L₁ : Module.Dual ℂ (typeDCartan r) →ₗ[ℂ] ℂ :=
    TauCeti.invForm (H := typeDCartan r) (soEvenWeightDual r w)
  let L₂ : Module.Dual ℂ (typeDCartan r) →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦ soEvenInvFormScale r hr *
        ∑ a : Fin r, (w.1 a : ℂ) * (2 * (TauCeti.typeDWeightEquiv (K := ℂ)).symm φ a)
      map_add' := fun φ ψ ↦ by simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c φ ↦ by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hL₂_eval : ∀ z : SoEvenWt r,
      L₂ (soEvenWeightDual r z) = soEvenInvFormScale r hr * (soEvenInner4 w.1 z.1 : ℂ) := by
    intro z
    simp only [L₂, LinearMap.coe_mk, AddHom.coe_mk, soEvenWeightDual_def,
      LinearEquiv.symm_apply_apply, soEvenInner4_eq', Int.cast_sum, Int.cast_mul]
    exact congrArg (soEvenInvFormScale r hr * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  let bs : Module.Basis (Fin r) ℂ (Module.Dual ℂ (typeDCartan r)) :=
    basisOfLinearIndependentOfCardEqFinrank' b.baseSupp b.linearIndependent_baseSupp (by
      simp [TauCeti.finrank_typeDDiagonalCartan])
  have hEq : L₁ = L₂ := by
    apply bs.ext; intro i
    have hbsi : bs i = soEvenWeightDual r (soEvenSimpleRoot r i) := by
      simp only [bs, coe_basisOfLinearIndependentOfCardEqFinrank']
      exact (soEvenWeightDual_simpleRoot hr i).symm
    rw [hbsi, hL₂_eval]
    have hcor := TauCeti.invForm_coroot (H := typeDCartan r)
      (soEvenWeightDual r w) (b.baseSupportEquiv i)
    have hroot : P.root (b.baseSupportEquiv i) = soEvenWeightDual r (soEvenSimpleRoot r i) := by
      rw [LieAlgebra.IsKilling.rootSystem_root_apply, LieAlgebra.Basis.coe_baseSupportEquiv_apply,
        soEvenWeightDual_simpleRoot hr i]
    have hcoroot : P.coroot (b.baseSupportEquiv i) = b.h' i := by
      rw [LieAlgebra.IsKilling.rootSystem_coroot_apply, LieAlgebra.Basis.coroot_eq_h']
    rw [hroot, hcoroot, soEvenWeightDual_apply_h' hr, invForm_simpleRoot_self hr i] at hcor
    have h4 : (soEvenInner4 w.1 (soEvenSimpleRoot r i).1 : ℂ) =
        4 * (soEvenCartanPair r w i : ℂ) := by
      exact_mod_cast soEvenInner4_simpleRoot (by omega : 2 ≤ r) w i
    change TauCeti.invForm (H := typeDCartan r)
      (soEvenWeightDual r w) (soEvenWeightDual r (soEvenSimpleRoot r i)) = _
    rw [h4]; linear_combination -hcor / 2
  have hres := congrArg (fun f : Module.Dual ℂ (typeDCartan r) →ₗ[ℂ] ℂ ↦
    f (soEvenWeightDual r u)) hEq
  rwa [hL₂_eval] at hres

/-- Exact evaluation of `TauCeti.casimirScalar` on `soEvenWeightDual r w`. -/
theorem casimirScalar_soEvenWeightDual {r : ℕ} (hr : 4 ≤ r)
    [LieAlgebra.IsKilling ℂ (typeDLie r)] [(typeDCartan r).IsCartanSubalgebra]
    [LieModule.IsTriangularizable ℂ (typeDCartan r) (typeDLie r)] (w : SoEvenWt r) :
    TauCeti.casimirScalar (typeDBasis r hr).base (soEvenWeightDual r w) =
      soEvenInvFormScale r hr * (soEvenInner4 w.1 (w + soEvenFourRho r).1 : ℂ) := by
  rw [TauCeti.casimirScalar_def, ← soEvenWeightDual_twoRho hr]
  have hsymm := (TauCeti.invForm_isSymm (H := typeDCartan r)).eq
    (soEvenWeightDual r (soEvenTwoRho r)) (soEvenWeightDual r w)
  have h4rho : (2 : ℂ) • soEvenWeightDual r (soEvenTwoRho r) =
      soEvenWeightDual r (soEvenFourRho r) := by
    rw [← two_smul_soEvenTwoRho r, soEvenWeightDual_zsmul]; norm_cast
  have hstep :
      TauCeti.invForm (H := typeDCartan r)
        (soEvenWeightDual r w + soEvenWeightDual r (soEvenTwoRho r))
        (soEvenWeightDual r w + soEvenWeightDual r (soEvenTwoRho r)) -
      TauCeti.invForm (H := typeDCartan r)
        (soEvenWeightDual r (soEvenTwoRho r)) (soEvenWeightDual r (soEvenTwoRho r)) =
      TauCeti.invForm (H := typeDCartan r)
        (soEvenWeightDual r w) (soEvenWeightDual r (w + soEvenFourRho r)) := by
    rw [soEvenWeightDual_add, ← h4rho]
    simp only [map_add, LinearMap.add_apply, map_smul, smul_eq_mul]
    rw [hsymm]; ring
  rw [hstep, invForm_soEvenWeightDual hr w (w + soEvenFourRho r)]

/-! ### Rescaled Classical Casimir and Split Casimir Operators for $\mathfrak{so}_{2r}$ -/

/-- Rescaled Casimir endomorphism `c₀⁻¹ ∑_k ρ(b_k) ∘ ρ(b^k)` for a `typeDLie r`-representation
`ρ` on `V`. -/
@[expose] noncomputable def soEvenCasimirEnd {r : ℕ} (hr : 4 ≤ r)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : typeDLie r →ₗ⁅ℂ⁆ Module.End ℂ V) : Module.End ℂ V :=
  let _ := isKilling_typeDLie r hr
  (soEvenInvFormScale r hr)⁻¹ •
    casimirEnd (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ (typeDLie r)) ρ

/-- Rescaled 2-body split Casimir operator `c₀⁻¹ ∑_k ρ₁(b_k) ⊗ ρ₂(b^k)` on `ι₁ × ι₂ → ℂ`. -/
@[expose] noncomputable def soEvenSplitCasimirOp {r : ℕ} (hr : 4 ≤ r)
    {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (ρ₁ : typeDLie r →ₗ⁅ℂ⁆ Module.End ℂ (ι₁ → ℂ))
    (ρ₂ : typeDLie r →ₗ⁅ℂ⁆ Module.End ℂ (ι₂ → ℂ)) :
    (ι₁ × ι₂ → ℂ) →ₗ[ℂ] (ι₁ × ι₂ → ℂ) :=
  let _ := isKilling_typeDLie r hr
  (soEvenInvFormScale r hr)⁻¹ •
    (tensorPiEquiv.toLinearMap ∘ₗ
      splitCasimirOp (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ (typeDLie r)) ρ₁ ρ₂ ∘ₗ
      tensorPiEquiv.symm.toLinearMap)

/-- Coordinate expansion of `soEvenSplitCasimirOp` in terms of `TauCeti.killingDualBasis`. -/
lemma soEvenSplitCasimirOp_eq {r : ℕ} (hr : 4 ≤ r) [LieAlgebra.IsKilling ℂ (typeDLie r)]
    {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (ρ₁ : typeDLie r →ₗ⁅ℂ⁆ Module.End ℂ (ι₁ → ℂ))
    (ρ₂ : typeDLie r →ₗ⁅ℂ⁆ Module.End ℂ (ι₂ → ℂ)) :
    let bs := Module.finBasis ℂ (typeDLie r)
    soEvenSplitCasimirOp hr ρ₁ ρ₂ =
      (soEvenInvFormScale r hr)⁻¹ •
        ∑ k, kroneckerMap (ρ₁ (bs k)) (ρ₂ (TauCeti.killingDualBasis bs k)) := by
  simp only [soEvenSplitCasimirOp, splitCasimirOp, lm_sum_comp, lm_comp_sum]
  exact congrArg ((soEvenInvFormScale r hr)⁻¹ • ·) (Finset.sum_congr rfl fun _ _ ↦ rfl)

/-- Rescaled classical Casimir operator on `TensorWordIdx L → ℂ`. -/
@[expose] noncomputable def classicalCasimirOp {r : ℕ} (hr : 4 ≤ r) (L : List (MinusculeRep r)) :
    (TensorWordIdx L → ℂ) →ₗ[ℂ] (TensorWordIdx L → ℂ) :=
  soEvenCasimirEnd hr (tensorWordClassicalLieHom hr L)

@[simp] lemma classicalCasimirOp_nil {r : ℕ} (hr : 4 ≤ r) :
    classicalCasimirOp hr ([] : List (MinusculeRep r)) = 0 := by
  simp only [classicalCasimirOp, soEvenCasimirEnd]
  have hzero : tensorWordClassicalLieHom hr ([] : List (MinusculeRep r)) = 0 := rfl
  rw [hzero, casimirEnd_zero, smul_zero]

/-- 2-body tensor decomposition of `soEvenCasimirEnd` on `kroneckerLieHom ρ₁ ρ₂`. -/
lemma soEvenCasimirEnd_kroneckerLieHom {r : ℕ} (hr : 4 ≤ r)
    {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (ρ₁ : typeDLie r →ₗ⁅ℂ⁆ Module.End ℂ (ι₁ → ℂ))
    (ρ₂ : typeDLie r →ₗ⁅ℂ⁆ Module.End ℂ (ι₂ → ℂ)) :
    soEvenCasimirEnd hr (kroneckerLieHom ρ₁ ρ₂) =
      kroneckerMap (soEvenCasimirEnd hr ρ₁) LinearMap.id +
        kroneckerMap LinearMap.id (soEvenCasimirEnd hr ρ₂) +
        (2 : ℂ) • soEvenSplitCasimirOp hr ρ₁ ρ₂ := by
  let _ := isKilling_typeDLie r hr
  have hnd := LieAlgebra.IsKilling.killingForm_nondegenerate ℂ (typeDLie r)
  have hsymm := LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm ℂ (typeDLie r)
    (typeDLie r))
  simp only [soEvenCasimirEnd, soEvenSplitCasimirOp]
  rw [casimirEnd_kroneckerLieHom hnd hsymm ρ₁ ρ₂, smul_add, smul_add,
    kroneckerMap_smul_left, kroneckerMap_smul_right, smul_comm]

private lemma casimirElement_apply_eq {r : ℕ} [LieAlgebra.IsKilling ℂ (typeDLie r)]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule (typeDLie r) V]
    [LieModule ℂ (typeDLie r) V] (v : V) :
    TauCeti.UniversalEnvelopingAlgebra.representation ℂ (typeDLie r) V
        (TauCeti.casimirElement ℂ (typeDLie r)) v =
      ∑ k, ⁅Module.finBasis ℂ (typeDLie r) k,
        ⁅TauCeti.killingDualBasis (Module.finBasis ℂ (typeDLie r)) k, v⁆⁆ := by
  let bs := Module.finBasis ℂ (typeDLie r)
  rw [TauCeti.casimirElement_eq_sum bs, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, mul_apply_eq_comp, TauCeti.UniversalEnvelopingAlgebra.representation_ι,
    TauCeti.UniversalEnvelopingAlgebra.representation_ι]
  rfl

/-- On `ClassicalMinMod M hr`, `soEvenCasimirEnd hr (M.toClassicalLieHom hr)` acts by the scalar
`soEvenInner4 (M.wt M.pMax).1 (M.wt M.pMax + soEvenFourRho r).1`. -/
lemma soEvenCasimirEnd_minuscule {r : ℕ} (hr : 4 ≤ r) (M : MinusculeRep r) :
    soEvenCasimirEnd hr (M.toClassicalLieHom hr) =
      (soEvenInner4 (M.wt M.pMax).1 (M.wt M.pMax + soEvenFourRho r).1 : ℂ) • LinearMap.id := by
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  apply LinearMap.ext; intro v
  have hcas := TauCeti.casimir_smul_of_isHighestWeightVector_of_lieSpan_eq_top
    (ClassicalMinMod.isHighestWeightVector_hwVec M hr)
    (ClassicalMinMod.lieSpan_hwVec_eq_top M hr) ⟨v⟩
  rw [casimirElement_apply_eq] at hcas
  have hval := congrArg ClassicalMinMod.val hcas
  have hsum_val : (∑ k, ⁅Module.finBasis ℂ (typeDLie r) k,
        ⁅TauCeti.killingDualBasis (Module.finBasis ℂ (typeDLie r)) k,
          (⟨v⟩ : ClassicalMinMod M hr)⁆⁆).val =
      (∑ k, M.toClassicalLieHom hr (Module.finBasis ℂ (typeDLie r) k) ∘ₗ
        M.toClassicalLieHom hr
          (TauCeti.killingDualBasis (Module.finBasis ℂ (typeDLie r)) k)) v := by
    change (ClassicalMinMod.toFunEquiv M hr) (∑ k, ⁅Module.finBasis ℂ (typeDLie r) k,
        ⁅TauCeti.killingDualBasis (Module.finBasis ℂ (typeDLie r)) k,
          (⟨v⟩ : ClassicalMinMod M hr)⁆⁆) = _
    rw [map_sum, LinearMap.sum_apply]; rfl
  rw [hsum_val, casimirScalar_soEvenWeightDual hr (M.wt M.pMax)] at hval
  simp only [soEvenCasimirEnd, casimirEnd, LinearMap.smul_apply, LinearMap.id_apply]
  change (soEvenInvFormScale r hr)⁻¹ •
    (∑ k, M.toClassicalLieHom hr (Module.finBasis ℂ (typeDLie r) k) ∘ₗ
      M.toClassicalLieHom hr (TauCeti.killingDualBasis (Module.finBasis ℂ (typeDLie r)) k)) v = _
  rw [hval]
  change (soEvenInvFormScale r hr)⁻¹ • ((soEvenInvFormScale r hr *
    (soEvenInner4 (M.wt M.pMax).1 (M.wt M.pMax + soEvenFourRho r).1 : ℂ)) • v) = _
  rw [smul_smul, inv_mul_cancel_left₀ (soEvenInvFormScale_ne_zero r hr)]

/-- On `ClassicalWordMod L hr`, `classicalCasimirOp hr L` matches the rescaled action of
`TauCeti.casimirElement`. -/
lemma classicalCasimirOp_apply_eq_rep {r : ℕ} (hr : 4 ≤ r)
    [LieAlgebra.IsKilling ℂ (typeDLie r)] (L : List (MinusculeRep r))
    (v : ClassicalWordMod L hr) :
    classicalCasimirOp hr L v.val =
      (soEvenInvFormScale r hr)⁻¹ •
        (TauCeti.UniversalEnvelopingAlgebra.representation ℂ (typeDLie r) (ClassicalWordMod L hr)
          (TauCeti.casimirElement ℂ (typeDLie r)) v).val := by
  rw [casimirElement_apply_eq]
  have hsum_val : (∑ k, ⁅Module.finBasis ℂ (typeDLie r) k,
        ⁅TauCeti.killingDualBasis (Module.finBasis ℂ (typeDLie r)) k, v⁆⁆).val =
      (∑ k, tensorWordClassicalLieHom hr L (Module.finBasis ℂ (typeDLie r) k) ∘ₗ
        tensorWordClassicalLieHom hr L
          (TauCeti.killingDualBasis (Module.finBasis ℂ (typeDLie r)) k)) v.val := by
    change (ClassicalWordMod.toFunEquiv L hr) (∑ k, ⁅Module.finBasis ℂ (typeDLie r) k,
        ⁅TauCeti.killingDualBasis (Module.finBasis ℂ (typeDLie r)) k, v⁆⁆) = _
    rw [map_sum, LinearMap.sum_apply]; rfl
  rw [hsum_val]; rfl

end LieCasimir

/-! ### Parameter-Normalized Derivative Operators and Root-Space Splitting -/

/-- Derivative of a 1-parameter coordinate operator family `f` at `t₀` normalized by the
derivative `deriv γ t₀` of a scalar parameter curve `γ : ℝ → ℂ`. -/
@[expose] noncomputable def normalizedEntryDeriv {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (γ : ℝ → ℂ) (f : ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (t₀ : ℝ) :
    (ι → ℂ) →ₗ[ℂ] (κ → ℂ) :=
  (deriv γ t₀)⁻¹ • entryDeriv f t₀

@[simp] lemma normalizedEntryDeriv_const {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (γ : ℝ → ℂ) (A : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (t₀ : ℝ) :
    normalizedEntryDeriv γ (fun _ ↦ A) t₀ = 0 := by
  simp [normalizedEntryDeriv, entryDeriv_const]

lemma normalizedEntryDeriv_zpow_single {ι κ : Type} [Fintype ι] [DecidableEq ι]
    {γ : ℝ → ℂ} {f : ℝ → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)} {t₀ : ℝ}
    (hγ_diff : DifferentiableAt ℝ γ t₀) (hγ_one : γ t₀ = 1) (hγ_deriv : deriv γ t₀ ≠ 0)
    {q : ι} {p : κ} {n : ℤ} {c : ℂ}
    (hf : ∀ t : ℝ, f t (Pi.single q 1) p = γ t ^ n * c) :
    normalizedEntryDeriv γ f t₀ (Pi.single q 1) p = (n : ℂ) * c := by
  simp only [normalizedEntryDeriv, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    entryDeriv_single_apply]
  have hfun : (fun t : ℝ ↦ f t (Pi.single q 1) p) = fun t : ℝ ↦ γ t ^ n * c := funext hf
  have hpow : HasDerivAt (fun t : ℝ ↦ γ t ^ n) ((n : ℂ) * deriv γ t₀) t₀ := by
    cases n with
    | ofNat m => simpa [hγ_one] using hγ_diff.hasDerivAt.fun_pow m
    | negSucc m =>
      have hp : HasDerivAt (fun t : ℝ ↦ γ t ^ (m + 1)) ((m + 1 : ℂ) * deriv γ t₀) t₀ := by
        simpa [hγ_one] using hγ_diff.hasDerivAt.fun_pow (m + 1)
      have hi := hp.inv (by simp [hγ_one])
      have heq : (fun t : ℝ ↦ γ t ^ Int.negSucc m) = fun t : ℝ ↦ (γ t ^ (m + 1))⁻¹ := by
        funext t; rw [zpow_negSucc]
      rw [heq]
      convert hi using 1
      simp only [hγ_one, one_pow, Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
      ring
  rw [hfun, deriv_mul_const hpow.differentiableAt, hpow.deriv]
  field_simp [hγ_deriv]

/-- Derivative of `piMinPiExt A B` at `t = 0` normalized by `deriv qZeta 0`. -/
@[expose] noncomputable def piDerivOp {r : ℕ} (A B : MinusculeRep r) :
    (A.idx × B.idx → ℂ) →ₗ[ℂ] (A.idx × B.idx → ℂ) :=
  normalizedEntryDeriv qZeta (piMinPiExt A B) 0

/-- Derivative of `thetaMinPiExt A B` at `t = 0` normalized by `deriv qZeta 0`. -/
@[expose] noncomputable def thetaDerivOp {r : ℕ} (A B : MinusculeRep r) :
    (A.idx × B.idx → ℂ) →ₗ[ℂ] (A.idx × B.idx → ℂ) :=
  normalizedEntryDeriv qZeta (thetaMinPiExt A B) 0

lemma deriv_qZeta_zpow_zero (n : ℤ) :
    deriv (fun t : ℝ ↦ qZeta t ^ n) 0 = (n : ℂ) * Real.pi * Complex.I / 4 := by
  simpa using (hasDerivAt_qZeta_zpow n 0).deriv

lemma deriv_qZeta_zero : deriv qZeta 0 = Real.pi * Complex.I / 4 := by
  simpa using deriv_qZeta_zpow_zero 1

lemma deriv_qZeta_zero_ne_zero : deriv qZeta 0 ≠ 0 := by
  rw [deriv_qZeta_zero]
  exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero)
    (by norm_num)

lemma inv_deriv_qZeta_zero : (deriv qZeta 0)⁻¹ = (4 : ℂ) / (Complex.I * Real.pi) := by
  rw [deriv_qZeta_zero]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp [hpi, hI]

lemma piDerivOp_eq_smul {r : ℕ} (A B : MinusculeRep r) :
    piDerivOp A B = ((4 : ℂ) / (Complex.I * Real.pi)) • entryDeriv (piMinPiExt A B) 0 := by
  rw [piDerivOp, normalizedEntryDeriv, inv_deriv_qZeta_zero]

lemma thetaDerivOp_eq_smul {r : ℕ} (A B : MinusculeRep r) :
    thetaDerivOp A B = ((4 : ℂ) / (Complex.I * Real.pi)) • entryDeriv (thetaMinPiExt A B) 0 := by
  rw [thetaDerivOp, normalizedEntryDeriv, inv_deriv_qZeta_zero]

private lemma piMinPiExt_single {r : ℕ} (A B : MinusculeRep r) (t : ℝ) (a : A.idx) (b : B.idx) :
    piMinPiExt A B t (Pi.single (a, b) 1) =
      qZeta t ^ soEvenInner4 (A.wt a).1 (B.wt b).1 • Pi.single (a, b) 1 := by
  change (∑ w₁ ∈ A.wtSupp, ∑ w₂ ∈ B.wtSupp,
      qZeta t ^ soEvenInner4 w₁.1 w₂.1 • kroneckerMap (A.wtProj w₁) (B.wtProj w₂))
    (Pi.single (a, b) 1) = _
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_eq_single (A.wt a)]
  · rw [Finset.sum_eq_single (B.wt b)]
    · congr 1; funext ⟨a', b'⟩
      rw [kroneckerMap_single_apply, A.wtProj_single, B.wtProj_single]
      rcases eq_or_ne a' a with rfl | ha <;> rcases eq_or_ne b' b with rfl | hb <;> simp [*]
    · intro w₂ _ hw₂
      rw [show kroneckerMap (A.wtProj (A.wt a)) (B.wtProj w₂) (Pi.single (a, b) 1) = 0 from by
        funext ⟨a', b'⟩
        rw [kroneckerMap_single_apply, B.wtProj_single]; simp [hw₂.symm], smul_zero]
    · intro h; exact (h (Finset.mem_image_of_mem B.wt (Finset.mem_univ b))).elim
  · intro w₁ _ hw₁
    exact Finset.sum_eq_zero fun w₂ _ ↦ by
      rw [show kroneckerMap (A.wtProj w₁) (B.wtProj w₂) (Pi.single (a, b) 1) = 0 from by
        funext ⟨a', b'⟩
        rw [kroneckerMap_single_apply, A.wtProj_single]; simp [hw₁.symm], smul_zero]
  · intro h; exact (h (Finset.mem_image_of_mem A.wt (Finset.mem_univ a))).elim

@[simp] lemma piMinPiExt_zero {r : ℕ} (A B : MinusculeRep r) :
    piMinPiExt A B 0 = LinearMap.id := by
  apply (Pi.basisFun ℂ (A.idx × B.idx)).ext; rintro ⟨a, b⟩; simp [piMinPiExt_single]

@[simp] lemma thetaMinPiExt_zero {r : ℕ} (A B : MinusculeRep r) :
    thetaMinPiExt A B 0 = LinearMap.id := by
  apply (Pi.basisFun ℂ (A.idx × B.idx)).ext; rintro ⟨a, b⟩
  change (tensorPiEquiv.toLinearMap ∘ₗ MinusculeRep.thetaMinExt A B 0 ∘ₗ
    tensorPiEquiv.symm.toLinearMap) (Pi.basisFun ℂ (A.idx × B.idx) (a, b)) = _
  rw [MinusculeRep.thetaMinExt_zero]; simp

lemma piDerivOp_single {r : ℕ} (A B : MinusculeRep r) (a : A.idx) (b : B.idx) :
    piDerivOp A B (Pi.single (a, b) 1) =
      (soEvenInner4 (A.wt a).1 (B.wt b).1 : ℂ) • Pi.single (a, b) 1 := by
  funext p
  have hdiff : DifferentiableAt ℝ qZeta 0 := by
    have h := (hasDerivAt_qZeta_zpow 1 0).differentiableAt; simpa using h
  have hval := normalizedEntryDeriv_zpow_single hdiff qZeta_zero deriv_qZeta_zero_ne_zero
    (f := piMinPiExt A B) (q := (a, b)) (p := p)
    (n := soEvenInner4 (A.wt a).1 (B.wt b).1)
    (c := (Pi.single (a, b) (1 : ℂ) : A.idx × B.idx → ℂ) p)
    (fun t ↦ by rw [piMinPiExt_single, Pi.smul_apply, smul_eq_mul])
  simpa [piDerivOp, Pi.smul_apply, smul_eq_mul] using hval

lemma prodComm_comp_kroneckerMap {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂]
    (g : (ι₁ → ℂ) →ₗ[ℂ] (ι₁ → ℂ)) (h : (ι₂ → ℂ) →ₗ[ℂ] (ι₂ → ℂ)) :
    (reindexLinear (Equiv.prodComm ι₂ ι₁)).toLinearMap ∘ₗ
        kroneckerMap h g ∘ₗ (reindexLinear (Equiv.prodComm ι₁ ι₂)).toLinearMap =
      kroneckerMap g h := by
  classical
  apply (Pi.basisFun ℂ (ι₁ × ι₂)).ext; rintro ⟨a, b⟩; funext ⟨a', b'⟩
  simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    reindexLinear_single, Equiv.prodComm_apply, Prod.swap_prod_mk, reindexLinear_apply,
    Equiv.prodComm_symm, kroneckerMap_single_apply]
  ring

lemma swap_piDerivOp_swap {r : ℕ} (A B : MinusculeRep r) :
    (reindexLinear (Equiv.prodComm B.idx A.idx)).toLinearMap ∘ₗ
        piDerivOp B A ∘ₗ (reindexLinear (Equiv.prodComm A.idx B.idx)).toLinearMap =
      piDerivOp A B := by
  apply (Pi.basisFun ℂ (A.idx × B.idx)).ext; rintro ⟨a, b⟩
  simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    reindexLinear_single, Equiv.prodComm_apply, Prod.swap_prod_mk, piDerivOp_single, map_smul,
    soEvenInner4_comm (B.wt b).1 (A.wt a).1]

section LieRootSplitting

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Bilinear pairing `(x, y) ↦ ρ_A(x) ⊗ ρ_B(y)` on `typeDLie r`. -/
@[expose] noncomputable def kronBilin {r : ℕ} (hr : 4 ≤ r) (A B : MinusculeRep r) :
    typeDLie r →ₗ[ℂ] typeDLie r →ₗ[ℂ] Module.End ℂ (A.idx × B.idx → ℂ) :=
  LinearMap.mk₂ ℂ (fun x y ↦ kroneckerMap (A.toClassicalLieHom hr x) (B.toClassicalLieHom hr y))
    (fun x₁ x₂ y ↦ by rw [map_add, kroneckerMap_add_left])
    (fun c x y ↦ by rw [map_smul, kroneckerMap_smul_left])
    (fun x y₁ y₂ ↦ by rw [map_add, kroneckerMap_add_right])
    (fun c x y ↦ by rw [map_smul, kroneckerMap_smul_right])

private lemma kronBilin_apply {r : ℕ} (hr : 4 ≤ r) (A B : MinusculeRep r) (x y : typeDLie r) :
    kronBilin hr A B x y =
      kroneckerMap (A.toClassicalLieHom hr x) (B.toClassicalLieHom hr y) := rfl

/-- Zero-weight (Cartan) part of `soEvenSplitCasimirOp` on `A ⊗ B`. -/
@[expose] noncomputable def splitZero {r : ℕ} (hr : 4 ≤ r) (A B : MinusculeRep r) :
    (A.idx × B.idx → ℂ) →ₗ[ℂ] (A.idx × B.idx → ℂ) :=
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  let _ := Classical.decEq (LieModule.Weight ℂ (typeDCartan r) (typeDLie r))
  let bs := Module.finBasis ℂ (typeDLie r)
  let ys := TauCeti.killingDualBasis bs
  (soEvenInvFormScale r hr)⁻¹ •
    ∑ χ ∈ Finset.univ \ (typeDCartan r).root, ∑ k,
      kronBilin hr A B
        (TauCeti.genWeightSpaceProjection ℂ (typeDCartan r) (typeDLie r) χ (bs k))
        (TauCeti.genWeightSpaceProjection ℂ (typeDCartan r) (typeDLie r) (-χ) (ys k))

/-- Positive-root part of `soEvenSplitCasimirOp` on `A ⊗ B`. -/
@[expose] noncomputable def splitPos {r : ℕ} (hr : 4 ≤ r) (A B : MinusculeRep r) :
    (A.idx × B.idx → ℂ) →ₗ[ℂ] (A.idx × B.idx → ℂ) :=
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  let bs := Module.finBasis ℂ (typeDLie r)
  let ys := TauCeti.killingDualBasis bs
  (soEvenInvFormScale r hr)⁻¹ •
    ∑ α ∈ TauCeti.posRootsFinset (LieAlgebra.IsKilling.rootSystem (typeDCartan r))
        (typeDBasis r hr).base, ∑ k,
      kronBilin hr A B
        (TauCeti.genWeightSpaceProjection ℂ (typeDCartan r) (typeDLie r) α.1 (bs k))
        (TauCeti.genWeightSpaceProjection ℂ (typeDCartan r) (typeDLie r) (-α.1) (ys k))

/-- Negative-root part of `soEvenSplitCasimirOp` on `A ⊗ B`. -/
@[expose] noncomputable def splitNeg {r : ℕ} (hr : 4 ≤ r) (A B : MinusculeRep r) :
    (A.idx × B.idx → ℂ) →ₗ[ℂ] (A.idx × B.idx → ℂ) :=
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  let _ := Classical.decEq (typeDCartan r).root
  let bs := Module.finBasis ℂ (typeDLie r)
  let ys := TauCeti.killingDualBasis bs
  (soEvenInvFormScale r hr)⁻¹ •
    ∑ α ∈ Finset.univ \ TauCeti.posRootsFinset (LieAlgebra.IsKilling.rootSystem (typeDCartan r))
        (typeDBasis r hr).base, ∑ k,
      kronBilin hr A B
        (TauCeti.genWeightSpaceProjection ℂ (typeDCartan r) (typeDLie r) α.1 (bs k))
        (TauCeti.genWeightSpaceProjection ℂ (typeDCartan r) (typeDLie r) (-α.1) (ys k))

lemma splitCasimirOp_eq_zero_add_pos_add_neg {r : ℕ} (hr : 4 ≤ r) (A B : MinusculeRep r) :
    soEvenSplitCasimirOp hr (A.toClassicalLieHom hr) (B.toClassicalLieHom hr) =
      splitZero hr A B + splitPos hr A B + splitNeg hr A B := by
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  let _ := Classical.decEq (LieModule.Weight ℂ (typeDCartan r) (typeDLie r))
  let _ := Classical.decEq (typeDCartan r).root
  let bs := Module.finBasis ℂ (typeDLie r)
  let P := LieAlgebra.IsKilling.rootSystem (typeDCartan r)
  rw [soEvenSplitCasimirOp_eq hr]
  simp only [splitZero, splitPos, splitNeg]
  rw [← smul_add, ← smul_add]
  congr 1
  simp only [← kronBilin_apply]
  rw [TauCeti.sum_apply_killingDualBasis_eq_sum_weight (typeDCartan r) (kronBilin hr A B) bs,
    ← Finset.sum_sdiff (Finset.subset_univ (typeDCartan r).root), add_assoc]
  congr 1
  rw [← Finset.sum_coe_sort (typeDCartan r).root,
    ← Finset.sum_sdiff (Finset.subset_univ (TauCeti.posRootsFinset P (typeDBasis r hr).base)),
    add_comm]

private lemma sum_killingExtend_mul_killingExtend_polarized {r : ℕ}
    [LieAlgebra.IsKilling ℂ (typeDLie r)] [(typeDCartan r).IsCartanSubalgebra]
    (lam mu : Module.Dual ℂ (typeDCartan r)) :
    let bs := Module.finBasis ℂ (typeDLie r)
    ∑ k, TauCeti.killingExtend lam (bs k) *
        TauCeti.killingExtend mu (TauCeti.killingDualBasis bs k) =
      TauCeti.invForm (H := typeDCartan r) lam mu := by
  let bs := Module.finBasis ℂ (typeDLie r)
  have hrep := congrArg (TauCeti.killingExtend mu)
    (LinearMap.BilinForm.sum_apply_smul_dualBasis
      (LieAlgebra.IsKilling.killingForm_nondegenerate ℂ (typeDLie r)) bs
      (((LieAlgebra.IsKilling.cartanEquivDual (typeDCartan r)).symm lam : typeDCartan r) :
        typeDLie r))
  rw [map_sum] at hrep
  simp only [map_smul, smul_eq_mul, ← TauCeti.killingExtend_apply] at hrep
  rw [(TauCeti.invForm_isSymm (H := typeDCartan r)).eq lam mu,
    TauCeti.invForm_apply_apply, ← TauCeti.killingExtend_apply_cartan mu, ← hrep]

private lemma sum_killingExtend_proj_mul_polarized {r : ℕ}
    [LieAlgebra.IsKilling ℂ (typeDLie r)] [(typeDCartan r).IsCartanSubalgebra]
    [LieModule.IsTriangularizable ℂ (typeDCartan r) (typeDLie r)]
    (lam mu : Module.Dual ℂ (typeDCartan r)) (x y : typeDLie r) :
    ∑ χ : LieModule.Weight ℂ (typeDCartan r) (typeDLie r),
      TauCeti.killingExtend lam
        (TauCeti.genWeightSpaceProjection ℂ (typeDCartan r) (typeDLie r) χ x) *
      TauCeti.killingExtend mu
        (TauCeti.genWeightSpaceProjection ℂ (typeDCartan r) (typeDLie r) χ y) =
      TauCeti.killingExtend lam x * TauCeti.killingExtend mu y := by
  conv_rhs =>
    rw [← TauCeti.sum_genWeightSpaceProjection_apply (K := ℂ) (L := typeDCartan r) x,
      ← TauCeti.sum_genWeightSpaceProjection_apply (K := ℂ) (L := typeDCartan r) y]
  rw [map_sum, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun χ _ ↦ (Finset.sum_eq_single
    (f := fun ψ : LieModule.Weight ℂ (typeDCartan r) (typeDLie r) ↦
      TauCeti.killingExtend lam
        (TauCeti.genWeightSpaceProjection ℂ (typeDCartan r) (typeDLie r) χ x) *
      TauCeti.killingExtend mu
        (TauCeti.genWeightSpaceProjection ℂ (typeDCartan r) (typeDLie r) ψ y))
    χ (fun ψ _ hψ ↦ ?_) (fun h ↦ absurd (Finset.mem_univ χ) h)).symm
  by_cases hχ : χ.IsZero
  · exact mul_eq_zero_of_right _ (TauCeti.killingExtend_apply_eq_zero mu (χ := ψ)
      (fun hz ↦ hψ (LieModule.Weight.ext fun z ↦ by rw [hz.eq, hχ.eq]))
      (TauCeti.genWeightSpaceProjection_apply_mem ψ y))
  · exact mul_eq_zero_of_left
      (TauCeti.killingExtend_apply_eq_zero lam hχ
        (TauCeti.genWeightSpaceProjection_apply_mem χ x)) _

lemma splitZero_eq_piDerivOp {r : ℕ} (hr : 4 ≤ r) (A B : MinusculeRep r) :
    splitZero hr A B = piDerivOp A B := by
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  let _ := Classical.decEq (LieModule.Weight ℂ (typeDCartan r) (typeDLie r))
  let bs := Module.finBasis ℂ (typeDLie r)
  let ys := TauCeti.killingDualBasis bs
  apply (Pi.basisFun ℂ (A.idx × B.idx)).ext; rintro ⟨a, b⟩
  rw [Pi.basisFun_apply, piDerivOp_single]
  let lam := soEvenWeightDual r (A.wt a)
  let mu := soEvenWeightDual r (B.wt b)
  let u : LieModule.Weight ℂ (typeDCartan r) (typeDLie r) → ℂ := fun χ ↦
    ∑ k, TauCeti.killingExtend lam
        (TauCeti.genWeightSpaceProjection ℂ (typeDCartan r) (typeDLie r) χ (bs k)) *
      TauCeti.killingExtend mu
        (TauCeti.genWeightSpaceProjection ℂ (typeDCartan r) (typeDLie r) χ (ys k))
  have hu_root : ∀ χ ∈ (typeDCartan r).root, u χ = 0 := fun χ hχ ↦
    Finset.sum_eq_zero fun k _ ↦ mul_eq_zero_of_left
      (TauCeti.killingExtend_apply_eq_zero lam ((typeDCartan r).isNonZero_coe_root ⟨χ, hχ⟩)
        (TauCeti.genWeightSpaceProjection_apply_mem χ (bs k))) _
  have hu_total : ∑ χ : LieModule.Weight ℂ (typeDCartan r) (typeDLie r), u χ =
      TauCeti.invForm (H := typeDCartan r) lam mu := by
    dsimp only [u]
    rw [Finset.sum_comm, ← sum_killingExtend_mul_killingExtend_polarized lam mu]
    exact Finset.sum_congr rfl fun k _ ↦ sum_killingExtend_proj_mul_polarized lam mu (bs k) (ys k)
  have hterm : ∀ χ ∈ Finset.univ \ (typeDCartan r).root,
      (∑ k, kronBilin hr A B
        (TauCeti.genWeightSpaceProjection ℂ (typeDCartan r) (typeDLie r) χ (bs k))
        (TauCeti.genWeightSpaceProjection ℂ (typeDCartan r) (typeDLie r) (-χ) (ys k)))
          (Pi.single (a, b) 1) = u χ • Pi.single (a, b) 1 := by
    intro χ hχ
    have hz : χ.IsZero :=
      not_not.mp (by simpa [LieSubalgebra.root] using (Finset.mem_sdiff.mp hχ).2)
    have hmemH : ∀ z : typeDLie r,
        TauCeti.genWeightSpaceProjection ℂ (typeDCartan r) (typeDLie r) χ z ∈ typeDCartan r := by
      intro z
      have hm := TauCeti.genWeightSpaceProjection_apply_mem (K := ℂ) (L := typeDCartan r) χ z
      rw [hz.eq] at hm; change _ ∈ LieAlgebra.rootSpace (typeDCartan r) 0 at hm
      rwa [LieAlgebra.rootSpace_zero_eq, LieSubalgebra.mem_toLieSubmodule] at hm
    have hneg : -χ = χ := LieModule.Weight.ext fun z ↦ by simp [hz.eq]
    rw [hneg, LinearMap.sum_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    let xH : typeDCartan r := ⟨_, hmemH (bs k)⟩
    let yH : typeDCartan r := ⟨_, hmemH (ys k)⟩
    have hA : A.toClassicalLieHom hr (xH : typeDLie r) (Pi.single a 1) = lam xH • Pi.single a 1 :=
      congrArg ClassicalMinMod.val (ClassicalMinMod.cartan_bracket_single (M := A) (hr := hr) a xH)
    have hB : B.toClassicalLieHom hr (yH : typeDLie r) (Pi.single b 1) = mu yH • Pi.single b 1 :=
      congrArg ClassicalMinMod.val (ClassicalMinMod.cartan_bracket_single (M := B) (hr := hr) b yH)
    funext ⟨a', b'⟩
    change kroneckerMap (A.toClassicalLieHom hr (xH : typeDLie r))
        (B.toClassicalLieHom hr (yH : typeDLie r)) (Pi.single (a, b) 1) (a', b') =
      ((TauCeti.killingExtend lam (xH : typeDLie r) * TauCeti.killingExtend mu (yH : typeDLie r)) •
        Pi.single (a, b) (1 : ℂ)) (a', b')
    rw [kroneckerMap_single_apply, hA, hB,
      TauCeti.killingExtend_apply_cartan lam xH, TauCeti.killingExtend_apply_cartan mu yH]
    rcases eq_or_ne a' a with rfl | ha <;> rcases eq_or_ne b' b with rfl | hb <;> simp [*]
  simp only [splitZero, LinearMap.smul_apply]
  rw [LinearMap.sum_apply, Finset.sum_congr rfl hterm, ← Finset.sum_smul]
  have hsum_eq : ∑ χ ∈ Finset.univ \ (typeDCartan r).root, u χ =
      TauCeti.invForm (H := typeDCartan r) lam mu := by
    rw [← hu_total, ← Finset.sum_sdiff (Finset.subset_univ (typeDCartan r).root),
      Finset.sum_eq_zero hu_root, add_zero]
  rw [hsum_eq, invForm_soEvenWeightDual hr (A.wt a) (B.wt b), smul_smul,
    inv_mul_cancel_left₀ (soEvenInvFormScale_ne_zero r hr)]

lemma swap_splitPos_swap {r : ℕ} (hr : 4 ≤ r) (A B : MinusculeRep r) :
    (reindexLinear (Equiv.prodComm B.idx A.idx)).toLinearMap ∘ₗ
        splitPos hr B A ∘ₗ (reindexLinear (Equiv.prodComm A.idx B.idx)).toLinearMap =
      splitNeg hr A B := by
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  let _ := Classical.decEq (typeDCartan r).root
  let bs := Module.finBasis ℂ (typeDLie r)
  let ys := TauCeti.killingDualBasis bs
  let P := LieAlgebra.IsKilling.rootSystem (typeDCartan r)
  have hneg_refl : ∀ α : (typeDCartan r).root, (P.reflectionPerm α α).1 = -α.1 := fun α ↦ by
    apply LieModule.Weight.ext; intro h
    have hroot : P.root (P.reflectionPerm α α) = -P.root α := by
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
    simpa only [P, LieAlgebra.IsKilling.rootSystem_root_apply, LinearMap.neg_apply,
      LieModule.Weight.toLinear_apply, LieModule.Weight.coe_neg, Pi.neg_apply] using
      congrArg (fun f : Module.Dual ℂ (typeDCartan r) ↦ f h) hroot
  have hterm : ∀ α : (typeDCartan r).root,
      (reindexLinear (Equiv.prodComm B.idx A.idx)).toLinearMap ∘ₗ
        (∑ k, kronBilin hr B A
          (TauCeti.genWeightSpaceProjection ℂ (typeDCartan r) (typeDLie r) α.1 (bs k))
          (TauCeti.genWeightSpaceProjection ℂ (typeDCartan r) (typeDLie r) (-α.1) (ys k))) ∘ₗ
        (reindexLinear (Equiv.prodComm A.idx B.idx)).toLinearMap =
      ∑ k, kronBilin hr A B
        (TauCeti.genWeightSpaceProjection ℂ (typeDCartan r) (typeDLie r) (-α.1) (bs k))
        (TauCeti.genWeightSpaceProjection ℂ (typeDCartan r) (typeDLie r) α.1 (ys k)) := by
    intro α
    rw [lm_sum_comp, lm_comp_sum, Finset.sum_congr rfl fun k _ ↦
      show (reindexLinear (Equiv.prodComm B.idx A.idx)).toLinearMap ∘ₗ
          kronBilin hr B A _ _ ∘ₗ
          (reindexLinear (Equiv.prodComm A.idx B.idx)).toLinearMap =
        kronBilin hr A B _ _ from prodComm_comp_kroneckerMap _ _]
    exact (sum_apply_killingDualBasis_swap ((kronBilin hr A B).compl₁₂
      (TauCeti.genWeightSpaceProjection ℂ (typeDCartan r) (typeDLie r) (-α.1))
      (TauCeti.genWeightSpaceProjection ℂ (typeDCartan r) (typeDLie r) α.1)) bs).symm
  simp only [splitPos, splitNeg]
  rw [LinearMap.smul_comp, LinearMap.comp_smul]
  congr 1
  rw [lm_sum_comp, lm_comp_sum, Finset.sum_congr rfl fun α _ ↦ hterm α]
  refine Finset.sum_nbij (fun α : (typeDCartan r).root ↦ P.reflectionPerm α α)
    (fun α hα ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hpos ↦
      TauCeti.reflectionPerm_self_notMem_posRoots P (typeDBasis r hr).base
        ((TauCeti.mem_posRootsFinset P (typeDBasis r hr).base α).mp hα)
        ((TauCeti.mem_posRootsFinset P (typeDBasis r hr).base _).mp hpos)⟩)
    (fun _ _ _ _ h ↦ (TauCeti.reflectionPerm_self_involutive P).injective h) (fun β hβ ↦ ?_)
    (fun α _ ↦ by rw [hneg_refl α, neg_neg])
  have hneg : β ∈ TauCeti.negRoots P (typeDBasis r hr).base :=
    (TauCeti.not_mem_posRoots_iff_mem_negRoots P (typeDBasis r hr).base β).mp fun hpos ↦
      (Finset.mem_sdiff.mp hβ).2 ((TauCeti.mem_posRootsFinset P (typeDBasis r hr).base β).mpr hpos)
  exact ⟨P.reflectionPerm β β, (TauCeti.mem_posRootsFinset P (typeDBasis r hr).base _).mpr
    ((TauCeti.reflectionPerm_self_mem_posRoots_iff_mem_negRoots P
      (typeDBasis r hr).base β).mpr hneg),
    TauCeti.reflectionPerm_self_involutive P β⟩

private lemma minMod_cartan_apply_coord {r : ℕ} (hr : 4 ≤ r) (M : MinusculeRep r)
    (h : typeDCartan r) (v : ClassicalMinMod M hr) (q : M.idx) :
    (⁅(h : typeDLie r), v⁆).val q = soEvenWeightDual r (M.wt q) h * v.val q := by
  have hdecomp : v = ∑ p : M.idx, v.val p • (⟨Pi.single p 1⟩ : ClassicalMinMod M hr) := by
    apply (ClassicalMinMod.toFunEquiv M hr).injective; rw [map_sum]
    change v.val = _; conv_lhs => rw [← Finset.univ_sum_single v.val]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [map_smul]; change Pi.single p (v.val p) = v.val p • Pi.single p 1
      ext; simp [Pi.single_apply]
  conv_lhs => rw [hdecomp]
  rw [lie_sum, Finset.sum_congr rfl fun p _ ↦ by
    rw [lie_smul, ClassicalMinMod.cartan_bracket_single]]
  have h2 := (congrFun (map_sum (ClassicalMinMod.toFunEquiv M hr)
    (fun p : M.idx ↦ v.val p • (soEvenWeightDual r (M.wt p) h •
      (⟨Pi.single p 1⟩ : ClassicalMinMod M hr))) Finset.univ) q).trans (Finset.sum_apply q _ _)
  rw [show (∑ p : M.idx, v.val p • (soEvenWeightDual r (M.wt p) h •
      (⟨Pi.single p 1⟩ : ClassicalMinMod M hr))).val q = _ from h2, Finset.sum_eq_single q]
  · change v.val q * (soEvenWeightDual r (M.wt q) h * (Pi.single q (1 : ℂ) : M.idx → ℂ) q) = _
    simp [mul_comm]
  · intro p _ hpq
    change v.val p * (soEvenWeightDual r (M.wt p) h * (Pi.single p (1 : ℂ) : M.idx → ℂ) q) = 0
    simp [Pi.single_eq_of_ne (Ne.symm hpq)]
  · intro hq; exact (hq (Finset.mem_univ q)).elim

private lemma rootSpace_action_wt {r : ℕ} (hr : 4 ≤ r) (M : MinusculeRep r)
    {χ : Module.Dual ℂ (typeDCartan r)} {x : typeDLie r}
    (hx : x ∈ LieAlgebra.rootSpace (typeDCartan r) (χ : typeDCartan r → ℂ))
    {p q : M.idx} (hne : M.toClassicalLieHom hr x (Pi.single p 1) q ≠ 0) :
    soEvenWeightDual r (M.wt q) = soEvenWeightDual r (M.wt p) + χ := by
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  have hx_eig : ∀ h : typeDCartan r, ⁅(h : typeDLie r), x⁆ = χ h • x :=
    TauCeti.mem_genWeightSpace_iff_forall_lie_eq_smul.mp hx
  ext h
  let ep : ClassicalMinMod M hr := ⟨Pi.single p 1⟩
  let v : ClassicalMinMod M hr := ⁅x, ep⁆
  have hv_leib : ⁅(h : typeDLie r), v⁆ = (χ h + soEvenWeightDual r (M.wt p) h) • v := by
    dsimp only [v]
    rw [leibniz_lie, hx_eig h, smul_lie, ClassicalMinMod.cartan_bracket_single, lie_smul, add_smul]
  have hq2 : (⁅(h : typeDLie r), v⁆).val q = (χ h + soEvenWeightDual r (M.wt p) h) * v.val q :=
    congrFun (congrArg ClassicalMinMod.val hv_leib) q
  rw [minMod_cartan_apply_coord hr M h v q] at hq2
  have hval : v.val q = M.toClassicalLieHom hr x (Pi.single p 1) q := rfl
  rw [hval] at hq2
  have hscalar := mul_right_cancel₀ hne hq2
  simp only [LinearMap.add_apply]; rw [add_comm]; exact hscalar

private lemma posRoot_exists_soEvenWt {r : ℕ} (hr : 4 ≤ r)
    [LieAlgebra.IsKilling ℂ (typeDLie r)] [(typeDCartan r).IsCartanSubalgebra]
    [LieModule.IsTriangularizable ℂ (typeDCartan r) (typeDLie r)]
    {α : (typeDCartan r).root}
    (hα : α ∈ TauCeti.posRootsFinset (LieAlgebra.IsKilling.rootSystem (typeDCartan r))
        (typeDBasis r hr).base) :
    ∃ w : SoEvenWt r,
      (α.1 : Module.Dual ℂ (typeDCartan r)) = soEvenWeightDual r w ∧
      8 ≤ soEvenInner4 w.1 (soEvenFourRho r).1 := by
  let P := LieAlgebra.IsKilling.rootSystem (typeDCartan r)
  have hcone := TauCeti.root_mem_posRootCone_of_mem_posRoots P (typeDBasis r hr).base
    ((TauCeti.mem_posRootsFinset P (typeDBasis r hr).base α).mp hα)
  rw [LieAlgebra.IsKilling.rootSystem_root_apply] at hcone
  obtain ⟨c, hc⟩ := exists_nat_combo_of_mem_posRootCone hr hcone
  let w : SoEvenWt r := ∑ i : Fin r, (c i : ℤ) • soEvenSimpleRoot r i
  refine ⟨w, hc, ?_⟩
  have hht : soEvenInner4 w.1 (soEvenFourRho r).1 = 8 * ∑ i : Fin r, (c i : ℤ) := by
    have hlin : ∀ s : Finset (Fin r),
        soEvenInner4 (∑ i ∈ s, (c i : ℤ) • soEvenSimpleRoot r i).1 (soEvenFourRho r).1 =
          ∑ i ∈ s, 8 * (c i : ℤ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, AddSubgroup.coe_add,
          soEvenInner4_add_left, ih]
        congr 1
        change soEvenInner4 ((c a : ℤ) • (soEvenSimpleRoot r a).1) (soEvenFourRho r).1 = _
        rw [soEvenInner4_smul_left, soEvenInner4_comm,
          soEvenInner4_simpleRoot (by omega : 2 ≤ r),
          soEvenCartanPair_fourRho (by omega : 2 ≤ r)]
        ring
    rw [hlin, ← Finset.mul_sum]
  have hnz : ∃ i : Fin r, c i ≠ 0 := by
    by_contra hall; push Not at hall
    have hw0 : w = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
    change (α.1 : Module.Dual ℂ (typeDCartan r)) = soEvenWeightDual r w at hc
    rw [hw0, soEvenWeightDual_zero] at hc
    exact LieModule.Weight.coe_toLinear_ne_zero_iff.mpr ((typeDCartan r).isNonZero_coe_root α) hc
  rcases hnz with ⟨i0, hi0⟩
  have hge1 : 1 ≤ ∑ i : Fin r, (c i : ℤ) :=
    (by omega : (1 : ℤ) ≤ (c i0 : ℤ)).trans
      (Finset.single_le_sum (fun j _ ↦ Int.natCast_nonneg (c j)) (Finset.mem_univ i0))
  omega

private lemma kronBilin_proj_support {r : ℕ} (hr : 4 ≤ r)
    [LieAlgebra.IsKilling ℂ (typeDLie r)] [(typeDCartan r).IsCartanSubalgebra]
    [LieModule.IsTriangularizable ℂ (typeDCartan r) (typeDLie r)]
    (A B : MinusculeRep r) {a a' : A.idx} {b b' : B.idx} {α : (typeDCartan r).root}
    (hα : α ∈ TauCeti.posRootsFinset (LieAlgebra.IsKilling.rootSystem (typeDCartan r))
        (typeDBasis r hr).base)
    {x y : typeDLie r}
    (hx : x ∈ LieAlgebra.rootSpace (typeDCartan r)
      ((α.1 : Module.Dual ℂ (typeDCartan r)) : typeDCartan r → ℂ))
    (hy : y ∈ LieAlgebra.rootSpace (typeDCartan r)
      ((-(α.1 : Module.Dual ℂ (typeDCartan r))) : typeDCartan r → ℂ))
    (hterm : kronBilin hr A B x y (Pi.single (a, b) 1) (a', b') ≠ 0) :
    A.wt a' + B.wt b' = A.wt a + B.wt b ∧
      soEvenInner4 (A.wt a).1 (soEvenFourRho r).1 + 8 ≤
        soEvenInner4 (A.wt a').1 (soEvenFourRho r).1 := by
  rw [kronBilin_apply, kroneckerMap_single_apply] at hterm
  have hwtA := rootSpace_action_wt hr A (χ := (α.1 : Module.Dual ℂ (typeDCartan r))) hx
    (left_ne_zero_of_mul hterm)
  have hwtB := rootSpace_action_wt hr B (χ := -(α.1 : Module.Dual ℂ (typeDCartan r))) hy
    (right_ne_zero_of_mul hterm)
  obtain ⟨w, hw_eq, hw_ht⟩ := posRoot_exists_soEvenWt hr hα
  have hAeq : A.wt a' = A.wt a + w := by
    apply soEvenWeightDual_injective r; rw [soEvenWeightDual_add, ← hw_eq]; exact hwtA
  have hBeq : B.wt b' = B.wt b - w := by
    apply soEvenWeightDual_injective r
    rw [soEvenWeightDual_sub, ← hw_eq, sub_eq_add_neg]; exact hwtB
  refine ⟨Subtype.ext (funext fun j ↦ ?_), ?_⟩
  · rw [hAeq, hBeq]
    change (A.wt a).1 j + w.1 j + ((B.wt b).1 j - w.1 j) = (A.wt a).1 j + (B.wt b).1 j; ring
  · rw [hAeq, AddSubgroup.coe_add, soEvenInner4_add_left]; omega

lemma splitPos_support {r : ℕ} (hr : 4 ≤ r) (A B : MinusculeRep r)
    {a a' : A.idx} {b b' : B.idx}
    (hne : splitPos hr A B (Pi.single (a, b) 1) (a', b') ≠ 0) :
    A.wt a' + B.wt b' = A.wt a + B.wt b ∧
      soEvenInner4 (A.wt a).1 (soEvenFourRho r).1 + 8 ≤
        soEvenInner4 (A.wt a').1 (soEvenFourRho r).1 := by
  let _ := isKilling_typeDLie r hr
  let _ := (typeDBasis r hr).isCartanSubalgebra
  let _ := (typeDBasis r hr).isTriangularizable
  by_contra hnot; apply hne
  simp only [splitPos, LinearMap.smul_apply, Pi.smul_apply, LinearMap.sum_apply, Finset.sum_apply]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun α hα ↦ Finset.sum_eq_zero fun k _ ↦ ?_)
  by_contra hterm
  have hχ1 : (α.1 : typeDCartan r → ℂ) =
      ((α.1 : Module.Dual ℂ (typeDCartan r)) : typeDCartan r → ℂ) :=
    funext fun h ↦ (LieModule.Weight.toLinear_apply ℂ (typeDCartan r) (typeDLie r) α.1 h).symm
  have hχ2 : ((-α.1 : LieModule.Weight ℂ (typeDCartan r) (typeDLie r)) : typeDCartan r → ℂ) =
      ((-(α.1 : Module.Dual ℂ (typeDCartan r))) : typeDCartan r → ℂ) :=
    funext fun h ↦ by
      simp only [LieModule.Weight.coe_neg, Pi.neg_apply, LieModule.Weight.toLinear_apply]
  have hx := TauCeti.genWeightSpaceProjection_apply_mem (K := ℂ) (L := typeDCartan r) α.1
    (Module.finBasis ℂ (typeDLie r) k)
  have hy := TauCeti.genWeightSpaceProjection_apply_mem (K := ℂ) (L := typeDCartan r) (-α.1)
    (TauCeti.killingDualBasis (Module.finBasis ℂ (typeDLie r)) k)
  rw [hχ1] at hx; rw [hχ2] at hy
  exact hnot (kronBilin_proj_support hr A B hα hx hy hterm)

private lemma splitNeg_support {r : ℕ} (hr : 4 ≤ r) (A B : MinusculeRep r)
    {a a' : A.idx} {b b' : B.idx}
    (hne : splitNeg hr A B (Pi.single (a, b) 1) (a', b') ≠ 0) :
    A.wt a' + B.wt b' = A.wt a + B.wt b ∧
      soEvenInner4 (A.wt a').1 (soEvenFourRho r).1 + 8 ≤
        soEvenInner4 (A.wt a).1 (soEvenFourRho r).1 := by
  rw [← swap_splitPos_swap hr A B] at hne
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, reindexLinear_single,
    Equiv.prodComm_apply, Prod.swap_prod_mk, reindexLinear_apply, Equiv.prodComm_symm] at hne
  have h := splitPos_support hr B A hne
  have hsum : A.wt a' + B.wt b' = A.wt a + B.wt b := by rw [add_comm (A.wt a'), h.1, add_comm]
  refine ⟨hsum, ?_⟩
  have hht_eq : soEvenInner4 (A.wt a').1 (soEvenFourRho r).1 +
      soEvenInner4 (B.wt b').1 (soEvenFourRho r).1 =
      soEvenInner4 (A.wt a).1 (soEvenFourRho r).1 +
      soEvenInner4 (B.wt b).1 (soEvenFourRho r).1 := by
    rw [← soEvenInner4_add_left, ← soEvenInner4_add_left]
    exact congrArg (fun z : SoEvenWt r ↦ soEvenInner4 z.1 (soEvenFourRho r).1) hsum
  omega

private lemma comm_opE_splitCasimirOp {r : ℕ} (hr : 4 ≤ r) (A B : MinusculeRep r) (i : Fin r) :
    (kroneckerMap (A.opE i) LinearMap.id + kroneckerMap LinearMap.id (B.opE i)) ∘ₗ
        soEvenSplitCasimirOp hr (A.toClassicalLieHom hr) (B.toClassicalLieHom hr) =
      soEvenSplitCasimirOp hr (A.toClassicalLieHom hr) (B.toClassicalLieHom hr) ∘ₗ
        (kroneckerMap (A.opE i) LinearMap.id + kroneckerMap LinearMap.id (B.opE i)) := by
  let _ := isKilling_typeDLie r hr
  let bs := Module.finBasis ℂ (typeDLie r)
  let ys := TauCeti.killingDualBasis bs
  let ei : typeDLie r := (typeDBasis r hr).e i
  have hinv := TauCeti.sum_apply_lie_killingDualBasis_add_eq_zero (kronBilin hr A B) bs ei
  have hterm : ∀ x y : typeDLie r,
      (kroneckerMap (A.opE i) LinearMap.id + kroneckerMap LinearMap.id (B.opE i)) ∘ₗ
          kronBilin hr A B x y -
        kronBilin hr A B x y ∘ₗ
          (kroneckerMap (A.opE i) LinearMap.id + kroneckerMap LinearMap.id (B.opE i)) =
        kronBilin hr A B ⁅ei, x⁆ y + kronBilin hr A B x ⁅ei, y⁆ := fun x y ↦ by
    have hA : A.toClassicalLieHom hr ⁅ei, x⁆ =
        A.opE i ∘ₗ A.toClassicalLieHom hr x - A.toClassicalLieHom hr x ∘ₗ A.opE i := by
      have h := (A.toClassicalLieHom hr).map_lie ei x; rwa [A.toClassicalLieHom_e hr i] at h
    have hB : B.toClassicalLieHom hr ⁅ei, y⁆ =
        B.opE i ∘ₗ B.toClassicalLieHom hr y - B.toClassicalLieHom hr y ∘ₗ B.opE i := by
      have h := (B.toClassicalLieHom hr).map_lie ei y; rwa [B.toClassicalLieHom_e hr i] at h
    have hsubL : ∀ (P Q : (A.idx → ℂ) →ₗ[ℂ] (A.idx → ℂ)) (R : (B.idx → ℂ) →ₗ[ℂ] (B.idx → ℂ)),
        kroneckerMap (P - Q) R = kroneckerMap P R - kroneckerMap Q R := fun P Q R ↦ by
      rw [sub_eq_add_neg, kroneckerMap_add_left, ← neg_one_smul ℂ Q, kroneckerMap_smul_left,
        neg_one_smul, sub_eq_add_neg]
    have hsubR : ∀ (P : (A.idx → ℂ) →ₗ[ℂ] (A.idx → ℂ)) (Q R : (B.idx → ℂ) →ₗ[ℂ] (B.idx → ℂ)),
        kroneckerMap P (Q - R) = kroneckerMap P Q - kroneckerMap P R := fun P Q R ↦ by
      rw [sub_eq_add_neg, kroneckerMap_add_right, ← neg_one_smul ℂ R, kroneckerMap_smul_right,
        neg_one_smul, sub_eq_add_neg]
    simp only [kronBilin_apply]
    rw [hA, hB, LinearMap.add_comp, LinearMap.comp_add, kroneckerMap_comp, kroneckerMap_comp,
      kroneckerMap_comp, kroneckerMap_comp, LinearMap.id_comp, LinearMap.comp_id,
      LinearMap.id_comp, LinearMap.comp_id, hsubL, hsubR]; abel
  apply sub_eq_zero.mp
  rw [soEvenSplitCasimirOp_eq hr, LinearMap.comp_smul, LinearMap.smul_comp, ← smul_sub,
    lm_comp_sum, lm_sum_comp, ← Finset.sum_sub_distrib]
  have hsum0 : ∑ k, ((kroneckerMap (A.opE i) LinearMap.id + kroneckerMap LinearMap.id (B.opE i)) ∘ₗ
        kronBilin hr A B (bs k) (ys k) -
      kronBilin hr A B (bs k) (ys k) ∘ₗ
        (kroneckerMap (A.opE i) LinearMap.id + kroneckerMap LinearMap.id (B.opE i))) = 0 := by
    rw [Finset.sum_congr rfl fun k _ ↦ hterm (bs k) (ys k), Finset.sum_add_distrib]; exact hinv
  simp only [← kronBilin_apply]; rw [hsum0, smul_zero]

lemma eStep_ht_add {r : ℕ} (hr : 2 ≤ r) (M : MinusculeRep r) {i : Fin r} {a a' : M.idx}
    (hs : M.eStep i a = some a') :
    soEvenInner4 (M.wt a').1 (soEvenFourRho r).1 =
      soEvenInner4 (M.wt a).1 (soEvenFourRho r).1 + 8 := by
  rw [M.eStep_wt i a a' hs, AddSubgroup.coe_add, soEvenInner4_add_left,
    soEvenInner4_comm (soEvenSimpleRoot r i).1, soEvenInner4_simpleRoot hr,
    soEvenCartanPair_fourRho hr]; ring

lemma kroneckerMap_opE_id_single {r : ℕ} (A B : MinusculeRep r) (i : Fin r)
    (a : A.idx) (b : B.idx) :
    kroneckerMap (A.opE i) (LinearMap.id : (B.idx → ℂ) →ₗ[ℂ] _) (Pi.single (a, b) 1) =
      match A.eStep i a with | some a₁ => Pi.single (a₁, b) 1 | none => 0 := by
  funext ⟨a', b'⟩
  rw [kroneckerMap_single_apply, LinearMap.id_apply, opE_eq_c, partialStepOp_single]
  cases A.eStep i a with
  | none => simp
  | some a₁ =>
    rcases eq_or_ne a' a₁ with rfl | ha <;> rcases eq_or_ne b' b with rfl | hb <;> simp [*]

lemma kroneckerMap_id_opE_single {r : ℕ} (A B : MinusculeRep r) (i : Fin r)
    (a : A.idx) (b : B.idx) :
    kroneckerMap (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _) (B.opE i) (Pi.single (a, b) 1) =
      match B.eStep i b with | some b₁ => Pi.single (a, b₁) 1 | none => 0 := by
  funext ⟨u, v⟩
  rw [kroneckerMap_single_apply, LinearMap.id_apply, opE_eq_c, partialStepOp_single]
  cases B.eStep i b with
  | none => simp
  | some b₁ =>
    rcases eq_or_ne u a with rfl | ha <;> rcases eq_or_ne v b₁ with rfl | hb <;> simp [*]

lemma kroneckerMap_opE_id_apply {r : ℕ} (A B : MinusculeRep r) (i : Fin r)
    (v : A.idx × B.idx → ℂ) (u : A.idx) (w : B.idx) :
    (kroneckerMap (A.opE i) (LinearMap.id : (B.idx → ℂ) →ₗ[ℂ] _) v) (u, w) =
      ∑ a₁ : A.idx, if A.eStep i a₁ = some u then v (a₁, w) else 0 := by
  have hv : v = ∑ q : A.idx × B.idx, v q • Pi.single q (1 : ℂ) := by
    funext q; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum, Finset.sum_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
  rw [Finset.sum_eq_single w]
  · rw [map_smul, Pi.smul_apply, smul_eq_mul, kroneckerMap_single_apply, LinearMap.id_apply,
      Pi.single_eq_same, mul_one, opE_eq_c, partialStepOp_single]
    cases A.eStep i a₁ with
    | none => simp
    | some u' => by_cases hu : u' = u <;> simp [hu]
  · intro b₁ _ hb₁
    rw [map_smul, Pi.smul_apply, smul_eq_mul, kroneckerMap_single_apply, LinearMap.id_apply,
      Pi.single_eq_of_ne (Ne.symm hb₁), mul_zero, mul_zero]
  · intro h; exact (h (Finset.mem_univ w)).elim

lemma kroneckerMap_id_opE_apply {r : ℕ} (A B : MinusculeRep r) (i : Fin r)
    (v : A.idx × B.idx → ℂ) (u : A.idx) (w : B.idx) :
    (kroneckerMap (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _) (B.opE i) v) (u, w) =
      ∑ b₁ : B.idx, if B.eStep i b₁ = some w then v (u, b₁) else 0 := by
  have hv : v = ∑ q : A.idx × B.idx, v q • Pi.single q (1 : ℂ) := by
    funext q; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum, Finset.sum_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
  · refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, kroneckerMap_single_apply, LinearMap.id_apply,
      Pi.single_eq_same, one_mul, opE_eq_c, partialStepOp_single]
    cases B.eStep i b₁ with
    | none => simp
    | some w' => by_cases hw : w' = w <;> simp [hw]
  · intro a₁ _ ha₁
    exact Finset.sum_eq_zero fun b₁ _ ↦ by
      rw [map_smul, Pi.smul_apply, smul_eq_mul, kroneckerMap_single_apply, LinearMap.id_apply,
        Pi.single_eq_of_ne (Ne.symm ha₁), zero_mul, mul_zero]
  · intro h; exact (h (Finset.mem_univ u)).elim

private lemma comm_opE_splitZero {r : ℕ} (hr : 4 ≤ r) (A B : MinusculeRep r) (i : Fin r) :
    (kroneckerMap (A.opE i) LinearMap.id) ∘ₗ splitZero hr A B -
      splitZero hr A B ∘ₗ (kroneckerMap (A.opE i) LinearMap.id) =
      (-4 : ℂ) • kroneckerMap (A.opE i) (B.opH i) := by
  rw [splitZero_eq_piDerivOp hr A B]
  apply (Pi.basisFun ℂ (A.idx × B.idx)).ext; rintro ⟨a, b⟩
  simp only [Pi.basisFun_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    piDerivOp_single, map_smul]
  have heq2 : kroneckerMap (A.opE i) (B.opH i) (Pi.single (a, b) 1) =
      (soEvenCartanPair r (B.wt b) i : ℂ) •
        kroneckerMap (A.opE i) (LinearMap.id : (B.idx → ℂ) →ₗ[ℂ] _) (Pi.single (a, b) 1) := by
    funext ⟨a', b'⟩
    rw [kroneckerMap_single_apply, Pi.smul_apply, smul_eq_mul, kroneckerMap_single_apply,
      LinearMap.id_apply, B.opH_single, Pi.smul_apply, smul_eq_mul]; ring
  rw [heq2, kroneckerMap_opE_id_single]
  cases ha : A.eStep i a with
  | none => simp
  | some a₁ =>
    rw [piDerivOp_single, A.eStep_wt i a a₁ ha, AddSubgroup.coe_add, soEvenInner4_add_left,
      Int.cast_add, soEvenInner4_comm (soEvenSimpleRoot r i).1,
      soEvenInner4_simpleRoot (by omega : 2 ≤ r), Int.cast_mul, Int.cast_ofNat, ← sub_smul,
      smul_smul]; congr 1; ring

private lemma comm_id_opE_splitZero_eq_zero {r : ℕ} (hr : 4 ≤ r) (A B : MinusculeRep r) (i : Fin r)
    {a a' : A.idx} {b b' : B.idx}
    (hgt : soEvenInner4 (A.wt a).1 (soEvenFourRho r).1 <
      soEvenInner4 (A.wt a').1 (soEvenFourRho r).1) :
    ((kroneckerMap (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _) (B.opE i) ∘ₗ splitZero hr A B -
      splitZero hr A B ∘ₗ kroneckerMap (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _) (B.opE i))
        (Pi.single (a, b) 1)) (a', b') = 0 := by
  rw [splitZero_eq_piDerivOp hr A B]
  have hne : a' ≠ a := fun h ↦ by rw [h] at hgt; omega
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, piDerivOp_single, map_smul,
    kroneckerMap_id_opE_single, Pi.sub_apply]
  cases B.eStep i b with
  | none => simp
  | some b₁ =>
    rw [piDerivOp_single]
    simp [Pi.single_eq_of_ne (show (a', b') ≠ (a, b₁) from fun h ↦ hne (Prod.mk.inj h).1)]

private lemma comm_opE_entry_zero_of_vanish {r : ℕ} (A B : MinusculeRep r) (i : Fin r)
    (T : (A.idx × B.idx → ℂ) →ₗ[ℂ] (A.idx × B.idx → ℂ)) {a a' : A.idx} {b b' : B.idx}
    (hvan : ∀ (a₀ a₁ : A.idx) (b₀ b₁ : B.idx),
      ((a₀ = a ∧ a₁ = a') ∨ (a₀ = a ∧ A.eStep i a₁ = some a') ∨
        (A.eStep i a = some a₀ ∧ a₁ = a')) →
      T (Pi.single (a₀, b₀) 1) (a₁, b₁) = 0) :
    (((kroneckerMap (A.opE i) (LinearMap.id : (B.idx → ℂ) →ₗ[ℂ] _) +
        kroneckerMap (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _) (B.opE i)) ∘ₗ T -
      T ∘ₗ (kroneckerMap (A.opE i) (LinearMap.id : (B.idx → ℂ) →ₗ[ℂ] _) +
        kroneckerMap (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _) (B.opE i)))
      (Pi.single (a, b) 1)) (a', b') = 0 := by
  have hL1 : (kroneckerMap (A.opE i) (LinearMap.id : (B.idx → ℂ) →ₗ[ℂ] _)
      (T (Pi.single (a, b) 1))) (a', b') = 0 := by
    rw [kroneckerMap_opE_id_apply]
    exact Finset.sum_eq_zero fun a₀ _ ↦ by
      split_ifs with hs
      · exact hvan a a₀ b b' (Or.inr (Or.inl ⟨rfl, hs⟩))
      · rfl
  have hL2 : (kroneckerMap (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _) (B.opE i)
      (T (Pi.single (a, b) 1))) (a', b') = 0 := by
    rw [kroneckerMap_id_opE_apply]
    exact Finset.sum_eq_zero fun b₀ _ ↦ by
      split_ifs with hs
      · exact hvan a a' b b₀ (Or.inl ⟨rfl, rfl⟩)
      · rfl
  have hR1 : (T (kroneckerMap (A.opE i) (LinearMap.id : (B.idx → ℂ) →ₗ[ℂ] _)
      (Pi.single (a, b) 1))) (a', b') = 0 := by
    rw [kroneckerMap_opE_id_single]
    cases hs : A.eStep i a with
    | none => simp
    | some a₁ => exact hvan a₁ a' b b' (Or.inr (Or.inr ⟨hs, rfl⟩))
  have hR2 : (T (kroneckerMap (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _) (B.opE i)
      (Pi.single (a, b) 1))) (a', b') = 0 := by
    rw [kroneckerMap_id_opE_single]
    cases hs : B.eStep i b with
    | none => simp
    | some b₁ => exact hvan a a' b₁ b' (Or.inl ⟨rfl, rfl⟩)
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, map_add,
    Pi.sub_apply, Pi.add_apply, hL1, hL2, hR1, hR2, add_zero, sub_zero]

private lemma comm_opE_splitNeg_of_ht_gt {r : ℕ} (hr : 4 ≤ r) (A B : MinusculeRep r) (i : Fin r)
    {a a' : A.idx} {b b' : B.idx}
    (hgt : soEvenInner4 (A.wt a).1 (soEvenFourRho r).1 <
      soEvenInner4 (A.wt a').1 (soEvenFourRho r).1) :
    (((kroneckerMap (A.opE i) (LinearMap.id : (B.idx → ℂ) →ₗ[ℂ] _) +
        kroneckerMap (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _) (B.opE i)) ∘ₗ splitNeg hr A B -
      splitNeg hr A B ∘ₗ
        (kroneckerMap (A.opE i) (LinearMap.id : (B.idx → ℂ) →ₗ[ℂ] _) +
          kroneckerMap (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _) (B.opE i)))
        (Pi.single (a, b) 1)) (a', b') = 0 := by
  refine comm_opE_entry_zero_of_vanish A B i (splitNeg hr A B) fun a₀ a₁ b₀ b₁ h₀ ↦ ?_
  by_contra hne
  have hsup := (splitNeg_support hr A B hne).2
  rcases h₀ with ⟨rfl, rfl⟩ | ⟨rfl, hs₁⟩ | ⟨hs₀, rfl⟩
  · omega
  · have := eStep_ht_add (by omega : 2 ≤ r) A hs₁; omega
  · have := eStep_ht_add (by omega : 2 ≤ r) A hs₀; omega

lemma comm_opE_two_smul_splitPos {r : ℕ} (hr : 4 ≤ r) (A B : MinusculeRep r) (i : Fin r) :
    (kroneckerMap (A.opE i) LinearMap.id + kroneckerMap LinearMap.id (B.opE i)) ∘ₗ
        ((2 : ℂ) • splitPos hr A B) -
      ((2 : ℂ) • splitPos hr A B) ∘ₗ
        (kroneckerMap (A.opE i) LinearMap.id + kroneckerMap LinearMap.id (B.opE i)) =
      (8 : ℂ) • kroneckerMap (A.opE i) (B.opH i) := by
  have h1 : (kroneckerMap (A.opE i) LinearMap.id + kroneckerMap LinearMap.id (B.opE i)) ∘ₗ
        splitPos hr A B -
      splitPos hr A B ∘ₗ
        (kroneckerMap (A.opE i) LinearMap.id + kroneckerMap LinearMap.id (B.opE i)) =
      (4 : ℂ) • kroneckerMap (A.opE i) (B.opH i) := by
    apply (Pi.basisFun ℂ (A.idx × B.idx)).ext; rintro ⟨a, b⟩; funext ⟨a', b'⟩
    rw [Pi.basisFun_apply]
    by_cases hgt : soEvenInner4 (A.wt a).1 (soEvenFourRho r).1 <
        soEvenInner4 (A.wt a').1 (soEvenFourRho r).1
    · have htot := sub_eq_zero.mpr (comm_opE_splitCasimirOp hr A B i)
      rw [splitCasimirOp_eq_zero_add_pos_add_neg hr A B] at htot
      have hval := congrFun (congrArg (fun f : _ →ₗ[ℂ] _ ↦ f (Pi.single (a, b) 1)) htot) (a', b')
      have hZ1 := congrFun (congrArg (fun f : _ →ₗ[ℂ] _ ↦ f (Pi.single (a, b) 1))
        (comm_opE_splitZero hr A B i)) (a', b')
      have hZ2 := comm_id_opE_splitZero_eq_zero hr A B i (b := b) (b' := b') hgt
      have hN := comm_opE_splitNeg_of_ht_gt hr A B i (b := b) (b' := b') hgt
      simp only [LinearMap.comp_add, LinearMap.add_comp, LinearMap.sub_apply,
        LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.zero_apply,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hval hZ1 hZ2 hN ⊢
      linear_combination hval - hZ1 - hZ2 - hN
    · have hRHS : kroneckerMap (A.opE i) (B.opH i) (Pi.single (a, b) 1) (a', b') = 0 := by
        rw [kroneckerMap_single_apply, opE_eq_c, partialStepOp_single]
        cases hs : A.eStep i a with
        | none => simp
        | some a₁ =>
          by_cases ha' : a' = a₁
          · subst ha'; have hstep := eStep_ht_add (by omega : 2 ≤ r) A hs; omega
          · simp [Pi.single_eq_of_ne ha']
      have hLHS : (((kroneckerMap (A.opE i) (LinearMap.id : (B.idx → ℂ) →ₗ[ℂ] _) +
            kroneckerMap (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _) (B.opE i)) ∘ₗ splitPos hr A B -
          splitPos hr A B ∘ₗ (kroneckerMap (A.opE i) (LinearMap.id : (B.idx → ℂ) →ₗ[ℂ] _) +
            kroneckerMap (LinearMap.id : (A.idx → ℂ) →ₗ[ℂ] _) (B.opE i)))
          (Pi.single (a, b) 1)) (a', b') = 0 := by
        refine comm_opE_entry_zero_of_vanish A B i (splitPos hr A B) fun a₀ a₁ b₀ b₁ h₀ ↦ ?_
        by_contra hne
        have hsup := (splitPos_support hr A B hne).2
        rcases h₀ with ⟨rfl, rfl⟩ | ⟨rfl, hs₁⟩ | ⟨hs₀, rfl⟩
        · omega
        · have := eStep_ht_add (by omega : 2 ≤ r) A hs₁; omega
        · have := eStep_ht_add (by omega : 2 ≤ r) A hs₀; omega
      simpa [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, hRHS] using hLHS
  rw [LinearMap.comp_smul, LinearMap.smul_comp, ← smul_sub, h1, smul_smul]; norm_num

end LieRootSplitting

end PaperLib.CategoryTheory.ModularTensorExtension
