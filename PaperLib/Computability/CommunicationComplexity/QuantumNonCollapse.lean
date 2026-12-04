module

public import PaperLib.Computability.CommunicationComplexity.BoxCommunication

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Quantum Correlations Do Not Collapse Communication Complexity

This module proves that bipartite correlations realizable by finite-dimensional quantum tensor
strategies ($C_q$), their topological limits ($C_{qa}$), and local hidden-variable correlations
($\mathcal{L}$) cannot collapse communication complexity (`¬ CollapsesCC P`), via the
quantum-vs-inner-product Cauchy--Schwarz argument of Cleve, van Dam, Nielsen, and Tapp (1999).

## Main declarations

- `CommunicationComplexity.not_collapsesCC_of_mem_finiteTensorCorrelations`: no box in $C_q$
  collapses communication complexity.
- `CommunicationComplexity.not_collapsesCC_of_mem_approxTensorCorrelations`: no box in $C_{qa}$
  collapses communication complexity.
- `CommunicationComplexity.not_collapsesCC_of_mem_localCorrelations`: no box in $\mathcal{L}$
  collapses communication complexity.
-/

public section

noncomputable section

namespace CommunicationComplexity

open scoped ComplexOrder InnerProductSpace
open CStarAlgebra

section MultiSlotOperators

private lemma euclideanSpace_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) :
    v = ∑ i : ι, v i • (PiLp.single 2 i (1 : ℂ) : EuclideanSpace ℂ ι) := by
  ext j; simp [Pi.single_apply]

private lemma clm_euclideanSpace_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (v : EuclideanSpace ℂ ι) (i : ι) :
    T v i = ∑ k : ι, v k * T (PiLp.single 2 k (1 : ℂ)) i := by
  conv_lhs => rw [euclideanSpace_eq_sum_single v]
  rw [map_sum]; simp [smul_eq_mul]

private def slotOp {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} (k : ι)
    (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℂ (ι → Fin d) →L[ℂ] EuclideanSpace ℂ (ι → Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 fun i : ι → Fin d ↦
        T (WithLp.toLp 2 fun r : Fin d ↦ u (Function.update i k r)) (i k)
      map_add' := fun u v ↦ by
        ext i; exact congrFun (congrArg WithLp.ofLp
          (map_add T (WithLp.toLp 2 fun r ↦ u (Function.update i k r))
            (WithLp.toLp 2 fun r ↦ v (Function.update i k r)))) (i k)
      map_smul' := fun c u ↦ by
        ext i; exact congrFun (congrArg WithLp.ofLp
          (map_smul T c (WithLp.toLp 2 fun r ↦ u (Function.update i k r)))) (i k) }

private lemma slotOp_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} (k : ι)
    (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
    (u : EuclideanSpace ℂ (ι → Fin d)) (i : ι → Fin d) :
    slotOp k T u i = T (WithLp.toLp 2 fun r ↦ u (Function.update i k r)) (i k) := rfl

private lemma slotOp_one {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} (k : ι) :
    slotOp (ι := ι) k (1 : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) = 1 := by
  ext u i; simp [slotOp_apply]

private lemma slotOp_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} (k : ι) :
    slotOp (ι := ι) k (0 : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) = 0 := by
  ext u i; simp [slotOp_apply]

private lemma slotOp_add {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} (k : ι)
    (T₁ T₂ : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
    slotOp (ι := ι) k (T₁ + T₂) = slotOp k T₁ + slotOp k T₂ := by
  ext u i; rfl

private lemma slotOp_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} (k : ι)
    (T₁ T₂ : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
    slotOp (ι := ι) k (T₁ * T₂) = slotOp k T₁ * slotOp k T₂ := by
  ext u i
  change (T₁ (T₂ (WithLp.toLp 2 fun r ↦ u (Function.update i k r)))) (i k) =
    T₁ (WithLp.toLp 2 fun r ↦ (slotOp k T₂ u) (Function.update i k r)) (i k)
  refine congrFun (congrArg WithLp.ofLp (congrArg T₁ ?_)) (i k)
  ext r
  simp [slotOp_apply, Function.update_idem]

private lemma slotOp_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} (k : ι) (s : Finset κ)
    (T : κ → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
    slotOp (ι := ι) k (∑ a ∈ s, T a) = ∑ a ∈ s, slotOp k (T a) := by
  classical
  exact Finset.induction_on s (by simp [slotOp_zero]) fun a t hat ih ↦ by
    rw [Finset.sum_insert hat, Finset.sum_insert hat, slotOp_add, ih]

private lemma slotOp_star {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} (k : ι)
    (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
    slotOp (ι := ι) k (star T) = star (slotOp k T) := by
  classical
  ext1 v; apply ext_inner_left ℂ; intro u
  conv_rhs => rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  let pEquiv : (ι → Fin d) ≃ (∀ j : {j : ι // j ≠ k}, Fin d) × Fin d :=
    { toFun := fun i ↦ (fun j ↦ i j.1, i k)
      invFun := fun q j ↦ if h : j = k then q.2 else q.1 ⟨j, h⟩
      left_inv := fun i ↦ by ext j; by_cases h : j = k <;> simp [h]
      right_inv := fun q ↦ Prod.ext (funext fun ⟨j, hj⟩ ↦ by simp [hj]) (by simp) }
  have hp_eq (q : (∀ j : {j : ι // j ≠ k}, Fin d) × Fin d) (r : Fin d) :
      Function.update (pEquiv.symm q) k r = pEquiv.symm (q.1, r) := by
    ext j; by_cases h : j = k <;> simp [pEquiv, h]
  have hk_eq (q : (∀ j : {j : ι // j ≠ k}, Fin d) × Fin d) :
      pEquiv.symm q k = q.2 := by simp [pEquiv]
  simp only [PiLp.inner_apply]
  have hl_eq : (∑ i : ι → Fin d, ⟪u i, slotOp k (star T) v i⟫_ℂ) =
      ∑ q : (∀ j : {j : ι // j ≠ k}, Fin d) × Fin d,
        ⟪u (pEquiv.symm q), slotOp k (star T) v (pEquiv.symm q)⟫_ℂ :=
    (Fintype.sum_equiv pEquiv.symm _ _ (fun _ ↦ rfl)).symm
  have hr_eq : (∑ i : ι → Fin d, ⟪slotOp k T u i, v i⟫_ℂ) =
      ∑ q : (∀ j : {j : ι // j ≠ k}, Fin d) × Fin d,
        ⟪slotOp k T u (pEquiv.symm q), v (pEquiv.symm q)⟫_ℂ :=
    (Fintype.sum_equiv pEquiv.symm _ _ (fun _ ↦ rfl)).symm
  rw [hl_eq, hr_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have h := ContinuousLinearMap.adjoint_inner_right T
    (WithLp.toLp 2 fun r : Fin d ↦ u (pEquiv.symm (f, r)))
    (WithLp.toLp 2 fun r : Fin d ↦ v (pEquiv.symm (f, r)))
  rw [← ContinuousLinearMap.star_eq_adjoint] at h
  simpa [PiLp.inner_apply, slotOp_apply, hp_eq, hk_eq] using h

private lemma slotOp_comm {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} {k₁ k₂ : ι}
    (hne : k₁ ≠ k₂) (T₁ T₂ : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
    slotOp (ι := ι) k₁ T₁ * slotOp k₂ T₂ = slotOp k₂ T₂ * slotOp k₁ T₁ := by
  ext u i
  change T₁ (WithLp.toLp 2 fun r₁ ↦ slotOp k₂ T₂ u (Function.update i k₁ r₁)) (i k₁) =
    T₂ (WithLp.toLp 2 fun r₂ ↦ slotOp k₁ T₁ u (Function.update i k₂ r₂)) (i k₂)
  rw [clm_euclideanSpace_apply, clm_euclideanSpace_apply]
  have hl : (∑ r₁ : Fin d,
      (WithLp.toLp 2 fun r ↦ slotOp k₂ T₂ u (Function.update i k₁ r)) r₁ *
        T₁ (PiLp.single 2 r₁ (1 : ℂ)) (i k₁)) =
      ∑ r₁ : Fin d, ∑ r₂ : Fin d,
        u (Function.update (Function.update i k₁ r₁) k₂ r₂) *
          T₂ (PiLp.single 2 r₂ (1 : ℂ)) (i k₂) * T₁ (PiLp.single 2 r₁ (1 : ℂ)) (i k₁) :=
    Finset.sum_congr rfl fun r₁ _ ↦ by
      change slotOp k₂ T₂ u (Function.update i k₁ r₁) * T₁ (PiLp.single 2 r₁ (1 : ℂ)) (i k₁) = _
      rw [slotOp_apply, clm_euclideanSpace_apply, Function.update_of_ne hne.symm, Finset.sum_mul]
  have hr : (∑ r₂ : Fin d,
      (WithLp.toLp 2 fun r ↦ slotOp k₁ T₁ u (Function.update i k₂ r)) r₂ *
        T₂ (PiLp.single 2 r₂ (1 : ℂ)) (i k₂)) =
      ∑ r₂ : Fin d, ∑ r₁ : Fin d,
        u (Function.update (Function.update i k₂ r₂) k₁ r₁) *
          T₁ (PiLp.single 2 r₁ (1 : ℂ)) (i k₁) * T₂ (PiLp.single 2 r₂ (1 : ℂ)) (i k₂) :=
    Finset.sum_congr rfl fun r₂ _ ↦ by
      change slotOp k₁ T₁ u (Function.update i k₂ r₂) * T₂ (PiLp.single 2 r₂ (1 : ℂ)) (i k₂) = _
      rw [slotOp_apply, clm_euclideanSpace_apply, Function.update_of_ne hne, Finset.sum_mul]
  rw [hl, hr, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  rw [Function.update_comm hne]; ring

private def prodLeftCLM {ι : Type*} [Fintype ι] [DecidableEq ι] {dA dB : ℕ}
    (T : EuclideanSpace ℂ (ι → Fin dA) →L[ℂ] EuclideanSpace ℂ (ι → Fin dA)) :
    EuclideanSpace ℂ ((ι → Fin dA) × (ι → Fin dB)) →L[ℂ]
      EuclideanSpace ℂ ((ι → Fin dA) × (ι → Fin dB)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ ↦ WithLp.toLp 2 fun p ↦ (T (WithLp.toLp 2 fun i ↦ ξ (i, p.2))) p.1
      map_add' := fun ξ η ↦ by ext p; exact congrFun (congrArg WithLp.ofLp
        (map_add T (WithLp.toLp 2 fun i ↦ ξ (i, p.2)) (WithLp.toLp 2 fun i ↦ η (i, p.2)))) p.1
      map_smul' := fun c ξ ↦ by ext p; exact congrFun (congrArg WithLp.ofLp
        (map_smul T c (WithLp.toLp 2 fun i ↦ ξ (i, p.2)))) p.1 }

private def prodRightCLM {ι : Type*} [Fintype ι] [DecidableEq ι] {dA dB : ℕ}
    (S : EuclideanSpace ℂ (ι → Fin dB) →L[ℂ] EuclideanSpace ℂ (ι → Fin dB)) :
    EuclideanSpace ℂ ((ι → Fin dA) × (ι → Fin dB)) →L[ℂ]
      EuclideanSpace ℂ ((ι → Fin dA) × (ι → Fin dB)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ ↦ WithLp.toLp 2 fun p ↦ (S (WithLp.toLp 2 fun j ↦ ξ (p.1, j))) p.2
      map_add' := fun ξ η ↦ by ext p; exact congrFun (congrArg WithLp.ofLp
        (map_add S (WithLp.toLp 2 fun j ↦ ξ (p.1, j)) (WithLp.toLp 2 fun j ↦ η (p.1, j)))) p.2
      map_smul' := fun c ξ ↦ by ext p; exact congrFun (congrArg WithLp.ofLp
        (map_smul S c (WithLp.toLp 2 fun j ↦ ξ (p.1, j)))) p.2 }

private lemma prodLeftCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {dA dB : ℕ}
    (T : EuclideanSpace ℂ (ι → Fin dA) →L[ℂ] EuclideanSpace ℂ (ι → Fin dA))
    (ξ : EuclideanSpace ℂ ((ι → Fin dA) × (ι → Fin dB))) (p : (ι → Fin dA) × (ι → Fin dB)) :
    prodLeftCLM T ξ p = T (WithLp.toLp 2 fun i ↦ ξ (i, p.2)) p.1 := rfl

private lemma prodRightCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {dA dB : ℕ}
    (S : EuclideanSpace ℂ (ι → Fin dB) →L[ℂ] EuclideanSpace ℂ (ι → Fin dB))
    (ξ : EuclideanSpace ℂ ((ι → Fin dA) × (ι → Fin dB))) (p : (ι → Fin dA) × (ι → Fin dB)) :
    prodRightCLM S ξ p = S (WithLp.toLp 2 fun j ↦ ξ (p.1, j)) p.2 := rfl

private lemma prodLeftCLM_one {ι : Type*} [Fintype ι] [DecidableEq ι] {dA dB : ℕ} :
    prodLeftCLM (dB := dB)
      (1 : EuclideanSpace ℂ (ι → Fin dA) →L[ℂ] EuclideanSpace ℂ (ι → Fin dA)) = 1 := by
  ext ξ p; rfl

private lemma prodLeftCLM_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {dA dB : ℕ} :
    prodLeftCLM (dB := dB)
      (0 : EuclideanSpace ℂ (ι → Fin dA) →L[ℂ] EuclideanSpace ℂ (ι → Fin dA)) = 0 := by
  ext ξ p; rfl

private lemma prodLeftCLM_add {ι : Type*} [Fintype ι] [DecidableEq ι] {dA dB : ℕ}
    (T₁ T₂ : EuclideanSpace ℂ (ι → Fin dA) →L[ℂ] EuclideanSpace ℂ (ι → Fin dA)) :
    prodLeftCLM (dB := dB) (T₁ + T₂) = prodLeftCLM T₁ + prodLeftCLM T₂ := by ext ξ p; rfl

private lemma prodLeftCLM_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {dA dB : ℕ}
    (T₁ T₂ : EuclideanSpace ℂ (ι → Fin dA) →L[ℂ] EuclideanSpace ℂ (ι → Fin dA)) :
    prodLeftCLM (dB := dB) (T₁ - T₂) = prodLeftCLM T₁ - prodLeftCLM T₂ := by ext ξ p; rfl

private lemma prodLeftCLM_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {dA dB : ℕ}
    (T₁ T₂ : EuclideanSpace ℂ (ι → Fin dA) →L[ℂ] EuclideanSpace ℂ (ι → Fin dA)) :
    prodLeftCLM (dB := dB) (T₁ * T₂) = prodLeftCLM T₁ * prodLeftCLM T₂ := by ext ξ p; rfl

private lemma prodLeftCLM_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] {dA dB : ℕ} (s : Finset κ)
    (T : κ → EuclideanSpace ℂ (ι → Fin dA) →L[ℂ] EuclideanSpace ℂ (ι → Fin dA)) :
    prodLeftCLM (dB := dB) (∑ k ∈ s, T k) = ∑ k ∈ s, prodLeftCLM (T k) := by
  classical
  exact Finset.induction_on s (by simp [prodLeftCLM_zero]) fun a t hat ih ↦ by
    rw [Finset.sum_insert hat, Finset.sum_insert hat, prodLeftCLM_add, ih]

private lemma prodLeftCLM_star {ι : Type*} [Fintype ι] [DecidableEq ι] {dA dB : ℕ}
    (T : EuclideanSpace ℂ (ι → Fin dA) →L[ℂ] EuclideanSpace ℂ (ι → Fin dA)) :
    prodLeftCLM (dB := dB) (star T) = star (prodLeftCLM T) := by
  ext1 η; apply ext_inner_left ℂ; intro ξ
  conv_rhs => rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  simp only [PiLp.inner_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := ContinuousLinearMap.adjoint_inner_right T
    (WithLp.toLp 2 fun i ↦ ξ (i, j)) (WithLp.toLp 2 fun i ↦ η (i, j))
  rw [← ContinuousLinearMap.star_eq_adjoint] at h
  simp only [PiLp.inner_apply, RCLike.inner_apply] at h ⊢
  simpa [prodLeftCLM_apply] using h

private lemma prodRightCLM_one {ι : Type*} [Fintype ι] [DecidableEq ι] {dA dB : ℕ} :
    prodRightCLM (dA := dA)
      (1 : EuclideanSpace ℂ (ι → Fin dB) →L[ℂ] EuclideanSpace ℂ (ι → Fin dB)) = 1 := by
  ext ξ p; rfl

private lemma prodRightCLM_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {dA dB : ℕ} :
    prodRightCLM (dA := dA)
      (0 : EuclideanSpace ℂ (ι → Fin dB) →L[ℂ] EuclideanSpace ℂ (ι → Fin dB)) = 0 := by
  ext ξ p; rfl

private lemma prodRightCLM_add {ι : Type*} [Fintype ι] [DecidableEq ι] {dA dB : ℕ}
    (S₁ S₂ : EuclideanSpace ℂ (ι → Fin dB) →L[ℂ] EuclideanSpace ℂ (ι → Fin dB)) :
    prodRightCLM (dA := dA) (S₁ + S₂) = prodRightCLM S₁ + prodRightCLM S₂ := by ext ξ p; rfl

private lemma prodRightCLM_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {dA dB : ℕ}
    (S₁ S₂ : EuclideanSpace ℂ (ι → Fin dB) →L[ℂ] EuclideanSpace ℂ (ι → Fin dB)) :
    prodRightCLM (dA := dA) (S₁ * S₂) = prodRightCLM S₁ * prodRightCLM S₂ := by ext ξ p; rfl

private lemma prodRightCLM_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] {dA dB : ℕ} (s : Finset κ)
    (S : κ → EuclideanSpace ℂ (ι → Fin dB) →L[ℂ] EuclideanSpace ℂ (ι → Fin dB)) :
    prodRightCLM (dA := dA) (∑ k ∈ s, S k) = ∑ k ∈ s, prodRightCLM (S k) := by
  classical
  exact Finset.induction_on s (by simp [prodRightCLM_zero]) fun a t hat ih ↦ by
    rw [Finset.sum_insert hat, Finset.sum_insert hat, prodRightCLM_add, ih]

private lemma prodRightCLM_star {ι : Type*} [Fintype ι] [DecidableEq ι] {dA dB : ℕ}
    (S : EuclideanSpace ℂ (ι → Fin dB) →L[ℂ] EuclideanSpace ℂ (ι → Fin dB)) :
    prodRightCLM (dA := dA) (star S) = star (prodRightCLM S) := by
  ext1 η; apply ext_inner_left ℂ; intro ξ
  conv_rhs => rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  simp only [PiLp.inner_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := ContinuousLinearMap.adjoint_inner_right S
    (WithLp.toLp 2 fun j ↦ ξ (i, j)) (WithLp.toLp 2 fun j ↦ η (i, j))
  rw [← ContinuousLinearMap.star_eq_adjoint] at h
  simp only [PiLp.inner_apply, RCLike.inner_apply] at h ⊢
  simpa [prodRightCLM_apply] using h

private lemma prodLeftCLM_mul_prodRightCLM {ι : Type*} [Fintype ι] [DecidableEq ι] {dA dB : ℕ}
    (T : EuclideanSpace ℂ (ι → Fin dA) →L[ℂ] EuclideanSpace ℂ (ι → Fin dA))
    (S : EuclideanSpace ℂ (ι → Fin dB) →L[ℂ] EuclideanSpace ℂ (ι → Fin dB)) :
    prodLeftCLM T * prodRightCLM S = prodRightCLM S * prodLeftCLM T := by
  ext ξ p; rcases p with ⟨i, j⟩
  change prodLeftCLM T (prodRightCLM S ξ) (i, j) = prodRightCLM S (prodLeftCLM T ξ) (i, j)
  rw [prodLeftCLM_apply, prodRightCLM_apply, clm_euclideanSpace_apply, clm_euclideanSpace_apply]
  have hl : (∑ i' : ι → Fin dA,
      (WithLp.toLp 2 fun k ↦ prodRightCLM S ξ (k, j)) i' * T (PiLp.single 2 i' 1) i) =
      ∑ i' : ι → Fin dA, ∑ j' : ι → Fin dB,
        ξ (i', j') * S (PiLp.single 2 j' 1) j * T (PiLp.single 2 i' 1) i :=
    Finset.sum_congr rfl fun i' _ ↦ by
      change prodRightCLM S ξ (i', j) * T (PiLp.single 2 i' 1) i = _
      rw [prodRightCLM_apply, clm_euclideanSpace_apply, Finset.sum_mul]
  have hr : (∑ j' : ι → Fin dB,
      (WithLp.toLp 2 fun k ↦ prodLeftCLM T ξ (i, k)) j' * S (PiLp.single 2 j' 1) j) =
      ∑ j' : ι → Fin dB, ∑ i' : ι → Fin dA,
        ξ (i', j') * T (PiLp.single 2 i' 1) i * S (PiLp.single 2 j' 1) j :=
    Finset.sum_congr rfl fun j' _ ↦ by
      change prodLeftCLM T ξ (i, j') * S (PiLp.single 2 j' 1) j = _
      rw [prodLeftCLM_apply, clm_euclideanSpace_apply, Finset.sum_mul]
  rw [hl, hr, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma isStarProjection_prodLeftCLM {ι : Type*} [Fintype ι] [DecidableEq ι] {dA dB : ℕ}
    {T : EuclideanSpace ℂ (ι → Fin dA) →L[ℂ] EuclideanSpace ℂ (ι → Fin dA)}
    (hT : IsStarProjection T) :
    IsStarProjection (prodLeftCLM (dB := dB) T) :=
  ⟨by change prodLeftCLM T * prodLeftCLM T = _; rw [← prodLeftCLM_mul, hT.isIdempotentElem],
   by change star (prodLeftCLM T) = _; rw [← prodLeftCLM_star, hT.isSelfAdjoint.star_eq]⟩

private lemma isStarProjection_prodRightCLM {ι : Type*} [Fintype ι] [DecidableEq ι] {dA dB : ℕ}
    {S : EuclideanSpace ℂ (ι → Fin dB) →L[ℂ] EuclideanSpace ℂ (ι → Fin dB)}
    (hS : IsStarProjection S) :
    IsStarProjection (prodRightCLM (dA := dA) S) :=
  ⟨by change prodRightCLM S * prodRightCLM S = _; rw [← prodRightCLM_mul, hS.isIdempotentElem],
   by change star (prodRightCLM S) = _; rw [← prodRightCLM_star, hS.isSelfAdjoint.star_eq]⟩

private lemma isStarProjection_mul_of_commute {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {P Q : H →L[ℂ] H}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hcomm : P * Q = Q * P) :
    IsStarProjection (P * Q) :=
  ⟨by change (P * Q) * (P * Q) = P * Q
      calc (P * Q) * (P * Q) = P * (Q * P) * Q := by simp [mul_assoc]
        _ = (P * P) * (Q * Q) := by rw [← hcomm]; simp [mul_assoc]
        _ = P * Q := by rw [hP.isIdempotentElem.eq, hQ.isIdempotentElem.eq],
   by change star (P * Q) = P * Q
      rw [star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq, hcomm]⟩

private lemma inner_eq_re_of_isStarProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {P : H →L[ℂ] H} (hP : IsStarProjection P) (ξ : H) :
    ((⟪ξ, P ξ⟫_ℂ).re : ℂ) = ⟪ξ, P ξ⟫_ℂ := by
  have h2 : ⟪ξ, P ξ⟫_ℂ = ⟪P ξ, P ξ⟫_ℂ := by
    conv_lhs => rw [show P = star P * P by rw [hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq]]
    change ⟪ξ, (star P) (P ξ)⟫_ℂ = ⟪P ξ, P ξ⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rw [h2]
  exact Complex.ext rfl (by simpa using (inner_self_im (𝕜 := ℂ) (P ξ)).symm)

end MultiSlotOperators

section TensorBornFactorization

private def tensorState (ι : Type*) [Fintype ι] {dA dB : ℕ}
    (ξ : EuclideanSpace ℂ (Fin dA × Fin dB)) :
    EuclideanSpace ℂ ((ι → Fin dA) × (ι → Fin dB)) :=
  WithLp.toLp 2 fun p ↦ ∏ k : ι, ξ (p.1 k, p.2 k)

private lemma tensorState_apply (ι : Type*) [Fintype ι] {dA dB : ℕ}
    (ξ : EuclideanSpace ℂ (Fin dA × Fin dB)) (p : (ι → Fin dA) × (ι → Fin dB)) :
    tensorState ι ξ p = ∏ k : ι, ξ (p.1 k, p.2 k) := rfl

private lemma norm_tensorState {ι : Type*} [Fintype ι] [DecidableEq ι] {dA dB : ℕ}
    {ξ : EuclideanSpace ℂ (Fin dA × Fin dB)} (hξ : ‖ξ‖ = 1) :
    ‖tensorState ι ξ‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [one_pow, EuclideanSpace.norm_sq_eq]
  have hsq : ∑ p : Fin dA × Fin dB, ‖ξ p‖ ^ 2 = 1 := by
    simpa [hξ] using (EuclideanSpace.norm_sq_eq ξ).symm
  let e : ((ι → Fin dA) × (ι → Fin dB)) ≃ (ι → Fin dA × Fin dB) :=
    ⟨fun p k ↦ (p.1 k, p.2 k), fun q ↦ (fun k ↦ (q k).1, fun k ↦ (q k).2),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum_eq : (∑ p : (ι → Fin dA) × (ι → Fin dB), ‖tensorState ι ξ p‖ ^ 2) =
      ∑ q : ι → Fin dA × Fin dB, ∏ k : ι, ‖ξ (q k)‖ ^ 2 := by
    refine (Fintype.sum_equiv e.symm (fun q ↦ ∏ k : ι, ‖ξ (q k)‖ ^ 2)
      (fun p ↦ ‖tensorState ι ξ p‖ ^ 2) fun q ↦ ?_).symm
    change ∏ k : ι, ‖ξ (q k)‖ ^ 2 = ‖∏ k : ι, ξ ((q k).1, (q k).2)‖ ^ 2
    rw [norm_prod, Finset.prod_pow]
  rw [hsum_eq, ← Fintype.prod_sum fun (_ : ι) (p : Fin dA × Fin dB) ↦ ‖ξ p‖ ^ 2, hsq,
    Finset.prod_const_one]

private lemma slotOp_tensorVec {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (T : ι → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
    (s : Finset ι) (comm : (s : Set ι).Pairwise (Function.onFun Commute fun k ↦ slotOp k (T k)))
    (g : ι → EuclideanSpace ℂ (Fin d)) (i : ι → Fin d) :
    (s.noncommProd (fun k ↦ slotOp k (T k)) comm) (WithLp.toLp 2 fun j ↦ ∏ k : ι, g k (j k)) i =
      (∏ k ∈ s, (T k) (g k) (i k)) * (∏ k ∈ Finset.univ \ s, g k (i k)) := by
  classical
  induction s using Finset.induction_on generalizing i with
  | empty =>
      simp only [Finset.noncommProd_empty, one_apply_eq_self, Finset.prod_empty,
        one_mul, Finset.sdiff_empty]
  | @insert k s hks ih =>
      rw [Finset.noncommProd_insert_of_notMem s k (fun k ↦ slotOp k (T k)) comm hks,
        mul_apply_eq_comp, slotOp_apply]
      set u : EuclideanSpace ℂ (ι → Fin d) :=
        (s.noncommProd (fun m ↦ slotOp m (T m)) (comm.mono fun _ ↦ Finset.mem_insert_of_mem))
          (WithLp.toLp 2 fun j ↦ ∏ m : ι, g m (j m))
      have hu (r : Fin d) :
          u (Function.update i k r) =
            ((∏ m ∈ s, (T m) (g m) (i m)) * (∏ m ∈ (Finset.univ \ s).erase k, g m (i m))) *
              g k r := by
        rw [ih _ (Function.update i k r)]
        have h1 : ∏ m ∈ s, (T m) (g m) (Function.update i k r m) = ∏ m ∈ s, (T m) (g m) (i m) :=
          Finset.prod_congr rfl fun m hm ↦ by
            have hmk : m ≠ k := fun h ↦ hks (h ▸ hm)
            rw [Function.update_of_ne hmk]
        have hk_mem : k ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hks⟩
        rw [h1, ← Finset.mul_prod_erase (Finset.univ \ s)
            (fun m ↦ g m (Function.update i k r m)) hk_mem, Function.update_self]
        have h2 : ∏ m ∈ (Finset.univ \ s).erase k, g m (Function.update i k r m) =
            ∏ m ∈ (Finset.univ \ s).erase k, g m (i m) :=
          Finset.prod_congr rfl fun m hm ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
        rw [h2]; ring
      have hvec : (WithLp.toLp 2 fun r : Fin d ↦ u (Function.update i k r)) =
          ((∏ m ∈ s, (T m) (g m) (i m)) * (∏ m ∈ (Finset.univ \ s).erase k, g m (i m))) •
            g k := by
        ext r; exact hu r
      rw [hvec, map_smul, PiLp.smul_apply, smul_eq_mul, Finset.prod_insert hks,
        show Finset.univ \ insert k s = (Finset.univ \ s).erase k by ext; simp [eq_comm]]
      ring

private lemma tensor_born_single_factor {dA dB : ℕ}
    (T : EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))
    (S : EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB))
    (ξ : EuclideanSpace ℂ (Fin dA × Fin dB)) :
    (∑ a : Fin dA, ∑ b : Fin dB,
        star (ξ (a, b)) * ∑ a' : Fin dA, ∑ b' : Fin dB,
          ξ (a', b') * T (PiLp.single 2 a' (1 : ℂ)) a * S (PiLp.single 2 b' (1 : ℂ)) b) =
      ⟪ξ, ((tensorLeftCLM (dB := dB) T * tensorRightCLM (dA := dA) S :
        EuclideanSpace ℂ (Fin dA × Fin dB) →L[ℂ]
          EuclideanSpace ℂ (Fin dA × Fin dB)) ξ)⟫_ℂ := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, RCLike.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_comm _ (starRingEnd ℂ (ξ (a, b)))]
  refine congrArg (star (ξ (a, b)) * ·) ?_
  change _ = ((tensorLeftCLM (dB := dB) T) ((tensorRightCLM (dA := dA) S) ξ)) (a, b)
  rw [tensorLeftCLM_apply, clm_euclideanSpace_apply]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  have h1 : (WithLp.toLp 2 fun i ↦ (tensorRightCLM (dA := dA) S ξ) (i, b)) a' =
      ∑ b' : Fin dB, ξ (a', b') * S (PiLp.single 2 b' 1) b := by
    change (tensorRightCLM (dA := dA) S ξ) (a', b) = _
    rw [tensorRightCLM_apply, clm_euclideanSpace_apply]
  rw [h1, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b' _ ↦ by ring

private lemma tensor_born_factorization {ι : Type*} [Fintype ι] [DecidableEq ι] {dA dB : ℕ}
    (T : ι → EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))
    (S : ι → EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB))
    (ξ : EuclideanSpace ℂ (Fin dA × Fin dB)) :
    ⟪tensorState ι ξ,
      ((Finset.univ.noncommProd (fun k ↦ prodLeftCLM (dB := dB) (slotOp k (T k)))
          (fun _ _ _ _ hne ↦ by
            change prodLeftCLM _ * prodLeftCLM _ = prodLeftCLM _ * prodLeftCLM _
            rw [← prodLeftCLM_mul, ← prodLeftCLM_mul, slotOp_comm hne]) *
        Finset.univ.noncommProd (fun k ↦ prodRightCLM (dA := dA) (slotOp k (S k)))
          (fun _ _ _ _ hne ↦ by
            change prodRightCLM _ * prodRightCLM _ = prodRightCLM _ * prodRightCLM _
            rw [← prodRightCLM_mul, ← prodRightCLM_mul, slotOp_comm hne]) :
        EuclideanSpace ℂ ((ι → Fin dA) × (ι → Fin dB)) →L[ℂ]
          EuclideanSpace ℂ ((ι → Fin dA) × (ι → Fin dB)))
        (tensorState ι ξ))⟫_ℂ =
      ∏ k : ι, ⟪ξ, ((tensorLeftCLM (dB := dB) (T k) * tensorRightCLM (dA := dA) (S k) :
        EuclideanSpace ℂ (Fin dA × Fin dB) →L[ℂ]
          EuclideanSpace ℂ (Fin dA × Fin dB)) ξ)⟫_ℂ := by
  classical
  let e : (ι → Fin dA × Fin dB) ≃ (ι → Fin dA) × (ι → Fin dB) :=
    ⟨fun q ↦ (fun k ↦ (q k).1, fun k ↦ (q k).2), fun p k ↦ (p.1 k, p.2 k),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let commA : ((Finset.univ : Finset ι) : Set ι).Pairwise
      (Function.onFun Commute fun k ↦ slotOp k (T k)) :=
    fun _ _ _ _ hne ↦ slotOp_comm hne _ _
  let commB : ((Finset.univ : Finset ι) : Set ι).Pairwise
      (Function.onFun Commute fun k ↦ slotOp k (S k)) :=
    fun _ _ _ _ hne ↦ slotOp_comm hne _ _
  let φ : (EuclideanSpace ℂ (ι → Fin dA) →L[ℂ] EuclideanSpace ℂ (ι → Fin dA)) →*
      (EuclideanSpace ℂ ((ι → Fin dA) × (ι → Fin dB)) →L[ℂ]
        EuclideanSpace ℂ ((ι → Fin dA) × (ι → Fin dB))) :=
    ⟨⟨prodLeftCLM, prodLeftCLM_one⟩, prodLeftCLM_mul⟩
  let ψ : (EuclideanSpace ℂ (ι → Fin dB) →L[ℂ] EuclideanSpace ℂ (ι → Fin dB)) →*
      (EuclideanSpace ℂ ((ι → Fin dA) × (ι → Fin dB)) →L[ℂ]
        EuclideanSpace ℂ ((ι → Fin dA) × (ι → Fin dB))) :=
    ⟨⟨prodRightCLM, prodRightCLM_one⟩, prodRightCLM_mul⟩
  have hprodA : Finset.univ.noncommProd (fun k ↦ prodLeftCLM (dB := dB) (slotOp k (T k)))
      (fun _ _ _ _ hne ↦ by
        change prodLeftCLM _ * prodLeftCLM _ = prodLeftCLM _ * prodLeftCLM _
        rw [← prodLeftCLM_mul, ← prodLeftCLM_mul, slotOp_comm hne]) =
      prodLeftCLM (Finset.univ.noncommProd (fun k ↦ slotOp k (T k)) commA) :=
    (Finset.map_noncommProd Finset.univ (fun k ↦ slotOp k (T k)) commA φ).symm
  have hprodB : Finset.univ.noncommProd (fun k ↦ prodRightCLM (dA := dA) (slotOp k (S k)))
      (fun _ _ _ _ hne ↦ by
        change prodRightCLM _ * prodRightCLM _ = prodRightCLM _ * prodRightCLM _
        rw [← prodRightCLM_mul, ← prodRightCLM_mul, slotOp_comm hne]) =
      prodRightCLM (Finset.univ.noncommProd (fun k ↦ slotOp k (S k)) commB) :=
    (Finset.map_noncommProd Finset.univ (fun k ↦ slotOp k (S k)) commB ψ).symm
  rw [hprodA, hprodB, mul_apply_eq_comp]
  have hstep1 (i : ι → Fin dA) (j : ι → Fin dB) :
      prodRightCLM (Finset.univ.noncommProd (fun k ↦ slotOp k (S k)) commB) (tensorState ι ξ)
          (i, j) =
        ∏ k : ι, ∑ b' : Fin dB, ξ (i k, b') * S k (PiLp.single 2 b' (1 : ℂ)) (j k) := by
    rw [prodRightCLM_apply]
    have h := slotOp_tensorVec S Finset.univ commB
      (fun k ↦ WithLp.toLp 2 fun b' ↦ ξ (i k, b')) j
    simp only [Finset.sdiff_self, Finset.prod_empty, mul_one] at h
    rw [show (WithLp.toLp 2 fun j' ↦ tensorState ι ξ (i, j')) =
      WithLp.toLp 2 fun j' ↦ ∏ k : ι, (WithLp.toLp 2 fun b' ↦ ξ (i k, b')) (j' k) from rfl, h]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [clm_euclideanSpace_apply]
  have hstep2 (i : ι → Fin dA) (j : ι → Fin dB) :
      prodLeftCLM (Finset.univ.noncommProd (fun k ↦ slotOp k (T k)) commA)
        (prodRightCLM (Finset.univ.noncommProd (fun k ↦ slotOp k (S k)) commB)
          (tensorState ι ξ)) (i, j) =
        ∏ k : ι, ∑ a' : Fin dA, ∑ b' : Fin dB,
          ξ (a', b') * T k (PiLp.single 2 a' (1 : ℂ)) (i k) *
            S k (PiLp.single 2 b' (1 : ℂ)) (j k) := by
    rw [prodLeftCLM_apply]
    have hvec : (WithLp.toLp 2 fun i' ↦
          prodRightCLM (Finset.univ.noncommProd (fun k ↦ slotOp k (S k)) commB)
            (tensorState ι ξ) (i', j)) =
        WithLp.toLp 2 fun i' ↦ ∏ k : ι, (WithLp.toLp 2 fun a' ↦
          ∑ b' : Fin dB, ξ (a', b') * S k (PiLp.single 2 b' (1 : ℂ)) (j k)) (i' k) := by
      ext i'; exact hstep1 i' j
    have h := slotOp_tensorVec T Finset.univ commA
      (fun k ↦ WithLp.toLp 2 fun a' ↦
        ∑ b' : Fin dB, ξ (a', b') * S k (PiLp.single 2 b' (1 : ℂ)) (j k)) i
    simp only [Finset.sdiff_self, Finset.prod_empty, mul_one] at h
    rw [hvec, h]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [clm_euclideanSpace_apply]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    change (∑ b' : Fin dB, ξ (a', b') * S k (PiLp.single 2 b' (1 : ℂ)) (j k)) *
        T k (PiLp.single 2 a' (1 : ℂ)) (i k) = _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun b' _ ↦ by ring
  conv_lhs => rw [PiLp.inner_apply, Fintype.sum_prod_type]
  trans ∑ p : (ι → Fin dA) × (ι → Fin dB),
      star (tensorState ι ξ p) *
        (∏ k : ι, ∑ a' : Fin dA, ∑ b' : Fin dB,
          ξ (a', b') * T k (PiLp.single 2 a' (1 : ℂ)) (p.1 k) *
            S k (PiLp.single 2 b' (1 : ℂ)) (p.2 k))
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, mul_comm _ (starRingEnd ℂ (tensorState ι ξ (i, j)))]
    exact congrArg (star (tensorState ι ξ (i, j)) * ·) (hstep2 i j)
  · have heq1 :
        (∑ p : (ι → Fin dA) × (ι → Fin dB),
            star (tensorState ι ξ p) *
              (∏ k : ι, ∑ a' : Fin dA, ∑ b' : Fin dB,
                ξ (a', b') * T k (PiLp.single 2 a' (1 : ℂ)) (p.1 k) *
                  S k (PiLp.single 2 b' (1 : ℂ)) (p.2 k))) =
          ∑ q : ι → Fin dA × Fin dB,
            ∏ k : ι, star (ξ (q k)) * ∑ a' : Fin dA, ∑ b' : Fin dB,
              ξ (a', b') * T k (PiLp.single 2 a' (1 : ℂ)) (q k).1 *
                S k (PiLp.single 2 b' (1 : ℂ)) (q k).2 := by
      refine (Fintype.sum_equiv e (fun q ↦ ∏ k : ι, star (ξ (q k)) *
            ∑ a' : Fin dA, ∑ b' : Fin dB,
              ξ (a', b') * T k (PiLp.single 2 a' (1 : ℂ)) (q k).1 *
                S k (PiLp.single 2 b' (1 : ℂ)) (q k).2)
          (fun p ↦ star (tensorState ι ξ p) *
            (∏ k : ι, ∑ a' : Fin dA, ∑ b' : Fin dB,
              ξ (a', b') * T k (PiLp.single 2 a' (1 : ℂ)) (p.1 k) *
                S k (PiLp.single 2 b' (1 : ℂ)) (p.2 k))) fun q ↦ ?_).symm
      simp only [e, Equiv.coe_fn_mk, tensorState_apply, star_prod, ← Finset.prod_mul_distrib]
    rw [heq1, ← Fintype.prod_sum fun k (ab : Fin dA × Fin dB) ↦
      star (ξ ab) * ∑ a' : Fin dA, ∑ b' : Fin dB,
        ξ (a', b') * T k (PiLp.single 2 a' (1 : ℂ)) ab.1 *
          S k (PiLp.single 2 b' (1 : ℂ)) ab.2]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_prod_type]
    exact tensor_born_single_factor (T k) (S k) ξ

end TensorBornFactorization

section TreeCompilation

private def treeProj {ι α : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (E : Bool → Bool → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
    BoxQueryTree ι α → α → EuclideanSpace ℂ (ι → Fin d) →L[ℂ] EuclideanSpace ℂ (ι → Fin d)
  | .leaf v, out => by
      classical
      exact if v = out then 1 else 0
  | .query s inp next, out => ∑ b : Bool, slotOp s (E inp b) * treeProj E (next b) out

private lemma treeProj_leaf {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] {d : ℕ}
    (E : Bool → Bool → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
    (v out : α) :
    treeProj E (.leaf v : BoxQueryTree ι α) out = if v = out then 1 else 0 := by
  classical
  simp only [treeProj]
  congr

private lemma treeProj_query {ι α : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (E : Bool → Bool → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
    (s : ι) (inp : Bool) (next : Bool → BoxQueryTree ι α) (out : α) :
    treeProj E (.query s inp next) out =
      ∑ b : Bool, slotOp s (E inp b) * treeProj E (next b) out := rfl

private lemma commute_slotOp_treeProj {ι α : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (E : Bool → Bool → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
    {t : BoxQueryTree ι α} {used : Finset ι} (ht : t.NonRepeating used) {k : ι} (hk : k ∈ used)
    (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) (out : α) :
    slotOp k T * treeProj E t out = treeProj E t out * slotOp k T := by
  classical
  induction t generalizing used with
  | leaf v =>
      simp only [treeProj]; split_ifs <;> simp
  | query s inp next ih =>
      rw [BoxQueryTree.nonRepeating_query] at ht
      have hne : k ≠ s := fun h ↦ ht.1 (h ▸ hk)
      simp only [treeProj_query, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← mul_assoc, slotOp_comm hne, mul_assoc,
        ih b (ht.2 b) (Finset.mem_insert_of_mem hk), mul_assoc]

private lemma isStarProjection_treeProj {ι α : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {E : Bool → Bool → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)}
    (hE : IsCompletePVMSystem (EuclideanSpace ℂ (Fin d)) E)
    {t : BoxQueryTree ι α} {used : Finset ι} (ht : t.NonRepeating used) (out : α) :
    IsStarProjection (treeProj E t out) := by
  classical
  induction t generalizing used with
  | leaf v =>
      simp only [treeProj]; split_ifs
      · exact IsStarProjection.one _
      · exact IsStarProjection.zero _
  | query s inp next ih =>
      rw [BoxQueryTree.nonRepeating_query] at ht
      have hcomm (b : Bool) (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
          slotOp s T * treeProj E (next b) out = treeProj E (next b) out * slotOp s T :=
        commute_slotOp_treeProj E (ht.2 b) (Finset.mem_insert_self s used) T out
      have horth (b₁ b₂ : Bool) (hne : b₁ ≠ b₂) :
          (slotOp s (E inp b₁) * treeProj E (next b₁) out) *
            (slotOp s (E inp b₂) * treeProj E (next b₂) out) = 0 := by
        calc (slotOp s (E inp b₁) * treeProj E (next b₁) out) *
              (slotOp s (E inp b₂) * treeProj E (next b₂) out)
            = slotOp s (E inp b₁) * (treeProj E (next b₁) out * slotOp s (E inp b₂)) *
                treeProj E (next b₂) out := by simp [mul_assoc]
          _ = (slotOp s (E inp b₁) * slotOp s (E inp b₂)) *
                (treeProj E (next b₁) out * treeProj E (next b₂) out) := by
                rw [← hcomm b₁ (E inp b₂)]; simp [mul_assoc]
          _ = 0 := by rw [← slotOp_mul, hE.2.1 inp b₁ b₂ hne, slotOp_zero, zero_mul]
      have hidemp :
          (∑ b : Bool, slotOp s (E inp b) * treeProj E (next b) out) *
            (∑ b : Bool, slotOp s (E inp b) * treeProj E (next b) out) =
            ∑ b : Bool, slotOp s (E inp b) * treeProj E (next b) out := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
        rw [Finset.sum_eq_single b₁ (fun b₂ _ hne ↦ horth b₂ b₁ hne)
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        calc (slotOp s (E inp b₁) * treeProj E (next b₁) out) *
              (slotOp s (E inp b₁) * treeProj E (next b₁) out)
            = (slotOp s (E inp b₁) * slotOp s (E inp b₁)) *
                (treeProj E (next b₁) out * treeProj E (next b₁) out) := by
                rw [mul_assoc, ← mul_assoc (treeProj E (next b₁) out),
                  ← hcomm b₁ (E inp b₁), mul_assoc, ← mul_assoc]
          _ = slotOp s (E inp b₁) * treeProj E (next b₁) out := by
                rw [← slotOp_mul, (hE.1 inp b₁).isIdempotentElem.eq,
                  (ih b₁ (ht.2 b₁)).isIdempotentElem.eq]
      have hself : star (∑ b : Bool, slotOp s (E inp b) * treeProj E (next b) out) =
          ∑ b : Bool, slotOp s (E inp b) * treeProj E (next b) out := by
        rw [star_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [star_mul, ← slotOp_star, (hE.1 inp b).isSelfAdjoint.star_eq,
          (ih b (ht.2 b)).isSelfAdjoint.star_eq, hcomm b (E inp b)]
      exact ⟨hidemp, hself⟩

private lemma treeProj_mul_eq_zero {ι α : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {E : Bool → Bool → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)}
    (hE : IsCompletePVMSystem (EuclideanSpace ℂ (Fin d)) E)
    {t : BoxQueryTree ι α} {used : Finset ι} (ht : t.NonRepeating used)
    {out₁ out₂ : α} (hne : out₁ ≠ out₂) :
    treeProj E t out₁ * treeProj E t out₂ = 0 := by
  classical
  induction t generalizing used with
  | leaf v =>
      simp only [treeProj]
      split_ifs with h1 h2
      · exact (hne (h1 ▸ h2)).elim
      · simp
      · simp
      · simp
  | query s inp next ih =>
      rw [BoxQueryTree.nonRepeating_query] at ht
      have hcomm (b : Bool) (out : α)
          (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :
          slotOp s T * treeProj E (next b) out = treeProj E (next b) out * slotOp s T :=
        commute_slotOp_treeProj E (ht.2 b) (Finset.mem_insert_self s used) T out
      simp only [treeProj_query, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_eq_zero fun b₁ _ ↦ Finset.sum_eq_zero fun b₂ _ ↦ ?_
      calc (slotOp s (E inp b₂) * treeProj E (next b₂) out₁) *
            (slotOp s (E inp b₁) * treeProj E (next b₁) out₂)
          = slotOp s (E inp b₂) * (treeProj E (next b₂) out₁ * slotOp s (E inp b₁)) *
              treeProj E (next b₁) out₂ := by simp [mul_assoc]
        _ = (slotOp s (E inp b₂) * slotOp s (E inp b₁)) *
              (treeProj E (next b₂) out₁ * treeProj E (next b₁) out₂) := by
              rw [← hcomm b₂ out₁ (E inp b₁)]; simp [mul_assoc]
        _ = 0 := by
              by_cases hb : b₂ = b₁
              · subst hb; rw [ih b₂ (ht.2 b₂), mul_zero]
              · rw [← slotOp_mul, hE.2.1 inp b₂ b₁ hb, slotOp_zero, zero_mul]

private lemma sum_treeProj_eq_one {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] {d : ℕ}
    {E : Bool → Bool → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)}
    (hE : IsCompletePVMSystem (EuclideanSpace ℂ (Fin d)) E)
    (t : BoxQueryTree ι α) :
    ∑ out : α, treeProj E t out = 1 := by
  classical
  induction t with
  | leaf v => simp [treeProj]
  | query s inp next ih =>
      simp only [treeProj_query]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ih, mul_one, ← slotOp_sum, hE.2.2 inp, slotOp_one]

private lemma sum_pi_bool_split_gen {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (slot : ι) (b₀ : Bool) (G : (ι → Bool) → M) :
    ∑ f : ι → Bool, G f = ∑ b : Bool, ∑ f : ι → Bool,
      if f slot = b₀ then G (Function.update f slot b) else 0 := by
  let flip : (ι → Bool) ≃ (ι → Bool) :=
    ⟨fun f ↦ Function.update f slot (!f slot), fun f ↦ Function.update f slot (!f slot),
      fun f ↦ by ext k; by_cases hk : k = slot <;> simp [hk],
      fun f ↦ by ext k; by_cases hk : k = slot <;> simp [hk]⟩
  have h0 : (∑ f : ι → Bool, if f slot = b₀ then G (Function.update f slot b₀) else 0) =
      ∑ f : ι → Bool, if f slot = b₀ then G f else 0 := Finset.sum_congr rfl fun f _ ↦ by
    split_ifs with h
    · rw [show Function.update f slot b₀ = f from
        funext fun k ↦ by by_cases hk : k = slot <;> simp [hk, h]]
    · rfl
  have h1 : (∑ f : ι → Bool, if f slot = b₀ then G (Function.update f slot (!b₀)) else 0) =
      ∑ f : ι → Bool, if f slot = !b₀ then G f else 0 :=
    Fintype.sum_equiv flip _ (fun f ↦ if f slot = !b₀ then G f else 0) fun f ↦ by
      by_cases hf : f slot = b₀
      · have hfl : Function.update f slot (!b₀) = flip f :=
          funext fun k ↦ by by_cases hk : k = slot <;> simp [flip, hk, hf]
        have hfs : flip f slot = !b₀ := by simp [flip, hf]
        simp [hf, hfl, hfs]
      · have hfs : flip f slot = b₀ := by
          simp only [flip, Equiv.coe_fn_mk, Function.update_self]
          cases b₀ <;> cases h : f slot <;> simp_all
        simp [hf, hfs]
  have hsum : (∑ b : Bool, ∑ f : ι → Bool,
      if f slot = b₀ then G (Function.update f slot b) else 0) =
      (∑ f : ι → Bool, if f slot = b₀ then G (Function.update f slot b₀) else 0) +
      (∑ f : ι → Bool, if f slot = b₀ then G (Function.update f slot (!b₀)) else 0) := by
    cases b₀ <;> simp [add_comm]
  rw [hsum, h0, h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  cases b₀ <;> cases f slot <;> simp

private lemma sum_noncommProd_slotOp_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {E : Bool → Bool → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)}
    (hE : IsCompletePVMSystem (EuclideanSpace ℂ (Fin d)) E)
    (s : Finset ι) (fixed : ι → Bool) :
    ∑ f : ι → Bool, (if ∀ k ∉ s, f k = fixed k then
        s.noncommProd (fun k ↦ slotOp k (E false (f k)))
          (fun _ _ _ _ hne ↦ slotOp_comm hne _ _)
      else 0) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_eq_single fixed (fun f _ hne ↦ ?_)
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h (fun _ _ ↦ rfl)).elim)]
        exact Finset.noncommProd_empty _ _
      · have hex : ∃ k, f k ≠ fixed k := by
          by_contra! hall; exact hne (funext hall)
        rcases hex with ⟨k, hk⟩
        have hn : ¬ ∀ m ∉ (∅ : Finset ι), f m = fixed m :=
          fun h ↦ hk (h k (Finset.notMem_empty k))
        exact ite_eq_right_iff.mpr fun h ↦ (hn h).elim
  | @insert a s has ih =>
      rw [sum_pi_bool_split_gen a (fixed a)]
      have hbranch (b : Bool) :
          (∑ f : ι → Bool, if f a = fixed a then
              if ∀ k ∉ insert a s, Function.update f a b k = fixed k then
                (insert a s).noncommProd (fun k ↦ slotOp k (E false (Function.update f a b k)))
                  (fun _ _ _ _ hne ↦ slotOp_comm hne _ _) else 0 else 0) =
            slotOp a (E false b) * 1 := by
        rw [← ih, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        by_cases hfa : f a = fixed a
        · have hs_iff : (∀ k ∉ insert a s, Function.update f a b k = fixed k) ↔
              ∀ k ∉ s, f k = fixed k := by
            refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
            · by_cases hka : k = a
              · exact hka ▸ hfa
              · rw [← Function.update_of_ne hka b f]
                exact h k fun hm ↦ (Finset.mem_insert.mp hm).elim hka hk
            · have hka : k ≠ a := fun e ↦ hk (e ▸ Finset.mem_insert_self a s)
              rw [Function.update_of_ne hka]
              exact h k (fun hm ↦ hk (Finset.mem_insert_of_mem hm))
          by_cases hfs : ∀ k ∉ s, f k = fixed k
          · have hfs' := hs_iff.mpr hfs
            rw [ite_eq_left_iff.mpr (fun h ↦ (h hfa).elim),
              ite_eq_left_iff.mpr (fun h ↦ (h hfs').elim),
              ite_eq_left_iff.mpr (fun h ↦ (h hfs).elim),
              Finset.noncommProd_insert_of_notMem s a
                (fun k ↦ slotOp k (E false (Function.update f a b k)))
                (fun _ _ _ _ hne ↦ slotOp_comm hne _ _) has,
              Function.update_self]
            refine congrArg (slotOp a (E false b) * ·) ?_
            refine Finset.noncommProd_congr rfl (fun k hk ↦ ?_) _
            have hka : k ≠ a := fun h ↦ has (h ▸ hk)
            rw [Function.update_of_ne hka]
          · have hfs' : ¬ ∀ k ∉ insert a s, Function.update f a b k = fixed k :=
              fun h ↦ hfs (hs_iff.mp h)
            rw [ite_eq_left_iff.mpr (fun h ↦ (h hfa).elim),
              ite_eq_right_iff.mpr (fun h ↦ (hfs' h).elim),
              ite_eq_right_iff.mpr (fun h ↦ (hfs h).elim), mul_zero]
        · have hfs : ¬ ∀ k ∉ s, f k = fixed k := fun h ↦ hfa (h a has)
          rw [ite_eq_right_iff.mpr (fun h ↦ (hfa h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (hfs h).elim), mul_zero]
      simp_rw [hbranch, mul_one, ← slotOp_sum, hE.2.2 false, slotOp_one]

private lemma treeProj_eq_sum_noncommProd_aux {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] {d : ℕ}
    {E : Bool → Bool → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)}
    (hE : IsCompletePVMSystem (EuclideanSpace ℂ (Fin d)) E)
    (t : BoxQueryTree ι α) (used : Finset ι) (ht : t.NonRepeating used)
    (fixed : ι → Bool) (out : α) :
    treeProj E t out =
      ∑ ans : ι → Bool,
        if (∀ k ∈ used, ans k = fixed k) ∧ t.evalTree ans = out then
          (Finset.univ \ used).noncommProd
            (fun k ↦ slotOp k (E ((t.traceSlotInp ans k).getD false) (ans k)))
            (fun _ _ _ _ hne ↦ slotOp_comm hne _ _)
        else 0 := by
  classical
  induction t generalizing used fixed with
  | leaf v =>
      simp only [treeProj_leaf, BoxQueryTree.evalTree_leaf, BoxQueryTree.traceSlotInp_leaf,
        Option.getD_none]
      by_cases hv : v = out
      · subst hv; simp only [↓reduceIte, and_true]
        rw [← sum_noncommProd_slotOp_eq_one hE (Finset.univ \ used) fixed]
        refine Finset.sum_congr rfl fun ans _ ↦ ?_
        have hiff : (∀ k ∈ used, ans k = fixed k) ↔ ∀ k ∉ Finset.univ \ used, ans k = fixed k := by
          simp
        by_cases hc : ∀ k ∈ used, ans k = fixed k
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h hc).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h (hiff.mp hc)).elim)]
        · have hnc := mt hiff.mpr hc
          rw [ite_eq_right_iff.mpr (fun h ↦ (hc h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (hnc h).elim)]
      · simp only [hv, ↓reduceIte, and_false, Finset.sum_const_zero]
  | query s inp next ih =>
      rw [BoxQueryTree.nonRepeating_query] at ht
      have hs_sdiff : s ∈ Finset.univ \ used := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, ht.1⟩
      have herase : (Finset.univ \ used).erase s = Finset.univ \ insert s used := by
        ext k; simp [eq_comm]
      have hbranch (b : Bool) :
          slotOp s (E inp b) * treeProj E (next b) out =
            ∑ ans : ι → Bool,
              if (∀ k ∈ used, ans k = fixed k) ∧
                  (BoxQueryTree.query s inp next).evalTree ans = out then
                if ans s = b then
                  (Finset.univ \ used).noncommProd
                    (fun k ↦ slotOp k
                      (E (((BoxQueryTree.query s inp next).traceSlotInp ans k).getD false)
                        (ans k)))
                    (fun _ _ _ _ hne ↦ slotOp_comm hne _ _)
                else 0 else 0 := by
        rw [ih b (insert s used) (ht.2 b) (Function.update fixed s b), Finset.mul_sum]
        refine Finset.sum_congr rfl fun ans _ ↦ ?_
        have hc1 : (∀ k ∈ insert s used, ans k = Function.update fixed s b k) ↔
            (∀ k ∈ used, ans k = fixed k) ∧ ans s = b := by
          constructor
          · intro h
            refine ⟨fun k hk ↦ ?_, by simpa using h s (Finset.mem_insert_self s used)⟩
            have hne : k ≠ s := fun e ↦ ht.1 (e ▸ hk)
            simpa [hne] using h k (Finset.mem_insert_of_mem hk)
          · rintro ⟨h1, h2⟩ k hk
            rcases Finset.mem_insert.mp hk with rfl | hm
            · simpa using h2
            · have hne : k ≠ s := fun e ↦ ht.1 (e ▸ hm)
              simpa [hne] using h1 k hm
        by_cases hfix : ∀ k ∈ used, ans k = fixed k
        · by_cases has : ans s = b
          · have hc1' : ∀ k ∈ insert s used, ans k = Function.update fixed s b k :=
              hc1.mpr ⟨hfix, has⟩
            have hev : (next b).evalTree ans = out ↔
                (BoxQueryTree.query s inp next).evalTree ans = out := by
              rw [BoxQueryTree.evalTree_query, has]
            by_cases ho : (next b).evalTree ans = out
            · have ho' := hev.mp ho
              rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨hc1', ho⟩).elim),
                ite_eq_left_iff.mpr (fun h ↦ (h ⟨hfix, ho'⟩).elim),
                ite_eq_left_iff.mpr (fun h ↦ (h has).elim),
                ← Finset.mul_noncommProd_erase (Finset.univ \ used) hs_sdiff
                  (fun k ↦ slotOp k
                    (E (((BoxQueryTree.query s inp next).traceSlotInp ans k).getD false)
                      (ans k)))
                  (fun _ _ _ _ hne ↦ slotOp_comm hne _ _)]
              simp only [BoxQueryTree.traceSlotInp_query, ↓reduceIte, Option.getD_some, has]
              refine congrArg (slotOp s (E inp b) * ·) ?_
              exact (Finset.noncommProd_congr herase (fun k hk ↦ by
                have hks : k ≠ s :=
                  fun h ↦ (Finset.mem_sdiff.mp hk).2 (h ▸ Finset.mem_insert_self s used)
                simp only [hks, ↓reduceIte]) _).symm
            · have ho' := mt hev.mpr ho
              rw [ite_eq_right_iff.mpr (fun h ↦ (ho h.2).elim),
                ite_eq_right_iff.mpr (fun h ↦ (ho' h.2).elim), mul_zero]
          · have hc1' : ¬ ∀ k ∈ insert s used, ans k = Function.update fixed s b k :=
              fun h ↦ has (hc1.mp h).2
            rw [ite_eq_right_iff.mpr (fun h ↦ (hc1' h.1).elim), mul_zero]
            by_cases hcond : (∀ k ∈ used, ans k = fixed k) ∧
                (BoxQueryTree.query s inp next).evalTree ans = out
            · rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim),
                ite_eq_right_iff.mpr (fun h ↦ (has h).elim)]
            · rw [ite_eq_right_iff.mpr (fun h ↦ (hcond h).elim)]
        · have hc1' : ¬ ∀ k ∈ insert s used, ans k = Function.update fixed s b k :=
            fun h ↦ hfix (hc1.mp h).1
          rw [ite_eq_right_iff.mpr (fun h ↦ (hc1' h.1).elim),
            ite_eq_right_iff.mpr (fun h ↦ (hfix h.1).elim), mul_zero]
      rw [treeProj_query, Fintype.sum_bool, hbranch true, hbranch false, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ans _ ↦ ?_
      cases ans s <;> simp

private lemma treeProj_eq_sum_noncommProd {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] {d : ℕ}
    {E : Bool → Bool → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)}
    (hE : IsCompletePVMSystem (EuclideanSpace ℂ (Fin d)) E)
    {t : BoxQueryTree ι α} (ht : t.NonRepeating ∅) (out : α) :
    treeProj E t out =
      ∑ ans : ι → Bool,
        if t.evalTree ans = out then
          Finset.univ.noncommProd
            (fun k ↦ slotOp k (E ((t.traceSlotInp ans k).getD false) (ans k)))
            (fun _ _ _ _ hne ↦ slotOp_comm hne _ _)
        else 0 := by
  simpa using treeProj_eq_sum_noncommProd_aux hE t ∅ ht (fun _ ↦ false) out

private lemma treeJointProb_eq_re_inner_treeProj {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] [DecidableEq β] {dA dB : ℕ}
    {E : Bool → Bool → EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)}
    {F : Bool → Bool → EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)}
    (hE : IsCompletePVMSystem (EuclideanSpace ℂ (Fin dA)) E)
    (hF : IsCompletePVMSystem (EuclideanSpace ℂ (Fin dB)) F)
    (ξ : EuclideanSpace ℂ (Fin dA × Fin dB))
    {tA : BoxQueryTree ι α} {tB : BoxQueryTree ι β}
    (htA : tA.NonRepeating ∅) (htB : tB.NonRepeating ∅) (a : α) (b : β) :
    treeJointProb (pvmCorrelationTable (fun x a ↦ tensorLeftCLM (E x a))
        (fun y b ↦ tensorRightCLM (F y b)) ξ) tA tB a b =
      (⟪tensorState ι ξ,
        ((prodLeftCLM (dB := dB) (treeProj E tA a) *
            prodRightCLM (dA := dA) (treeProj F tB b) :
          EuclideanSpace ℂ ((ι → Fin dA) × (ι → Fin dB)) →L[ℂ]
            EuclideanSpace ℂ ((ι → Fin dA) × (ι → Fin dB)))
          (tensorState ι ξ))⟫_ℂ).re := by
  let P : BinaryBox := pvmCorrelationTable (fun x a ↦ tensorLeftCLM (E x a))
    (fun y b ↦ tensorRightCLM (F y b)) ξ
  have hre (ansA ansB : ι → Bool) (k : ι) :
      ((P ((tA.traceSlotInp ansA k).getD false) ((tB.traceSlotInp ansB k).getD false)
          (ansA k) (ansB k) : ℝ) : ℂ) =
        ⟪ξ, ((tensorLeftCLM (dB := dB) (E ((tA.traceSlotInp ansA k).getD false) (ansA k)) *
          tensorRightCLM (dA := dA) (F ((tB.traceSlotInp ansB k).getD false) (ansB k)) :
            EuclideanSpace ℂ (Fin dA × Fin dB) →L[ℂ]
              EuclideanSpace ℂ (Fin dA × Fin dB)) ξ)⟫_ℂ := by
    change ((pvmCorrelationTable (fun x a ↦ tensorLeftCLM (dB := dB) (E x a))
        (fun y b ↦ tensorRightCLM (dA := dA) (F y b)) ξ
        ((tA.traceSlotInp ansA k).getD false) ((tB.traceSlotInp ansB k).getD false)
        (ansA k) (ansB k) : ℝ) : ℂ) = _
    rw [pvmCorrelationTable_apply]
    exact inner_eq_re_of_isStarProjection
      (isStarProjection_mul_of_commute
        (isStarProjection_tensorLeftCLM (hE.1 _ _))
        (isStarProjection_tensorRightCLM (hF.1 _ _))
        (tensorLeftCLM_mul_tensorRightCLM _ _)) ξ
  rw [treeProj_eq_sum_noncommProd hE htA a, treeProj_eq_sum_noncommProd hF htB b,
    prodLeftCLM_sum, prodRightCLM_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, sum_apply, inner_sum, Complex.re_sum]
  rw [treeJointProb_def]
  refine Finset.sum_congr rfl fun ansA _ ↦ Finset.sum_congr rfl fun ansB _ ↦ ?_
  by_cases ha : tA.evalTree ansA = a <;> by_cases hb : tB.evalTree ansB = b
  · simp only [ha, hb, and_self, ↓reduceIte]
    have hborn := tensor_born_factorization
      (fun k ↦ E ((tA.traceSlotInp ansA k).getD false) (ansA k))
      (fun k ↦ F ((tB.traceSlotInp ansB k).getD false) (ansB k)) ξ
    have hprod_re :
        ((∏ k : ι, P ((tA.traceSlotInp ansA k).getD false)
            ((tB.traceSlotInp ansB k).getD false) (ansA k) (ansB k) : ℝ) : ℂ) =
          ∏ k : ι, ⟪ξ, ((tensorLeftCLM (dB := dB)
              (E ((tA.traceSlotInp ansA k).getD false) (ansA k)) *
            tensorRightCLM (dA := dA) (F ((tB.traceSlotInp ansB k).getD false) (ansB k)) :
              EuclideanSpace ℂ (Fin dA × Fin dB) →L[ℂ]
                EuclideanSpace ℂ (Fin dA × Fin dB)) ξ)⟫_ℂ := by
      rw [Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun k _ ↦ hre ansA ansB k
    rw [← hprod_re] at hborn
    let φ : (EuclideanSpace ℂ (ι → Fin dA) →L[ℂ] EuclideanSpace ℂ (ι → Fin dA)) →*
        (EuclideanSpace ℂ ((ι → Fin dA) × (ι → Fin dB)) →L[ℂ]
          EuclideanSpace ℂ ((ι → Fin dA) × (ι → Fin dB))) :=
      ⟨⟨prodLeftCLM, prodLeftCLM_one⟩, prodLeftCLM_mul⟩
    let ψ : (EuclideanSpace ℂ (ι → Fin dB) →L[ℂ] EuclideanSpace ℂ (ι → Fin dB)) →*
        (EuclideanSpace ℂ ((ι → Fin dA) × (ι → Fin dB)) →L[ℂ]
          EuclideanSpace ℂ ((ι → Fin dA) × (ι → Fin dB))) :=
      ⟨⟨prodRightCLM, prodRightCLM_one⟩, prodRightCLM_mul⟩
    have hmapA := (Finset.map_noncommProd Finset.univ
      (fun k ↦ slotOp k (E ((tA.traceSlotInp ansA k).getD false) (ansA k)))
      (fun _ _ _ _ hne ↦ slotOp_comm hne _ _) φ).symm
    have hmapB := (Finset.map_noncommProd Finset.univ
      (fun k ↦ slotOp k (F ((tB.traceSlotInp ansB k).getD false) (ansB k)))
      (fun _ _ _ _ hne ↦ slotOp_comm hne _ _) ψ).symm
    change (∏ k : ι, P ((tA.traceSlotInp ansA k).getD false)
        ((tB.traceSlotInp ansB k).getD false) (ansA k) (ansB k)) =
      (⟪tensorState ι ξ, (φ _ * ψ _) (tensorState ι ξ)⟫_ℂ).re
    rw [← hmapA, ← hmapB]
    exact congrArg Complex.re hborn.symm
  · simp [ha, hb, prodRightCLM_zero]
  · simp [ha, hb, prodLeftCLM_zero]
  · simp [ha, hb, prodLeftCLM_zero, prodRightCLM_zero]

end TreeCompilation

section CvDNTInnerProductBound

private def innerProdBit (n : ℕ) (x y : Hypercube n) : Bool :=
  Fin.foldl n (fun acc i ↦ xor acc (x i && y i)) false

private lemma boolSign_fin_foldl_xor (n : ℕ) (b : Bool) (g : Fin n → Bool) :
    boolSign (Fin.foldl n (fun acc i ↦ xor acc (g i)) b) =
      boolSign b * ∏ i : Fin n, boolSign (g i) := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
      rw [Fin.foldl_succ, Fin.prod_univ_succ, ih (xor b (g 0)) (fun i ↦ g i.succ)]
      have hx : boolSign (xor b (g 0)) = boolSign b * boolSign (g 0) :=
        boolSign_bne b (g 0)
      rw [hx]; ring

private lemma boolSign_innerProdBit (n : ℕ) (x y : Hypercube n) :
    boolSign (innerProdBit n x y) = ∏ i : Fin n, boolSign (x i && y i) := by
  rw [innerProdBit, boolSign_fin_foldl_xor, boolSign_false, one_mul]

private lemma sum_boolSign_innerProdBit_mul (n : ℕ) (y y' : Hypercube n) :
    (∑ x : Hypercube n, boolSign (innerProdBit n x y) * boolSign (innerProdBit n x y')) =
      if y = y' then (2 : ℝ) ^ n else 0 := by
  simp_rw [boolSign_innerProdBit, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun i b ↦ boolSign (b && y i) * boolSign (b && y' i)]
  by_cases hy : y = y'
  · subst hy; rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    have hfac (i : Fin n) :
        (∑ b : Bool, boolSign (b && y i) * boolSign (b && y i)) = (2 : ℝ) := by
      cases y i <;> simp [boolSign_false]
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hy h).elim)]
    have hex : ∃ i, y i ≠ y' i := by
      by_contra! hall; exact hy (funext hall)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    cases hyi : y i <;> cases hy'i : y' i
    · exact (hi (hyi.trans hy'i.symm)).elim
    · simp
    · simp
    · exact (hi (hyi.trans hy'i.symm)).elim

private lemma protocol_prob_diff_bound {n : ℕ} {dA dB : ℕ}
    {E : Bool → Bool → EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA)}
    {F : Bool → Bool → EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)}
    (hE : IsCompletePVMSystem (EuclideanSpace ℂ (Fin dA)) E)
    (hF : IsCompletePVMSystem (EuclideanSpace ℂ (Fin dB)) F)
    {ξ : EuclideanSpace ℂ (Fin dA × Fin dB)} (hξ : ‖ξ‖ = 1)
    (prot : BoxOneBitProtocol (Hypercube n) (Hypercube n)) :
    let P : BinaryBox := pvmCorrelationTable (fun x a ↦ tensorLeftCLM (E x a))
      (fun y b ↦ tensorRightCLM (F y b)) ξ
    (∑ x : Hypercube n, ∑ y : Hypercube n,
        boolSign (innerProdBit n x y) *
          (prot.prob P x y false - prot.prob P x y true)) ^ 2 ≤
      2 * ((2 : ℝ) ^ n) ^ 3 := by
  classical
  intro P
  let H := EuclideanSpace ℂ ((prot.ι → Fin dA) × (prot.ι → Fin dB))
  let ψ : H := tensorState prot.ι ξ
  have hψ : ‖ψ‖ = 1 := norm_tensorState hξ
  have hseed (s : prot.σ) :
      (∑ x : Hypercube n, ∑ y : Hypercube n,
          boolSign (innerProdBit n x y) *
            ((∑ dec : Bool → Bool, ∑ m : Bool,
                if dec m = false then treeJointProb P (prot.tA s x) (prot.tB s y) dec m else 0) -
              (∑ dec : Bool → Bool, ∑ m : Bool,
                if dec m = true then
                  treeJointProb P (prot.tA s x) (prot.tB s y) dec m else 0))) ^ 2 ≤
        2 * ((2 : ℝ) ^ n) ^ 3 := by
    let Pb (x : Hypercube n) (m b : Bool) :
        EuclideanSpace ℂ (prot.ι → Fin dA) →L[ℂ] EuclideanSpace ℂ (prot.ι → Fin dA) :=
      ∑ dec : Bool → Bool, if dec m = b then treeProj E (prot.tA s x) dec else 0
    let Axm (x : Hypercube n) (m : Bool) :
        EuclideanSpace ℂ (prot.ι → Fin dA) →L[ℂ] EuclideanSpace ℂ (prot.ι → Fin dA) :=
      Pb x m false - Pb x m true
    have hAxm_sq (x : Hypercube n) (m : Bool) : Axm x m * Axm x m = 1 := by
      have hPb_sq (b : Bool) : Pb x m b * Pb x m b = Pb x m b := by
        simp only [Pb, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun dec₁ _ ↦ ?_
        by_cases h1 : dec₁ m = b
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim),
            Finset.sum_eq_single dec₁ (fun dec₂ _ hne ↦ by
              split_ifs
              · exact treeProj_mul_eq_zero hE (prot.nonrepA s x) hne
              · exact zero_mul _) (fun h ↦ (h (Finset.mem_univ _)).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h h1).elim)]
          exact (isStarProjection_treeProj hE (prot.nonrepA s x) dec₁).isIdempotentElem.eq
        · simp [h1]
      have hPb_orth {b₁ b₂ : Bool} (hb : b₁ ≠ b₂) : Pb x m b₁ * Pb x m b₂ = 0 := by
        simp only [Pb, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_eq_zero fun dec₁ _ ↦ Finset.sum_eq_zero fun dec₂ _ ↦ ?_
        split_ifs with h1 h2
        · exact treeProj_mul_eq_zero hE (prot.nonrepA s x)
            fun h ↦ hb (by rw [← h2, ← h1, h])
        · exact mul_zero _
        · exact zero_mul _
        · exact zero_mul _
      have hP0_add_P1 : Pb x m false + Pb x m true = 1 := by
        rw [← Finset.sum_add_distrib]
        trans ∑ dec : Bool → Bool, treeProj E (prot.tA s x) dec
        · exact Finset.sum_congr rfl fun dec _ ↦ by cases dec m <;> simp
        · exact sum_treeProj_eq_one hE (prot.tA s x)
      calc (Pb x m false - Pb x m true) * (Pb x m false - Pb x m true)
          = Pb x m false * Pb x m false - Pb x m false * Pb x m true -
              Pb x m true * Pb x m false + Pb x m true * Pb x m true := by noncomm_ring
        _ = Pb x m false + Pb x m true := by
              rw [hPb_sq false, hPb_sq true, hPb_orth (by decide), hPb_orth (by decide)]
              abel
        _ = 1 := hP0_add_P1
    have hAxm_star (x : Hypercube n) (m : Bool) : star (Axm x m) = Axm x m := by
      simp only [Axm, Pb, star_sub, star_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun dec _ ↦ by
        split_ifs
        · exact (isStarProjection_treeProj hE (prot.nonrepA s x) dec).isSelfAdjoint.star_eq
        · exact star_zero _
    let u (x : Hypercube n) (m : Bool) : H := prodLeftCLM (Axm x m) ψ
    let v (y : Hypercube n) (m : Bool) : H := prodRightCLM (treeProj F (prot.tB s y) m) ψ
    have hu_norm (x : Hypercube n) (m : Bool) : ‖u x m‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
      have hstar : star (prodLeftCLM (dB := dB) (Axm x m)) = prodLeftCLM (Axm x m) := by
        rw [← prodLeftCLM_star, hAxm_star]
      have hid : ⟪u x m, u x m⟫_ℂ = ⟪ψ, ψ⟫_ℂ :=
        calc ⟪u x m, u x m⟫_ℂ
            = ⟪ψ, ((star (prodLeftCLM (dB := dB) (Axm x m)) *
                prodLeftCLM (dB := dB) (Axm x m) : H →L[ℂ] H) ψ)⟫_ℂ := by
                rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
                  ContinuousLinearMap.adjoint_inner_right]
          _ = ⟪ψ, ψ⟫_ℂ := by
                rw [hstar, ← prodLeftCLM_mul, hAxm_sq x m, prodLeftCLM_one, one_apply_eq_self]
      rw [hid, inner_self_eq_norm_sq (𝕜 := ℂ), hψ, one_pow]
    have hv_norm_sum (y : Hypercube n) : ∑ m : Bool, ‖v y m‖ ^ 2 = 1 := by
      have hterm (m : Bool) :
          (‖v y m‖ ^ 2 : ℝ) = (⟪ψ, prodRightCLM (treeProj F (prot.tB s y) m) ψ⟫_ℂ).re := by
        have hproj := isStarProjection_prodRightCLM (dA := dA)
          (isStarProjection_treeProj hF (prot.nonrepB s y) m)
        have hid : ⟪v y m, v y m⟫_ℂ = ⟪ψ, prodRightCLM (treeProj F (prot.tB s y) m) ψ⟫_ℂ :=
          calc ⟪v y m, v y m⟫_ℂ
              = ⟪ψ, ((star (prodRightCLM (dA := dA) (treeProj F (prot.tB s y) m)) *
                  prodRightCLM (dA := dA) (treeProj F (prot.tB s y) m) : H →L[ℂ] H) ψ)⟫_ℂ := by
                  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
                    ContinuousLinearMap.adjoint_inner_right]
            _ = ⟪ψ, prodRightCLM (treeProj F (prot.tB s y) m) ψ⟫_ℂ := by
                  rw [hproj.isSelfAdjoint.star_eq, hproj.isIdempotentElem.eq]
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (v y m)]
        exact congrArg Complex.re hid
      simp_rw [hterm, ← Complex.re_sum, ← inner_sum, ← sum_apply, ← prodRightCLM_sum,
        sum_treeProj_eq_one hF (prot.tB s y), prodRightCLM_one, one_apply_eq_self]
      have hre1 : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := by
        simpa using (inner_self_eq_norm_sq (𝕜 := ℂ) ψ)
      rw [hre1, hψ, one_pow]
    have hdiff (x y : Hypercube n) :
        ((∑ dec : Bool → Bool, ∑ m : Bool,
            if dec m = false then treeJointProb P (prot.tA s x) (prot.tB s y) dec m else 0) -
          (∑ dec : Bool → Bool, ∑ m : Bool,
            if dec m = true then treeJointProb P (prot.tA s x) (prot.tB s y) dec m else 0)) =
          ∑ m : Bool, (⟪u x m, v y m⟫_ℂ).re := by
      have hterm (b : Bool) :
          (∑ dec : Bool → Bool, ∑ m : Bool,
              if dec m = b then treeJointProb P (prot.tA s x) (prot.tB s y) dec m else 0) =
            ∑ m : Bool, (⟪prodLeftCLM (Pb x m b) ψ, v y m⟫_ℂ).re := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hsum_dec :
            (∑ dec : Bool → Bool,
                if dec m = b then treeJointProb P (prot.tA s x) (prot.tB s y) dec m else 0) =
              ∑ dec : Bool → Bool,
                (⟪prodLeftCLM (if dec m = b then treeProj E (prot.tA s x) dec else 0) ψ,
                    v y m⟫_ℂ).re := by
          refine Finset.sum_congr rfl fun dec _ ↦ ?_
          by_cases hdm : dec m = b
          · simp only [hdm, ↓reduceIte]
            rw [treeJointProb_eq_re_inner_treeProj hE hF ξ (prot.nonrepA s x) (prot.nonrepB s y)]
            congr 1
            rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
              ← ContinuousLinearMap.star_eq_adjoint, ← prodLeftCLM_star,
              (isStarProjection_treeProj hE (prot.nonrepA s x) dec).isSelfAdjoint.star_eq]
          · simp [hdm, prodLeftCLM_zero]
        rw [hsum_dec, ← Complex.re_sum, ← sum_inner, ← sum_apply, ← prodLeftCLM_sum]
      rw [hterm false, hterm true, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Complex.sub_re, ← inner_sub_left, ← sub_apply, ← prodLeftCLM_sub]
    simp_rw [hdiff, Finset.mul_sum]
    have hsum_re :
        (∑ x : Hypercube n, ∑ y : Hypercube n, ∑ m : Bool,
            boolSign (innerProdBit n x y) * (⟪u x m, v y m⟫_ℂ).re) =
          ∑ p : Bool × Hypercube n,
            (⟪u p.2 p.1,
              ∑ y : Hypercube n, (boolSign (innerProdBit n p.2 y) : ℂ) • v y p.1⟫_ℂ).re := by
      rw [Fintype.sum_prod_type]
      trans ∑ x : Hypercube n, ∑ m : Bool, ∑ y : Hypercube n,
          boolSign (innerProdBit n x y) * (⟪u x m, v y m⟫_ℂ).re
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        rw [inner_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hsum_re]
    have hle_abs :
        (∑ p : Bool × Hypercube n,
            (⟪u p.2 p.1,
                ∑ y : Hypercube n, (boolSign (innerProdBit n p.2 y) : ℂ) • v y p.1⟫_ℂ).re) ^ 2 ≤
          (∑ p : Bool × Hypercube n,
              ‖u p.2 p.1‖ *
                ‖∑ y : Hypercube n, (boolSign (innerProdBit n p.2 y) : ℂ) • v y p.1‖) ^ 2 := by
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans ?_) 2
      exact Finset.sum_le_sum fun p _ ↦
        (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Bool × Hypercube n))
      (fun p ↦ ‖u p.2 p.1‖)
      (fun p ↦ ‖∑ y : Hypercube n, (boolSign (innerProdBit n p.2 y) : ℂ) • v y p.1‖)
    have hnorm_u : (∑ p : Bool × Hypercube n, ‖u p.2 p.1‖ ^ 2) = 2 * (2 : ℝ) ^ n := by
      simp_rw [hu_norm, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_bool, card_hypercube]
      norm_num
    have hnorm_v :
        (∑ p : Bool × Hypercube n,
            ‖∑ y : Hypercube n, (boolSign (innerProdBit n p.2 y) : ℂ) • v y p.1‖ ^ 2) =
          ((2 : ℝ) ^ n) ^ 2 := by
      rw [Fintype.sum_prod_type]
      have hm (m : Bool) :
          (∑ x : Hypercube n,
              ‖∑ y : Hypercube n, (boolSign (innerProdBit n x y) : ℂ) • v y m‖ ^ 2) =
            (2 : ℝ) ^ n * ∑ y : Hypercube n, ‖v y m‖ ^ 2 := by
        have h_c (x : Hypercube n) :
            ((‖∑ y : Hypercube n, (boolSign (innerProdBit n x y) : ℂ) • v y m‖ ^ 2 : ℝ) : ℂ) =
              ∑ y : Hypercube n, ∑ y' : Hypercube n,
                ((boolSign (innerProdBit n x y) * boolSign (innerProdBit n x y') : ℝ) : ℂ) *
                  ⟪v y m, v y' m⟫_ℂ := by
          have hnorm_inner :
              ((‖∑ y : Hypercube n, (boolSign (innerProdBit n x y) : ℂ) • v y m‖ ^ 2 : ℝ) : ℂ) =
                ⟪∑ y : Hypercube n, (boolSign (innerProdBit n x y) : ℂ) • v y m,
                  ∑ y : Hypercube n, (boolSign (innerProdBit n x y) : ℂ) • v y m⟫_ℂ := by
            rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
            exact Complex.ext rfl (by simpa using (inner_self_im (𝕜 := ℂ) _).symm)
          rw [hnorm_inner, sum_inner]
          simp_rw [inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
            Complex.ofReal_mul]
          exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun y' _ ↦ by ring
        rw [← Complex.ofReal_inj, Complex.ofReal_sum]
        simp_rw [h_c]
        rw [Finset.sum_comm]
        have horth (y y' : Hypercube n) :
            (∑ x : Hypercube n,
                ((boolSign (innerProdBit n x y) * boolSign (innerProdBit n x y') : ℝ) : ℂ)) =
              ((if y = y' then (2 : ℝ) ^ n else 0 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_sum, sum_boolSign_innerProdBit_mul]
        calc (∑ y : Hypercube n, ∑ x : Hypercube n, ∑ y' : Hypercube n,
                ((boolSign (innerProdBit n x y) * boolSign (innerProdBit n x y') : ℝ) : ℂ) *
                  ⟪v y m, v y' m⟫_ℂ)
            = ∑ y : Hypercube n, ∑ y' : Hypercube n,
                ((if y = y' then (2 : ℝ) ^ n else 0 : ℝ) : ℂ) * ⟪v y m, v y' m⟫_ℂ := by
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun y' _ ↦ ?_
                rw [← Finset.sum_mul, horth y y']
          _ = ∑ y : Hypercube n, ((2 : ℝ) ^ n : ℂ) * ((‖v y m‖ ^ 2 : ℝ) : ℂ) := by
                refine Finset.sum_congr rfl fun y _ ↦ ?_
                rw [Finset.sum_eq_single y (fun y' _ hne ↦ by simp [Ne.symm hne])
                  (fun h ↦ (h (Finset.mem_univ _)).elim)]
                simp only [↓reduceIte]
                have hvy : ⟪v y m, v y m⟫_ℂ = ((‖v y m‖ ^ 2 : ℝ) : ℂ) := by
                  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
                  exact Complex.ext rfl (by simpa using (inner_self_im (𝕜 := ℂ) (v y m)))
                rw [hvy]
                simp
          _ = (((2 : ℝ) ^ n * ∑ y : Hypercube n, ‖v y m‖ ^ 2 : ℝ) : ℂ) := by
                rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]; norm_cast
      simp_rw [hm, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [hv_norm_sum, Finset.sum_const, Finset.card_univ, card_hypercube]
      simp [pow_two]
    calc (∑ p : Bool × Hypercube n,
            (⟪u p.2 p.1,
                ∑ y : Hypercube n, (boolSign (innerProdBit n p.2 y) : ℂ) • v y p.1⟫_ℂ).re) ^ 2
        ≤ (∑ p : Bool × Hypercube n,
              ‖u p.2 p.1‖ *
                ‖∑ y : Hypercube n, (boolSign (innerProdBit n p.2 y) : ℂ) • v y p.1‖) ^ 2 :=
            hle_abs
      _ ≤ (∑ p : Bool × Hypercube n, ‖u p.2 p.1‖ ^ 2) *
            (∑ p : Bool × Hypercube n,
              ‖∑ y : Hypercube n, (boolSign (innerProdBit n p.2 y) : ℂ) • v y p.1‖ ^ 2) := hcs
      _ = (2 * (2 : ℝ) ^ n) * ((2 : ℝ) ^ n) ^ 2 := by rw [hnorm_u, hnorm_v]
      _ = 2 * ((2 : ℝ) ^ n) ^ 3 := by ring
  let term (s : prot.σ) (x y : Hypercube n) : ℝ :=
    (∑ dec : Bool → Bool, ∑ m : Bool,
        if dec m = false then treeJointProb P (prot.tA s x) (prot.tB s y) dec m else 0) -
      (∑ dec : Bool → Bool, ∑ m : Bool,
        if dec m = true then treeJointProb P (prot.tA s x) (prot.tB s y) dec m else 0)
  let S (s : prot.σ) : ℝ :=
    ∑ x : Hypercube n, ∑ y : Hypercube n, boolSign (innerProdBit n x y) * term s x y
  have havg_eq :
      (∑ x : Hypercube n, ∑ y : Hypercube n,
          boolSign (innerProdBit n x y) * (prot.prob P x y false - prot.prob P x y true)) =
        ∑ s : prot.σ, prot.w s * S s := by
    have hxy (x y : Hypercube n) :
        boolSign (innerProdBit n x y) * (prot.prob P x y false - prot.prob P x y true) =
          ∑ s : prot.σ, prot.w s * (boolSign (innerProdBit n x y) * term s x y) := by
      rw [BoxOneBitProtocol.prob_def, BoxOneBitProtocol.prob_def, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp only [term]; ring
    simp_rw [hxy]
    trans ∑ x : Hypercube n, ∑ s : prot.σ, ∑ y : Hypercube n,
        prot.w s * (boolSign (innerProdBit n x y) * term s x y)
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp_rw [← Finset.mul_sum]; rfl
  rw [havg_eq]
  have hrew : (∑ s : prot.σ, prot.w s * S s) =
      ∑ s : prot.σ, Real.sqrt (prot.w s) * (Real.sqrt (prot.w s) * S s) :=
    Finset.sum_congr rfl fun s _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (prot.hw0 s)]
  rw [hrew]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun s ↦ Real.sqrt (prot.w s)) (fun s ↦ Real.sqrt (prot.w s) * S s)).trans ?_
  have h1 : (∑ s : prot.σ, (Real.sqrt (prot.w s)) ^ 2) = 1 := by
    simp_rw [Real.sq_sqrt (prot.hw0 _), prot.hw1]
  have h2 : (∑ s : prot.σ, (Real.sqrt (prot.w s) * S s) ^ 2) ≤ 2 * ((2 : ℝ) ^ n) ^ 3 := by
    calc ∑ s : prot.σ, (Real.sqrt (prot.w s) * S s) ^ 2
        = ∑ s : prot.σ, prot.w s * S s ^ 2 :=
            Finset.sum_congr rfl fun s _ ↦ by rw [mul_pow, Real.sq_sqrt (prot.hw0 s)]
      _ ≤ ∑ s : prot.σ, prot.w s * (2 * ((2 : ℝ) ^ n) ^ 3) :=
            Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hseed s) (prot.hw0 s)
      _ = 2 * ((2 : ℝ) ^ n) ^ 3 := by rw [← Finset.sum_mul, prot.hw1, one_mul]
  rw [h1, one_mul]; exact h2

private lemma finiteTensorCorrelations_bias_le {n : ℕ} {Q : BinaryBox}
    (hQ : Q ∈ FiniteTensorCorrelations Bool Bool Bool Bool)
    (prot : BoxOneBitProtocol (Hypercube n) (Hypercube n)) {p : ℝ} (hp : (1 / 2 : ℝ) < p)
    (hacc : ∀ x y : Hypercube n, p ≤ prot.prob Q x y (innerProdBit n x y)) :
    (2 * p - 1) ^ 2 * (2 : ℝ) ^ n ≤ 2 := by
  have hQ_ns : Q ∈ NoSignalingSet Bool Bool Bool Bool :=
    commutingOperatorCorrelations_subset_noSignalingSet Bool Bool Bool Bool
      (finiteTensorCorrelations_subset_commutingOperatorCorrelations Bool Bool Bool Bool hQ)
  rcases mem_finiteTensorCorrelations_iff.mp hQ with
    ⟨dA, dB, _, _, E, F, ξ, hE, hF, hξ, rfl⟩
  have hupper := protocol_prob_diff_bound hE hF hξ prot
  have hterm (x y : Hypercube n) :
      2 * p - 1 ≤ boolSign (innerProdBit n x y) *
        (prot.prob (pvmCorrelationTable (fun x a ↦ tensorLeftCLM (E x a))
          (fun y b ↦ tensorRightCLM (F y b)) ξ) x y false -
          prot.prob (pvmCorrelationTable (fun x a ↦ tensorLeftCLM (E x a))
          (fun y b ↦ tensorRightCLM (F y b)) ξ) x y true) := by
    have hsum := prot.prob_add_not_eq_one hQ_ns x y
    have hxy := hacc x y
    cases hb : innerProdBit n x y <;> simp only [hb, boolSign_false, boolSign_true] at hxy ⊢ <;>
      linarith
  have hlower :
      (2 * p - 1) * ((2 : ℝ) ^ n) ^ 2 ≤
        ∑ x : Hypercube n, ∑ y : Hypercube n,
          boolSign (innerProdBit n x y) *
            (prot.prob (pvmCorrelationTable (fun x a ↦ tensorLeftCLM (E x a))
              (fun y b ↦ tensorRightCLM (F y b)) ξ) x y false -
              prot.prob (pvmCorrelationTable (fun x a ↦ tensorLeftCLM (E x a))
              (fun y b ↦ tensorRightCLM (F y b)) ξ) x y true) := by
    calc (2 * p - 1) * ((2 : ℝ) ^ n) ^ 2
        = ∑ _x : Hypercube n, ∑ _y : Hypercube n, (2 * p - 1) := by
            simp [Finset.sum_const, pow_two]; ring
      _ ≤ ∑ x : Hypercube n, ∑ y : Hypercube n,
            boolSign (innerProdBit n x y) *
              (prot.prob (pvmCorrelationTable (fun x a ↦ tensorLeftCLM (E x a))
                (fun y b ↦ tensorRightCLM (F y b)) ξ) x y false -
                prot.prob (pvmCorrelationTable (fun x a ↦ tensorLeftCLM (E x a))
                (fun y b ↦ tensorRightCLM (F y b)) ξ) x y true) :=
            Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hterm x y
  have hnonneg : 0 ≤ (2 * p - 1) * ((2 : ℝ) ^ n) ^ 2 :=
    mul_nonneg (by linarith) (by positivity)
  have hsq : ((2 * p - 1) * ((2 : ℝ) ^ n) ^ 2) ^ 2 ≤ 2 * ((2 : ℝ) ^ n) ^ 3 :=
    (pow_le_pow_left₀ hnonneg hlower 2).trans hupper
  have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ 3 := by positivity
  have hsplit : ((2 * p - 1) * ((2 : ℝ) ^ n) ^ 2) ^ 2 =
      ((2 * p - 1) ^ 2 * (2 : ℝ) ^ n) * ((2 : ℝ) ^ n) ^ 3 := by ring
  rw [hsplit] at hsq
  exact le_of_mul_le_mul_right hsq hpow_pos

private lemma nat_lt_two_pow (n : ℕ) : (n : ℝ) < (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      push_cast
      linarith [show (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n + (2 : ℝ) ^ n by ring]

end CvDNTInnerProductBound

section MainTheorems

/-- No finite-dimensional tensor-product quantum correlation collapses communication complexity. -/
theorem not_collapsesCC_of_mem_finiteTensorCorrelations {P : BinaryBox}
    (hP : P ∈ FiniteTensorCorrelations Bool Bool Bool Bool) :
    ¬ CollapsesCC P := by
  intro hcoll
  rw [collapsesCC_iff] at hcoll
  rcases hcoll with ⟨p, hp, hprot⟩
  have hdelta : 0 < 2 * p - 1 := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / (2 * p - 1) ^ 2)
  rcases hprot n n (fun q ↦ innerProdBit n q.1 q.2) with ⟨prot, hacc⟩
  have hle := finiteTensorCorrelations_bias_le hP prot hp hacc
  have hgt : 2 / (2 * p - 1) ^ 2 < (2 : ℝ) ^ n := hn.trans (nat_lt_two_pow n)
  have hgt' : 2 < (2 * p - 1) ^ 2 * (2 : ℝ) ^ n := by
    have hp2 : 0 < (2 * p - 1) ^ 2 := sq_pos_of_pos hdelta
    calc (2 : ℝ) = (2 * p - 1) ^ 2 * (2 / (2 * p - 1) ^ 2) := by field_simp
      _ < (2 * p - 1) ^ 2 * (2 : ℝ) ^ n := mul_lt_mul_of_pos_left hgt hp2
  linarith

/-- No approximate finite-dimensional tensor-product quantum correlation collapses communication
complexity. -/
theorem not_collapsesCC_of_mem_approxTensorCorrelations {P : BinaryBox}
    (hP : P ∈ ApproxTensorCorrelations Bool Bool Bool Bool) :
    ¬ CollapsesCC P := by
  intro hcoll
  rw [collapsesCC_iff] at hcoll
  rcases hcoll with ⟨p, hp, hprot⟩
  set δ : ℝ := 2 * p - 1
  have hdelta : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (8 / δ ^ 2)
  rcases hprot n n (fun q ↦ innerProdBit n q.1 q.2) with ⟨prot, hacc⟩
  let U : Set BinaryBox :=
    ⋂ (x : Hypercube n) (y : Hypercube n),
      {Q : BinaryBox | p - δ / 4 < prot.prob Q x y (innerProdBit n x y)}
  have hU_open : IsOpen U := by
    refine isOpen_iInter_of_finite fun x ↦ isOpen_iInter_of_finite fun y ↦ ?_
    exact isOpen_Ioi.preimage (continuous_boxOneBitProtocol_prob prot x y (innerProdBit n x y))
  have hP_U : P ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq]
    intro x y
    linarith [hacc x y]
  rw [approxTensorCorrelations_def] at hP
  obtain ⟨Q, hQU, hQ_mem⟩ := mem_closure_iff.mp hP U hU_open hP_U
  simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hQU
  have hp' : (1 / 2 : ℝ) < p - δ / 4 := by dsimp [δ]; linarith
  have hle := finiteTensorCorrelations_bias_le hQ_mem prot hp' fun x y ↦ (hQU x y).le
  have heq : 2 * (p - δ / 4) - 1 = δ / 2 := by dsimp [δ]; ring
  rw [heq] at hle
  have hgt : 8 / δ ^ 2 < (2 : ℝ) ^ n := hn.trans (nat_lt_two_pow n)
  have hgt' : 2 < (δ / 2) ^ 2 * (2 : ℝ) ^ n := by
    have hd2 : 0 < δ ^ 2 := sq_pos_of_pos hdelta
    have hmul : 8 < δ ^ 2 * (2 : ℝ) ^ n := by
      calc (8 : ℝ) = δ ^ 2 * (8 / δ ^ 2) := by field_simp
        _ < δ ^ 2 * (2 : ℝ) ^ n := mul_lt_mul_of_pos_left hgt hd2
    linarith [show (δ / 2) ^ 2 * (2 : ℝ) ^ n = (δ ^ 2 * (2 : ℝ) ^ n) / 4 by ring]
  linarith

/-- No local hidden-variable correlation collapses communication complexity. -/
theorem not_collapsesCC_of_mem_localCorrelations {P : BinaryBox}
    (hP : P ∈ LocalCorrelations Bool Bool Bool Bool) :
    ¬ CollapsesCC P :=
  not_collapsesCC_of_mem_finiteTensorCorrelations
    (localCorrelations_subset_finiteTensorCorrelations Bool Bool Bool Bool hP)

end MainTheorems

end CommunicationComplexity

end
