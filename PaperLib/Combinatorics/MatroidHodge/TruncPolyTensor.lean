module

public import PaperLib.Combinatorics.MatroidHodge.KahlerTensor
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncated-Polynomial Tensor Kähler Package

Establishes that the tensor product of two internally `ℕ`-graded finite-piece real algebras
satisfying the Kähler package again satisfies the Kähler package:

1. **Graded tensor product**: defines `tensorPiece`, proves `SetLike.GradedMonoid`,
   `FiniteDimensional`, `DirectSum.IsInternal`, and `GradedAlgebra` on `A ⊗[ℝ] B`, and constructs
   the product degree map `tensorDeg : tensorPiece 𝒜 ℬ (d₁ + d₂) →ₗ[ℝ] ℝ`.
2. **Polynomial finite-difference identity**: proves
   `∑ j : Fin (m + 1), (-1)^j * C(m, j) * P(j) = (-1)^m * m! * P.coeff m` for `P.natDegree ≤ m`.
3. **Truncated polynomial tensor model**: proves `satisfiesKahlerPackage_truncPoly_tensor` on
   `TruncPoly ℝ r ⊗[ℝ] TruncPoly ℝ s` via explicit primitive classes `v_m` and
   `satisfiesKahlerPackage_of_orthoDirectSum`.
4. **Lefschetz string decomposition and general tensor product**: decomposes any finite-piece
   Kähler algebra into an orthogonal direct sum of shifted `TruncPoly` models and deduces
   `SatisfiesKahlerPackage.tensorProduct`.
-/

@[expose] public section

open Finset
open scoped DirectSum TensorProduct Polynomial

namespace GradedAlgebra

/-! ### 1. Graded Tensor Product -/

section TensorGrading

variable {A B : Type*} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]

/-- Degree-`k` homogeneous piece of `A ⊗[ℝ] B` spanned by pure tensors `a ⊗ₜ b` with
`a ∈ 𝒜 i`, `b ∈ ℬ j`, `i + j = k`. -/
def tensorPiece (𝒜 : ℕ → Submodule ℝ A) (ℬ : ℕ → Submodule ℝ B) (k : ℕ) :
    Submodule ℝ (A ⊗[ℝ] B) :=
  Submodule.span ℝ {z : A ⊗[ℝ] B |
    ∃ i j : ℕ, i + j = k ∧ ∃ a ∈ 𝒜 i, ∃ b ∈ ℬ j, z = a ⊗ₜ[ℝ] b}

/-- Pure tensor membership in `tensorPiece 𝒜 ℬ (i + j)`. -/
lemma tmul_mem_tensorPiece {𝒜 : ℕ → Submodule ℝ A} {ℬ : ℕ → Submodule ℝ B}
    {i j : ℕ} {a : A} {b : B} (ha : a ∈ 𝒜 i) (hb : b ∈ ℬ j) :
    a ⊗ₜ[ℝ] b ∈ tensorPiece 𝒜 ℬ (i + j) :=
  Submodule.subset_span ⟨i, j, rfl, a, ha, b, hb, rfl⟩

/-- Pure tensor membership in `tensorPiece 𝒜 ℬ k` when `i + j = k`. -/
lemma tmul_mem_tensorPiece_of_eq {𝒜 : ℕ → Submodule ℝ A} {ℬ : ℕ → Submodule ℝ B}
    {i j k : ℕ} (hk : i + j = k) {a : A} {b : B} (ha : a ∈ 𝒜 i) (hb : b ∈ ℬ j) :
    a ⊗ₜ[ℝ] b ∈ tensorPiece 𝒜 ℬ k :=
  hk ▸ tmul_mem_tensorPiece ha hb

/-- Multiplicative grading compatibility on `A ⊗[ℝ] B`. -/
instance instGradedMonoidTensorPiece (𝒜 : ℕ → Submodule ℝ A) (ℬ : ℕ → Submodule ℝ B)
    [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ] :
    SetLike.GradedMonoid (tensorPiece 𝒜 ℬ) where
  one_mem := by
    rw [Algebra.TensorProduct.one_def]
    exact tmul_mem_tensorPiece SetLike.GradedOne.one_mem SetLike.GradedOne.one_mem
  mul_mem := by
    intro k₁ k₂ x y hx hy
    refine Submodule.span_induction (p := fun u _ ↦ u * y ∈ tensorPiece 𝒜 ℬ (k₁ + k₂))
      ?_ (by simp) (fun u v _ _ hu hv ↦ by rw [add_mul]; exact Submodule.add_mem _ hu hv)
      (fun r u _ hu ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu) hx
    rintro _ ⟨i₁, j₁, hij₁, a₁, ha₁, b₁, hb₁, rfl⟩
    refine Submodule.span_induction
      (p := fun v _ ↦ (a₁ ⊗ₜ[ℝ] b₁) * v ∈ tensorPiece 𝒜 ℬ (k₁ + k₂))
      ?_ (by simp) (fun u v _ _ hu hv ↦ by rw [mul_add]; exact Submodule.add_mem _ hu hv)
      (fun r u _ hu ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu) hy
    rintro _ ⟨i₂, j₂, hij₂, a₂, ha₂, b₂, hb₂, rfl⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    exact tmul_mem_tensorPiece_of_eq (by omega)
      (SetLike.GradedMul.mul_mem ha₁ ha₂) (SetLike.GradedMul.mul_mem hb₁ hb₂)

/-- Vanishing of `tensorPiece 𝒜 ℬ k` above `d₁ + d₂` when `𝒜` vanishes above `d₁` and `ℬ`
vanishes above `d₂`. -/
theorem tensorPiece_eq_bot_of_gt {𝒜 : ℕ → Submodule ℝ A} {ℬ : ℕ → Submodule ℝ B} {d₁ d₂ : ℕ}
    (hvanA : ∀ i, d₁ < i → 𝒜 i = ⊥) (hvanB : ∀ j, d₂ < j → ℬ j = ⊥) {k : ℕ}
    (hk : d₁ + d₂ < k) : tensorPiece 𝒜 ℬ k = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  refine Submodule.span_induction (p := fun u _ ↦ u ∈ (⊥ : Submodule ℝ (A ⊗[ℝ] B)))
    ?_ (Submodule.zero_mem _) (fun _ _ _ _ hu hv ↦ Submodule.add_mem _ hu hv)
    (fun r _ _ hu ↦ Submodule.smul_mem _ r hu) hz
  rintro _ ⟨i, j, hij, a, ha, b, hb, rfl⟩
  rw [Submodule.mem_bot]
  by_cases hi : d₁ < i
  · rw [hvanA i hi, Submodule.mem_bot] at ha; simp [ha]
  · have hj : d₂ < j := by omega
    rw [hvanB j hj, Submodule.mem_bot] at hb; simp [hb]

/-- Finite-dimensionality of each homogeneous piece `tensorPiece 𝒜 ℬ k`. -/
instance instFiniteDimensionalTensorPiece (𝒜 : ℕ → Submodule ℝ A) (ℬ : ℕ → Submodule ℝ B)
    [∀ i, FiniteDimensional ℝ (𝒜 i)] [∀ j, FiniteDimensional ℝ (ℬ j)] (k : ℕ) :
    FiniteDimensional ℝ (tensorPiece 𝒜 ℬ k) := by
  let Φ : (∀ i : Fin (k + 1), 𝒜 i.1 ⊗[ℝ] ℬ (k - i.1)) →ₗ[ℝ] A ⊗[ℝ] B :=
    { toFun := fun f ↦ ∑ i : Fin (k + 1),
        TensorProduct.map (𝒜 i.1).subtype (ℬ (k - i.1)).subtype (f i)
      map_add' := fun f g ↦ by simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun r f ↦ by simp [map_smul, Finset.smul_sum] }
  have hle : tensorPiece 𝒜 ℬ k ≤ LinearMap.range Φ := by
    rw [tensorPiece, Submodule.span_le]
    rintro _ ⟨i, j, hij, a, ha, b, hb, rfl⟩
    have hi : i < k + 1 := by omega
    have hj : j = k - i := by omega
    subst hj
    classical
    refine ⟨Pi.single (M := fun m : Fin (k + 1) ↦ 𝒜 m.1 ⊗[ℝ] ℬ (k - m.1))
        ⟨i, hi⟩ ((⟨a, ha⟩ : 𝒜 i) ⊗ₜ[ℝ] (⟨b, hb⟩ : ℬ (k - i))), ?_⟩
    change ∑ m : Fin (k + 1), TensorProduct.map (𝒜 m.1).subtype (ℬ (k - m.1)).subtype
      (Pi.single (M := fun m : Fin (k + 1) ↦ 𝒜 m.1 ⊗[ℝ] ℬ (k - m.1))
        ⟨i, hi⟩ ((⟨a, ha⟩ : 𝒜 i) ⊗ₜ[ℝ] (⟨b, hb⟩ : ℬ (k - i))) m) = a ⊗ₜ[ℝ] b
    rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp [Pi.single_eq_same]
    · intro m _ hmi
      rw [Pi.single_eq_of_ne hmi, map_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  let _ : FiniteDimensional ℝ (LinearMap.range Φ) := LinearMap.finiteDimensional_range Φ
  exact Submodule.finiteDimensional_of_le hle

/-- Component projection `A →ₗ[ℝ] 𝒜 i` for an internally `ℕ`-graded algebra. -/
noncomputable def gradedProj (𝒜 : ℕ → Submodule ℝ A) [GradedAlgebra 𝒜] (i : ℕ) :
    A →ₗ[ℝ] 𝒜 i :=
  (DirectSum.component ℝ ℕ (fun k ↦ 𝒜 k) i).comp (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

@[simp]
lemma gradedProj_of_mem (𝒜 : ℕ → Submodule ℝ A) [GradedAlgebra 𝒜] {i : ℕ} {a : A}
    (ha : a ∈ 𝒜 i) : gradedProj 𝒜 i a = ⟨a, ha⟩ := by
  ext
  change ((DirectSum.decompose 𝒜 a i : 𝒜 i) : A) = a
  exact DirectSum.decompose_of_mem_same 𝒜 ha

lemma gradedProj_of_mem_ne (𝒜 : ℕ → Submodule ℝ A) [GradedAlgebra 𝒜] {i j : ℕ} {a : A}
    (ha : a ∈ 𝒜 i) (hij : i ≠ j) : gradedProj 𝒜 j a = 0 := by
  ext
  change ((DirectSum.decompose 𝒜 a j : 𝒜 j) : A) = 0
  exact DirectSum.decompose_of_mem_ne 𝒜 ha hij

/-- Degree-`k` projection endomorphism on `A ⊗[ℝ] B`. -/
noncomputable def tensorProj (𝒜 : ℕ → Submodule ℝ A) (ℬ : ℕ → Submodule ℝ B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (k : ℕ) :
    A ⊗[ℝ] B →ₗ[ℝ] A ⊗[ℝ] B :=
  ∑ i : Fin (k + 1),
    TensorProduct.map ((𝒜 i.1).subtype.comp (gradedProj 𝒜 i.1))
      ((ℬ (k - i.1)).subtype.comp (gradedProj ℬ (k - i.1)))

lemma tensorProj_tmul_of_mem (𝒜 : ℕ → Submodule ℝ A) (ℬ : ℕ → Submodule ℝ B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {k i j : ℕ} {a : A} {b : B}
    (ha : a ∈ 𝒜 i) (hb : b ∈ ℬ j) :
    tensorProj 𝒜 ℬ k (a ⊗ₜ[ℝ] b) = if i + j = k then a ⊗ₜ[ℝ] b else 0 := by
  simp only [tensorProj, LinearMap.sum_apply, TensorProduct.map_tmul, LinearMap.comp_apply,
    Submodule.coe_subtype]
  by_cases h : i + j = k
  · rw [ite_eq_left h]
    have hi : i < k + 1 := by omega
    rw [Finset.sum_eq_single ⟨i, hi⟩]
    · have hj : k - i = j := by omega
      rw [gradedProj_of_mem 𝒜 ha, hj, gradedProj_of_mem ℬ hb]
    · intro m _ hmi
      have hne : i ≠ m.1 := fun heq ↦ hmi (Fin.ext heq.symm)
      rw [gradedProj_of_mem_ne 𝒜 ha hne, Submodule.coe_zero, TensorProduct.zero_tmul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases him : i = m.1
    · have hjm : j ≠ k - m.1 := by omega
      rw [gradedProj_of_mem_ne ℬ hb hjm, Submodule.coe_zero, TensorProduct.tmul_zero]
    · rw [gradedProj_of_mem_ne 𝒜 ha him, Submodule.coe_zero, TensorProduct.zero_tmul]

lemma tensorProj_eq_self_of_mem (𝒜 : ℕ → Submodule ℝ A) (ℬ : ℕ → Submodule ℝ B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {k : ℕ} {z : A ⊗[ℝ] B}
    (hz : z ∈ tensorPiece 𝒜 ℬ k) : tensorProj 𝒜 ℬ k z = z := by
  refine Submodule.span_induction (p := fun u _ ↦ tensorProj 𝒜 ℬ k u = u)
    ?_ (map_zero _) (fun u v _ _ hu hv ↦ by rw [map_add, hu, hv])
    (fun r u _ hu ↦ by rw [map_smul, hu]) hz
  rintro _ ⟨i, j, hij, a, ha, b, hb, rfl⟩
  rw [tensorProj_tmul_of_mem 𝒜 ℬ ha hb, ite_eq_left hij]

lemma tensorProj_eq_zero_of_mem_ne (𝒜 : ℕ → Submodule ℝ A) (ℬ : ℕ → Submodule ℝ B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {k m : ℕ} (hkm : m ≠ k) {z : A ⊗[ℝ] B}
    (hz : z ∈ tensorPiece 𝒜 ℬ m) : tensorProj 𝒜 ℬ k z = 0 := by
  refine Submodule.span_induction (p := fun u _ ↦ tensorProj 𝒜 ℬ k u = 0)
    ?_ (map_zero _) (fun u v _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero])
    (fun r u _ hu ↦ by rw [map_smul, hu, smul_zero]) hz
  rintro _ ⟨i, j, hij, a, ha, b, hb, rfl⟩
  rw [tensorProj_tmul_of_mem 𝒜 ℬ ha hb, ite_eq_right (by omega)]

/-- `tensorPiece 𝒜 ℬ` forms an internal direct-sum decomposition of `A ⊗[ℝ] B`. -/
theorem isInternal_tensorPiece (𝒜 : ℕ → Submodule ℝ A) (ℬ : ℕ → Submodule ℝ B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] :
    DirectSum.IsInternal (tensorPiece 𝒜 ℬ) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]
    intro k
    rw [disjoint_iff, eq_bot_iff]
    intro z ⟨hzk, hzrest⟩
    rw [Submodule.mem_bot, ← tensorProj_eq_self_of_mem 𝒜 ℬ hzk]
    have hker : (⨆ (m : ℕ) (_ : m ≠ k), tensorPiece 𝒜 ℬ m) ≤
        LinearMap.ker (tensorProj 𝒜 ℬ k) := by
      refine iSup₂_le fun m hm u hu ↦ ?_
      exact tensorProj_eq_zero_of_mem_ne 𝒜 ℬ hm hu
    exact hker hzrest
  · classical
    rw [eq_top_iff]
    intro z _
    refine TensorProduct.inductionOn z (fun a b ↦ ?_)
      (fun u v hu hv ↦ Submodule.add_mem _ hu hv)
    have ha : a = ∑ i ∈ (DirectSum.decompose 𝒜 a).support, (DirectSum.decompose 𝒜 a i : A) :=
      (DirectSum.sum_support_decompose 𝒜 a).symm
    have hb : b = ∑ j ∈ (DirectSum.decompose ℬ b).support, (DirectSum.decompose ℬ b j : B) :=
      (DirectSum.sum_support_decompose ℬ b).symm
    rw [ha, hb, TensorProduct.sum_tmul]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [TensorProduct.tmul_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    exact Submodule.mem_iSup_of_mem (i + j)
      (tmul_mem_tensorPiece (DirectSum.decompose 𝒜 a i).2 (DirectSum.decompose ℬ b j).2)

/-- Internal `ℕ`-graded algebra structure on `A ⊗[ℝ] B`. -/
@[instance_reducible]
noncomputable def tensorGradedAlgebra (𝒜 : ℕ → Submodule ℝ A) (ℬ : ℕ → Submodule ℝ B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] :
    GradedAlgebra (tensorPiece 𝒜 ℬ) :=
  DirectSum.IsInternal.gradedAlgebra (isInternal_tensorPiece 𝒜 ℬ)

/-- Global product degree linear functional `A ⊗[ℝ] B →ₗ[ℝ] ℝ` sending `a ⊗ₜ b` to
`degA (projA d₁ a) * degB (projB d₂ b)`. -/
noncomputable def tensorDegFull (𝒜 : ℕ → Submodule ℝ A) (ℬ : ℕ → Submodule ℝ B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {d₁ d₂ : ℕ}
    (degA : 𝒜 d₁ →ₗ[ℝ] ℝ) (degB : ℬ d₂ →ₗ[ℝ] ℝ) :
    A ⊗[ℝ] B →ₗ[ℝ] ℝ :=
  TensorProduct.lift
    (LinearMap.mk₂ ℝ (fun a b ↦ degA (gradedProj 𝒜 d₁ a) * degB (gradedProj ℬ d₂ b))
      (fun a₁ a₂ b ↦ by simp [map_add, add_mul])
      (fun r a b ↦ by simp [map_smul, mul_assoc])
      (fun a b₁ b₂ ↦ by simp [map_add, mul_add])
      (fun r a b ↦ by simp [map_smul]; ring))

@[simp]
lemma tensorDegFull_tmul (𝒜 : ℕ → Submodule ℝ A) (ℬ : ℕ → Submodule ℝ B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {d₁ d₂ : ℕ}
    (degA : 𝒜 d₁ →ₗ[ℝ] ℝ) (degB : ℬ d₂ →ₗ[ℝ] ℝ) (a : A) (b : B) :
    tensorDegFull 𝒜 ℬ degA degB (a ⊗ₜ[ℝ] b) =
      degA (gradedProj 𝒜 d₁ a) * degB (gradedProj ℬ d₂ b) := rfl

/-- Product degree functional `tensorPiece 𝒜 ℬ (d₁ + d₂) →ₗ[ℝ] ℝ`. -/
noncomputable def tensorDeg (𝒜 : ℕ → Submodule ℝ A) (ℬ : ℕ → Submodule ℝ B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {d₁ d₂ : ℕ}
    (degA : 𝒜 d₁ →ₗ[ℝ] ℝ) (degB : ℬ d₂ →ₗ[ℝ] ℝ) :
    tensorPiece 𝒜 ℬ (d₁ + d₂) →ₗ[ℝ] ℝ :=
  (tensorDegFull 𝒜 ℬ degA degB).comp (tensorPiece 𝒜 ℬ (d₁ + d₂)).subtype

lemma tensorDeg_tmul_of_mem (𝒜 : ℕ → Submodule ℝ A) (ℬ : ℕ → Submodule ℝ B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {d₁ d₂ : ℕ}
    (degA : 𝒜 d₁ →ₗ[ℝ] ℝ) (degB : ℬ d₂ →ₗ[ℝ] ℝ) {a : A} {b : B}
    (ha : a ∈ 𝒜 d₁) (hb : b ∈ ℬ d₂) :
    tensorDeg 𝒜 ℬ degA degB ⟨a ⊗ₜ[ℝ] b, tmul_mem_tensorPiece ha hb⟩ =
      degA ⟨a, ha⟩ * degB ⟨b, hb⟩ := by
  simp [tensorDeg, gradedProj_of_mem 𝒜 ha, gradedProj_of_mem ℬ hb]

lemma tensorDeg_tmul_eq_zero_of_ne (𝒜 : ℕ → Submodule ℝ A) (ℬ : ℕ → Submodule ℝ B)
    [GradedAlgebra 𝒜] [GradedAlgebra ℬ] {d₁ d₂ i j : ℕ}
    (degA : 𝒜 d₁ →ₗ[ℝ] ℝ) (degB : ℬ d₂ →ₗ[ℝ] ℝ) {a : A} {b : B}
    (ha : a ∈ 𝒜 i) (hb : b ∈ ℬ j) (hij : i + j = d₁ + d₂) (hne : i ≠ d₁) :
    tensorDeg 𝒜 ℬ degA degB ⟨a ⊗ₜ[ℝ] b, tmul_mem_tensorPiece_of_eq hij ha hb⟩ = 0 := by
  simp [tensorDeg, gradedProj_of_mem_ne 𝒜 ha hne]

/-- Product hyperplane class `ℓA ⊗ₜ 1 + 1 ⊗ₜ ℓB` in `A ⊗[ℝ] B`. -/
noncomputable def tensorClass (ℓA : A) (ℓB : B) : A ⊗[ℝ] B :=
  ℓA ⊗ₜ[ℝ] (1 : B) + (1 : A) ⊗ₜ[ℝ] ℓB

lemma tensorClass_mem_one {𝒜 : ℕ → Submodule ℝ A} {ℬ : ℕ → Submodule ℝ B}
    [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid ℬ]
    {ℓA : A} {ℓB : B} (hℓA : ℓA ∈ 𝒜 1) (hℓB : ℓB ∈ ℬ 1) :
    tensorClass ℓA ℓB ∈ tensorPiece 𝒜 ℬ 1 :=
  Submodule.add_mem _
    (tmul_mem_tensorPiece_of_eq (add_zero 1) hℓA SetLike.GradedOne.one_mem)
    (tmul_mem_tensorPiece_of_eq (zero_add 1) SetLike.GradedOne.one_mem hℓB)

end TensorGrading

/-! ### 2. Polynomial Finite-Difference Identity -/

section FiniteDifference

private lemma coeff_comp_X_add_one_sub (P : ℝ[X]) (m : ℕ) (hdeg : P.natDegree ≤ m + 1) :
    (P.comp (Polynomial.X + 1) - P).natDegree ≤ m ∧
    (P.comp (Polynomial.X + 1) - P).coeff m = ((m + 1 : ℕ) : ℝ) * P.coeff (m + 1) := by
  have hmon : ∀ n : ℕ, n ≤ m + 1 →
      ((Polynomial.X + 1 : ℝ[X]) ^ n - Polynomial.X ^ n).natDegree ≤ m ∧
      ((Polynomial.X + 1 : ℝ[X]) ^ n - Polynomial.X ^ n).coeff m =
        if n = m + 1 then ((m + 1 : ℕ) : ℝ) else 0 := by
    intro n hn
    have hexp : (Polynomial.X + 1 : ℝ[X]) ^ n - Polynomial.X ^ n =
        ∑ k ∈ Finset.range n,
          Polynomial.C ((n.choose k : ℕ) : ℝ) * Polynomial.X ^ k := by
      rw [add_pow, Finset.sum_range_succ]
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.C_eq_natCast, mul_comm]
    rw [hexp]
    constructor
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    · change (Polynomial.lcoeff ℝ m) _ = _
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hnm : n = m + 1
      · rw [ite_eq_left hnm, Finset.sum_eq_single m]
        · simp [hnm]
        · intro k _ hkm; simp [hkm.symm]
        · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
      · rw [ite_eq_right hnm]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkn : k < n := Finset.mem_range.mp hk
        simp [show m ≠ k by omega]
  have hP_eq : P = ∑ n ∈ Finset.range (m + 2),
      Polynomial.C (P.coeff n) * Polynomial.X ^ n := by
    simpa [Polynomial.C_mul_X_pow_eq_monomial] using
      Polynomial.as_sum_range_C_mul_X_pow' (p := P) (n := m + 2) (by omega)
  have hΔ : P.comp (Polynomial.X + 1) - P =
      ∑ n ∈ Finset.range (m + 2),
        Polynomial.C (P.coeff n) * ((Polynomial.X + 1 : ℝ[X]) ^ n - Polynomial.X ^ n) := by
    conv_lhs => rw [hP_eq]
    rw [Polynomial.sum_comp, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, mul_sub]
  rw [hΔ]
  constructor
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun n hn ↦ ?_
    have hnm : n ≤ m + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hmon n hnm).1
  · change (Polynomial.lcoeff ℝ m) _ = _
    rw [map_sum, Finset.sum_eq_single (m + 1)]
    · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, (hmon (m + 1) le_rfl).2,
        ite_eq_left rfl, mul_comm]
    · intro n hn hne
      have hnm : n ≤ m + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, (hmon n hnm).2,
        ite_eq_right hne, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

/-- **Alternating Binomial Finite-Difference Identity**: for any real polynomial `P` of
`natDegree ≤ m`,
`∑_{j=0}^m (-1)^j C(m, j) P(j) = (-1)^m m! [X^m] P`. -/
theorem sum_neg_one_pow_choose_mul_eval (m : ℕ) (P : ℝ[X]) (hdeg : P.natDegree ≤ m) :
    ∑ j : Fin (m + 1), (-1 : ℝ) ^ j.1 * (m.choose j.1 : ℝ) * P.eval (j.1 : ℝ) =
      (-1 : ℝ) ^ m * (m.factorial : ℝ) * P.coeff m := by
  induction m generalizing P with
  | zero =>
    have hP : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero
      (Nat.eq_zero_of_le_zero hdeg)
    conv_lhs => rw [hP]
    simp
  | succ m ih =>
    let Q : ℝ[X] := P.comp (Polynomial.X + 1) - P
    have hQ := coeff_comp_X_add_one_sub P m hdeg
    have hshift :
        ∑ j : Fin (m + 2), (-1 : ℝ) ^ j.1 * ((m + 1).choose j.1 : ℝ) * P.eval (j.1 : ℝ) =
        -(∑ j : Fin (m + 1), (-1 : ℝ) ^ j.1 * (m.choose j.1 : ℝ) * Q.eval (j.1 : ℝ)) := by
      have hQeval : ∀ j : ℕ, Q.eval (j : ℝ) = P.eval ((j + 1 : ℕ) : ℝ) - P.eval (j : ℝ) := by
        intro j
        simp [Q, Polynomial.eval_sub, Polynomial.eval_comp, Nat.cast_add]
      have hrhs :
          -(∑ j : Fin (m + 1), (-1 : ℝ) ^ j.1 * (m.choose j.1 : ℝ) * Q.eval (j.1 : ℝ)) =
          (∑ j : Fin (m + 1), (-1 : ℝ) ^ j.1 * (m.choose j.1 : ℝ) * P.eval (j.1 : ℝ)) +
          (∑ j : Fin (m + 1), (-1 : ℝ) ^ (j.1 + 1) * (m.choose j.1 : ℝ) *
            P.eval ((j.1 + 1 : ℕ) : ℝ)) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hQeval j.1, pow_succ]; ring
      rw [hrhs, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ, pow_zero, one_mul,
        Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
      have hmid :
          ∑ j : Fin m, (-1 : ℝ) ^ (j.1 + 1) * ((m + 1).choose (j.1 + 1) : ℝ) *
            P.eval ((j.1 + 1 : ℕ) : ℝ) =
          (∑ j : Fin m, (-1 : ℝ) ^ (j.1 + 1) * (m.choose (j.1 + 1) : ℝ) *
            P.eval ((j.1 + 1 : ℕ) : ℝ)) +
          (∑ j : Fin m, (-1 : ℝ) ^ (j.1 + 1) * (m.choose j.1 : ℝ) *
            P.eval ((j.1 + 1 : ℕ) : ℝ)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.choose_succ_succ, Nat.cast_add]; ring
      rw [Fin.sum_univ_succ (f := fun j : Fin (m + 1) ↦
          (-1 : ℝ) ^ j.1 * (m.choose j.1 : ℝ) * P.eval (j.1 : ℝ)),
        Fin.sum_univ_castSucc (f := fun j : Fin (m + 1) ↦
          (-1 : ℝ) ^ (j.1 + 1) * (m.choose j.1 : ℝ) * P.eval ((j.1 + 1 : ℕ) : ℝ))]
      simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last, pow_zero, one_mul,
        Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
      rw [hmid]
      ring
    rw [hshift, ih Q hQ.1, hQ.2, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    ring

end FiniteDifference

/-! ### 3. Kähler Package for `TruncPoly ℝ r ⊗[ℝ] TruncPoly ℝ s` -/

section TruncPolyTensor

private lemma truncPoly_pow_eq_zero_of_gt (r a : ℕ) (ha : r < a) :
    truncPolyClass ℝ r ^ a = 0 := by
  have hmem : truncPolyClass ℝ r ^ a ∈ truncPolyPiece ℝ r a :=
    pow_mem_of_mem_one (truncPolyPiece ℝ r) (truncPolyClass_mem_one ℝ r) a
  rwa [truncPolyPiece_eq_bot_of_gt ℝ r ha, Submodule.mem_bot] at hmem

private lemma truncPoly_monomial_eq_pow (r a : ℕ) :
    Ideal.Quotient.mk (truncPolyIdeal ℝ r) (Polynomial.monomial a (1 : ℝ)) =
      truncPolyClass ℝ r ^ a := by
  rw [Polynomial.monomial_one_right_eq_X_pow, map_pow]; rfl

private lemma truncPolyDeg_eq_mul_coeff (r a b : ℕ) (hab : a + b = r) :
    truncPolyDeg ℝ r ⟨truncPolyClass ℝ r ^ a * truncPolyClass ℝ r ^ b, by
      have hm := SetLike.GradedMul.mul_mem
        (pow_mem_of_mem_one (truncPolyPiece ℝ r) (truncPolyClass_mem_one ℝ r) a)
        (pow_mem_of_mem_one (truncPolyPiece ℝ r) (truncPolyClass_mem_one ℝ r) b)
      rwa [hab] at hm⟩ = 1 := by
  convert truncPolyDeg_pow ℝ r using 2
  ext; simp [← pow_add, hab]

private lemma factorial_mul_prod_range (a b : ℕ) (hab : a ≤ b) :
    (a.factorial : ℝ) * ∏ t ∈ Finset.range (b - a), ((a + t + 1 : ℕ) : ℝ) =
      (b.factorial : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih (Nat.le_add_right _ _), ← Nat.add_assoc,
      Nat.factorial_succ, Nat.cast_mul]
    ring

private lemma prod_sub_X_natDegree_leadingCoeff (n : ℕ) (c : ℕ → ℝ) :
    (∏ t ∈ Finset.range n, (Polynomial.C (c t) - Polynomial.X)).natDegree = n ∧
    (∏ t ∈ Finset.range n, (Polynomial.C (c t) - Polynomial.X)).leadingCoeff = (-1 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hf_deg : (Polynomial.C (c n) - Polynomial.X).natDegree = 1 := by
      have h : Polynomial.C (c n) - Polynomial.X = -Polynomial.X + Polynomial.C (c n) := by ring
      rw [h, Polynomial.natDegree_add_C, Polynomial.natDegree_neg, Polynomial.natDegree_X]
    have hf_lc : (Polynomial.C (c n) - Polynomial.X).leadingCoeff = -1 := by
      rw [Polynomial.leadingCoeff, hf_deg, Polynomial.coeff_sub, Polynomial.coeff_C_succ,
        Polynomial.coeff_X_one, zero_sub]
    have hf_ne : Polynomial.C (c n) - Polynomial.X ≠ 0 := by
      intro h0; rw [h0, Polynomial.leadingCoeff_zero] at hf_lc; norm_num at hf_lc
    have hp_ne : (∏ t ∈ Finset.range n, (Polynomial.C (c t) - Polynomial.X)) ≠ 0 := by
      intro h0; rw [h0, Polynomial.leadingCoeff_zero] at ih
      exact pow_ne_zero n (by norm_num) ih.2.symm
    rw [Finset.prod_range_succ, Polynomial.natDegree_mul hp_ne hf_ne, ih.1, hf_deg,
      Polynomial.leadingCoeff_mul, ih.2, hf_lc, pow_succ]
    exact ⟨rfl, rfl⟩

private lemma prod_X_add_natDegree_leadingCoeff (n : ℕ) (c : ℕ → ℝ) :
    (∏ t ∈ Finset.range n, (Polynomial.X + Polynomial.C (c t))).natDegree = n ∧
    (∏ t ∈ Finset.range n, (Polynomial.X + Polynomial.C (c t))).leadingCoeff = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hf_mon : (Polynomial.X + Polynomial.C (c n)).Monic :=
      Polynomial.monic_X_add_C (c n)
    have hf_deg : (Polynomial.X + Polynomial.C (c n)).natDegree = 1 :=
      Polynomial.natDegree_X_add_C (c n)
    have hp_ne : (∏ t ∈ Finset.range n, (Polynomial.X + Polynomial.C (c t))) ≠ 0 := by
      intro h0; rw [h0, Polynomial.leadingCoeff_zero] at ih; norm_num at ih
    rw [Finset.prod_range_succ, Polynomial.natDegree_mul hp_ne hf_mon.ne_zero, ih.1, hf_deg,
      Polynomial.leadingCoeff_mul, ih.2, hf_mon.leadingCoeff, mul_one]
    exact ⟨rfl, rfl⟩

/-- Explicit `m`-th primitive element in `TruncPoly ℝ r ⊗[ℝ] TruncPoly ℝ s` (`r ≤ s`, `m ≤ r`). -/
private noncomputable def truncPrim (r s m : ℕ) : TruncPoly ℝ r ⊗[ℝ] TruncPoly ℝ s :=
  ∑ j : Fin (m + 1),
    ((-1 : ℝ) ^ j.1 * (m.choose j.1 : ℝ) * ((r - j.1).factorial : ℝ) *
      ((s - m + j.1).factorial : ℝ)) •
      ((truncPolyClass ℝ r ^ j.1) ⊗ₜ[ℝ] (truncPolyClass ℝ s ^ (m - j.1)))

private lemma truncPrim_mem (r s m : ℕ) :
    truncPrim r s m ∈ tensorPiece (truncPolyPiece ℝ r) (truncPolyPiece ℝ s) m := by
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  have hj : j.1 ≤ m := Nat.le_of_lt_succ j.2
  exact tmul_mem_tensorPiece_of_eq (by omega)
    (pow_mem_of_mem_one _ (truncPolyClass_mem_one ℝ r) j.1)
    (pow_mem_of_mem_one _ (truncPolyClass_mem_one ℝ s) (m - j.1))

/-- Key binomial-polynomial expansion of `E^p * truncPrim r s m` on every `(u, v)` basis
component. -/
private lemma truncPrim_pow_coeff {r s m p u v : ℕ} (hrs : r ≤ s) (hmr : m ≤ r)
    (hu : u ≤ r) (hv : v ≤ s) (huv : u + v = p + m) :
    let coeff := TensorProduct.lift
      (LinearMap.mk₂ ℝ (fun a b ↦ truncPolyCoeff ℝ r u hu a * truncPolyCoeff ℝ s v hv b)
        (fun _ _ _ ↦ by simp [map_add, add_mul])
        (fun _ _ _ ↦ by simp [map_smul, mul_assoc])
        (fun _ _ _ ↦ by simp [map_add, mul_add])
        (fun _ _ _ ↦ by simp [map_smul]; ring))
    let Q : ℝ[X] :=
      (∏ t ∈ Finset.range (r - u), (Polynomial.C ((u + t + 1 : ℕ) : ℝ) - Polynomial.X)) *
      (∏ t ∈ Finset.range (s - v),
        (Polynomial.X + Polynomial.C (((v + t + 1 : ℕ) : ℝ) - (m : ℝ))))
    coeff (tensorClass (truncPolyClass ℝ r) (truncPolyClass ℝ s) ^ p * truncPrim r s m) =
      (p.factorial : ℝ) *
        ∑ j : Fin (m + 1), (-1 : ℝ) ^ j.1 * (m.choose j.1 : ℝ) * Q.eval (j.1 : ℝ) := by
  intro coeff Q
  have hEpow : tensorClass (truncPolyClass ℝ r) (truncPolyClass ℝ s) ^ p =
      ∑ a ∈ Finset.range (p + 1), (p.choose a : ℝ) •
        ((truncPolyClass ℝ r ^ a) ⊗ₜ[ℝ] (truncPolyClass ℝ s ^ (p - a))) := by
    rw [tensorClass, add_pow]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hpow1 : ∀ n : ℕ, (truncPolyClass ℝ r ⊗ₜ[ℝ] (1 : TruncPoly ℝ s)) ^ n =
        (truncPolyClass ℝ r ^ n) ⊗ₜ[ℝ] (1 : TruncPoly ℝ s) := fun n ↦ by
      induction n with
      | zero => exact Algebra.TensorProduct.one_def
      | succ n ih => rw [pow_succ, pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    have hpow2 : ∀ n : ℕ, ((1 : TruncPoly ℝ r) ⊗ₜ[ℝ] truncPolyClass ℝ s) ^ n =
        (1 : TruncPoly ℝ r) ⊗ₜ[ℝ] (truncPolyClass ℝ s ^ n) := fun n ↦ by
      induction n with
      | zero => exact Algebra.TensorProduct.one_def
      | succ n ih => rw [pow_succ, pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [hpow1, hpow2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      Algebra.smul_def, map_natCast, mul_comm]
  have hcoeff_pow : ∀ a b : ℕ,
      coeff ((truncPolyClass ℝ r ^ a) ⊗ₜ[ℝ] (truncPolyClass ℝ s ^ b)) =
        if a = u ∧ b = v then 1 else 0 := by
    intro a b
    change truncPolyCoeff ℝ r u hu (truncPolyClass ℝ r ^ a) *
      truncPolyCoeff ℝ s v hv (truncPolyClass ℝ s ^ b) = _
    have hc1 : truncPolyCoeff ℝ r u hu (truncPolyClass ℝ r ^ a) = if a = u then 1 else 0 := by
      rw [← truncPoly_monomial_eq_pow, truncPolyCoeff_mk, Polynomial.coeff_monomial_apply]
    have hc2 : truncPolyCoeff ℝ s v hv (truncPolyClass ℝ s ^ b) = if b = v then 1 else 0 := by
      rw [← truncPoly_monomial_eq_pow, truncPolyCoeff_mk, Polynomial.coeff_monomial_apply]
    rw [hc1, hc2]
    split_ifs <;> simp_all
  rw [hEpow, truncPrim, Finset.sum_mul, map_sum, Finset.mul_sum]
  simp_rw [Finset.mul_sum, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.1 ≤ m := Nat.le_of_lt_succ j.2
  have hinner : ∑ a ∈ Finset.range (p + 1),
      coeff (((p.choose a : ℝ) •
          ((truncPolyClass ℝ r ^ a) ⊗ₜ[ℝ] (truncPolyClass ℝ s ^ (p - a)))) *
        (((-1 : ℝ) ^ j.1 * (m.choose j.1 : ℝ) * ((r - j.1).factorial : ℝ) *
          ((s - m + j.1).factorial : ℝ)) •
          ((truncPolyClass ℝ r ^ j.1) ⊗ₜ[ℝ] (truncPolyClass ℝ s ^ (m - j.1))))) =
      (p.factorial : ℝ) * ((-1 : ℝ) ^ j.1 * (m.choose j.1 : ℝ) * Q.eval (j.1 : ℝ)) := by
    have hterm : ∀ a ∈ Finset.range (p + 1),
        coeff (((p.choose a : ℝ) •
            ((truncPolyClass ℝ r ^ a) ⊗ₜ[ℝ] (truncPolyClass ℝ s ^ (p - a)))) *
          (((-1 : ℝ) ^ j.1 * (m.choose j.1 : ℝ) * ((r - j.1).factorial : ℝ) *
            ((s - m + j.1).factorial : ℝ)) •
            ((truncPolyClass ℝ r ^ j.1) ⊗ₜ[ℝ] (truncPolyClass ℝ s ^ (m - j.1))))) =
        if a + j.1 = u then
          (p.choose a : ℝ) * ((-1 : ℝ) ^ j.1 * (m.choose j.1 : ℝ) *
            ((r - j.1).factorial : ℝ) * ((s - m + j.1).factorial : ℝ))
        else 0 := by
      intro a ha
      have hap : a ≤ p := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
      rw [smul_mul_smul_comm, map_smul, Algebra.TensorProduct.tmul_mul_tmul, ← pow_add, ← pow_add,
        hcoeff_pow, smul_eq_mul]
      by_cases haju : a + j.1 = u
      · have hbv : (p - a) + (m - j.1) = v := by omega
        rw [ite_eq_left ⟨haju, hbv⟩, ite_eq_left haju, mul_one]
      · rw [ite_eq_right (fun h ↦ haju h.1), ite_eq_right haju, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    by_cases hrange : j.1 ≤ u ∧ u - j.1 ≤ p
    · rw [Finset.sum_eq_single (u - j.1)]
      · rw [ite_eq_left (Nat.sub_add_cancel hrange.1)]
        have hQ1 : (∏ t ∈ Finset.range (r - u),
            (Polynomial.C ((u + t + 1 : ℕ) : ℝ) - Polynomial.X)).eval (j.1 : ℝ) =
            ∏ t ∈ Finset.range ((r - j.1) - (u - j.1)),
              (((u - j.1) + t + 1 : ℕ) : ℝ) := by
          rw [Polynomial.eval_prod, show (r - j.1) - (u - j.1) = r - u by omega]
          refine Finset.prod_congr rfl fun t _ ↦ ?_
          simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
          have h1 : (u - j.1) + t + 1 + j.1 = u + t + 1 := by omega
          have h2 : (((u - j.1) + t + 1 : ℕ) : ℝ) + (j.1 : ℝ) = ((u + t + 1 : ℕ) : ℝ) := by
            exact_mod_cast h1
          linarith
        have hQ2 : (∏ t ∈ Finset.range (s - v),
            (Polynomial.X + Polynomial.C (((v + t + 1 : ℕ) : ℝ) - (m : ℝ)))).eval (j.1 : ℝ) =
            ∏ t ∈ Finset.range ((s - m + j.1) - (p - (u - j.1))),
              (((p - (u - j.1)) + t + 1 : ℕ) : ℝ) := by
          rw [Polynomial.eval_prod,
            show (s - m + j.1) - (p - (u - j.1)) = s - v by omega]
          refine Finset.prod_congr rfl fun t _ ↦ ?_
          simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
          have h1 : (p - (u - j.1)) + t + 1 + m = v + t + 1 + j.1 := by omega
          have h2 : (((p - (u - j.1)) + t + 1 : ℕ) : ℝ) + (m : ℝ) =
              ((v + t + 1 : ℕ) : ℝ) + (j.1 : ℝ) := by exact_mod_cast h1
          linarith
        have hfac1 := factorial_mul_prod_range (u - j.1) (r - j.1) (by omega)
        have hfac2 := factorial_mul_prod_range (p - (u - j.1)) (s - m + j.1) (by omega)
        have hchoose : ((p.choose (u - j.1) : ℕ) : ℝ) *
            (((u - j.1).factorial : ℝ) * ((p - (u - j.1)).factorial : ℝ)) =
            (p.factorial : ℝ) := by
          have hN := Nat.choose_mul_factorial_mul_factorial hrange.2
          rw [mul_assoc] at hN
          exact_mod_cast hN
        have hQeval : Q.eval (j.1 : ℝ) =
            (∏ t ∈ Finset.range ((r - j.1) - (u - j.1)),
              (((u - j.1) + t + 1 : ℕ) : ℝ)) *
            (∏ t ∈ Finset.range ((s - m + j.1) - (p - (u - j.1))),
              (((p - (u - j.1)) + t + 1 : ℕ) : ℝ)) := by
          simp only [Q, Polynomial.eval_mul, hQ1, hQ2]
        have hden : (((u - j.1).factorial : ℝ) * ((p - (u - j.1)).factorial : ℝ)) ≠ 0 := by
          positivity
        apply mul_right_cancel₀ hden
        calc (p.choose (u - j.1) : ℝ) *
              ((-1 : ℝ) ^ j.1 * (m.choose j.1 : ℝ) * ((r - j.1).factorial : ℝ) *
                ((s - m + j.1).factorial : ℝ)) *
              (((u - j.1).factorial : ℝ) * ((p - (u - j.1)).factorial : ℝ))
            = ((p.choose (u - j.1) : ℝ) *
                (((u - j.1).factorial : ℝ) * ((p - (u - j.1)).factorial : ℝ))) *
              ((-1 : ℝ) ^ j.1 * (m.choose j.1 : ℝ) * ((r - j.1).factorial : ℝ) *
                ((s - m + j.1).factorial : ℝ)) := by ring
          _ = (p.factorial : ℝ) * ((-1 : ℝ) ^ j.1 * (m.choose j.1 : ℝ) *
                ((u - j.1).factorial *
                  ∏ t ∈ Finset.range ((r - j.1) - (u - j.1)), (((u - j.1) + t + 1 : ℕ) : ℝ)) *
                ((p - (u - j.1)).factorial *
                  ∏ t ∈ Finset.range ((s - m + j.1) - (p - (u - j.1))),
                    (((p - (u - j.1)) + t + 1 : ℕ) : ℝ))) := by
              rw [hchoose, hfac1, hfac2]
          _ = (p.factorial : ℝ) * ((-1 : ℝ) ^ j.1 * (m.choose j.1 : ℝ) * Q.eval (j.1 : ℝ)) *
                (((u - j.1).factorial : ℝ) * ((p - (u - j.1)).factorial : ℝ)) := by
              rw [hQeval]; ring
      · intro a _ ha
        rw [ite_eq_right (by omega)]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · have hsum0 : ∑ a ∈ Finset.range (p + 1),
          (if a + j.1 = u then
            (p.choose a : ℝ) * ((-1 : ℝ) ^ j.1 * (m.choose j.1 : ℝ) *
              ((r - j.1).factorial : ℝ) * ((s - m + j.1).factorial : ℝ))
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have hap : a ≤ p := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
        rw [ite_eq_right (by omega)]
      have hQ0 : Q.eval (j.1 : ℝ) = 0 := by
        simp only [Q, Polynomial.eval_mul, Polynomial.eval_prod]
        rw [mul_eq_zero]
        by_cases hju : u < j.1
        · left
          refine Finset.prod_eq_zero (i := j.1 - u - 1)
            (Finset.mem_range.mpr (by omega)) ?_
          simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
          have h1 : u + (j.1 - u - 1) + 1 = j.1 := by omega
          have h2 : ((u + (j.1 - u - 1) + 1 : ℕ) : ℝ) = (j.1 : ℝ) := by exact_mod_cast h1
          linarith
        · right
          refine Finset.prod_eq_zero (i := m - v - 1 - j.1)
            (Finset.mem_range.mpr (by omega)) ?_
          simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
          have h1 : v + (m - v - 1 - j.1) + 1 + j.1 = m := by omega
          have h2 : ((v + (m - v - 1 - j.1) + 1 : ℕ) : ℝ) + (j.1 : ℝ) = (m : ℝ) := by
            exact_mod_cast h1
          linarith
      rw [hsum0, hQ0, mul_zero, mul_zero]
  simpa [Finset.sum_mul] using hinner

/-- Canonical power basis `{1, t, …, t^d}` on `TruncPoly ℝ d`. -/
private noncomputable def truncPolyBasis (d : ℕ) : Module.Basis (Fin (d + 1)) ℝ (TruncPoly ℝ d) :=
  Module.Basis.ofEquivFun
    { toFun := fun a u ↦ truncPolyCoeff ℝ d u.1 (Nat.le_of_lt_succ u.2) a
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _
      invFun := fun f ↦ ∑ u : Fin (d + 1), f u • truncPolyClass ℝ d ^ u.1
      left_inv := fun a ↦ by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
        have hp : Ideal.Quotient.mk (truncPolyIdeal ℝ d) p =
            Ideal.Quotient.mk (truncPolyIdeal ℝ d)
              (∑ u ∈ Finset.range (d + 1), Polynomial.monomial u (p.coeff u)) := by
          rw [Ideal.Quotient.eq]
          change _ ∈ Ideal.span ({Polynomial.X ^ (d + 1)} : Set ℝ[X])
          rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
          intro k hk
          rw [Polynomial.coeff_sub]
          have hsum : (∑ u ∈ Finset.range (d + 1), Polynomial.monomial u (p.coeff u)).coeff k =
              p.coeff k := by
            change (Polynomial.lcoeff ℝ k) _ = _
            rw [map_sum, Finset.sum_eq_single k]
            · simp
            · intro u _ huk; rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply,
                ite_eq_right huk]
            · intro h; exact absurd (Finset.mem_range.mpr hk) h
          rw [hsum, sub_self]
        dsimp only
        rw [hp, map_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← map_sum, truncPolyCoeff_mk]
        have hcu : (∑ i : Fin (d + 1), Polynomial.monomial i.1 (p.coeff i.1)).coeff u.1 =
            p.coeff u.1 := by
          change (Polynomial.lcoeff ℝ u.1) _ = _
          rw [map_sum, Finset.sum_eq_single u]
          · simp
          · intro w _ hwu; rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply,
              ite_eq_right (fun h ↦ hwu (Fin.ext h))]
          · intro h; exact absurd (Finset.mem_univ u) h
        rw [hcu, ← truncPoly_monomial_eq_pow]
        change (p.coeff u.1) • Ideal.Quotient.mkₐ ℝ _ (Polynomial.monomial u.1 1) =
          Ideal.Quotient.mkₐ ℝ _ (Polynomial.monomial u.1 (p.coeff u.1))
        rw [← map_smul, Polynomial.smul_monomial, smul_eq_mul, mul_one]
      right_inv := fun f ↦ funext fun u ↦ by
        dsimp only
        rw [map_sum, Finset.sum_eq_single u]
        · rw [map_smul, ← truncPoly_monomial_eq_pow, truncPolyCoeff_mk,
            Polynomial.coeff_monomial_same, smul_eq_mul, mul_one]
        · intro w _ hwu
          rw [map_smul, ← truncPoly_monomial_eq_pow, truncPolyCoeff_mk,
            Polynomial.coeff_monomial_apply, ite_eq_right (fun h ↦ hwu (Fin.ext h)), smul_zero]
        · intro h; exact absurd (Finset.mem_univ u) h }

/-- Basis-coefficient test for vanishing in `TruncPoly ℝ r ⊗[ℝ] TruncPoly ℝ s`. -/
private lemma truncPoly_tensor_eq_zero_of_coeffs (r s : ℕ)
    (z : TruncPoly ℝ r ⊗[ℝ] TruncPoly ℝ s)
    (hcoeff : ∀ (u : ℕ) (hu : u ≤ r) (v : ℕ) (hv : v ≤ s),
      TensorProduct.lift
        (LinearMap.mk₂ ℝ (fun a b ↦ truncPolyCoeff ℝ r u hu a * truncPolyCoeff ℝ s v hv b)
          (fun _ _ _ ↦ by simp [map_add, add_mul])
          (fun _ _ _ ↦ by simp [map_smul, mul_assoc])
          (fun _ _ _ ↦ by simp [map_add, mul_add])
          (fun _ _ _ ↦ by simp [map_smul]; ring)) z = 0) : z = 0 := by
  let bR := truncPolyBasis r
  let bS := truncPolyBasis s
  let bT := bR.tensorProduct bS
  apply bT.repr.injective
  ext ⟨u, v⟩
  rw [map_zero, Finsupp.zero_apply]
  have hrepr : ∀ x : TruncPoly ℝ r ⊗[ℝ] TruncPoly ℝ s,
      bT.repr x (u, v) =
        TensorProduct.lift
          (LinearMap.mk₂ ℝ (fun a b ↦
              truncPolyCoeff ℝ r u.1 (Nat.le_of_lt_succ u.2) a *
                truncPolyCoeff ℝ s v.1 (Nat.le_of_lt_succ v.2) b)
            (fun _ _ _ ↦ by simp [map_add, add_mul])
            (fun _ _ _ ↦ by simp [map_smul, mul_assoc])
            (fun _ _ _ ↦ by simp [map_add, mul_add])
            (fun _ _ _ ↦ by simp [map_smul]; ring)) x := by
    intro x
    refine TensorProduct.inductionOn x (fun a b ↦ ?_) (fun x₁ x₂ h₁ h₂ ↦ by
      rw [map_add, map_add, Finsupp.add_apply, h₁, h₂])
    simp [bT, bR, bS, truncPolyBasis, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul,
      mul_comm]
  rw [hrepr]
  exact hcoeff u.1 (Nat.le_of_lt_succ u.2) v.1 (Nat.le_of_lt_succ v.2)

/-- Primitivity of `truncPrim r s m`: `E ^ (r + s - 2 * m + 1) * truncPrim r s m = 0`. -/
private lemma truncPrim_annihilated {r s m : ℕ} (hrs : r ≤ s) (hmr : m ≤ r) :
    tensorClass (truncPolyClass ℝ r) (truncPolyClass ℝ s) ^ (r + s - 2 * m + 1) *
      truncPrim r s m = 0 := by
  let p := r + s - 2 * m + 1
  have hmem : tensorClass (truncPolyClass ℝ r) (truncPolyClass ℝ s) ^ p * truncPrim r s m ∈
      tensorPiece (truncPolyPiece ℝ r) (truncPolyPiece ℝ s) (p + m) :=
    SetLike.GradedMul.mul_mem
      (pow_mem_of_mem_one _ (tensorClass_mem_one (truncPolyClass_mem_one ℝ r)
        (truncPolyClass_mem_one ℝ s)) p)
      (truncPrim_mem r s m)
  refine truncPoly_tensor_eq_zero_of_coeffs r s _ fun u hu v hv ↦ ?_
  by_cases huv : u + v = p + m
  · rw [truncPrim_pow_coeff hrs hmr hu hv huv]
    set Q : ℝ[X] :=
      (∏ t ∈ Finset.range (r - u), (Polynomial.C ((u + t + 1 : ℕ) : ℝ) - Polynomial.X)) *
      (∏ t ∈ Finset.range (s - v),
        (Polynomial.X + Polynomial.C (((v + t + 1 : ℕ) : ℝ) - (m : ℝ))))
    have hdeg1 := prod_sub_X_natDegree_leadingCoeff (r - u) (fun t ↦ ((u + t + 1 : ℕ) : ℝ))
    have hdeg2 := prod_X_add_natDegree_leadingCoeff (s - v)
      (fun t ↦ ((v + t + 1 : ℕ) : ℝ) - (m : ℝ))
    have hQdeg : Q.natDegree ≤ (r - u) + (s - v) :=
      (Polynomial.natDegree_mul_le).trans (by rw [hdeg1.1, hdeg2.1])
    have hlt : (r - u) + (s - v) < m := by omega
    rw [sum_neg_one_pow_choose_mul_eval m Q (hQdeg.trans hlt.le),
      Polynomial.coeff_eq_zero_of_natDegree_lt (hQdeg.trans_lt hlt), mul_zero, mul_zero]
  · -- Degree mismatch: every generator `a ⊗ₜ b` in `tensorPiece (p + m)` has `(u, v)` coeff `0`
    let L := TensorProduct.lift
      (LinearMap.mk₂ ℝ (fun a b ↦ truncPolyCoeff ℝ r u hu a * truncPolyCoeff ℝ s v hv b)
        (fun _ _ _ ↦ by simp [map_add, add_mul])
        (fun _ _ _ ↦ by simp [map_smul, mul_assoc])
        (fun _ _ _ ↦ by simp [map_add, mul_add])
        (fun _ _ _ ↦ by simp [map_smul]; ring))
    change L (tensorClass (truncPolyClass ℝ r) (truncPolyClass ℝ s) ^ p * truncPrim r s m) = 0
    refine Submodule.span_induction (p := fun w _ ↦ L w = 0)
      ?_ (map_zero _) (fun _ _ _ _ h1 h2 ↦ by rw [map_add, h1, h2, add_zero])
      (fun c _ _ h1 ↦ by rw [map_smul, h1, smul_zero]) hmem
    rintro _ ⟨i, j, hij, a, ha, b, hb, rfl⟩
    change truncPolyCoeff ℝ r u hu a * truncPolyCoeff ℝ s v hv b = 0
    by_cases hi : i = u
    · have hj : j ≠ v := by omega
      obtain ⟨_, ⟨c, rfl⟩, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hb
      rw [truncPolyCoeff_mk, Polynomial.coeff_monomial_apply, ite_eq_right hj, mul_zero]
    · obtain ⟨_, ⟨c, rfl⟩, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp ha
      rw [truncPolyCoeff_mk, Polynomial.coeff_monomial_apply, ite_eq_right hi, zero_mul]

/-- Top-degree projection of `t^k * mk p` in `TruncPoly ℝ d` equals `p.coeff (d - k)`. -/
private lemma truncPolyDeg_gradedProj_pow_mul (d k : ℕ) (hk : k ≤ d) (p : ℝ[X]) :
    let _ := truncPolyGradedAlgebra ℝ d
    truncPolyDeg ℝ d (gradedProj (truncPolyPiece ℝ d) d
        (truncPolyClass ℝ d ^ k * Ideal.Quotient.mk (truncPolyIdeal ℝ d) p)) =
      p.coeff (d - k) := by
  dsimp only
  let _ := truncPolyGradedAlgebra ℝ d
  have hdecomp : Ideal.Quotient.mk (truncPolyIdeal ℝ d) p =
      ∑ i ∈ Finset.range (d + 1),
        Ideal.Quotient.mk (truncPolyIdeal ℝ d) (Polynomial.monomial i (p.coeff i)) := by
    rw [← map_sum, Ideal.Quotient.eq]
    change _ ∈ Ideal.span ({Polynomial.X ^ (d + 1)} : Set ℝ[X])
    rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
    intro n hn
    rw [Polynomial.coeff_sub]
    have hsum : (∑ i ∈ Finset.range (d + 1), Polynomial.monomial i (p.coeff i)).coeff n =
        p.coeff n := by
      change (Polynomial.lcoeff ℝ n) _ = _
      rw [map_sum, Finset.sum_eq_single n]
      · simp
      · intro i _ hin
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply, ite_eq_right hin]
      · intro h; exact absurd (Finset.mem_range.mpr hn) h
    rw [hsum, sub_self]
  rw [hdecomp, Finset.mul_sum, map_sum, map_sum, Finset.sum_eq_single (d - k)]
  · have hm : truncPolyClass ℝ d ^ k *
        Ideal.Quotient.mk (truncPolyIdeal ℝ d) (Polynomial.monomial (d - k) (p.coeff (d - k))) ∈
        truncPolyPiece ℝ d d := by
      have h1 : truncPolyClass ℝ d ^ k *
          Ideal.Quotient.mk (truncPolyIdeal ℝ d) (Polynomial.monomial (d - k) (p.coeff (d - k))) ∈
          truncPolyPiece ℝ d (k + (d - k)) :=
        SetLike.GradedMul.mul_mem
          (pow_mem_of_mem_one _ (truncPolyClass_mem_one ℝ d) k)
          (TauCeti.GradedAlgebra.mk_mem_quotientPiece (polyMonomialPiece ℝ)
            (truncPolyIdeal ℝ d) ⟨p.coeff (d - k), rfl⟩)
      rwa [show k + (d - k) = d by omega] at h1
    rw [gradedProj_of_mem _ hm]
    change truncPolyCoeff ℝ d d le_rfl (Ideal.Quotient.mk _ Polynomial.X ^ k *
      Ideal.Quotient.mk _ (Polynomial.monomial (d - k) (p.coeff (d - k)))) = _
    rw [← map_pow, ← map_mul, ← Polynomial.monomial_one_right_eq_X_pow,
      Polynomial.monomial_mul_monomial, one_mul, show k + (d - k) = d by omega,
      truncPolyCoeff_mk, Polynomial.coeff_monomial_same]
  · intro i _ hi
    have hm : truncPolyClass ℝ d ^ k *
        Ideal.Quotient.mk (truncPolyIdeal ℝ d) (Polynomial.monomial i (p.coeff i)) ∈
        truncPolyPiece ℝ d (k + i) :=
      SetLike.GradedMul.mul_mem
        (pow_mem_of_mem_one _ (truncPolyClass_mem_one ℝ d) k)
        (TauCeti.GradedAlgebra.mk_mem_quotientPiece (polyMonomialPiece ℝ)
          (truncPolyIdeal ℝ d) ⟨p.coeff i, rfl⟩)
    rw [gradedProj_of_mem_ne _ hm (by omega), map_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- Strict Hodge–Riemann positivity of `truncPrim r s m`:
`0 < (-1)^m * tensorDeg(E^(r + s - 2 * m) * (truncPrim r s m)^2)`. -/
private lemma truncPrim_norm_pos {r s m : ℕ} (hrs : r ≤ s) (hmr : m ≤ r) :
    let _ := truncPolyGradedAlgebra ℝ r
    let _ := truncPolyGradedAlgebra ℝ s
    0 < (-1 : ℝ) ^ m * tensorDeg (truncPolyPiece ℝ r) (truncPolyPiece ℝ s)
      (truncPolyDeg ℝ r) (truncPolyDeg ℝ s)
      ⟨tensorClass (truncPolyClass ℝ r) (truncPolyClass ℝ s) ^ (r + s - 2 * m) *
        (truncPrim r s m * truncPrim r s m),
        pow_sub_two_mul_mul_mem_top _ (r + s)
          (tensorClass_mem_one (truncPolyClass_mem_one ℝ r) (truncPolyClass_mem_one ℝ s))
          (by omega) (truncPrim_mem r s m) (truncPrim_mem r s m)⟩ := by
  dsimp only
  let _ := truncPolyGradedAlgebra ℝ r
  let _ := truncPolyGradedAlgebra ℝ s
  let p := r + s - 2 * m
  let E := tensorClass (truncPolyClass ℝ r) (truncPolyClass ℝ s)
  have hmul : E ^ p * (truncPrim r s m * truncPrim r s m) =
      ∑ j : Fin (m + 1),
        ((-1 : ℝ) ^ j.1 * (m.choose j.1 : ℝ) * ((r - j.1).factorial : ℝ) *
          ((s - m + j.1).factorial : ℝ)) •
        (((truncPolyClass ℝ r ^ j.1) ⊗ₜ[ℝ] (truncPolyClass ℝ s ^ (m - j.1))) *
          (E ^ p * truncPrim r s m)) := by
    calc E ^ p * (truncPrim r s m * truncPrim r s m)
        = truncPrim r s m * (E ^ p * truncPrim r s m) := by ring
      _ = _ := by
          conv_lhs => arg 1; rw [truncPrim]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_mul_assoc]
  have hdeg_term : ∀ j : Fin (m + 1),
      tensorDegFull (truncPolyPiece ℝ r) (truncPolyPiece ℝ s)
        (truncPolyDeg ℝ r) (truncPolyDeg ℝ s)
        (((truncPolyClass ℝ r ^ j.1) ⊗ₜ[ℝ] (truncPolyClass ℝ s ^ (m - j.1))) *
          (E ^ p * truncPrim r s m)) =
      (p.factorial : ℝ) * (-1 : ℝ) ^ m * (m.factorial : ℝ) * (-1 : ℝ) ^ j.1 := by
    intro j
    have hj : j.1 ≤ m := Nat.le_of_lt_succ j.2
    have hcoeff_eq :
        tensorDegFull (truncPolyPiece ℝ r) (truncPolyPiece ℝ s)
          (truncPolyDeg ℝ r) (truncPolyDeg ℝ s)
          (((truncPolyClass ℝ r ^ j.1) ⊗ₜ[ℝ] (truncPolyClass ℝ s ^ (m - j.1))) *
            (E ^ p * truncPrim r s m)) =
        TensorProduct.lift
          (LinearMap.mk₂ ℝ (fun a b ↦
              truncPolyCoeff ℝ r (r - j.1) (Nat.sub_le r j.1) a *
                truncPolyCoeff ℝ s (s - (m - j.1)) (Nat.sub_le s _) b)
            (fun _ _ _ ↦ by simp [map_add, add_mul])
            (fun _ _ _ ↦ by simp [map_smul, mul_assoc])
            (fun _ _ _ ↦ by simp [map_add, mul_add])
            (fun _ _ _ ↦ by simp [map_smul]; ring)) (E ^ p * truncPrim r s m) := by
      let L := TensorProduct.lift
        (LinearMap.mk₂ ℝ (fun a b ↦
            truncPolyCoeff ℝ r (r - j.1) (Nat.sub_le r j.1) a *
              truncPolyCoeff ℝ s (s - (m - j.1)) (Nat.sub_le s _) b)
          (fun _ _ _ ↦ by simp [map_add, add_mul])
          (fun _ _ _ ↦ by simp [map_smul, mul_assoc])
          (fun _ _ _ ↦ by simp [map_add, mul_add])
          (fun _ _ _ ↦ by simp [map_smul]; ring))
      let w := E ^ p * truncPrim r s m
      change tensorDegFull _ _ _ _ (((truncPolyClass ℝ r ^ j.1) ⊗ₜ[ℝ]
        (truncPolyClass ℝ s ^ (m - j.1))) * w) = L w
      refine TensorProduct.inductionOn w (fun a b ↦ ?_)
        (fun w₁ w₂ h₁ h₂ ↦ by rw [mul_add, map_add, map_add, h₁, h₂])
      dsimp only [L]
      rw [Algebra.TensorProduct.tmul_mul_tmul, tensorDegFull_tmul, TensorProduct.lift.tmul]
      obtain ⟨pa, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨pb, rfl⟩ := Ideal.Quotient.mk_surjective b
      rw [truncPolyDeg_gradedProj_pow_mul r j.1 (by omega) pa,
        truncPolyDeg_gradedProj_pow_mul s (m - j.1) (by omega) pb]
      rfl
    rw [hcoeff_eq, truncPrim_pow_coeff hrs hmr (Nat.sub_le r j.1) (Nat.sub_le s _) (by omega)]
    set Q : ℝ[X] :=
      (∏ t ∈ Finset.range (r - (r - j.1)),
        (Polynomial.C ((r - j.1 + t + 1 : ℕ) : ℝ) - Polynomial.X)) *
      (∏ t ∈ Finset.range (s - (s - (m - j.1))),
        (Polynomial.X + Polynomial.C (((s - (m - j.1) + t + 1 : ℕ) : ℝ) - (m : ℝ))))
    have h1 := prod_sub_X_natDegree_leadingCoeff (r - (r - j.1))
      (fun t ↦ ((r - j.1 + t + 1 : ℕ) : ℝ))
    have h2 := prod_X_add_natDegree_leadingCoeff (s - (s - (m - j.1)))
      (fun t ↦ ((s - (m - j.1) + t + 1 : ℕ) : ℝ) - (m : ℝ))
    have hne1 : (∏ t ∈ Finset.range (r - (r - j.1)),
        (Polynomial.C ((r - j.1 + t + 1 : ℕ) : ℝ) - Polynomial.X)) ≠ 0 := by
      intro h0; rw [h0, Polynomial.leadingCoeff_zero] at h1
      exact pow_ne_zero _ (by norm_num) h1.2.symm
    have hne2 : (∏ t ∈ Finset.range (s - (s - (m - j.1))),
        (Polynomial.X + Polynomial.C (((s - (m - j.1) + t + 1 : ℕ) : ℝ) - (m : ℝ)))) ≠ 0 := by
      intro h0; rw [h0, Polynomial.leadingCoeff_zero] at h2; norm_num at h2
    have hQdeg : Q.natDegree = m := by
      rw [Polynomial.natDegree_mul hne1 hne2, h1.1, h2.1]; omega
    have hQlc : Q.coeff m = (-1 : ℝ) ^ j.1 := by
      conv_lhs => rw [← hQdeg]
      rw [← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul, h1.2, h2.2, mul_one,
        show r - (r - j.1) = j.1 by omega]
    rw [sum_neg_one_pow_choose_mul_eval m Q hQdeg.le, hQlc]
    ring
  change 0 < (-1 : ℝ) ^ m * tensorDegFull _ _ _ _ (E ^ p * (truncPrim r s m * truncPrim r s m))
  rw [hmul, map_sum, Finset.mul_sum]
  have hterm_pos : ∀ j : Fin (m + 1),
      0 < (-1 : ℝ) ^ m * tensorDegFull (truncPolyPiece ℝ r) (truncPolyPiece ℝ s)
        (truncPolyDeg ℝ r) (truncPolyDeg ℝ s)
        (((-1 : ℝ) ^ j.1 * (m.choose j.1 : ℝ) * ((r - j.1).factorial : ℝ) *
          ((s - m + j.1).factorial : ℝ)) •
        (((truncPolyClass ℝ r ^ j.1) ⊗ₜ[ℝ] (truncPolyClass ℝ s ^ (m - j.1))) *
          (E ^ p * truncPrim r s m))) := by
    intro j
    rw [map_smul, smul_eq_mul, hdeg_term j]
    have hsq1 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hsq2 : (-1 : ℝ) ^ j.1 * (-1 : ℝ) ^ j.1 = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have heq : (-1 : ℝ) ^ m *
        ((-1 : ℝ) ^ j.1 * (m.choose j.1 : ℝ) * ((r - j.1).factorial : ℝ) *
          ((s - m + j.1).factorial : ℝ) *
          ((p.factorial : ℝ) * (-1 : ℝ) ^ m * (m.factorial : ℝ) * (-1 : ℝ) ^ j.1)) =
        (m.choose j.1 : ℝ) * ((r - j.1).factorial : ℝ) * ((s - m + j.1).factorial : ℝ) *
          (p.factorial : ℝ) * (m.factorial : ℝ) := by
      calc _ = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * ((-1 : ℝ) ^ j.1 * (-1 : ℝ) ^ j.1) *
              ((m.choose j.1 : ℝ) * ((r - j.1).factorial : ℝ) * ((s - m + j.1).factorial : ℝ) *
                (p.factorial : ℝ) * (m.factorial : ℝ)) := by ring
        _ = _ := by rw [hsq1, hsq2, one_mul, one_mul]
    rw [heq]
    have hch : 0 < (m.choose j.1 : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ j.2)
    have hf1 : (0 : ℝ) < ((r - j.1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hf2 : (0 : ℝ) < ((s - m + j.1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hf3 : (0 : ℝ) < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hf4 : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    positivity
  exact Finset.sum_pos (fun j _ ↦ hterm_pos j) Finset.univ_nonempty

/-- Each graded piece of `TruncPoly ℝ r` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalTruncPolyPiece (r k : ℕ) :
    FiniteDimensional ℝ (truncPolyPiece ℝ r k) := by
  by_cases hk : k ≤ r
  · exact (truncPolyPieceEquiv ℝ r k hk).finiteDimensional
  · rw [truncPolyPiece_eq_bot_of_gt ℝ r (by omega)]; infer_instance

/-- Dimension upper bound on each graded piece of `TruncPoly ℝ r ⊗[ℝ] TruncPoly ℝ s`. -/
private lemma finrank_tensorPiece_truncPoly_le {r s : ℕ} (hrs : r ≤ s) {k : ℕ} (hk : k ≤ r + s) :
    Module.finrank ℝ (tensorPiece (truncPolyPiece ℝ r) (truncPolyPiece ℝ s) k) ≤
      min r (min k (r + s - k)) + 1 := by
  let _ := truncPolyGradedAlgebra ℝ r
  let _ := truncPolyGradedAlgebra ℝ s
  let I : Finset ℕ := Finset.Icc (k - s) (min r k)
  have hcardI : I.card = min r (min k (r + s - k)) + 1 := by
    rw [Nat.card_Icc]; omega
  let ψ : (I → ℝ) →ₗ[ℝ] (TruncPoly ℝ r ⊗[ℝ] TruncPoly ℝ s) :=
    { toFun := fun c ↦
        ∑ i : I, c i • ((truncPolyClass ℝ r ^ i.1) ⊗ₜ[ℝ] (truncPolyClass ℝ s ^ (k - i.1)))
      map_add' := fun a b ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r' a ↦ by simp [Finset.smul_sum, smul_smul] }
  have hle_range : tensorPiece (truncPolyPiece ℝ r) (truncPolyPiece ℝ s) k ≤ LinearMap.range ψ := by
    rw [tensorPiece, Submodule.span_le]
    rintro _ ⟨i, j, hij, a, ha, b, hb, rfl⟩
    by_cases hir : r < i
    · rw [truncPolyPiece_eq_bot_of_gt ℝ r hir, Submodule.mem_bot] at ha
      rw [ha, TensorProduct.zero_tmul]; exact Submodule.zero_mem _
    · by_cases hjs : s < j
      · rw [truncPolyPiece_eq_bot_of_gt ℝ s hjs, Submodule.mem_bot] at hb
        rw [hb, TensorProduct.tmul_zero]; exact Submodule.zero_mem _
      · obtain ⟨_, ⟨ca, rfl⟩, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp ha
        obtain ⟨_, ⟨cb, rfl⟩, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hb
        have ha_eq : Ideal.Quotient.mk (truncPolyIdeal ℝ r) (Polynomial.monomial i ca) =
            ca • truncPolyClass ℝ r ^ i := by
          rw [← truncPoly_monomial_eq_pow, ← Ideal.Quotient.mkₐ_eq_mk ℝ, ← map_smul,
            Polynomial.smul_monomial, smul_eq_mul, mul_one]
        have hb_eq : Ideal.Quotient.mk (truncPolyIdeal ℝ s) (Polynomial.monomial j cb) =
            cb • truncPolyClass ℝ s ^ j := by
          rw [← truncPoly_monomial_eq_pow, ← Ideal.Quotient.mkₐ_eq_mk ℝ, ← map_smul,
            Polynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [ha_eq, hb_eq, TensorProduct.smul_tmul, smul_smul, TensorProduct.tmul_smul,
          show j = k - i by omega]
        have hiI : i ∈ I := Finset.mem_Icc.mpr (by omega)
        refine ⟨Pi.single (M := fun _ : I ↦ ℝ) ⟨i, hiI⟩ (ca * cb), ?_⟩
        change ∑ l : I, Pi.single (M := fun _ : I ↦ ℝ) ⟨i, hiI⟩ (ca * cb) l •
            ((truncPolyClass ℝ r ^ l.1) ⊗ₜ[ℝ] (truncPolyClass ℝ s ^ (k - l.1))) = _
        rw [Finset.sum_eq_single ⟨i, hiI⟩]
        · simp
        · intro l _ hl
          rw [Pi.single_eq_of_ne hl, zero_smul]
        · intro h; exact absurd (Finset.mem_univ _) h
  calc Module.finrank ℝ (tensorPiece (truncPolyPiece ℝ r) (truncPolyPiece ℝ s) k)
      ≤ Module.finrank ℝ (LinearMap.range ψ) := Submodule.finrank_mono hle_range
    _ ≤ Module.finrank ℝ (I → ℝ) := LinearMap.finrank_range_le ψ
    _ = I.card := by simp [Fintype.card_coe]
    _ = min r (min k (r + s - k)) + 1 := hcardI

/-- Normalized primitive generator `e_m ∈ A ⊗ B` with `deg(E^(r+s-2m) e_m^2) = (-1)^m`. -/
private noncomputable def truncPrimUnit (r s : ℕ) (m : Fin (r + 1)) :
    TruncPoly ℝ r ⊗[ℝ] TruncPoly ℝ s :=
  let _ := truncPolyGradedAlgebra ℝ r
  let _ := truncPolyGradedAlgebra ℝ s
  let E := tensorClass (truncPolyClass ℝ r) (truncPolyClass ℝ s)
  (Real.sqrt ((-1 : ℝ) ^ m.1 * tensorDegFull (truncPolyPiece ℝ r) (truncPolyPiece ℝ s)
    (truncPolyDeg ℝ r) (truncPolyDeg ℝ s)
    (E ^ (r + s - 2 * m.1) * (truncPrim r s m.1 * truncPrim r s m.1))))⁻¹ • truncPrim r s m.1

private lemma truncPrimUnit_mem (r s : ℕ) (m : Fin (r + 1)) :
    truncPrimUnit r s m ∈ tensorPiece (truncPolyPiece ℝ r) (truncPolyPiece ℝ s) m.1 :=
  Submodule.smul_mem _ _ (truncPrim_mem r s m.1)

private lemma truncPrimUnit_ann {r s : ℕ} (hrs : r ≤ s) (m : Fin (r + 1)) :
    tensorClass (truncPolyClass ℝ r) (truncPolyClass ℝ s) ^ (r + s - 2 * m.1 + 1) *
      truncPrimUnit r s m = 0 := by
  unfold truncPrimUnit
  dsimp only
  rw [mul_smul_comm, truncPrim_annihilated hrs (Nat.le_of_lt_succ m.2), smul_zero]

private lemma truncPrimUnit_norm {r s : ℕ} (hrs : r ≤ s) (m : Fin (r + 1)) :
    let _ := truncPolyGradedAlgebra ℝ r
    let _ := truncPolyGradedAlgebra ℝ s
    tensorDegFull (truncPolyPiece ℝ r) (truncPolyPiece ℝ s) (truncPolyDeg ℝ r) (truncPolyDeg ℝ s)
      (tensorClass (truncPolyClass ℝ r) (truncPolyClass ℝ s) ^ (r + s - 2 * m.1) *
        (truncPrimUnit r s m * truncPrimUnit r s m)) = (-1 : ℝ) ^ m.1 := by
  dsimp only
  let _ := truncPolyGradedAlgebra ℝ r
  let _ := truncPolyGradedAlgebra ℝ s
  have hpos := truncPrim_norm_pos hrs (Nat.le_of_lt_succ m.2)
  dsimp only at hpos
  let E := tensorClass (truncPolyClass ℝ r) (truncPolyClass ℝ s)
  set val := tensorDegFull (truncPolyPiece ℝ r) (truncPolyPiece ℝ s) (truncPolyDeg ℝ r)
    (truncPolyDeg ℝ s) (E ^ (r + s - 2 * m.1) * (truncPrim r s m.1 * truncPrim r s m.1))
  have hval_pos : 0 < (-1 : ℝ) ^ m.1 * val := by
    have hmem : E ^ (r + s - 2 * m.1) * (truncPrim r s m.1 * truncPrim r s m.1) ∈
        tensorPiece (truncPolyPiece ℝ r) (truncPolyPiece ℝ s) (r + s) := by
      have h1 := SetLike.GradedMul.mul_mem
        (pow_mem_of_mem_one (tensorPiece (truncPolyPiece ℝ r) (truncPolyPiece ℝ s))
          (tensorClass_mem_one (truncPolyClass_mem_one ℝ r) (truncPolyClass_mem_one ℝ s))
          (r + s - 2 * m.1))
        (SetLike.GradedMul.mul_mem (truncPrim_mem r s m.1) (truncPrim_mem r s m.1))
      rwa [show r + s - 2 * m.1 + (m.1 + m.1) = r + s by omega] at h1
    rw [show val = tensorDeg (truncPolyPiece ℝ r) (truncPolyPiece ℝ s) (truncPolyDeg ℝ r)
        (truncPolyDeg ℝ s) ⟨_, hmem⟩ from rfl]
    exact hpos
  set cm := (Real.sqrt ((-1 : ℝ) ^ m.1 * val))⁻¹
  have hsq : cm * cm * ((-1 : ℝ) ^ m.1 * val) = 1 := by
    simp only [cm]
    rw [← mul_inv, Real.mul_self_sqrt hval_pos.le, inv_mul_cancel₀ hval_pos.ne']
  have hsign2 : (-1 : ℝ) ^ m.1 * (-1 : ℝ) ^ m.1 = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hmul : E ^ (r + s - 2 * m.1) * (truncPrimUnit r s m * truncPrimUnit r s m) =
      (cm * cm) • (E ^ (r + s - 2 * m.1) * (truncPrim r s m.1 * truncPrim r s m.1)) := by
    change E ^ (r + s - 2 * m.1) * ((cm • truncPrim r s m.1) * (cm • truncPrim r s m.1)) = _
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [hmul, map_smul, smul_eq_mul]
  calc cm * cm * val
      = ((-1 : ℝ) ^ m.1 * (-1 : ℝ) ^ m.1) * (cm * cm * val) := by rw [hsign2, one_mul]
    _ = (-1 : ℝ) ^ m.1 * (cm * cm * ((-1 : ℝ) ^ m.1 * val)) := by ring
    _ = (-1 : ℝ) ^ m.1 := by rw [hsq, mul_one]

/-- Lefschetz string map `TruncPoly ℝ (r + s - 2 * m) →ₗ[ℝ] TruncPoly ℝ r ⊗[ℝ] TruncPoly ℝ s`. -/
private noncomputable def truncPrimMap {r s : ℕ} (hrs : r ≤ s) (m : Fin (r + 1)) :
    TruncPoly ℝ (r + s - 2 * m.1) →ₗ[ℝ] TruncPoly ℝ r ⊗[ℝ] TruncPoly ℝ s where
  toFun := Quot.lift
    (fun q : ℝ[X] ↦
      Polynomial.aeval (R := ℝ) (tensorClass (truncPolyClass ℝ r) (truncPolyClass ℝ s)) q *
        truncPrimUnit r s m) fun q₁ q₂ hq ↦ by
    have hmem : q₁ - q₂ ∈ Ideal.span ({Polynomial.X ^ (r + s - 2 * m.1 + 1)} : Set ℝ[X]) :=
      (Submodule.quotientRel_def _).mp hq
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨q', hq'⟩ := hmem
    have hsub : Polynomial.aeval (R := ℝ)
        (tensorClass (truncPolyClass ℝ r) (truncPolyClass ℝ s)) (q₁ - q₂) *
        truncPrimUnit r s m = 0 := by
      rw [hq', map_mul, map_pow, Polynomial.aeval_X, mul_assoc,
        mul_comm (Polynomial.aeval (R := ℝ) _ q'), ← mul_assoc, truncPrimUnit_ann hrs m, zero_mul]
    rw [map_sub, sub_mul, sub_eq_zero] at hsub
    exact hsub
  map_add' x y := by
    obtain ⟨q₁, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q₂, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Polynomial.aeval (R := ℝ) _ (q₁ + q₂) * truncPrimUnit r s m = _
    rw [map_add, add_mul]; rfl
  map_smul' c x := by
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Polynomial.aeval (R := ℝ) _ (c • q) * truncPrimUnit r s m = _
    rw [map_smul, smul_mul_assoc]; rfl

private lemma truncPrimMap_mk {r s : ℕ} (hrs : r ≤ s) (m : Fin (r + 1)) (q : ℝ[X]) :
    truncPrimMap hrs m (Ideal.Quotient.mk (truncPolyIdeal ℝ (r + s - 2 * m.1)) q) =
      Polynomial.aeval (R := ℝ) (tensorClass (truncPolyClass ℝ r) (truncPolyClass ℝ s)) q *
        truncPrimUnit r s m := rfl

private lemma truncPrimMap_mon {r s : ℕ} (hrs : r ≤ s) (m : Fin (r + 1)) (k : ℕ) (a : ℝ) :
    truncPrimMap hrs m
        (Ideal.Quotient.mk (truncPolyIdeal ℝ (r + s - 2 * m.1)) (Polynomial.monomial k a)) =
      a • (tensorClass (truncPolyClass ℝ r) (truncPolyClass ℝ s) ^ k * truncPrimUnit r s m) := by
  rw [truncPrimMap_mk, Polynomial.aeval_monomial, Algebra.smul_def, mul_assoc]

/-- Kähler package on `TruncPoly ℝ r ⊗[ℝ] TruncPoly ℝ s` for `r ≤ s`. -/
private theorem satisfiesKahlerPackage_truncPoly_tensor_of_le {r s : ℕ} (hrs : r ≤ s) :
    let _ := truncPolyGradedAlgebra ℝ r
    let _ := truncPolyGradedAlgebra ℝ s
    SatisfiesKahlerPackage (tensorPiece (truncPolyPiece ℝ r) (truncPolyPiece ℝ s)) (r + s)
      (tensorDeg (truncPolyPiece ℝ r) (truncPolyPiece ℝ s) (truncPolyDeg ℝ r) (truncPolyDeg ℝ s))
      (tensorClass_mem_one (truncPolyClass_mem_one ℝ r) (truncPolyClass_mem_one ℝ s)) := by
  dsimp only
  let _ := truncPolyGradedAlgebra ℝ r
  let _ := truncPolyGradedAlgebra ℝ s
  let E := tensorClass (truncPolyClass ℝ r) (truncPolyClass ℝ s)
  have hE : E ∈ tensorPiece (truncPolyPiece ℝ r) (truncPolyPiece ℝ s) 1 :=
    tensorClass_mem_one (truncPolyClass_mem_one ℝ r) (truncPolyClass_mem_one ℝ s)
  have hdeg_f : ∀ (m : Fin (r + 1)) (k : ℕ) (x : TruncPoly ℝ (r + s - 2 * m.1)),
      x ∈ truncPolyPiece ℝ (r + s - 2 * m.1) k →
        truncPrimMap hrs m x ∈ tensorPiece (truncPolyPiece ℝ r) (truncPolyPiece ℝ s) (k + m.1) := by
    intro m k x hx
    obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    rw [truncPrimMap_mon]
    exact Submodule.smul_mem _ _
      (SetLike.GradedMul.mul_mem (pow_mem_of_mem_one _ hE k) (truncPrimUnit_mem r s m))
  have hinter : ∀ (m : Fin (r + 1)) (x : TruncPoly ℝ (r + s - 2 * m.1)),
      E * truncPrimMap hrs m x = truncPrimMap hrs m (truncPolyClass ℝ (r + s - 2 * m.1) * x) := by
    intro m x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    change E * truncPrimMap hrs m (Ideal.Quotient.mk _ q) =
      truncPrimMap hrs m (Ideal.Quotient.mk _ (Polynomial.X * q))
    rw [truncPrimMap_mk, truncPrimMap_mk, map_mul, Polynomial.aeval_X, mul_assoc]
  have hortho : ∀ (m₁ m₂ : Fin (r + 1)), m₁ ≠ m₂ →
      ∀ (k₁ k₂ : ℕ) (hk : (k₁ + m₁.1) + (k₂ + m₂.1) = r + s)
        (x : TruncPoly ℝ (r + s - 2 * m₁.1)) (y : TruncPoly ℝ (r + s - 2 * m₂.1))
        (hx : x ∈ truncPolyPiece ℝ (r + s - 2 * m₁.1) k₁)
        (hy : y ∈ truncPolyPiece ℝ (r + s - 2 * m₂.1) k₂),
        tensorDeg (truncPolyPiece ℝ r) (truncPolyPiece ℝ s)
          (truncPolyDeg ℝ r) (truncPolyDeg ℝ s) ⟨truncPrimMap hrs m₁ x * truncPrimMap hrs m₂ y, by
            have h := SetLike.GradedMul.mul_mem (hdeg_f m₁ k₁ x hx) (hdeg_f m₂ k₂ y hy)
            rwa [hk] at h⟩ = 0 := by
    intro m₁ m₂ hne k₁ k₂ hk x y hx hy
    obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    obtain ⟨_, ⟨b, rfl⟩, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hy
    have hprod0 : (E ^ k₁ * truncPrimUnit r s m₁) * (E ^ k₂ * truncPrimUnit r s m₂) = 0 := by
      rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
      · have hge : r + s - 2 * m₂.1 + 1 ≤ k₁ + k₂ := by omega
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hge
        calc (E ^ k₁ * truncPrimUnit r s m₁) * (E ^ k₂ * truncPrimUnit r s m₂)
            = truncPrimUnit r s m₁ * (E ^ (k₁ + k₂) * truncPrimUnit r s m₂) := by rw [pow_add]; ring
          _ = truncPrimUnit r s m₁ * (E ^ t * (E ^ (r + s - 2 * m₂.1 + 1) *
                truncPrimUnit r s m₂)) := by rw [ht, pow_add]; ring
          _ = 0 := by rw [truncPrimUnit_ann hrs m₂, mul_zero, mul_zero]
      · have hge : r + s - 2 * m₁.1 + 1 ≤ k₁ + k₂ := by omega
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hge
        calc (E ^ k₁ * truncPrimUnit r s m₁) * (E ^ k₂ * truncPrimUnit r s m₂)
            = truncPrimUnit r s m₂ * (E ^ (k₁ + k₂) * truncPrimUnit r s m₁) := by rw [pow_add]; ring
          _ = truncPrimUnit r s m₂ * (E ^ t * (E ^ (r + s - 2 * m₁.1 + 1) *
                truncPrimUnit r s m₁)) := by rw [ht, pow_add]; ring
          _ = 0 := by rw [truncPrimUnit_ann hrs m₁, mul_zero, mul_zero]
    rw [← map_zero (tensorDeg (truncPolyPiece ℝ r) (truncPolyPiece ℝ s)
      (truncPolyDeg ℝ r) (truncPolyDeg ℝ s))]
    congr 1; apply Subtype.ext
    change truncPrimMap hrs m₁ _ * truncPrimMap hrs m₂ _ = 0
    rw [truncPrimMap_mon, truncPrimMap_mon, smul_mul_smul_comm, hprod0, smul_zero]
  have hdiag : ∀ (m : Fin (r + 1)) (k₁ k₂ : ℕ) (hk : k₁ + k₂ = r + s - 2 * m.1)
      (x y : TruncPoly ℝ (r + s - 2 * m.1))
      (hx : x ∈ truncPolyPiece ℝ (r + s - 2 * m.1) k₁)
      (hy : y ∈ truncPolyPiece ℝ (r + s - 2 * m.1) k₂),
      tensorDeg (truncPolyPiece ℝ r) (truncPolyPiece ℝ s)
        (truncPolyDeg ℝ r) (truncPolyDeg ℝ s) ⟨truncPrimMap hrs m x * truncPrimMap hrs m y, by
          have h := SetLike.GradedMul.mul_mem (hdeg_f m k₁ x hx) (hdeg_f m k₂ y hy)
          rwa [show k₁ + m.1 + (k₂ + m.1) = r + s by omega] at h⟩ =
        (-1 : ℝ) ^ m.1 * truncPolyDeg ℝ (r + s - 2 * m.1) ⟨x * y, by
          have h := SetLike.GradedMul.mul_mem hx hy; rwa [hk] at h⟩ := by
    intro m k₁ k₂ hk x y hx hy
    obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    obtain ⟨_, ⟨b, rfl⟩, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hy
    have hrhs : truncPolyDeg ℝ (r + s - 2 * m.1)
        ⟨Ideal.Quotient.mk (truncPolyIdeal ℝ (r + s - 2 * m.1)) (Polynomial.monomial k₁ a) *
          Ideal.Quotient.mk (truncPolyIdeal ℝ (r + s - 2 * m.1)) (Polynomial.monomial k₂ b), by
            have h := SetLike.GradedMul.mul_mem hx hy
            rwa [hk] at h⟩ = a * b := by
      change truncPolyCoeff ℝ (r + s - 2 * m.1) (r + s - 2 * m.1) le_rfl
        (Ideal.Quotient.mk _ (Polynomial.monomial k₁ a * Polynomial.monomial k₂ b)) = a * b
      rw [Polynomial.monomial_mul_monomial, hk, truncPolyCoeff_mk, Polynomial.coeff_monomial_same]
    rw [hrhs]
    change tensorDegFull (truncPolyPiece ℝ r) (truncPolyPiece ℝ s)
        (truncPolyDeg ℝ r) (truncPolyDeg ℝ s)
        (truncPrimMap hrs m _ * truncPrimMap hrs m _) = (-1 : ℝ) ^ m.1 * (a * b)
    rw [truncPrimMap_mon, truncPrimMap_mon, smul_mul_smul_comm, map_smul, smul_eq_mul]
    have hpow : (E ^ k₁ * truncPrimUnit r s m) * (E ^ k₂ * truncPrimUnit r s m) =
        E ^ (r + s - 2 * m.1) * (truncPrimUnit r s m * truncPrimUnit r s m) := by
      rw [← hk, pow_add]; ring
    rw [hpow, truncPrimUnit_norm hrs m, mul_comm]
  -- Prove surjectivity in each degree `k ≤ r + s` by dimension counting + orthogonality
  have hsurj : ∀ (k : ℕ), k ≤ r + s →
      ∀ z : tensorPiece (truncPolyPiece ℝ r) (truncPolyPiece ℝ s) k,
      ∃ x : ∀ m : Fin (r + 1), TruncPoly ℝ (r + s - 2 * m.1),
        (∀ m, (m.1 ≤ k → x m ∈ truncPolyPiece ℝ (r + s - 2 * m.1) (k - m.1)) ∧
          (k < m.1 → x m = 0)) ∧ z.1 = ∑ m, truncPrimMap hrs m (x m) := by
    intro k hk
    let J : Finset (Fin (r + 1)) := Finset.univ.filter (fun m ↦ m.1 ≤ k ∧ k - m.1 ≤ r + s - 2 * m.1)
    let Φ : (J → ℝ) →ₗ[ℝ] tensorPiece (truncPolyPiece ℝ r) (truncPolyPiece ℝ s) k :=
      { toFun := fun a ↦ ⟨∑ m : J, a m • (E ^ (k - m.1.1) * truncPrimUnit r s m.1),
          Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (by
            have hm := SetLike.GradedMul.mul_mem
              (pow_mem_of_mem_one _ hE (k - m.1.1)) (truncPrimUnit_mem r s m.1)
            have hle : m.1.1 ≤ k := (Finset.mem_filter.mp m.2).2.1
            rwa [Nat.sub_add_cancel hle] at hm)⟩
        map_add' := fun a b ↦ by
          ext; simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c a ↦ by
          ext; simp [Finset.smul_sum, smul_smul] }
    have hΦ_inj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      ext m
      have hm_cond := (Finset.mem_filter.mp m.2).2
      have hkm : k - m.1.1 ≤ r + s - 2 * m.1.1 := hm_cond.2
      have htest : (E ^ (r + s - k - m.1.1) * truncPrimUnit r s m.1) * (Φ a).1 = 0 := by
        rw [ha, Submodule.coe_zero, mul_zero]
      have hdeg0 : tensorDegFull (truncPolyPiece ℝ r) (truncPolyPiece ℝ s)
          (truncPolyDeg ℝ r) (truncPolyDeg ℝ s)
          ((E ^ (r + s - k - m.1.1) * truncPrimUnit r s m.1) * (Φ a).1) = 0 := by
        rw [htest, map_zero]
      have hsum : tensorDegFull (truncPolyPiece ℝ r) (truncPolyPiece ℝ s)
          (truncPolyDeg ℝ r) (truncPolyDeg ℝ s)
          ((E ^ (r + s - k - m.1.1) * truncPrimUnit r s m.1) * (Φ a).1) =
          a m * (-1 : ℝ) ^ m.1.1 := by
        change tensorDegFull (truncPolyPiece ℝ r) (truncPolyPiece ℝ s)
          (truncPolyDeg ℝ r) (truncPolyDeg ℝ s)
          ((E ^ (r + s - k - m.1.1) * truncPrimUnit r s m.1) *
            ∑ n : J, a n • (E ^ (k - n.1.1) * truncPrimUnit r s n.1)) = _
        rw [Finset.mul_sum, map_sum, Finset.sum_eq_single m]
        · rw [mul_smul_comm, map_smul, smul_eq_mul]
          congr 1
          have hpow : (E ^ (r + s - k - m.1.1) * truncPrimUnit r s m.1) *
              (E ^ (k - m.1.1) * truncPrimUnit r s m.1) =
              E ^ (r + s - 2 * m.1.1) * (truncPrimUnit r s m.1 * truncPrimUnit r s m.1) := by
            rw [show r + s - 2 * m.1.1 = (r + s - k - m.1.1) + (k - m.1.1) by omega, pow_add]; ring
          rw [hpow]
          exact truncPrimUnit_norm hrs m.1
        · intro n _ hnm
          have hne : m.1 ≠ n.1 := fun h ↦ hnm (Subtype.ext h.symm)
          rw [mul_smul_comm, map_smul, smul_eq_mul]
          have hn1 := (Finset.mem_filter.mp n.2).2.1
          have ho := hortho m.1 n.1 hne (r + s - k - m.1.1) (k - n.1.1) (by omega)
            (Ideal.Quotient.mk _ (Polynomial.monomial (r + s - k - m.1.1) 1))
            (Ideal.Quotient.mk _ (Polynomial.monomial (k - n.1.1) 1))
            (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ ⟨1, rfl⟩)
            (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ ⟨1, rfl⟩)
          have h0 : tensorDegFull (truncPolyPiece ℝ r) (truncPolyPiece ℝ s)
              (truncPolyDeg ℝ r) (truncPolyDeg ℝ s)
              ((E ^ (r + s - k - m.1.1) * truncPrimUnit r s m.1) *
                (E ^ (k - n.1.1) * truncPrimUnit r s n.1)) = 0 := by
            have hfeq : truncPrimMap hrs m.1
                (Ideal.Quotient.mk _ (Polynomial.monomial (r + s - k - m.1.1) 1)) *
                truncPrimMap hrs n.1 (Ideal.Quotient.mk _ (Polynomial.monomial (k - n.1.1) 1)) =
                (E ^ (r + s - k - m.1.1) * truncPrimUnit r s m.1) *
                  (E ^ (k - n.1.1) * truncPrimUnit r s n.1) := by
              rw [truncPrimMap_mon, truncPrimMap_mon, one_smul, one_smul]
            rw [← hfeq]
            exact ho
          rw [h0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ m) h
      rw [hsum] at hdeg0
      exact (mul_eq_zero.mp hdeg0).resolve_right (pow_ne_zero _ (by norm_num))
    have hcardJ : J.card = min r (min k (r + s - k)) + 1 := by
      have hJeq : J.image Fin.val = Finset.range (min r (min k (r + s - k)) + 1) := by
        ext n
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range, J]
        constructor
        · rintro ⟨m, ⟨h1, h2⟩, rfl⟩; omega
        · intro hn
          have hlt : n < r + 1 := by omega
          have h1 : n ≤ k := by omega
          have h2 : k - n ≤ r + s - 2 * n := by omega
          exact ⟨⟨n, hlt⟩, ⟨h1, h2⟩, rfl⟩
      rw [← Finset.card_image_of_injective J Fin.val_injective, hJeq, Finset.card_range]
    have hfinrank_le : Module.finrank ℝ (tensorPiece (truncPolyPiece ℝ r) (truncPolyPiece ℝ s) k) ≤
        J.card := by
      rw [hcardJ]
      exact finrank_tensorPiece_truncPoly_le hrs hk
    have hdim_dom : Module.finrank ℝ (J → ℝ) = J.card := by
      simp [Fintype.card_coe]
    have hΦ_surj : Function.Surjective Φ := by
      have hle_dom : Module.finrank ℝ (J → ℝ) ≤
          Module.finrank ℝ (tensorPiece (truncPolyPiece ℝ r) (truncPolyPiece ℝ s) k) :=
        LinearMap.finrank_le_finrank_of_injective hΦ_inj
      have heq_dim : Module.finrank ℝ (J → ℝ) =
          Module.finrank ℝ (tensorPiece (truncPolyPiece ℝ r) (truncPolyPiece ℝ s) k) := by
        omega
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq_dim).mp hΦ_inj
    intro z
    obtain ⟨a, ha⟩ := hΦ_surj z
    let x : ∀ m : Fin (r + 1), TruncPoly ℝ (r + s - 2 * m.1) := fun m ↦
      if hm : m ∈ J then
        Ideal.Quotient.mk (truncPolyIdeal ℝ (r + s - 2 * m.1))
          (Polynomial.monomial (k - m.1) (a ⟨m, hm⟩))
      else 0
    refine ⟨x, fun m ↦ ⟨fun hmk ↦ ?_, fun hlt ↦ ?_⟩, ?_⟩
    · by_cases hm : m ∈ J
      · simp only [x, dite_eq_left hm]
        exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ ⟨a ⟨m, hm⟩, rfl⟩
      · simp only [x, dite_eq_right hm, Submodule.zero_mem]
    · have hm : m ∉ J := by simp [J]; omega
      simp only [x, dite_eq_right hm]
    · rw [← ha]
      change (∑ m : J, a m • (E ^ (k - m.1.1) * truncPrimUnit r s m.1)) =
        ∑ m : Fin (r + 1), truncPrimMap hrs m (x m)
      have hterm : ∀ m : J, a m • (E ^ (k - m.1.1) * truncPrimUnit r s m.1) =
          truncPrimMap hrs m.1 (x m.1) := by
        intro m
        simp only [x, dite_eq_left m.2, truncPrimMap_mon]; rfl
      simp_rw [hterm]
      rw [Finset.sum_coe_sort J (fun m ↦ truncPrimMap hrs m (x m))]
      exact Finset.sum_subset (Finset.subset_univ J) fun m _ hm ↦ by
        simp only [x, dite_eq_right hm, map_zero]
  exact satisfiesKahlerPackage_of_orthoDirectSum
    (tensorPiece (truncPolyPiece ℝ r) (truncPolyPiece ℝ s)) (r + s)
    (fun m : Fin (r + 1) ↦ truncPolyPiece ℝ (r + s - 2 * m.1))
    (fun m : Fin (r + 1) ↦ r + s - 2 * m.1) (fun m : Fin (r + 1) ↦ m.1)
    (fun m ↦ by omega) (fun m k hk ↦ truncPolyPiece_eq_bot_of_gt ℝ _ hk)
    (tensorDeg (truncPolyPiece ℝ r) (truncPolyPiece ℝ s) (truncPolyDeg ℝ r) (truncPolyDeg ℝ s))
    hE (fun m ↦ truncPolyDeg ℝ (r + s - 2 * m.1)) (fun m ↦ truncPolyClass ℝ (r + s - 2 * m.1))
    (fun m ↦ truncPolyClass_mem_one ℝ (r + s - 2 * m.1)) (truncPrimMap hrs) hdeg_f hinter hortho
    hdiag hsurj (fun m ↦ satisfiesKahlerPackage_truncPoly ℝ (r + s - 2 * m.1))

/-- **Truncated Polynomial Tensor Product Kähler Package**: for any `r, s : ℕ`,
`TruncPoly ℝ r ⊗[ℝ] TruncPoly ℝ s` satisfies the Kähler package with top degree `r + s`,
product degree map `tensorDeg`, and hyperplane class `X ⊗ₜ 1 + 1 ⊗ₜ Y`. -/
theorem satisfiesKahlerPackage_truncPoly_tensor (r s : ℕ) :
    let _ := truncPolyGradedAlgebra ℝ r
    let _ := truncPolyGradedAlgebra ℝ s
    SatisfiesKahlerPackage (tensorPiece (truncPolyPiece ℝ r) (truncPolyPiece ℝ s)) (r + s)
      (tensorDeg (truncPolyPiece ℝ r) (truncPolyPiece ℝ s) (truncPolyDeg ℝ r) (truncPolyDeg ℝ s))
      (tensorClass_mem_one (truncPolyClass_mem_one ℝ r) (truncPolyClass_mem_one ℝ s)) := by
  dsimp only
  let _ := truncPolyGradedAlgebra ℝ r
  let _ := truncPolyGradedAlgebra ℝ s
  rcases le_total r s with hrs | hsr
  · exact satisfiesKahlerPackage_truncPoly_tensor_of_le hrs
  · -- Transfer from `(s, r)` to `(r, s)` via `Algebra.TensorProduct.comm`
    let e := Algebra.TensorProduct.comm ℝ (TruncPoly ℝ s) (TruncPoly ℝ r)
    have he_mem : ∀ k x, x ∈ tensorPiece (truncPolyPiece ℝ s) (truncPolyPiece ℝ r) k →
        e x ∈ tensorPiece (truncPolyPiece ℝ r) (truncPolyPiece ℝ s) k := by
      intro k x hx
      refine Submodule.span_induction
        (p := fun u _ ↦ e u ∈ tensorPiece (truncPolyPiece ℝ r) (truncPolyPiece ℝ s) k)
        ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2)
        (fun c _ _ h1 ↦ by rw [map_smul]; exact Submodule.smul_mem _ c h1) hx
      rintro _ ⟨i, j, hij, a, ha, b, hb, rfl⟩
      rw [Algebra.TensorProduct.comm_tmul]
      exact tmul_mem_tensorPiece_of_eq (by omega) hb ha
    have he_inv_mem : ∀ k z, z ∈ tensorPiece (truncPolyPiece ℝ r) (truncPolyPiece ℝ s) k →
        e.symm z ∈ tensorPiece (truncPolyPiece ℝ s) (truncPolyPiece ℝ r) k := by
      intro k z hz
      refine Submodule.span_induction
        (p := fun u _ ↦ e.symm u ∈ tensorPiece (truncPolyPiece ℝ s) (truncPolyPiece ℝ r) k)
        ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact Submodule.add_mem _ h1 h2)
        (fun c _ _ h1 ↦ by rw [map_smul]; exact Submodule.smul_mem _ c h1) hz
      rintro _ ⟨i, j, hij, a, ha, b, hb, rfl⟩
      change b ⊗ₜ[ℝ] a ∈ _
      exact tmul_mem_tensorPiece_of_eq (by omega) hb ha
    have he_deg : ∀ x : TruncPoly ℝ s ⊗[ℝ] TruncPoly ℝ r,
        tensorDegFull (truncPolyPiece ℝ r) (truncPolyPiece ℝ s)
          (truncPolyDeg ℝ r) (truncPolyDeg ℝ s) (e x) =
        tensorDegFull (truncPolyPiece ℝ s) (truncPolyPiece ℝ r)
          (truncPolyDeg ℝ s) (truncPolyDeg ℝ r) x := by
      intro x
      refine TensorProduct.inductionOn x (fun a b ↦ ?_)
        (fun u v hu hv ↦ by rw [map_add, map_add, map_add, hu, hv])
      simp [e, mul_comm]
    have hsr_KP := satisfiesKahlerPackage_truncPoly_tensor_of_le hsr
    dsimp only at hsr_KP
    refine satisfiesKahlerPackage_of_orthoDirectSum
      (tensorPiece (truncPolyPiece ℝ r) (truncPolyPiece ℝ s)) (r + s)
      (fun _ : Unit ↦ tensorPiece (truncPolyPiece ℝ s) (truncPolyPiece ℝ r))
      (fun _ : Unit ↦ s + r) (fun _ : Unit ↦ 0) (fun _ ↦ by omega)
      (fun _ k hk ↦ tensorPiece_eq_bot_of_gt
        (fun i hi ↦ truncPolyPiece_eq_bot_of_gt ℝ s hi)
        (fun j hj ↦ truncPolyPiece_eq_bot_of_gt ℝ r hj) hk)
      (tensorDeg (truncPolyPiece ℝ r) (truncPolyPiece ℝ s) (truncPolyDeg ℝ r) (truncPolyDeg ℝ s))
      (tensorClass_mem_one (truncPolyClass_mem_one ℝ r) (truncPolyClass_mem_one ℝ s))
      (fun _ ↦ tensorDeg (truncPolyPiece ℝ s) (truncPolyPiece ℝ r)
        (truncPolyDeg ℝ s) (truncPolyDeg ℝ r))
      (fun _ ↦ tensorClass (truncPolyClass ℝ s) (truncPolyClass ℝ r))
      (fun _ ↦ tensorClass_mem_one (truncPolyClass_mem_one ℝ s) (truncPolyClass_mem_one ℝ r))
      (fun _ ↦ e.toLinearMap) (fun _ k x hx ↦ he_mem k x hx)
      (fun _ x ↦ by
        change tensorClass (truncPolyClass ℝ r) (truncPolyClass ℝ s) * e x =
          e (tensorClass (truncPolyClass ℝ s) (truncPolyClass ℝ r) * x)
        rw [map_mul]
        congr 1
        simp [e, tensorClass, add_comm])
      (fun _ _ h ↦ absurd rfl h)
      (fun _ k₁ k₂ hk x y hx hy ↦ by
        simp only [pow_zero, one_mul]
        change tensorDegFull _ _ _ _ (e x * e y) = tensorDegFull _ _ _ _ (x * y)
        rw [← map_mul, he_deg])
      (fun k _ z ↦ ⟨fun _ ↦ e.symm z.1,
        fun _ ↦ ⟨fun _ ↦ by simpa using he_inv_mem k z.1 z.2, fun h ↦ absurd h (Nat.not_lt_zero _)⟩,
        by simp⟩)
      (fun _ ↦ hsr_KP)

end TruncPolyTensor


end GradedAlgebra
