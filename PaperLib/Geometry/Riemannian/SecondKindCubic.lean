/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.CubicWeylInvariants
public import PaperLib.Geometry.Riemannian.SecondKindAlgebra

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.FinCases

/-!
# Cubic Trace and Symmetric-Action Identities for the Curvature Operator of the Second Kind

Pointwise multilinear-algebraic cubic identities connecting the algebraic **curvature operator of
the second kind** `quadSecondKindOp`, the symmetric derivation action `symmActQuad`, and the cubic
curvature invariants `quadCubicA` and `quadCubicB` on finite-dimensional real inner product spaces
(`namespace LinearMap.BilinForm`) under standard Lean axioms:

* Base-case evaluations, bilinearity, homogeneity, and the constant-curvature cubic trace formula
  for `kulkarniNomizu (innerₗ W) (innerₗ W)`.
* The cubic trace formula for trace-free Weyl-type curvature tensors:
  `tr ((quadSecondKindOp T hswap) ^ 3) = -(1 / 8) * quadCubicA T + quadCubicB T`, together with its
  dimension-`≤ 5` consequence `quadCubicA T + 4 * quadCubicB T = 8 * tr ((quadSecondKindOp T) ^ 3)`.
* The curvature-weighted symmetric-action inner-product identity
  `∑ m, ∑ k, ⟪quadSecondKindOp T (S m), S k⟫ * ⟪S_m · T, S_k · T⟫_HS = 5 A(T) - 4 B(T)` and the
  resulting eigenbasis cubic identity
  `∑ j, μ_j ‖S_j · T‖_HS² + 16 ∑ j, μ_j³ = 3 (A(T) + 4 B(T))`.

## Main declarations

* `LinearMap.BilinForm.quadSecondKindOp_zero`, `LinearMap.BilinForm.symmActQuad_zero_left`,
  `LinearMap.BilinForm.symmActQuad_zero_right`, `LinearMap.BilinForm.symmActQuad_add_left`,
  `LinearMap.BilinForm.symmActQuad_smul_left`, `LinearMap.BilinForm.symmActQuad_smul_right`,
  `LinearMap.BilinForm.trace_pow_three_quadSecondKindOp_smul`,
  `LinearMap.BilinForm.trace_pow_three_quadSecondKindOp_kulkarniNomizu_innerₗ`.
* `LinearMap.BilinForm.trace_pow_three_quadSecondKindOp_weyl`,
  `quadCubicA_add_four_mul_quadCubicB_eq_eight_mul_trace_pow_three_of_finrank_le_five`.
* `LinearMap.BilinForm.sum_inner_quadSecondKindOp_symmActQuad_weyl`,
  `LinearMap.BilinForm.sum_eigenvalue_mul_quadHilbertSchmidtNormSq_symmActQuad_weyl`.
-/

public section

open LinearMap (BilinForm)
open LinearMap.BilinForm Module
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

namespace LinearMap.BilinForm

section SecondKindCubic

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

local notation "QuadForm" => W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ

/-! ### 1. Base-case evaluations, bilinearity, homogeneity, and constant-curvature witness -/

private lemma toEnd_zero : toEnd (0 : BilinForm ℝ W) = 0 := by
  ext u; exact ext_inner_right ℝ fun v ↦ by simp

private lemma toEnd_add (A B : BilinForm ℝ W) : toEnd (A + B) = toEnd A + toEnd B := by
  ext u; exact ext_inner_right ℝ fun v ↦ by simp [inner_add_left]

private lemma toEnd_smul (c : ℝ) (A : BilinForm ℝ W) : toEnd (c • A) = c • toEnd A := by
  ext u; exact ext_inner_right ℝ fun v ↦ by simp [real_inner_smul_left]

/-- The algebraic curvature operator of the second kind of the zero quadrilinear form is zero. -/
@[simp, grind =] theorem quadSecondKindOp_zero
    (hswap : ∀ u v w z : W, (0 : QuadForm) u v w z = (0 : QuadForm) w z u v) :
    quadSecondKindOp (0 : QuadForm) hswap = 0 := by
  let b := stdOrthonormalBasis ℝ W
  ext1 A; exact ext_inner_right ℝ fun B ↦ by
    simp [inner_quadSecondKindOp_eq_sum _ hswap A B b]

/-- The symmetric derivation action of the zero bilinear form annihilates any quadrilinear form. -/
@[simp, grind =] theorem symmActQuad_zero_left (T : QuadForm) :
    symmActQuad (0 : BilinForm ℝ W) T = 0 := by
  ext u v w z; simp [symmActQuad_apply, toEnd_zero]

/-- The symmetric derivation action of any bilinear form on the zero quadrilinear form is zero. -/
@[simp, grind =] theorem symmActQuad_zero_right (S : BilinForm ℝ W) :
    symmActQuad S (0 : QuadForm) = 0 := by
  ext u v w z; simp [symmActQuad_apply]

/-- Additivity of `symmActQuad` in the acting bilinear form. -/
@[simp, grind =] theorem symmActQuad_add_left (A B : BilinForm ℝ W) (T : QuadForm) :
    symmActQuad (A + B) T = symmActQuad A T + symmActQuad B T := by
  ext u v w z; simp only [symmActQuad_apply, toEnd_add, map_add, LinearMap.add_apply]; ring

/-- Scalar homogeneity of `symmActQuad` in the acting bilinear form. -/
@[simp, grind =] theorem symmActQuad_smul_left (c : ℝ) (S : BilinForm ℝ W) (T : QuadForm) :
    symmActQuad (c • S) T = c • symmActQuad S T := by
  ext u v w z
  simp only [symmActQuad_apply, toEnd_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

/-- Scalar homogeneity of `symmActQuad` in the quadrilinear form. -/
@[simp, grind =] theorem symmActQuad_smul_right (c : ℝ) (S : BilinForm ℝ W) (T : QuadForm) :
    symmActQuad S (c • T) = c • symmActQuad S T := by
  ext u v w z; simp only [symmActQuad_apply, LinearMap.smul_apply, smul_eq_mul]; ring

/-- Cubic homogeneity of `tr ((quadSecondKindOp T hT) ^ 3)` under scalar multiplication of `T`. -/
theorem trace_pow_three_quadSecondKindOp_smul (c : ℝ) (T : QuadForm)
    (hT : ∀ u v w z, T u v w z = T w z u v) :
    LinearMap.trace ℝ (TracelessSymmTwoTensor W)
        ((quadSecondKindOp (c • T) (fun u v w z ↦ by simp [hT u v w z])) ^ 3) =
      c ^ 3 * LinearMap.trace ℝ (TracelessSymmTwoTensor W) ((quadSecondKindOp T hT) ^ 3) := by
  have hsmul3 : (c • quadSecondKindOp T hT) ^ 3 = c ^ 3 • (quadSecondKindOp T hT) ^ 3 := by
    ext1 x; rw [pow_three (c • quadSecondKindOp T hT), pow_three (quadSecondKindOp T hT)]
    change (c • quadSecondKindOp T hT)
        ((c • quadSecondKindOp T hT) ((c • quadSecondKindOp T hT) x)) =
      c ^ 3 • quadSecondKindOp T hT (quadSecondKindOp T hT (quadSecondKindOp T hT x))
    simp only [LinearMap.smul_apply, map_smul, smul_smul]; congr 1; ring
  rw [quadSecondKindOp_smul c T hT, hsmul3, map_smul, smul_eq_mul]

/-- Explicit constant-curvature cubic trace witness: for `1 ≤ dim W`, the cube of the curvature
operator of the second kind of `g ⊙ g` has trace `4 (n - 1) (n + 2)`. -/
theorem trace_pow_three_quadSecondKindOp_kulkarniNomizu_innerₗ
    (hn : 1 ≤ Module.finrank ℝ W) :
    LinearMap.trace ℝ (TracelessSymmTwoTensor W)
        ((quadSecondKindOp (kulkarniNomizu (innerₗ W) (innerₗ W))
          ((isSymm_iff.mpr isSymm_inner).kulkarniNomizu_swap_pairs
            (isSymm_iff.mpr isSymm_inner))) ^ 3) =
      4 * ((Module.finrank ℝ W : ℝ) - 1) * ((Module.finrank ℝ W : ℝ) + 2) := by
  have hid3 : ((2 : ℝ) • (LinearMap.id :
      TracelessSymmTwoTensor W →ₗ[ℝ] TracelessSymmTwoTensor W)) ^ 3 = (8 : ℝ) • LinearMap.id := by
    ext1 x
    have h2 : (((2 : ℝ) • (LinearMap.id :
        TracelessSymmTwoTensor W →ₗ[ℝ] TracelessSymmTwoTensor W)) ^ 3) x =
      (2 : ℝ) • (2 : ℝ) • (2 : ℝ) • x := by rw [pow_three]; rfl
    rw [h2, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, smul_smul]; norm_num
  rw [quadSecondKindOp_kulkarniNomizu_innerₗ, hid3, map_smul, LinearMap.trace_id, smul_eq_mul,
    finrank_tracelessSymmTwoTensor_cast hn]
  ring

/-! ### 2. Six-index reindexing and trace-free curvature contraction helpers -/

private lemma sum6_eq_sum_fin {ι : Type*} [Fintype ι] (F : (Fin 6 → ι) → ℝ) :
    ∑ a : Fin 6 → ι, F a = ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, F ![i, j, k, l, p, q] := by
  let e₆ : (Fin 6 → ι) ≃ (ι × ι × ι × ι × ι × ι) :=
    { toFun := fun a ↦ (a 0, a 1, a 2, a 3, a 4, a 5)
      invFun := fun x ↦ ![x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2]
      left_inv := fun a ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e₆ F (fun x ↦ F (e₆.symm x)) fun a ↦ by simp]
  simp only [Fintype.sum_prod_type]; rfl

private lemma sum6_reindex {ι : Type*} [Fintype ι] (F G : (Fin 6 → ι) → ℝ)
    (perm : Equiv.Perm (Fin 6)) (h : ∀ a : Fin 6 → ι, F a = G (a ∘ perm)) :
    (∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, F ![i, j, k, l, p, q]) =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, G ![i, j, k, l, p, q] := by
  rw [← sum6_eq_sum_fin F, ← sum6_eq_sum_fin G]
  exact Fintype.sum_equiv
    { toFun := fun a ↦ a ∘ perm
      invFun := fun a ↦ a ∘ perm.symm
      left_inv := fun a ↦ funext fun i ↦ by simp
      right_inv := fun a ↦ funext fun i ↦ by simp } F G h

private lemma sum_pull_m_4 {ι μ : Type*} [Fintype ι] [Fintype μ]
    (f : μ → ι → ι → ι → ι → ℝ) :
    ∑ m, ∑ i, ∑ j, ∑ k, ∑ l, f m i j k l = ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, f m i j k l := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum4_swap_pairs {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private lemma sum_contract_first_last_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (T : QuadForm)
    (b : OrthonormalBasis ι ℝ W) (c : OrthonormalBasis κ ℝ W) (u v : W) :
    ∑ k, T (b k) u v (b k) = ∑ l, T (c l) u v (c l) := by
  let B : BilinForm ℝ W := LinearMap.mk₂ ℝ (fun x y ↦ T x u v y)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  change ∑ k, B (b k) (b k) = ∑ l, B (c l) (c l)
  rw [← TauCeti.bilinFormTrace_eq_sum B b, TauCeti.bilinFormTrace_eq_sum B c]

private lemma quadSecondKindOp_apply_eq_sum {ι : Type*} [Fintype ι] (T : QuadForm)
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (h₂ : ∀ u v w z, T u v w z = -T u v z w)
    (hswap : ∀ u v w z, T u v w z = T w z u v)
    {b : OrthonormalBasis ι ℝ W} (htr : ∀ u v, ∑ k, T (b k) u v (b k) = 0)
    (φ : TracelessSymmTwoTensor W) (u v : W) :
    (quadSecondKindOp T hswap φ).toBilinForm u v =
      ∑ k, ∑ l, T u (b k) v (b l) * φ.toBilinForm (b k) (b l) := by
  have h := congrArg (fun X ↦ X.toBilinForm u v)
    (quadSecondKindOp_toSymmTwoTensor_eq_of_trace_free T h₁ h₂ hswap htr φ)
  simpa only [TracelessSymmTwoTensor.toSymmTwoTensor_toBilinForm,
    quadToSymmOp_apply_eq_sum T hswap _ b u v] using h

private lemma sum_mul_quadSecondKindOp_apply {ι μ : Type*} [Fintype ι] [Fintype μ]
    (T : QuadForm)
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (h₂ : ∀ u v w z, T u v w z = -T u v z w)
    (hswap : ∀ u v w z, T u v w z = T w z u v)
    {b : OrthonormalBasis ι ℝ W} (htr : ∀ u v, ∑ k, T (b k) u v (b k) = 0)
    (S : OrthonormalBasis μ ℝ (TracelessSymmTwoTensor W)) (a₁ p a₂ q : ι) :
    ∑ m, (S m).toBilinForm (b a₁) (b p) *
        (quadSecondKindOp T hswap (S m)).toBilinForm (b a₂) (b q) =
      (1 / 2 : ℝ) * (T (b a₂) (b a₁) (b q) (b p) + T (b a₂) (b p) (b q) (b a₁)) := by
  classical
  have htr' (u v : W) : ∑ r, T u (b r) v (b r) = 0 := by
    have hf : ∑ r, T u (b r) v (b r) = -∑ r, T (b r) u v (b r) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun r _ ↦ h₁ u (b r) v (b r)
    rw [hf, htr u v, neg_zero]
  have hm (m : μ) :
      (S m).toBilinForm (b a₁) (b p) *
          (quadSecondKindOp T hswap (S m)).toBilinForm (b a₂) (b q) =
        ∑ r, ∑ s, T (b a₂) (b r) (b q) (b s) *
          ((S m).toBilinForm (b a₁) (b p) * (S m).toBilinForm (b r) (b s)) := by
    rw [quadSecondKindOp_apply_eq_sum T h₁ h₂ hswap htr (S m) (b a₂) (b a₂ |> fun _ ↦ b q),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).trans
      (Finset.sum_congr rfl fun _ _ ↦ by ring)
  simp_rw [hm]; rw [Finset.sum_comm]
  have hpull : ∑ r, ∑ m, ∑ s, T (b a₂) (b r) (b q) (b s) *
        ((S m).toBilinForm (b a₁) (b p) * (S m).toBilinForm (b r) (b s)) =
      ∑ r, ∑ s, T (b a₂) (b r) (b q) (b s) *
        ∑ m, (S m).toBilinForm (b a₁) (b p) * (S m).toBilinForm (b r) (b s) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm)
  rw [hpull]
  simp_rw [sum_orthonormalBasis_tracelessSymmTwoTensor_mul S b a₁ p, mul_sub,
    Finset.sum_sub_distrib]
  have htrZero : ∑ r, ∑ s, T (b a₂) (b r) (b q) (b s) *
      ((1 / (Module.finrank ℝ W : ℝ)) * (if a₁ = p then (1 : ℝ) else 0) *
        (if r = s then 1 else 0)) = 0 := by
    have hr (r : ι) : ∑ s, T (b a₂) (b r) (b q) (b s) *
        ((1 / (Module.finrank ℝ W : ℝ)) * (if a₁ = p then (1 : ℝ) else 0) *
          (if r = s then 1 else 0)) =
        ((1 / (Module.finrank ℝ W : ℝ)) * (if a₁ = p then (1 : ℝ) else 0)) *
          T (b a₂) (b r) (b q) (b r) := by
      have hs (s : ι) : T (b a₂) (b r) (b q) (b s) *
          ((1 / (Module.finrank ℝ W : ℝ)) * (if a₁ = p then (1 : ℝ) else 0) *
            (if r = s then 1 else 0)) =
          if r = s then ((1 / (Module.finrank ℝ W : ℝ)) * (if a₁ = p then (1 : ℝ) else 0)) *
            T (b a₂) (b r) (b q) (b s) else 0 := by split_ifs <;> ring
      simp only [hs, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [hr, ← Finset.mul_sum, htr' (b a₂) (b q), mul_zero]
  rw [htrZero, sub_zero]
  have hsym (r : ι) :
      ∑ s, T (b a₂) (b r) (b q) (b s) *
        ((1 / 2 : ℝ) * ((if a₁ = r then (1 : ℝ) else 0) * (if p = s then 1 else 0) +
          (if a₁ = s then (1 : ℝ) else 0) * (if p = r then 1 else 0))) =
      (if a₁ = r then (1 / 2 : ℝ) * T (b a₂) (b r) (b q) (b p) else 0) +
      (if p = r then (1 / 2 : ℝ) * T (b a₂) (b r) (b q) (b a₁) else 0) := by
    have hs (s : ι) : T (b a₂) (b r) (b q) (b s) *
        ((1 / 2 : ℝ) * ((if a₁ = r then (1 : ℝ) else 0) * (if p = s then 1 else 0) +
          (if a₁ = s then (1 : ℝ) else 0) * (if p = r then 1 else 0))) =
        (if p = s then (if a₁ = r then (1 / 2 : ℝ) * T (b a₂) (b r) (b q) (b s) else 0) else 0) +
        (if a₁ = s then (if p = r then (1 / 2 : ℝ) * T (b a₂) (b r) (b q) (b s) else 0) else 0) :=
      by split_ifs <;> ring
    simp only [hs, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [hsym, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring

private lemma sum6_pair_split_half_quadCubicA {ι : Type*} [Fintype ι] (T : QuadForm)
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (hswap : ∀ u v w z, T u v w z = T w z u v)
    (hcyc : ∀ u v w z, T u v w z + T v w u z + T w u v z = 0)
    (b : OrthonormalBasis ι ℝ W) :
    ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
        T (b p) (b q) (b i) (b j) * T (b p) (b q) (b k) (b l) * T (b i) (b k) (b j) (b l) =
      (1 / 2 : ℝ) * quadCubicA T := by
  have hpair := sum_lichnerowicz_pair2 T h₁ hswap hcyc b
  have hEq : ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ u,
        T (b i) (b j) (b k) (b l) * T (b m) (b i) (b j) (b u) * T (b u) (b m) (b k) (b l) =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
        T (b p) (b q) (b i) (b j) * T (b p) (b q) (b k) (b l) * T (b i) (b k) (b j) (b l) := by
    refine sum6_reindex
      (fun a ↦ T (b (a 0)) (b (a 1)) (b (a 2)) (b (a 3)) *
        T (b (a 4)) (b (a 0)) (b (a 1)) (b (a 5)) * T (b (a 5)) (b (a 4)) (b (a 2)) (b (a 3)))
      (fun a ↦ T (b (a 4)) (b (a 5)) (b (a 0)) (b (a 1)) *
        T (b (a 4)) (b (a 5)) (b (a 2)) (b (a 3)) * T (b (a 0)) (b (a 2)) (b (a 1)) (b (a 3)))
      (Equiv.ofBijective ![0, 1, 4, 5, 2, 3] (by decide)) fun a ↦ ?_
    have hπ : (Equiv.ofBijective ![0, 1, 4, 5, 2, 3] (by decide) : Equiv.Perm (Fin 6)) 0 = 0 ∧
        (Equiv.ofBijective ![0, 1, 4, 5, 2, 3] (by decide) : Equiv.Perm (Fin 6)) 1 = 1 ∧
        (Equiv.ofBijective ![0, 1, 4, 5, 2, 3] (by decide) : Equiv.Perm (Fin 6)) 2 = 4 ∧
        (Equiv.ofBijective ![0, 1, 4, 5, 2, 3] (by decide) : Equiv.Perm (Fin 6)) 3 = 5 ∧
        (Equiv.ofBijective ![0, 1, 4, 5, 2, 3] (by decide) : Equiv.Perm (Fin 6)) 4 = 2 ∧
        (Equiv.ofBijective ![0, 1, 4, 5, 2, 3] (by decide) : Equiv.Perm (Fin 6)) 5 = 3 := by
      decide
    simp only [Function.comp_apply, hπ]
    rw [hswap (b (a 0)) (b (a 1)) (b (a 2)) (b (a 3)),
      h₁ (b (a 4)) (b (a 0)) (b (a 1)) (b (a 5)),
      h₁ (b (a 5)) (b (a 4)) (b (a 2)) (b (a 3)),
      hswap (b (a 4)) (b (a 5)) (b (a 2)) (b (a 3))]; ring
  linarith

private lemma sum6_split_pair_eq {ι : Type*} [Fintype ι] (T : QuadForm)
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (h₂ : ∀ u v w z, T u v w z = -T u v z w)
    (hswap : ∀ u v w z, T u v w z = T w z u v)
    (hcyc : ∀ u v w z, T u v w z + T v w u z + T w u v z = 0)
    (b : OrthonormalBasis ι ℝ W) :
    ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
        T (b i) (b j) (b p) (b q) * T (b k) (b p) (b l) (b q) * T (b i) (b k) (b j) (b l) =
      (1 / 4 : ℝ) * quadCubicA T := by
  let Y : ℝ := ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
    T (b i) (b j) (b p) (b q) * T (b k) (b p) (b l) (b q) * T (b i) (b k) (b j) (b l)
  have hY2 : Y = ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
      T (b i) (b j) (b p) (b q) * T (b p) (b l) (b k) (b q) * T (b i) (b k) (b j) (b l) := by
    refine sum6_reindex
      (fun a ↦ T (b (a 0)) (b (a 1)) (b (a 4)) (b (a 5)) *
        T (b (a 2)) (b (a 4)) (b (a 3)) (b (a 5)) * T (b (a 0)) (b (a 2)) (b (a 1)) (b (a 3)))
      (fun a ↦ T (b (a 0)) (b (a 1)) (b (a 4)) (b (a 5)) *
        T (b (a 4)) (b (a 3)) (b (a 2)) (b (a 5)) * T (b (a 0)) (b (a 2)) (b (a 1)) (b (a 3)))
      (Equiv.ofBijective ![1, 0, 3, 2, 4, 5] (by decide)) fun a ↦ ?_
    have hπ : (Equiv.ofBijective ![1, 0, 3, 2, 4, 5] (by decide) : Equiv.Perm (Fin 6)) 0 = 1 ∧
        (Equiv.ofBijective ![1, 0, 3, 2, 4, 5] (by decide) : Equiv.Perm (Fin 6)) 1 = 0 ∧
        (Equiv.ofBijective ![1, 0, 3, 2, 4, 5] (by decide) : Equiv.Perm (Fin 6)) 2 = 3 ∧
        (Equiv.ofBijective ![1, 0, 3, 2, 4, 5] (by decide) : Equiv.Perm (Fin 6)) 3 = 2 ∧
        (Equiv.ofBijective ![1, 0, 3, 2, 4, 5] (by decide) : Equiv.Perm (Fin 6)) 4 = 4 ∧
        (Equiv.ofBijective ![1, 0, 3, 2, 4, 5] (by decide) : Equiv.Perm (Fin 6)) 5 = 5 := by
      decide
    simp only [Function.comp_apply, hπ]
    rw [h₁ (b (a 1)) (b (a 0)), h₁ (b (a 4)) (b (a 2)), hswap (b (a 1)) (b (a 3)) (b (a 0))]; ring
  have hY3 : -(1 / 2 : ℝ) * quadCubicA T = ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
      T (b i) (b j) (b p) (b q) * T (b l) (b k) (b p) (b q) * T (b i) (b k) (b j) (b l) := by
    rw [neg_mul, ← sum6_pair_split_half_quadCubicA T h₁ hswap hcyc b]
    simp_rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
        rw [hswap (b i) (b j) (b p) (b q), hswap (b l) (b k) (b p) (b q),
          h₂ (b p) (b q) (b l) (b k)]; ring
  have hsum : Y + Y + (-(1 / 2 : ℝ) * quadCubicA T) = 0 := by
    conv_lhs => arg 1; arg 2; rw [hY2]
    conv_lhs => arg 2; rw [hY3]
    dsimp only [Y]; simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦
      Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ by
        linear_combination T (b i) (b j) (b p) (b q) * T (b i) (b k) (b j) (b l) *
          hcyc (b k) (b p) (b l) (b q)
  linarith

private lemma sum6_prism_eq {ι : Type*} [Fintype ι] (T : QuadForm)
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (h₂ : ∀ u v w z, T u v w z = -T u v z w)
    (hswap : ∀ u v w z, T u v w z = T w z u v)
    (hcyc : ∀ u v w z, T u v w z + T v w u z + T w u v z = 0)
    (b : OrthonormalBasis ι ℝ W) :
    ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
        T (b i) (b q) (b j) (b p) * T (b k) (b p) (b l) (b q) * T (b i) (b k) (b j) (b l) =
      quadCubicB T - (1 / 4 : ℝ) * quadCubicA T := by
  let X : ℝ := ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
    T (b i) (b q) (b j) (b p) * T (b k) (b p) (b l) (b q) * T (b i) (b k) (b j) (b l)
  have hB : -quadCubicB T = ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
      T (b q) (b j) (b i) (b p) * T (b k) (b p) (b l) (b q) * T (b i) (b k) (b j) (b l) := by
    rw [quadCubicB_eq_sum T b]; simp_rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
        rw [hswap (b q) (b j) (b i) (b p), h₂ (b i) (b p) (b q) (b j)]; ring
  have hY : (1 / 4 : ℝ) * quadCubicA T = ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
      T (b j) (b i) (b q) (b p) * T (b k) (b p) (b l) (b q) * T (b i) (b k) (b j) (b l) := by
    rw [← sum6_split_pair_eq T h₁ h₂ hswap hcyc b]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
        rw [h₁ (b j) (b i), h₂ (b i) (b j) (b q) (b p)]; ring
  have hsum : X + (-quadCubicB T) + (1 / 4 : ℝ) * quadCubicA T = 0 := by
    conv_lhs => arg 1; arg 2; rw [hB]
    conv_lhs => arg 2; rw [hY]
    dsimp only [X]; simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦
      Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ by
        linear_combination T (b k) (b p) (b l) (b q) * T (b i) (b k) (b j) (b l) *
          hcyc (b i) (b q) (b j) (b p)
  linarith

/-! ### 3. Trace of the cube of `quadSecondKindOp` and dimension-five Weyl identity -/

/-- **Cubic trace formula for the algebraic curvature operator of the second kind**: for any
trace-free algebraic curvature tensor `T` on `W`,
`tr ((quadSecondKindOp T hswap) ^ 3) = -(1 / 8) A(T) + B(T)`. -/
theorem trace_pow_three_quadSecondKindOp_weyl {ι : Type*} [Fintype ι] (T : QuadForm)
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (h₂ : ∀ u v w z, T u v w z = -T u v z w)
    (hswap : ∀ u v w z, T u v w z = T w z u v)
    (hcyc : ∀ u v w z, T u v w z + T v w u z + T w u v z = 0)
    {b : OrthonormalBasis ι ℝ W} (htr : ∀ u v, ∑ k, T (b k) u v (b k) = 0) :
    LinearMap.trace ℝ (TracelessSymmTwoTensor W) ((quadSecondKindOp T hswap) ^ 3) =
      -(1 / 8 : ℝ) * quadCubicA T + quadCubicB T := by
  let L := quadSecondKindOp T hswap
  let S := stdOrthonormalBasis ℝ (TracelessSymmTwoTensor W)
  rw [LinearMap.trace_eq_sum_inner (L ^ 3) S]
  have hterm (m : _) : ⟪S m, (L ^ 3) (S m)⟫_ℝ =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
        T (b i) (b k) (b j) (b l) * T (b k) (b p) (b l) (b q) *
          ((S m).toBilinForm (b p) (b q) * (L (S m)).toBilinForm (b i) (b j)) := by
    have hpow : (L ^ 3) (S m) = L (L (L (S m))) := by rw [pow_three]; rfl
    rw [hpow, ← isSymmetric_quadSecondKindOp T h₁ h₂ hswap, real_inner_comm,
      inner_quadSecondKindOp_eq_sum T hswap (L (S m)) (L (S m)) b]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [quadSecondKindOp_apply_eq_sum T h₁ h₂ hswap htr (S m) (b k) (b l)]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  simp_rw [hterm]
  have hpull : ∑ m, ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
        T (b i) (b k) (b j) (b l) * T (b k) (b p) (b l) (b q) *
          ((S m).toBilinForm (b p) (b q) * (L (S m)).toBilinForm (b i) (b j)) =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
        T (b i) (b k) (b j) (b l) * T (b k) (b p) (b l) (b q) *
          ∑ m, (S m).toBilinForm (b p) (b q) * (L (S m)).toBilinForm (b i) (b j) := by
    rw [sum_pull_m_4]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun q _ ↦ (Finset.mul_sum _ _ _).symm)
  rw [hpull]; dsimp only [L]
  simp_rw [sum_mul_quadSecondKindOp_apply T h₁ h₂ hswap htr S]
  have hdist (i j k l p q : ι) :
      T (b i) (b k) (b j) (b l) * T (b k) (b p) (b l) (b q) *
        ((1 / 2 : ℝ) * (T (b i) (b p) (b j) (b q) + T (b i) (b q) (b j) (b p))) =
      (1 / 2 : ℝ) * (T (b i) (b p) (b j) (b q) * T (b k) (b p) (b l) (b q) *
        T (b i) (b k) (b j) (b l)) +
      (1 / 2 : ℝ) * (T (b i) (b q) (b j) (b p) * T (b k) (b p) (b l) (b q) *
        T (b i) (b k) (b j) (b l)) := by ring
  simp_rw [hdist, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← quadCubicB_eq_sum T b, sum6_prism_eq T h₁ h₂ hswap hcyc b]; ring

/-- **Dimension `≤ 5` cubic Weyl trace identity**: for any trace-free algebraic curvature tensor `T`
on an inner product space `W` of dimension `≤ 5`,
`A(T) + 4 B(T) = 8 * tr ((quadSecondKindOp T hswap) ^ 3)`. -/
theorem quadCubicA_add_four_mul_quadCubicB_eq_eight_mul_trace_pow_three_of_finrank_le_five
    {ι : Type*} [Fintype ι] (T : QuadForm)
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (h₂ : ∀ u v w z, T u v w z = -T u v z w)
    (hswap : ∀ u v w z, T u v w z = T w z u v)
    (hcyc : ∀ u v w z, T u v w z + T v w u z + T w u v z = 0)
    {b : OrthonormalBasis ι ℝ W} (htr : ∀ u v, ∑ k, T (b k) u v (b k) = 0)
    (hdim : Module.finrank ℝ W ≤ 5) :
    quadCubicA T + 4 * quadCubicB T =
      8 * LinearMap.trace ℝ (TracelessSymmTwoTensor W) ((quadSecondKindOp T hswap) ^ 3) := by
  have htr_std (u v : W) :
      ∑ k, T (stdOrthonormalBasis ℝ W k) u v (stdOrthonormalBasis ℝ W k) = 0 := by
    rw [sum_contract_first_last_eq T (stdOrthonormalBasis ℝ W) b u v, htr u v]
  have hsyz := quadCubicA_eq_two_mul_quadCubicB_of_finrank_le_five hdim T h₁ h₂ hswap hcyc htr_std
  rw [trace_pow_three_quadSecondKindOp_weyl T h₁ h₂ hswap hcyc htr, hsyz]; ring

/-! ### 4. Curvature-weighted symmetric-action pairing and eigenbasis cubic identity -/

private lemma quadInner_symmActQuad_collapse {ι : Type*} [Fintype ι] (A B : BilinForm ℝ W)
    (T : QuadForm) (h₁ : ∀ u v w z, T u v w z = -T v u w z)
    (h₂ : ∀ u v w z, T u v w z = -T u v z w) (hswap : ∀ u v w z, T u v w z = T w z u v)
    (b : OrthonormalBasis ι ℝ W) :
    quadHilbertSchmidtInner (symmActQuad A T) (symmActQuad B T) =
      4 * (∑ i, ∑ j, ∑ k, ∑ l, T (toEnd A (b i)) (b j) (b k) (b l) *
        T (toEnd B (b i)) (b j) (b k) (b l)) +
      4 * (∑ i, ∑ j, ∑ k, ∑ l, T (toEnd A (b i)) (b j) (b k) (b l) *
        T (b i) (toEnd B (b j)) (b k) (b l)) +
      8 * (∑ i, ∑ j, ∑ k, ∑ l, T (toEnd A (b i)) (b j) (b k) (b l) *
        T (b i) (b j) (toEnd B (b k)) (b l)) := by
  let a₁ (i j k l : ι) := T (toEnd A (b i)) (b j) (b k) (b l)
  let a₂ (i j k l : ι) := T (b i) (toEnd A (b j)) (b k) (b l)
  let a₃ (i j k l : ι) := T (b i) (b j) (toEnd A (b k)) (b l)
  let a₄ (i j k l : ι) := T (b i) (b j) (b k) (toEnd A (b l))
  let c₁ (i j k l : ι) := T (toEnd B (b i)) (b j) (b k) (b l)
  let c₂ (i j k l : ι) := T (b i) (toEnd B (b j)) (b k) (b l)
  let c₃ (i j k l : ι) := T (b i) (b j) (toEnd B (b k)) (b l)
  let c₄ (i j k l : ι) := T (b i) (b j) (b k) (toEnd B (b l))
  rw [quadHilbertSchmidtInner_eq_sum _ _ b]
  have hexp (i j k l : ι) :
      symmActQuad A T (b i) (b j) (b k) (b l) * symmActQuad B T (b i) (b j) (b k) (b l) =
      (a₁ i j k l * c₁ i j k l + a₂ i j k l * c₂ i j k l +
        a₃ i j k l * c₃ i j k l + a₄ i j k l * c₄ i j k l) +
      (a₁ i j k l * c₂ i j k l + a₂ i j k l * c₁ i j k l +
        a₃ i j k l * c₄ i j k l + a₄ i j k l * c₃ i j k l) +
      (a₁ i j k l * c₃ i j k l + a₁ i j k l * c₄ i j k l +
        a₂ i j k l * c₃ i j k l + a₂ i j k l * c₄ i j k l +
        a₃ i j k l * c₁ i j k l + a₃ i j k l * c₂ i j k l +
        a₄ i j k l * c₁ i j k l + a₄ i j k l * c₂ i j k l) := by
    simp only [symmActQuad_apply, a₁, a₂, a₃, a₄, c₁, c₂, c₃, c₄]; ring
  simp only [hexp, Finset.sum_add_distrib]
  have hsw34 (f : ι → ι → ι → ι → ℝ) :
      ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ i, ∑ j, ∑ k, ∑ l, f i j l k :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have h4eq {f g : ι → ι → ι → ι → ℝ} (h : ∀ i j k l, f i j k l = g i j k l) :
      (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ i, ∑ j, ∑ k, ∑ l, g i j k l :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ h i j k l
  have e22 : ∑ i, ∑ j, ∑ k, ∑ l, a₂ i j k l * c₂ i j k l =
      ∑ i, ∑ j, ∑ k, ∑ l, a₁ i j k l * c₁ i j k l :=
    Finset.sum_comm.trans (h4eq fun _ _ _ _ ↦ by
      simp only [a₁, a₂, c₁, c₂]; rw [h₁ (b _) (toEnd A _), h₁ (b _) (toEnd B _)]; ring)
  have e33 : ∑ i, ∑ j, ∑ k, ∑ l, a₃ i j k l * c₃ i j k l =
      ∑ i, ∑ j, ∑ k, ∑ l, a₁ i j k l * c₁ i j k l :=
    (sum4_swap_pairs _).trans (h4eq fun _ _ _ _ ↦ by
      simp only [a₁, a₃, c₁, c₃]
      rw [hswap (b _) (b _) (toEnd A _) (b _), hswap (b _) (b _) (toEnd B _) (b _)])
  have e44 : ∑ i, ∑ j, ∑ k, ∑ l, a₄ i j k l * c₄ i j k l =
      ∑ i, ∑ j, ∑ k, ∑ l, a₁ i j k l * c₁ i j k l := by
    rw [hsw34, ← e33]
    exact h4eq fun _ _ _ _ ↦ by
      simp only [a₃, a₄, c₃, c₄]
      rw [h₂ (b _) (b _) (b _) (toEnd A _), h₂ (b _) (b _) (b _) (toEnd B _)]; ring
  have e21 : ∑ i, ∑ j, ∑ k, ∑ l, a₂ i j k l * c₁ i j k l =
      ∑ i, ∑ j, ∑ k, ∑ l, a₁ i j k l * c₂ i j k l :=
    Finset.sum_comm.trans (h4eq fun _ _ _ _ ↦ by
      simp only [a₁, a₂, c₁, c₂]; rw [h₁ (b _) (toEnd A _), h₁ (toEnd B _) (b _)]; ring)
  have e34 : ∑ i, ∑ j, ∑ k, ∑ l, a₃ i j k l * c₄ i j k l =
      ∑ i, ∑ j, ∑ k, ∑ l, a₁ i j k l * c₂ i j k l :=
    (sum4_swap_pairs _).trans (h4eq fun _ _ _ _ ↦ by
      simp only [a₁, a₃, c₂, c₄]
      rw [hswap (b _) (b _) (toEnd A _) (b _), hswap (b _) (b _) (b _) (toEnd B _)])
  have e43 : ∑ i, ∑ j, ∑ k, ∑ l, a₄ i j k l * c₃ i j k l =
      ∑ i, ∑ j, ∑ k, ∑ l, a₁ i j k l * c₂ i j k l := by
    rw [hsw34, ← e34]
    exact h4eq fun _ _ _ _ ↦ by
      simp only [a₃, a₄, c₃, c₄]
      rw [h₂ (b _) (b _) (b _) (toEnd A _), h₂ (b _) (b _) (toEnd B _) (b _)]; ring
  have e14 : ∑ i, ∑ j, ∑ k, ∑ l, a₁ i j k l * c₄ i j k l =
      ∑ i, ∑ j, ∑ k, ∑ l, a₁ i j k l * c₃ i j k l :=
    (hsw34 _).trans (h4eq fun _ _ _ _ ↦ by
      simp only [a₁, c₃, c₄]
      rw [h₂ (toEnd A _) (b _) (b _) (b _), h₂ (b _) (b _) (b _) (toEnd B _)]; ring)
  have e23 : ∑ i, ∑ j, ∑ k, ∑ l, a₂ i j k l * c₃ i j k l =
      ∑ i, ∑ j, ∑ k, ∑ l, a₁ i j k l * c₃ i j k l :=
    Finset.sum_comm.trans (h4eq fun _ _ _ _ ↦ by
      simp only [a₁, a₂, c₃]
      rw [h₁ (b _) (toEnd A _) (b _) (b _), h₁ (b _) (b _) (toEnd B _) (b _)]; ring)
  have e24 : ∑ i, ∑ j, ∑ k, ∑ l, a₂ i j k l * c₄ i j k l =
      ∑ i, ∑ j, ∑ k, ∑ l, a₁ i j k l * c₃ i j k l := by
    rw [Finset.sum_comm, ← e14]
    exact h4eq fun _ _ _ _ ↦ by
      simp only [a₁, a₂, c₄]
      rw [h₁ (b _) (toEnd A _) (b _) (b _), h₁ (b _) (b _) (b _) (toEnd B _)]; ring
  have e31 : ∑ i, ∑ j, ∑ k, ∑ l, a₃ i j k l * c₁ i j k l =
      ∑ i, ∑ j, ∑ k, ∑ l, a₁ i j k l * c₃ i j k l :=
    (sum4_swap_pairs _).trans (h4eq fun _ _ _ _ ↦ by
      simp only [a₁, a₃, c₁, c₃]
      rw [hswap (b _) (b _) (toEnd A _) (b _), hswap (toEnd B _) (b _) (b _) (b _)])
  have e32 : ∑ i, ∑ j, ∑ k, ∑ l, a₃ i j k l * c₂ i j k l =
      ∑ i, ∑ j, ∑ k, ∑ l, a₁ i j k l * c₃ i j k l := by
    rw [sum4_swap_pairs, ← e14]
    exact h4eq fun _ _ _ _ ↦ by
      simp only [a₁, a₃, c₂, c₄]
      rw [hswap (b _) (b _) (toEnd A _) (b _), hswap (b _) (toEnd B _) (b _) (b _)]
  have e41 : ∑ i, ∑ j, ∑ k, ∑ l, a₄ i j k l * c₁ i j k l =
      ∑ i, ∑ j, ∑ k, ∑ l, a₁ i j k l * c₃ i j k l := by
    rw [hsw34, ← e31]
    exact h4eq fun _ _ _ _ ↦ by
      simp only [a₃, a₄, c₁]
      rw [h₂ (b _) (b _) (b _) (toEnd A _), h₂ (toEnd B _) (b _) (b _) (b _)]; ring
  have e42 : ∑ i, ∑ j, ∑ k, ∑ l, a₄ i j k l * c₂ i j k l =
      ∑ i, ∑ j, ∑ k, ∑ l, a₁ i j k l * c₃ i j k l := by
    rw [hsw34, ← e32]
    exact h4eq fun _ _ _ _ ↦ by
      simp only [a₃, a₄, c₂]
      rw [h₂ (b _) (b _) (b _) (toEnd A _), h₂ (b _) (toEnd B _) (b _) (b _)]; ring
  rw [e22, e33, e44, e21, e34, e43, e14, e23, e24, e31, e32, e41, e42]; ring

private lemma sum6_half_add {ι : Type*} [Fintype ι]
    (A B C : ι → ι → ι → ι → ι → ι → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
        A i j k l p q * ((1 / 2 : ℝ) * (B i j k l p q + C i j k l p q)) =
      (1 / 2 : ℝ) * (∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, A i j k l p q * B i j k l p q) +
      (1 / 2 : ℝ) * (∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, A i j k l p q * C i j k l p q) := by
  have h1 (i j k l p q : ι) :
      A i j k l p q * ((1 / 2 : ℝ) * (B i j k l p q + C i j k l p q)) =
        (1 / 2 : ℝ) * (A i j k l p q * B i j k l p q) +
        (1 / 2 : ℝ) * (A i j k l p q * C i j k l p q) := by ring
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma sum_pull_quadSecondKindOp {ι μ : Type*} [Fintype ι] [Fintype μ]
    (T : QuadForm)
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (h₂ : ∀ u v w z, T u v w z = -T u v z w)
    (hswap : ∀ u v w z, T u v w z = T w z u v)
    {b : OrthonormalBasis ι ℝ W} (htr : ∀ u v, ∑ k, T (b k) u v (b k) = 0)
    (S : OrthonormalBasis μ ℝ (TracelessSymmTwoTensor W))
    (F G : ι → ι → ι → ι → ι → ℝ)
    (a₁ a₂ : ι → ι → ι → ι → ι) :
    ∑ m, ∑ i, ∑ j, ∑ k, ∑ l,
        (∑ p, (S m).toBilinForm (b (a₁ i j k l)) (b p) * F i j k l p) *
        (∑ q, (quadSecondKindOp T hswap (S m)).toBilinForm (b (a₂ i j k l)) (b q) *
          G i j k l q) =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q, F i j k l p * G i j k l q *
        ((1 / 2 : ℝ) * (T (b (a₂ i j k l)) (b (a₁ i j k l)) (b q) (b p) +
          T (b (a₂ i j k l)) (b p) (b q) (b (a₁ i j k l)))) := by
  rw [sum_pull_m_4]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hm (m : μ) :
      (∑ p, (S m).toBilinForm (b (a₁ i j k l)) (b p) * F i j k l p) *
        (∑ q, (quadSecondKindOp T hswap (S m)).toBilinForm (b (a₂ i j k l)) (b q) *
          G i j k l q) =
      ∑ p, ∑ q, (F i j k l p * G i j k l q) *
        ((S m).toBilinForm (b (a₁ i j k l)) (b p) *
          (quadSecondKindOp T hswap (S m)).toBilinForm (b (a₂ i j k l)) (b q)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hm]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm.trans
    (Finset.sum_congr rfl fun q _ ↦ ?_)
  rw [← Finset.mul_sum, sum_mul_quadSecondKindOp_apply T h₁ h₂ hswap htr S]

private lemma sum_quadSecondKindOp_c12 {ι μ : Type*} [Fintype ι] [Fintype μ]
    (T : QuadForm)
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (h₂ : ∀ u v w z, T u v w z = -T u v z w)
    (hswap : ∀ u v w z, T u v w z = T w z u v)
    (hcyc : ∀ u v w z, T u v w z + T v w u z + T w u v z = 0)
    {b : OrthonormalBasis ι ℝ W} (htr : ∀ u v, ∑ k, T (b k) u v (b k) = 0)
    (S : OrthonormalBasis μ ℝ (TracelessSymmTwoTensor W)) :
    ∑ m, ∑ i, ∑ j, ∑ k, ∑ l,
        T (toEnd (S m).toBilinForm (b i)) (b j) (b k) (b l) *
          T (b i) (toEnd (quadSecondKindOp T hswap (S m)).toBilinForm (b j)) (b k) (b l) =
      (3 / 4 : ℝ) * quadCubicA T := by
  have ht1 (A : BilinForm ℝ W) (i j k l : ι) : T (toEnd A (b i)) (b j) (b k) (b l) =
      ∑ p, A (b i) (b p) * T (b p) (b j) (b k) (b l) := by
    simp only [toEnd_apply_eq_sum A b (b i), map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
  have ht2 (A : BilinForm ℝ W) (i j k l : ι) : T (b i) (toEnd A (b j)) (b k) (b l) =
      ∑ q, A (b j) (b q) * T (b i) (b q) (b k) (b l) := by
    simp only [toEnd_apply_eq_sum A b (b j), map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
  simp_rw [ht1, ht2]
  rw [sum_pull_quadSecondKindOp T h₁ h₂ hswap htr S
      (fun _ j k l p ↦ T (b p) (b j) (b k) (b l))
      (fun i _ k l q ↦ T (b i) (b q) (b k) (b l))
      (fun i _ _ _ ↦ i) (fun _ j _ _ ↦ j),
    sum6_half_add]
  have hp1 : ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
        T (b p) (b j) (b k) (b l) * T (b i) (b q) (b k) (b l) * T (b j) (b i) (b q) (b p) =
      (1 / 2 : ℝ) * quadCubicA T := by
    rw [← sum6_pair_split_half_quadCubicA T h₁ hswap hcyc b]
    refine sum6_reindex
      (fun a ↦ T (b (a 4)) (b (a 1)) (b (a 2)) (b (a 3)) *
        T (b (a 0)) (b (a 5)) (b (a 2)) (b (a 3)) *
        T (b (a 1)) (b (a 0)) (b (a 5)) (b (a 4)))
      (fun a ↦ T (b (a 4)) (b (a 5)) (b (a 0)) (b (a 1)) *
        T (b (a 4)) (b (a 5)) (b (a 2)) (b (a 3)) *
        T (b (a 0)) (b (a 2)) (b (a 1)) (b (a 3)))
      (Equiv.ofBijective ![1, 4, 0, 5, 2, 3] (by decide)) fun a ↦ ?_
    let π : Equiv.Perm (Fin 6) := Equiv.ofBijective ![1, 4, 0, 5, 2, 3] (by decide)
    have hπ : π 0 = 1 ∧ π 1 = 4 ∧ π 2 = 0 ∧ π 3 = 5 ∧ π 4 = 2 ∧ π 5 = 3 := by decide
    dsimp only [π] at hπ
    simp only [Function.comp_apply, hπ]
    rw [h₁ (b (a 4)) (b (a 1)) (b (a 2)) (b (a 3)),
      hswap (b (a 1)) (b (a 4)) (b (a 2)) (b (a 3)),
      hswap (b (a 0)) (b (a 5)) (b (a 2)) (b (a 3)),
      h₂ (b (a 1)) (b (a 0)) (b (a 5)) (b (a 4))]; ring
  have hp2 : ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
        T (b p) (b j) (b k) (b l) * T (b i) (b q) (b k) (b l) * T (b j) (b p) (b q) (b i) =
      quadCubicA T := by
    rw [quadCubicA_eq_sum T b]
    refine sum6_reindex
      (fun a ↦ T (b (a 4)) (b (a 1)) (b (a 2)) (b (a 3)) *
        T (b (a 0)) (b (a 5)) (b (a 2)) (b (a 3)) *
        T (b (a 1)) (b (a 4)) (b (a 5)) (b (a 0)))
      (fun a ↦ T (b (a 0)) (b (a 1)) (b (a 2)) (b (a 3)) *
        T (b (a 2)) (b (a 3)) (b (a 4)) (b (a 5)) *
        T (b (a 4)) (b (a 5)) (b (a 0)) (b (a 1)))
      (Equiv.ofBijective ![4, 1, 2, 3, 0, 5] (by decide)) fun a ↦ ?_
    let π : Equiv.Perm (Fin 6) := Equiv.ofBijective ![4, 1, 2, 3, 0, 5] (by decide)
    have hπ : π 0 = 4 ∧ π 1 = 1 ∧ π 2 = 2 ∧ π 3 = 3 ∧ π 4 = 0 ∧ π 5 = 5 := by decide
    dsimp only [π] at hπ
    simp only [Function.comp_apply, hπ]
    rw [hswap (b (a 0)) (b (a 5)) (b (a 2)) (b (a 3)),
      h₁ (b (a 1)) (b (a 4)) (b (a 5)) (b (a 0)),
      h₂ (b (a 4)) (b (a 1)) (b (a 5)) (b (a 0)),
      hswap (b (a 4)) (b (a 1)) (b (a 0)) (b (a 5))]; ring
  rw [hp1, hp2]; ring

private lemma sum_quadSecondKindOp_c13 {ι μ : Type*} [Fintype ι] [Fintype μ]
    (T : QuadForm)
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (h₂ : ∀ u v w z, T u v w z = -T u v z w)
    (hswap : ∀ u v w z, T u v w z = T w z u v)
    (hcyc : ∀ u v w z, T u v w z + T v w u z + T w u v z = 0)
    {b : OrthonormalBasis ι ℝ W} (htr : ∀ u v, ∑ k, T (b k) u v (b k) = 0)
    (S : OrthonormalBasis μ ℝ (TracelessSymmTwoTensor W)) :
    ∑ m, ∑ i, ∑ j, ∑ k, ∑ l,
        T (toEnd (S m).toBilinForm (b i)) (b j) (b k) (b l) *
          T (b i) (b j) (toEnd (quadSecondKindOp T hswap (S m)).toBilinForm (b k)) (b l) =
      (1 / 4 : ℝ) * quadCubicA T - (1 / 2 : ℝ) * quadCubicB T := by
  have ht1 (A : BilinForm ℝ W) (i j k l : ι) : T (toEnd A (b i)) (b j) (b k) (b l) =
      ∑ p, A (b i) (b p) * T (b p) (b j) (b k) (b l) := by
    simp only [toEnd_apply_eq_sum A b (b i), map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
  have ht3 (A : BilinForm ℝ W) (i j k l : ι) : T (b i) (b j) (toEnd A (b k)) (b l) =
      ∑ q, A (b k) (b q) * T (b i) (b j) (b q) (b l) := by
    simp only [toEnd_apply_eq_sum A b (b k), map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
  simp_rw [ht1, ht3]
  rw [sum_pull_quadSecondKindOp T h₁ h₂ hswap htr S
      (fun _ j k l p ↦ T (b p) (b j) (b k) (b l))
      (fun i j _ l q ↦ T (b i) (b j) (b q) (b l))
      (fun i _ _ _ ↦ i) (fun _ _ k _ ↦ k),
    sum6_half_add]
  have hq1 : ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
        T (b p) (b j) (b k) (b l) * T (b i) (b j) (b q) (b l) * T (b k) (b i) (b q) (b p) =
      -(quadCubicB T - (1 / 4 : ℝ) * quadCubicA T) := by
    rw [← sum6_prism_eq T h₁ h₂ hswap hcyc b]
    simp_rw [← Finset.sum_neg_distrib]
    refine sum6_reindex
      (fun a ↦ T (b (a 4)) (b (a 1)) (b (a 2)) (b (a 3)) *
        T (b (a 0)) (b (a 1)) (b (a 5)) (b (a 3)) *
        T (b (a 2)) (b (a 0)) (b (a 5)) (b (a 4)))
      (fun a ↦ -(T (b (a 0)) (b (a 5)) (b (a 1)) (b (a 4)) *
        T (b (a 2)) (b (a 4)) (b (a 3)) (b (a 5)) *
        T (b (a 0)) (b (a 2)) (b (a 1)) (b (a 3))))
      (Equiv.ofBijective ![2, 4, 0, 5, 1, 3] (by decide)) fun a ↦ ?_
    let π : Equiv.Perm (Fin 6) := Equiv.ofBijective ![2, 4, 0, 5, 1, 3] (by decide)
    have hπ : π 0 = 2 ∧ π 1 = 4 ∧ π 2 = 0 ∧ π 3 = 5 ∧ π 4 = 1 ∧ π 5 = 3 := by decide
    dsimp only [π] at hπ
    simp only [Function.comp_apply, hπ]
    rw [hswap (b (a 4)) (b (a 1)) (b (a 2)) (b (a 3)),
      h₂ (b (a 2)) (b (a 0)) (b (a 5)) (b (a 4))]; ring
  have hq2 : ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
        T (b p) (b j) (b k) (b l) * T (b i) (b j) (b q) (b l) * T (b k) (b p) (b q) (b i) =
      (1 / 4 : ℝ) * quadCubicA T := by
    rw [← sum6_split_pair_eq T h₁ h₂ hswap hcyc b]
    refine sum6_reindex
      (fun a ↦ T (b (a 4)) (b (a 1)) (b (a 2)) (b (a 3)) *
        T (b (a 0)) (b (a 1)) (b (a 5)) (b (a 3)) *
        T (b (a 2)) (b (a 4)) (b (a 5)) (b (a 0)))
      (fun a ↦ T (b (a 0)) (b (a 1)) (b (a 4)) (b (a 5)) *
        T (b (a 2)) (b (a 4)) (b (a 3)) (b (a 5)) *
        T (b (a 0)) (b (a 2)) (b (a 1)) (b (a 3)))
      (Equiv.ofBijective ![2, 4, 3, 1, 5, 0] (by decide)) fun a ↦ ?_
    let π : Equiv.Perm (Fin 6) := Equiv.ofBijective ![2, 4, 3, 1, 5, 0] (by decide)
    have hπ : π 0 = 2 ∧ π 1 = 4 ∧ π 2 = 3 ∧ π 3 = 1 ∧ π 4 = 5 ∧ π 5 = 0 := by decide
    dsimp only [π] at hπ
    simp only [Function.comp_apply, hπ]
    rw [hswap (b (a 4)) (b (a 1)) (b (a 2)) (b (a 3)),
      h₁ (b (a 0)) (b (a 1)) (b (a 5)) (b (a 3)),
      h₂ (b (a 1)) (b (a 0)) (b (a 5)) (b (a 3)),
      hswap (b (a 1)) (b (a 0)) (b (a 3)) (b (a 5))]; ring
  rw [hq1, hq2]; ring

/-- **Curvature-weighted symmetric-action inner-product identity**: for any trace-free algebraic
curvature tensor `T` on `W` and any orthonormal basis `S` of `TracelessSymmTwoTensor W`,
`∑ m, ∑ k, ⟪quadSecondKindOp T (S m), S k⟫ * ⟪S_m · T, S_k · T⟫_HS = 5 A(T) - 4 B(T)`. -/
theorem sum_inner_quadSecondKindOp_symmActQuad_weyl {ι μ : Type*} [Fintype ι] [Fintype μ]
    (T : QuadForm)
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (h₂ : ∀ u v w z, T u v w z = -T u v z w)
    (hswap : ∀ u v w z, T u v w z = T w z u v)
    (hcyc : ∀ u v w z, T u v w z + T v w u z + T w u v z = 0)
    {b : OrthonormalBasis ι ℝ W} (htr : ∀ u v, ∑ k, T (b k) u v (b k) = 0)
    (S : OrthonormalBasis μ ℝ (TracelessSymmTwoTensor W)) :
    ∑ m, ∑ k, ⟪quadSecondKindOp T hswap (S m), S k⟫_ℝ *
        quadHilbertSchmidtInner (symmActQuad (S m).toBilinForm T)
          (symmActQuad (S k).toBilinForm T) =
      5 * quadCubicA T - 4 * quadCubicB T := by
  let L := quadSecondKindOp T hswap
  have hk_collapse (m : μ) :
      ∑ k, ⟪quadSecondKindOp T hswap (S m), S k⟫_ℝ *
          quadHilbertSchmidtInner (symmActQuad (S m).toBilinForm T)
            (symmActQuad (S k).toBilinForm T) =
        quadHilbertSchmidtInner (symmActQuad (S m).toBilinForm T)
          (symmActQuad (L (S m)).toBilinForm T) := by
    let φ : TracelessSymmTwoTensor W →ₗ[ℝ] ℝ :=
      { toFun := fun Z ↦ quadHilbertSchmidtInner (symmActQuad (S m).toBilinForm T)
          (symmActQuad Z.toBilinForm T)
        map_add' := fun Z₁ Z₂ ↦ by
          rw [TracelessSymmTwoTensor.toBilinForm_add, symmActQuad_add_left,
            quadHilbertSchmidtInner_add_right]
        map_smul' := fun c Z ↦ by
          rw [TracelessSymmTwoTensor.toBilinForm_smul, symmActQuad_smul_left,
            quadHilbertSchmidtInner_smul_right, RingHom.id_apply, smul_eq_mul] }
    have hrepr := congrArg φ (S.sum_repr' (L (S m)))
    simp only [map_sum, map_smul, smul_eq_mul, φ, LinearMap.coe_mk, AddHom.coe_mk] at hrepr
    rw [← hrepr]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm]
  simp_rw [hk_collapse, quadInner_symmActQuad_collapse _ _ T h₁ h₂ hswap b,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  have ht1 (A : BilinForm ℝ W) (i j k l : ι) : T (toEnd A (b i)) (b j) (b k) (b l) =
      ∑ p, A (b i) (b p) * T (b p) (b j) (b k) (b l) := by
    simp only [toEnd_apply_eq_sum A b (b i), map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
  have hD : ∑ m, ∑ i, ∑ j, ∑ k, ∑ l,
      T (toEnd (S m).toBilinForm (b i)) (b j) (b k) (b l) *
        T (toEnd (L (S m)).toBilinForm (b i)) (b j) (b k) (b l) = 0 := by
    simp_rw [ht1]
    dsimp only [L]
    rw [sum_pull_quadSecondKindOp T h₁ h₂ hswap htr S
      (fun _ j k l p ↦ T (b p) (b j) (b k) (b l))
      (fun _ j k l q ↦ T (b q) (b j) (b k) (b l)) (fun i _ _ _ ↦ i) (fun i _ _ _ ↦ i)]
    have hdiag (u v w : W) : T u u v w = 0 := by linarith [h₁ u u v w]
    simp_rw [hdiag, zero_add]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hfac (i : ι) :
        T (b p) (b j) (b k) (b l) * T (b q) (b j) (b k) (b l) *
          ((1 / 2 : ℝ) * T (b i) (b p) (b q) (b i)) =
        (T (b p) (b j) (b k) (b l) * T (b q) (b j) (b k) (b l) * (1 / 2 : ℝ)) *
          T (b i) (b p) (b q) (b i) := by ring
    simp_rw [hfac, ← Finset.mul_sum, htr (b p) (b q), mul_zero]
  rw [hD, sum_quadSecondKindOp_c12 T h₁ h₂ hswap hcyc htr S,
    sum_quadSecondKindOp_c13 T h₁ h₂ hswap hcyc htr S]; ring

/-- **Eigenbasis cubic identity for the algebraic curvature operator of the second kind**: for any
trace-free algebraic curvature tensor `T` on `W` and any orthonormal eigenbasis `S` of
`quadSecondKindOp T hswap` with eigenvalues `μ_val`,
`∑ j, μ_val j * ‖S_j · T‖_HS² + 16 * ∑ j, (μ_val j) ^ 3 = 3 * (A(T) + 4 B(T))`. -/
theorem sum_eigenvalue_mul_quadHilbertSchmidtNormSq_symmActQuad_weyl
    {ι μ : Type*} [Fintype ι] [Fintype μ] (T : QuadForm)
    (h₁ : ∀ u v w z, T u v w z = -T v u w z) (h₂ : ∀ u v w z, T u v w z = -T u v z w)
    (hswap : ∀ u v w z, T u v w z = T w z u v)
    (hcyc : ∀ u v w z, T u v w z + T v w u z + T w u v z = 0)
    {b : OrthonormalBasis ι ℝ W} (htr : ∀ u v, ∑ k, T (b k) u v (b k) = 0)
    (S : OrthonormalBasis μ ℝ (TracelessSymmTwoTensor W)) (μ_val : μ → ℝ)
    (heig : ∀ j, quadSecondKindOp T hswap (S j) = μ_val j • S j) :
    ∑ j, μ_val j * quadHilbertSchmidtNormSq (symmActQuad (S j).toBilinForm T) +
        16 * ∑ j, (μ_val j) ^ 3 =
      3 * (quadCubicA T + 4 * quadCubicB T) := by
  classical
  have hact : ∑ j, μ_val j * quadHilbertSchmidtNormSq (symmActQuad (S j).toBilinForm T) =
      5 * quadCubicA T - 4 * quadCubicB T := by
    rw [← sum_inner_quadSecondKindOp_symmActQuad_weyl T h₁ h₂ hswap hcyc htr S]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hk (k : μ) : ⟪quadSecondKindOp T hswap (S j), S k⟫_ℝ *
          quadHilbertSchmidtInner (symmActQuad (S j).toBilinForm T)
            (symmActQuad (S k).toBilinForm T) =
        if j = k then μ_val j * quadHilbertSchmidtInner (symmActQuad (S j).toBilinForm T)
          (symmActQuad (S k).toBilinForm T) else 0 := by
      rw [heig j, real_inner_smul_left, orthonormal_iff_ite.mp S.orthonormal j k]
      split_ifs <;> ring
    simp only [hk, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, quadHilbertSchmidtNormSq_def]
  have htr3 : ∑ j, (μ_val j) ^ 3 = -(1 / 8 : ℝ) * quadCubicA T + quadCubicB T := by
    rw [← trace_pow_three_quadSecondKindOp_weyl T h₁ h₂ hswap hcyc htr,
      LinearMap.trace_eq_sum_inner _ S]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heig3 : ((quadSecondKindOp T hswap) ^ 3) (S j) = (μ_val j) ^ 3 • S j := by
      rw [pow_three]
      change quadSecondKindOp T hswap
          (quadSecondKindOp T hswap (quadSecondKindOp T hswap (S j))) = (μ_val j) ^ 3 • S j
      simp only [heig j, map_smul, smul_smul]; congr 1; ring
    have h1 : ⟪S j, S j⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, S.orthonormal.1 j, one_pow]
    rw [heig3, real_inner_smul_right, h1, mul_one]
  rw [hact, htr3]; ring

end SecondKindCubic

end LinearMap.BilinForm

end
