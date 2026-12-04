/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.NumericalRange
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Sectorial Complex Matrices, Half-Plane Angles, and Congruence Helpers

Foundational definitions and invariance APIs for sectorial complex matrices ($0 \notin W(A)$)
and continuous-branch half-plane angles:

1. **Sectoriality & open-half-plane separation**: `Matrix.IsSectorial`, invertibility,
   $*$-congruence, reindexing, and isometric-compression invariance, dimension bounds for
   isometries and full-column-rank matrices (`Matrix.card_le_of_conjTranspose_mul_self_eq_one`,
   `Matrix.card_le_of_rank_eq`), and the open-half-plane separation theorem
   (`Matrix.IsSectorial.exists_unit_re_mul_pos`,
   `Matrix.IsSectorial.exists_angle_re_exp_mul_pos`).
2. **Continuous-branch half-plane argument**: `Matrix.halfPlaneAngle`, scaling and $e^{i \theta}$
   inversion identities, $(c - \pi/2, c + \pi/2)$ bounds, $\arctan$ representation, and weighted
   complex-sum bounds `Matrix.halfPlaneAngle_weighted_sum_bounds`.
3. **Open-half-plane containment**: `Matrix.IsInHalfPlane`, quadratic-form characterization,
   $*$-congruence, reindexing, isometric, and full-column-rank compression invariance, and shared
   diagonal/charpoly congruence helpers (`Matrix.sectorial_*`).

## Main declarations

- `Matrix.IsSectorial`, `Matrix.isSectorial_def`, `Matrix.isSectorial_iff`,
  `Matrix.isSectorial_iff_forall_norm_eq_one`, `Matrix.isSectorial_iff_forall_dotProduct_ne_zero`,
  `Matrix.isSectorial_of_isEmpty`, `Matrix.isSectorial_conjTranspose_iff`,
  `Matrix.IsSectorial.isUnit`, `Matrix.IsSectorial.det_ne_zero`, `Matrix.IsSectorial.inv`,
  `Matrix.IsSectorial.conjTranspose_mul_mul`, `Matrix.isSectorial_conjTranspose_mul_mul_iff`,
  `Matrix.IsSectorial.reindex`, `Matrix.isSectorial_reindex_iff`,
  `Matrix.IsSectorial.conjTranspose_mul_mul_of_isometry`,
  `Matrix.IsSectorial.exists_unit_re_mul_pos`, `Matrix.IsSectorial.exists_angle_re_exp_mul_pos`,
  `Matrix.card_le_of_conjTranspose_mul_self_eq_one`, `Matrix.card_le_of_rank_eq`.
- `Matrix.halfPlaneAngle`, `Matrix.halfPlaneAngle_def`, `Matrix.halfPlaneAngle_zero`,
  `Matrix.halfPlaneAngle_real_mul`, `Matrix.halfPlaneAngle_exp_mul_I`,
  `Matrix.exp_I_mul_halfPlaneAngle_of_norm_eq_one`, `Matrix.halfPlaneAngle_mem_Ioo`,
  `Matrix.halfPlaneAngle_eq_add_arctan`, `Matrix.halfPlaneAngle_weighted_sum_bounds`.
- `Matrix.IsInHalfPlane`, `Matrix.isInHalfPlane_def`, `Matrix.isInHalfPlane_iff`,
  `Matrix.IsInHalfPlane.isSectorial`, `Matrix.isInHalfPlane_iff_forall_dotProduct_pos`,
  `Matrix.IsInHalfPlane.conjTranspose_mul_mul`, `Matrix.isInHalfPlane_conjTranspose_mul_mul_iff`,
  `Matrix.IsInHalfPlane.reindex`, `Matrix.isInHalfPlane_reindex_iff`,
  `Matrix.IsInHalfPlane.conjTranspose_mul_mul_of_isometry`,
  `Matrix.IsInHalfPlane.conjTranspose_mul_mul_of_rank_eq`.
- Shared congruence and spectral helpers `Matrix.sectorial_inner_eq_dotProduct`,
  `Matrix.sectorial_normalize_dotProduct`, `Matrix.sectorial_mulVec_injective_of_isUnit`,
  `Matrix.sectorial_isUnit_of_mulVec_injective`,
  `Matrix.sectorial_conjTranspose_mul_mul_inv_eq`,
  `Matrix.sectorial_mulVec_injective_of_rank_eq`,
  `Matrix.sectorial_rank_eq_card_of_mulVec_injective`,
  `Matrix.sectorial_mulVec_injective_of_isometry`, `Matrix.sectorial_isUnit_diagonal_iff`,
  `Matrix.sectorial_inv_diagonal`, `Matrix.sectorial_embMatrix_conjTranspose_diagonal_mul`,
  `Matrix.sectorial_exists_permMatrix_of_perm`,
  `Matrix.sectorial_dotProduct_conjTranspose_diagonal_mul`,
  `Matrix.sectorial_isInHalfPlane_of_decomp`,
  `Matrix.sectorial_re_unit_mul_diag_pos_of_decomp`,
  `Matrix.sectorial_charpoly_inv_conj_diagonal`, `Matrix.sectorial_roots_charpoly_diagonal`,
  `Matrix.sectorial_multiset_map_eq_of_injOn`.
-/

public section

noncomputable section

open Complex Matrix Polynomial Set
open scoped InnerProductSpace

namespace Matrix

/-! ### 1. Inner-Product, Injectivity, and Congruence Helpers -/

section Helpers

/-- Rewrites a Euclidean inner product `⟪x, A.toEuclideanLin y⟫_ℂ` as
`star x.ofLp ⬝ᵥ A *ᵥ y.ofLp`. -/
theorem sectorial_inner_eq_dotProduct {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) (x : EuclideanSpace ℂ m) (y : EuclideanSpace ℂ n) :
    ⟪x, A.toEuclideanLin y⟫_ℂ = star x.ofLp ⬝ᵥ A *ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def, dotProduct,
    Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Normalizes a nonzero vector `v : n → ℂ` to a unit vector `u` in `EuclideanSpace ℂ n`
representing `star v ⬝ᵥ A *ᵥ v` as a positive scalar multiple of `⟪u, A.toEuclideanLin u⟫_ℂ`. -/
theorem sectorial_normalize_dotProduct {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    {v : n → ℂ} (hv : v ≠ 0) :
    ∃ u : EuclideanSpace ℂ n, ‖u‖ = 1 ∧
      star v ⬝ᵥ A *ᵥ v = ((‖WithLp.toLp 2 v‖ ^ 2 : ℝ) : ℂ) * ⟪u, A.toEuclideanLin u⟫_ℂ := by
  let x : EuclideanSpace ℂ n := WithLp.toLp 2 v
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr fun h ↦ hv (congrArg WithLp.ofLp h)
  let u : EuclideanSpace ℂ n := ((‖x‖ : ℂ)⁻¹) • x
  refine ⟨u, by rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnx.le,
    inv_mul_cancel₀ hnx.ne'], ?_⟩
  rw [← sectorial_inner_eq_dotProduct A x x]
  conv_lhs => rw [(smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hnx.ne') x).symm]
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, ← sq]

/-- Left multiplication by an invertible square matrix `A` is injective on `n → ℂ`. -/
theorem sectorial_mulVec_injective_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsUnit A) : Function.Injective A.mulVecLin := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  intro v₁ v₂ h
  have hsub : A *ᵥ (v₁ - v₂) = 0 := by rw [mulVec_sub]; exact sub_eq_zero.mpr h
  exact sub_eq_zero.mp <| calc
    v₁ - v₂ = (A⁻¹ * A) *ᵥ (v₁ - v₂) := by rw [nonsing_inv_mul A hdet, one_mulVec]
    _ = A⁻¹ *ᵥ (A *ᵥ (v₁ - v₂)) := (mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hsub, mulVec_zero]

/-- A square complex matrix whose `mulVecLin` is injective is invertible (`IsUnit A`). -/
theorem sectorial_isUnit_of_mulVec_injective {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hinj : Function.Injective A.mulVecLin) : IsUnit A := by
  have hinj' : Function.Injective (Matrix.toLin' A) := fun v₁ v₂ h ↦
    hinj (by simpa only [Matrix.toLin'_apply, Matrix.mulVecLin_apply] using h)
  have hdet : LinearMap.det (Matrix.toLin' A) ≠ 0 :=
    (LinearEquiv.ofBijective (Matrix.toLin' A)
      ⟨hinj', LinearMap.injective_iff_surjective.mp hinj'⟩).isUnit_det'.ne_zero
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← LinearMap.det_toLin']; exact hdet

/-- Inverting a $*$-congruence `(Q⁻¹)ᴴ * (Qᴴ * A * Q) * Q⁻¹ = A` for invertible `Q`. -/
theorem sectorial_conjTranspose_mul_mul_inv_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A Q : Matrix n n ℂ} (hQ : IsUnit Q) : (Q⁻¹)ᴴ * (Qᴴ * A * Q) * Q⁻¹ = A := by
  have hdet : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hQ
  calc (Q⁻¹)ᴴ * (Qᴴ * A * Q) * Q⁻¹
      = ((Q * Q⁻¹)ᴴ * A) * (Q * Q⁻¹) := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = A := by rw [mul_nonsing_inv Q hdet, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- A full-column-rank matrix `C : Matrix n m ℂ` (`C.rank = Fintype.card m`) has injective
`mulVecLin`. -/
theorem sectorial_mulVec_injective_of_rank_eq {m n : Type*} [Fintype m]
    {C : Matrix n m ℂ} (hC : C.rank = Fintype.card m) : Function.Injective C.mulVecLin := by
  have hsum := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
  rw [Module.finrank_pi] at hsum
  have hrk : Module.finrank ℂ (LinearMap.range C.mulVecLin) = Fintype.card m := hC
  have hker : Module.finrank ℂ (LinearMap.ker C.mulVecLin) = 0 := by omega
  rw [Submodule.finrank_eq_zero] at hker; exact LinearMap.ker_eq_bot.mp hker

/-- A matrix `C : Matrix n m ℂ` with injective `mulVecLin` has full column rank
`C.rank = Fintype.card m`. -/
theorem sectorial_rank_eq_card_of_mulVec_injective {m n : Type*} [Fintype m]
    {C : Matrix n m ℂ} (hinj : Function.Injective C.mulVecLin) :
    C.rank = Fintype.card m := by
  have hsum := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
  rw [Module.finrank_pi, LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero] at hsum
  exact hsum

/-- An isometric matrix `U : Matrix n m ℂ` (`Uᴴ * U = 1`) has injective `mulVecLin`. -/
theorem sectorial_mulVec_injective_of_isometry {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {U : Matrix n m ℂ} (hU : Uᴴ * U = 1) : Function.Injective U.mulVecLin := by
  intro v₁ v₂ h
  have hsub : U *ᵥ (v₁ - v₂) = 0 := by rw [mulVec_sub]; exact sub_eq_zero.mpr h
  exact sub_eq_zero.mp <| calc
    v₁ - v₂ = (Uᴴ * U) *ᵥ (v₁ - v₂) := by rw [hU, one_mulVec]
    _ = Uᴴ *ᵥ (U *ᵥ (v₁ - v₂)) := (mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hsub, mulVec_zero]

/-- If `U : Matrix n m ℂ` satisfies `Uᴴ * U = 1`, then `Fintype.card m ≤ Fintype.card n`. -/
theorem card_le_of_conjTranspose_mul_self_eq_one {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] {U : Matrix n m ℂ} (hU : Uᴴ * U = 1) : Fintype.card m ≤ Fintype.card n := by
  simpa only [Module.finrank_pi] using
    LinearMap.finrank_le_finrank_of_injective (sectorial_mulVec_injective_of_isometry hU)

/-- If `C : Matrix n m ℂ` has full column rank `C.rank = Fintype.card m`, then
`Fintype.card m ≤ Fintype.card n`. -/
theorem card_le_of_rank_eq {m n : Type*} [Fintype m] [Fintype n]
    {C : Matrix n m ℂ} (hC : C.rank = Fintype.card m) : Fintype.card m ≤ Fintype.card n := by
  simpa only [Module.finrank_pi] using
    LinearMap.finrank_le_finrank_of_injective (sectorial_mulVec_injective_of_rank_eq hC)

/-- A diagonal matrix over a commutative ring is a unit iff every diagonal entry is a unit. -/
theorem sectorial_isUnit_diagonal_iff {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (d : n → R) : IsUnit (diagonal d) ↔ ∀ i, IsUnit (d i) := by
  rw [isUnit_iff_isUnit_det, det_diagonal, IsUnit.prod_iff]
  simp only [Finset.mem_univ, forall_true_left]

/-- Inversion formula for a diagonal matrix with all entries nonzero. -/
theorem sectorial_inv_diagonal {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Field 𝕜]
    (d : n → 𝕜) (hd : ∀ i, d i ≠ 0) : (diagonal d)⁻¹ = diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hd i)

/-- Reindexing a diagonal matrix via `J b a = if b = f a then 1 else 0` gives
`Jᴴ * diagonal g * J = diagonal (fun a ↦ g (f a))`. -/
theorem sectorial_embMatrix_conjTranspose_diagonal_mul {α β : Type*} [DecidableEq α]
    [Fintype β] [DecidableEq β] (f : α ↪ β) (g : β → ℂ) :
    let J : Matrix β α ℂ := Matrix.of fun b a ↦ if b = f a then 1 else 0
    Jᴴ * diagonal g * J = diagonal (fun a ↦ g (f a)) := by
  intro J; ext i j; rw [Matrix.mul_apply, diagonal_apply]
  have hrow : ∀ b : β, (Jᴴ * diagonal g) i b = if b = f i then g b else 0 := fun b ↦ by
    rw [Matrix.mul_apply]
    have hterm : ∀ r : β, Jᴴ i r * diagonal g r b =
        if r = b then (if r = f i then g r else 0) else 0 := fun r ↦ by
      simp only [J, conjTranspose_apply, of_apply, diagonal_apply]; split_ifs <;> simp_all
    rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_ite_eq' Finset.univ b]; simp
  rw [Finset.sum_congr rfl fun b _ ↦ congrArg (· * J b j) (hrow b)]
  have hterm2 : ∀ b : β, (if b = f i then g b else 0) * J b j =
      if b = f i then (if i = j then g (f i) else 0) else 0 := fun b ↦ by
    by_cases hb : b = f i
    · subst hb; simp only [↓reduceIte, J, of_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, ↓reduceIte, mul_ite, mul_one, mul_zero]
        split_ifs with h
        · exact absurd (f.injective h) hij
        · rfl
    · simp [hb]
  rw [Finset.sum_congr rfl fun b _ ↦ hterm2 b, Finset.sum_ite_eq' Finset.univ (f i)]; simp

/-- Existence of an invertible permutation matrix `P` realizing `diagonal d` as a $*$-congruence
of `diagonal (fun i ↦ d (σ i))`. -/
theorem sectorial_exists_permMatrix_of_perm {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    ∃ P : Matrix α α ℂ, IsUnit P ∧
      ∀ d : α → ℂ, diagonal d = Pᴴ * diagonal (fun i ↦ d (σ i)) * P := by
  let P : Matrix α α ℂ := Matrix.of fun i j ↦ if i = σ.symm j then 1 else 0
  have hPhP : Pᴴ * P = 1 := by
    simpa [P, diagonal_one] using
      sectorial_embMatrix_conjTranspose_diagonal_mul σ.symm.toEmbedding (fun _ ↦ 1)
  have hP_unit : IsUnit P := sectorial_isUnit_of_mulVec_injective fun v₁ v₂ h ↦ by
    have h1 : (Pᴴ * P) *ᵥ v₁ = (Pᴴ * P) *ᵥ v₂ := by
      rw [← mulVec_mulVec, ← mulVec_mulVec]; exact congrArg (Pᴴ *ᵥ ·) h
    simpa [hPhP] using h1
  refine ⟨P, hP_unit, fun d ↦ ?_⟩
  have hquad :=
    sectorial_embMatrix_conjTranspose_diagonal_mul σ.symm.toEmbedding (fun i ↦ d (σ i))
  simpa [P] using hquad.symm

/-- Quadratic-form expansion of `A = Qᴴ * diagonal (fun a ↦ exp (I * θ a)) * Q` as a weighted
sum of unit-circle exponentials. -/
theorem sectorial_dotProduct_conjTranspose_diagonal_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A Q : Matrix n n ℂ} {θ : n → ℝ}
    (hA : A = Qᴴ * diagonal (fun a ↦ Complex.exp (Complex.I * θ a)) * Q) (v : n → ℂ) :
    star v ⬝ᵥ A *ᵥ v =
      ∑ a : n, ((Complex.normSq ((Q *ᵥ v) a) : ℝ) : ℂ) * Complex.exp (Complex.I * θ a) := by
  calc star v ⬝ᵥ A *ᵥ v
      = star (Q *ᵥ v) ⬝ᵥ diagonal (fun a ↦ Complex.exp (Complex.I * θ a)) *ᵥ (Q *ᵥ v) := by
        rw [hA, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
          vecMul_conjTranspose, star_star]
    _ = ∑ a : n, ((Complex.normSq ((Q *ᵥ v) a) : ℝ) : ℂ) * Complex.exp (Complex.I * θ a) := by
        simp only [dotProduct, mulVec_diagonal, Pi.star_apply, RCLike.star_def]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← mul_assoc, mul_comm (starRingEnd ℂ ((Q *ᵥ v) a)), mul_assoc,
          mul_comm (starRingEnd ℂ ((Q *ᵥ v) a)), Complex.mul_conj, mul_comm]

/-- Characteristic polynomial invariance under invertible conjugation of a diagonal matrix. -/
theorem sectorial_charpoly_inv_conj_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℂ} (hQ : IsUnit Q) (f : n → ℂ) :
    (Q⁻¹ * diagonal f * Q).charpoly = (diagonal f).charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    mul_nonsing_inv Q ((isUnit_iff_isUnit_det Q).mp hQ), Matrix.one_mul]

/-- The roots multiset of `(diagonal f).charpoly` equals `Finset.univ.val.map f`. -/
theorem sectorial_roots_charpoly_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (f : n → ℂ) : (diagonal f).charpoly.roots = Finset.univ.val.map f := by
  rw [charpoly_diagonal]
  have hprod :
      (∏ i : n, (X - C (f i))) = ((Finset.univ.val.map f).map (fun a ↦ X - C a)).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]

/-- If `f` is injective on the support of `s₁ + s₂` and `s₁.map f = s₂.map f`, then `s₁ = s₂`. -/
theorem sectorial_multiset_map_eq_of_injOn {α β : Type*}
    (f : α → β) {s₁ s₂ : Multiset α}
    (hinj : ∀ x ∈ s₁ + s₂, ∀ y ∈ s₁ + s₂, f x = f y → x = y)
    (hmap : s₁.map f = s₂.map f) : s₁ = s₂ := by
  classical
  ext z
  by_cases hz₁ : z ∈ s₁ <;> by_cases hz₂ : z ∈ s₂
  · have hinj₁ : Set.InjOn f {x : α | x ∈ s₁} := fun x hx y hy hxy ↦
      hinj x (Multiset.mem_add.mpr (Or.inl hx)) y (Multiset.mem_add.mpr (Or.inl hy)) hxy
    have hinj₂ : Set.InjOn f {x : α | x ∈ s₂} := fun x hx y hy hxy ↦
      hinj x (Multiset.mem_add.mpr (Or.inr hx)) y (Multiset.mem_add.mpr (Or.inr hy)) hxy
    rw [← Multiset.count_map_eq_count f s₁ hinj₁ z hz₁,
      ← Multiset.count_map_eq_count f s₂ hinj₂ z hz₂, hmap]
  · have hinj₁ : Set.InjOn f {x : α | x ∈ s₁} := fun x hx y hy hxy ↦
      hinj x (Multiset.mem_add.mpr (Or.inl hx)) y (Multiset.mem_add.mpr (Or.inl hy)) hxy
    have hnot : f z ∉ s₂.map f := by
      intro hmem
      obtain ⟨y, hy, hfy⟩ := Multiset.mem_map.mp hmem
      exact hz₂ (hinj y (Multiset.mem_add.mpr (Or.inr hy))
        z (Multiset.mem_add.mpr (Or.inl hz₁)) hfy ▸ hy)
    have h0 : s₁.count z = 0 := by
      rw [← Multiset.count_map_eq_count f s₁ hinj₁ z hz₁, hmap, Multiset.count_eq_zero.mpr hnot]
    exact absurd (Multiset.count_pos.mpr hz₁) (by omega)
  · have hinj₂ : Set.InjOn f {x : α | x ∈ s₂} := fun x hx y hy hxy ↦
      hinj x (Multiset.mem_add.mpr (Or.inr hx)) y (Multiset.mem_add.mpr (Or.inr hy)) hxy
    have hnot : f z ∉ s₁.map f := by
      intro hmem
      obtain ⟨y, hy, hfy⟩ := Multiset.mem_map.mp hmem
      exact hz₁ (hinj y (Multiset.mem_add.mpr (Or.inl hy))
        z (Multiset.mem_add.mpr (Or.inr hz₂)) hfy ▸ hy)
    have h0 : s₂.count z = 0 := by
      rw [← Multiset.count_map_eq_count f s₂ hinj₂ z hz₂, ← hmap, Multiset.count_eq_zero.mpr hnot]
    exact absurd (Multiset.count_pos.mpr hz₂) (by omega)
  · rw [Multiset.count_eq_zero.mpr hz₁, Multiset.count_eq_zero.mpr hz₂]

end Helpers

/-! ### 2. Sectorial Matrices, Invertibility, Congruence, and Half-Plane Separation -/

section IsSectorial

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A square complex matrix `A` is sectorial if `0 ∉ A.numericalRange`. -/
def IsSectorial (A : Matrix n n ℂ) : Prop := (0 : ℂ) ∉ A.numericalRange

/-- Definitional expansion of `Matrix.IsSectorial`. -/
theorem isSectorial_def (A : Matrix n n ℂ) :
    A.IsSectorial = ((0 : ℂ) ∉ A.numericalRange) := by rfl

/-- Characterization of `Matrix.IsSectorial` as `0 ∉ A.numericalRange`. -/
@[simp, grind =]
theorem isSectorial_iff {A : Matrix n n ℂ} : A.IsSectorial ↔ (0 : ℂ) ∉ A.numericalRange := by
  rfl

/-- `A` is sectorial iff `⟪x, A.toEuclideanLin x⟫_ℂ ≠ 0` on the Euclidean unit sphere. -/
theorem isSectorial_iff_forall_norm_eq_one {A : Matrix n n ℂ} :
    A.IsSectorial ↔ ∀ x : EuclideanSpace ℂ n, ‖x‖ = 1 → ⟪x, A.toEuclideanLin x⟫_ℂ ≠ 0 := by
  rw [isSectorial_iff]; simp only [mem_numericalRange_iff, not_exists, not_and]

/-- `A` is sectorial iff `star v ⬝ᵥ A *ᵥ v ≠ 0` for every nonzero vector `v : n → ℂ`. -/
theorem isSectorial_iff_forall_dotProduct_ne_zero {A : Matrix n n ℂ} :
    A.IsSectorial ↔ ∀ v : n → ℂ, v ≠ 0 → star v ⬝ᵥ A *ᵥ v ≠ 0 := by
  rw [isSectorial_iff_forall_norm_eq_one]
  refine ⟨fun h v hv h0 ↦ ?_, fun h x hx h0 ↦ ?_⟩
  · obtain ⟨u, hu, hquad⟩ := sectorial_normalize_dotProduct A hv
    rw [h0, zero_eq_mul] at hquad
    rcases hquad with hnorm | hu0
    · exact absurd hnorm (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr fun h1 ↦
        hv (congrArg WithLp.ofLp h1))).ne')
    · exact h u hu hu0
  · have hx0 : x.ofLp ≠ 0 := fun h1 ↦ by
      have h0' : x = 0 := WithLp.ofLp_injective 2 h1
      rw [h0', norm_zero] at hx; norm_num at hx
    refine h x.ofLp hx0 ?_; rwa [← sectorial_inner_eq_dotProduct]

/-- Every matrix on an empty index type is vacuously sectorial. -/
theorem isSectorial_of_isEmpty [IsEmpty n] (A : Matrix n n ℂ) : A.IsSectorial := by
  rw [isSectorial_iff, numericalRange_eq_empty_of_isEmpty]; simp

/-- Conjugate transposition preserves sectoriality: `Aᴴ.IsSectorial ↔ A.IsSectorial`. -/
theorem isSectorial_conjTranspose_iff {A : Matrix n n ℂ} : Aᴴ.IsSectorial ↔ A.IsSectorial := by
  rw [isSectorial_iff, isSectorial_iff, numericalRange_conjTranspose]
  exact ⟨fun h h0 ↦ h ⟨0, h0, star_zero ℂ⟩,
    fun h ⟨z, hz, hz0⟩ ↦ h ((star_eq_zero.mp hz0) ▸ hz)⟩

/-- Every sectorial matrix is invertible (`IsUnit A`). -/
theorem IsSectorial.isUnit {A : Matrix n n ℂ} (hA : A.IsSectorial) : IsUnit A := by
  refine sectorial_isUnit_of_mulVec_injective fun v₁ v₂ h ↦ by_contra fun hne ↦ ?_
  have hAv : A *ᵥ (v₁ - v₂) = 0 := by rw [mulVec_sub]; exact sub_eq_zero.mpr h
  exact (isSectorial_iff_forall_dotProduct_ne_zero.mp hA (v₁ - v₂) (sub_ne_zero.mpr hne))
    (by rw [hAv, dotProduct_zero])

/-- Every sectorial matrix has nonzero determinant. -/
theorem IsSectorial.det_ne_zero {A : Matrix n n ℂ} (hA : A.IsSectorial) : A.det ≠ 0 :=
  ((isUnit_iff_isUnit_det A).mp hA.isUnit).ne_zero

/-- The inverse of a sectorial matrix is sectorial. -/
theorem IsSectorial.inv {A : Matrix n n ℂ} (hA : A.IsSectorial) : A⁻¹.IsSectorial := by
  rw [isSectorial_iff_forall_dotProduct_ne_zero]; intro v hv h0
  let w : n → ℂ := A⁻¹ *ᵥ v
  have hAw : A *ᵥ w = v := by
    rw [mulVec_mulVec, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
  have hquad : star (star w ⬝ᵥ A *ᵥ w) = star v ⬝ᵥ A⁻¹ *ᵥ v := by
    calc star (star w ⬝ᵥ A *ᵥ w)
        = star (A *ᵥ w) ⬝ᵥ w := by rw [star_dotProduct, star_star, dotProduct_comm]
      _ = star v ⬝ᵥ A⁻¹ *ᵥ v := by simp [w, hAw]
  rw [← hquad, star_eq_zero] at h0
  exact (isSectorial_iff_forall_dotProduct_ne_zero.mp hA w (fun hw0 ↦ hv (by
    rw [← hAw, hw0, mulVec_zero]))) h0

/-- Invertible $*$-congruence preserves sectoriality. -/
theorem IsSectorial.conjTranspose_mul_mul {A Q : Matrix n n ℂ} (hA : A.IsSectorial)
    (hQ : IsUnit Q) : (Qᴴ * A * Q).IsSectorial := by
  rw [isSectorial_iff_forall_dotProduct_ne_zero]; intro v hv
  have hQv : Q *ᵥ v ≠ 0 := fun h ↦
    hv (sectorial_mulVec_injective_of_isUnit hQ (by simpa using h))
  rw [show star v ⬝ᵥ (Qᴴ * A * Q) *ᵥ v = star (Q *ᵥ v) ⬝ᵥ A *ᵥ (Q *ᵥ v) by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_conjTranspose, star_star]]
  exact isSectorial_iff_forall_dotProduct_ne_zero.mp hA (Q *ᵥ v) hQv

/-- Invertible $*$-congruence equivalence for sectoriality. -/
theorem isSectorial_conjTranspose_mul_mul_iff {A Q : Matrix n n ℂ} (hQ : IsUnit Q) :
    (Qᴴ * A * Q).IsSectorial ↔ A.IsSectorial :=
  ⟨fun h ↦ by simpa only [sectorial_conjTranspose_mul_mul_inv_eq hQ] using
    h.conjTranspose_mul_mul (isUnit_nonsing_inv_iff.mpr hQ), fun h ↦ h.conjTranspose_mul_mul hQ⟩

/-- Reindexing along an equivalence `e : n ≃ m` preserves sectoriality. -/
theorem IsSectorial.reindex {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix n n ℂ}
    (hA : A.IsSectorial) (e : n ≃ m) : (Matrix.reindex e e A).IsSectorial := by
  rw [isSectorial_iff_forall_dotProduct_ne_zero]; intro v hv
  have hv' : v ∘ e ≠ 0 := fun h ↦ hv (funext fun i ↦ by simpa using congrFun h (e.symm i))
  have hquad :
      star v ⬝ᵥ (Matrix.reindex e e A) *ᵥ v = star (v ∘ e) ⬝ᵥ A *ᵥ (v ∘ e) := by
    simp only [dotProduct, mulVec, reindex_apply, submatrix_apply, Pi.star_apply,
      Function.comp_apply]
    rw [← e.sum_comp (fun i ↦ star (v i) * ∑ j : m, A (e.symm i) (e.symm j) * v j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Equiv.symm_apply_apply]
    congr 1
    simpa only [Equiv.symm_apply_apply] using
      (e.sum_comp (fun j ↦ A i (e.symm j) * v j)).symm
  rw [hquad]; exact isSectorial_iff_forall_dotProduct_ne_zero.mp hA (v ∘ e) hv'

/-- Reindexing invariance of `Matrix.IsSectorial`. -/
theorem isSectorial_reindex_iff {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix n n ℂ}
    (e : n ≃ m) : (Matrix.reindex e e A).IsSectorial ↔ A.IsSectorial :=
  ⟨fun h ↦ by
    have hid : Matrix.reindex e.symm e.symm (Matrix.reindex e e A) = A := by ext i j; simp
    simpa only [hid] using h.reindex e.symm, fun h ↦ h.reindex e⟩

/-- Isometric compression (`Uᴴ * U = 1`) preserves sectoriality. -/
theorem IsSectorial.conjTranspose_mul_mul_of_isometry {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix n n ℂ} (hA : A.IsSectorial) {U : Matrix n m ℂ} (hU : Uᴴ * U = 1) :
    (Uᴴ * A * U).IsSectorial :=
  fun h0 ↦ hA (numericalRange_conjTranspose_mul_mul_subset hU A h0)

/-- **Open-half-plane separation theorem**: for nonempty `n` and sectorial `A`, there exist
`u : ℂ` (`‖u‖ = 1`) and `c > 0` with `c ≤ (u * z).re` for all `z ∈ A.numericalRange`. -/
theorem IsSectorial.exists_unit_re_mul_pos [Nonempty n] {A : Matrix n n ℂ} (hA : A.IsSectorial) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∃ c > 0, ∀ z ∈ A.numericalRange, c ≤ (u * z).re := by
  obtain ⟨z₀, hz₀, hmin⟩ := A.isCompact_numericalRange.exists_isMinOn
    (numericalRange_nonempty_iff.mpr inferInstance) continuous_norm.continuousOn
  set c : ℝ := ‖z₀‖
  have hc_pos : 0 < c := norm_pos_iff.mpr (fun h ↦ hA (h ▸ hz₀))
  set u : ℂ := star z₀ / (c : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
      div_self hc_pos.ne']
  have huz₀ : u * z₀ = (c : ℂ) := by
    rw [div_mul_eq_mul_div, Complex.star_def, mul_comm (starRingEnd ℂ z₀),
      Complex.mul_conj, Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hc_pos.ne')]
  refine ⟨u, hu_norm, c, hc_pos, fun z hz ↦ ?_⟩
  by_contra hlt; push Not at hlt
  set w : ℂ := u * z; set δ : ℝ := c - w.re; set D : ℝ := ‖w - (c : ℂ)‖ ^ 2
  have hD_pos : 0 < D := sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre; linarith)
  set t : ℝ := min 1 (c * δ / D)
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (mul_pos hc_pos (sub_pos.mpr hlt)) hD_pos)
  have hle_norm : c ≤ ‖(c : ℂ) + (t : ℂ) * (w - (c : ℂ))‖ := calc
    c ≤ ‖(1 - t) • z₀ + t • z‖ :=
        hmin (A.convex_numericalRange hz₀ hz (sub_nonneg.mpr (min_le_left 1 _)) ht_pos.le
          (by ring))
    _ = ‖u * ((1 - t) • z₀ + t • z)‖ := by rw [norm_mul, hu_norm, one_mul]
    _ = ‖(c : ℂ) + (t : ℂ) * (w - (c : ℂ))‖ := by
        congr 1; rw [Complex.real_smul, Complex.real_smul, mul_add, ← mul_assoc, ← mul_assoc,
          mul_right_comm u, huz₀]; push_cast; ring
  have hsq : c ^ 2 ≤ ‖(c : ℂ) + (t : ℂ) * (w - (c : ℂ))‖ ^ 2 := by nlinarith
  have hexp : ‖(c : ℂ) + (t : ℂ) * (w - (c : ℂ))‖ ^ 2 = c ^ 2 - 2 * c * t * δ + t ^ 2 * D := by
    have hD_eq : D = (w.re - c) ^ 2 + w.im ^ 2 := by
      dsimp only [D]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.sub_re, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, Complex.sub_im,
      zero_add]
    rw [hD_eq]; dsimp only [δ]; ring
  rw [hexp] at hsq
  have htD : t * D ≤ c * δ := (le_div_iff₀ hD_pos).mp (min_le_right 1 _)
  have hcd_pos : 0 < t * (c * δ) := mul_pos ht_pos (mul_pos hc_pos (sub_pos.mpr hlt))
  have httD : t * (t * D) ≤ t * (c * δ) := mul_le_mul_of_nonneg_left htD ht_pos.le
  have hneg : 0 < 2 * c * t * δ - t ^ 2 * D := by linarith
  linarith

/-- Angle form of open-half-plane separation: for nonempty `n` and sectorial `A`, there exist
`α : ℝ` and `c > 0` with `c ≤ (Complex.exp (-Complex.I * α) * z).re` for all
`z ∈ A.numericalRange`. -/
theorem IsSectorial.exists_angle_re_exp_mul_pos [Nonempty n] {A : Matrix n n ℂ}
    (hA : A.IsSectorial) :
    ∃ α : ℝ, ∃ c > 0, ∀ z ∈ A.numericalRange, c ≤ (Complex.exp (-Complex.I * α) * z).re := by
  obtain ⟨u, hu, c, hc, hz⟩ := hA.exists_unit_re_mul_pos
  refine ⟨-Complex.arg u, c, hc, fun z hzm ↦ ?_⟩
  have hexp : Complex.exp (-Complex.I * ((-Complex.arg u : ℝ) : ℂ)) = u := by
    have h := Complex.norm_mul_exp_arg_mul_I u
    rw [hu, Complex.ofReal_one, one_mul] at h; convert h using 2; push_cast; ring
  simpa only [hexp] using hz z hzm

/-- Given a decomposition `A = Qᴴ * diagonal d * Q` and an open half-plane direction `u` with
`0 < (u * z).re` on `A.numericalRange`, each diagonal entry satisfies `0 < (u * d i).re`. -/
theorem sectorial_re_unit_mul_diag_pos_of_decomp {A Q : Matrix n n ℂ} {d : n → ℂ}
    {u : ℂ} (huz : ∀ z ∈ A.numericalRange, 0 < (u * z).re)
    (hQ : IsUnit Q) (hA : A = Qᴴ * diagonal d * Q) (i : n) : 0 < (u * d i).re := by
  let v : n → ℂ := Q⁻¹ *ᵥ Pi.single i (1 : ℂ)
  have hQv : Q *ᵥ v = Pi.single i (1 : ℂ) := by
    rw [mulVec_mulVec, mul_nonsing_inv Q ((isUnit_iff_isUnit_det Q).mp hQ), one_mulVec]
  have hv_ne : v ≠ 0 := fun h ↦ by
    have h0 : (Pi.single i (1 : ℂ) : n → ℂ) i = (0 : n → ℂ) i := by rw [← hQv, h, mulVec_zero]
    simp at h0
  obtain ⟨w, hw_norm, hquad⟩ := sectorial_normalize_dotProduct A hv_ne
  have hdi : star v ⬝ᵥ A *ᵥ v = d i := calc
    star v ⬝ᵥ A *ᵥ v = star (Q *ᵥ v) ⬝ᵥ diagonal d *ᵥ (Q *ᵥ v) := by
        rw [hA, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
          vecMul_conjTranspose, star_star]
    _ = d i := by rw [hQv]; simp [dotProduct, mulVec_single, Pi.single_apply]
  have hnx : 0 < ‖WithLp.toLp 2 v‖ := norm_pos_iff.mpr fun h ↦ hv_ne (congrArg WithLp.ofLp h)
  rw [hdi] at hquad
  rw [hquad, ← mul_assoc, mul_comm u _, mul_assoc, Complex.re_ofReal_mul]
  exact mul_pos (sq_pos_of_pos hnx) (huz _ (mem_numericalRange_iff.mpr ⟨w, hw_norm, rfl⟩))

end IsSectorial

/-! ### 3. Continuous-Branch Half-Plane Angle and Open-Half-Plane Containment -/

section HalfPlaneAngle

/-- Continuous half-plane argument `c + arg (exp (-I * c) * z)` centered at angle `c`. -/
def halfPlaneAngle (c : ℝ) (z : ℂ) : ℝ := c + Complex.arg (Complex.exp (-Complex.I * c) * z)

/-- Definitional expansion of `Matrix.halfPlaneAngle`. -/
theorem halfPlaneAngle_def (c : ℝ) (z : ℂ) :
    halfPlaneAngle c z = c + Complex.arg (Complex.exp (-Complex.I * c) * z) := by rfl

/-- At center `c = 0`, `Matrix.halfPlaneAngle 0 z` reduces to `Complex.arg z`. -/
@[simp]
theorem halfPlaneAngle_zero (z : ℂ) : halfPlaneAngle 0 z = Complex.arg z := by
  simp [halfPlaneAngle_def]

/-- Positive real scaling preserves `Matrix.halfPlaneAngle c`. -/
theorem halfPlaneAngle_real_mul (c : ℝ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    halfPlaneAngle c ((r : ℂ) * z) = halfPlaneAngle c z := by
  rw [halfPlaneAngle_def, halfPlaneAngle_def, mul_left_comm, Complex.arg_real_mul _ hr]

/-- Inversion of `Complex.exp (Complex.I * θ)` on the cut interval `(c - π, c + π]`. -/
theorem halfPlaneAngle_exp_mul_I {c θ : ℝ} (hθ : θ ∈ Set.Ioc (c - Real.pi) (c + Real.pi)) :
    halfPlaneAngle c (Complex.exp (Complex.I * θ)) = θ := by
  rw [halfPlaneAngle_def, ← Complex.exp_add]
  have hexp : Complex.exp (-Complex.I * c + Complex.I * θ) =
      Complex.cos ((θ - c : ℝ) : ℂ) + Complex.sin ((θ - c : ℝ) : ℂ) * Complex.I := by
    rw [show -Complex.I * c + Complex.I * θ = ((θ - c : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
  rw [hexp, Complex.arg_cos_add_sin_mul_I ⟨by linarith [hθ.1], by linarith [hθ.2]⟩]
  ring

/-- On the unit circle (`‖z‖ = 1`), `Complex.exp (Complex.I * halfPlaneAngle c z) = z`. -/
theorem exp_I_mul_halfPlaneAngle_of_norm_eq_one (c : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (Complex.I * halfPlaneAngle c z) = z := by
  set w : ℂ := Complex.exp (-Complex.I * c) * z
  have hexp_norm : ‖Complex.exp (-Complex.I * c)‖ = 1 := by
    rw [show (-Complex.I * (c : ℂ)) = ((-c : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hw_exp : Complex.exp (Complex.arg w * Complex.I) = w := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rwa [norm_mul, hexp_norm, hz, mul_one, Complex.ofReal_one, one_mul] at h
  rw [halfPlaneAngle_def]; push_cast
  rw [mul_add, Complex.exp_add, mul_comm Complex.I (Complex.arg w : ℂ), hw_exp, ← mul_assoc,
    ← Complex.exp_add, ← add_mul, add_neg_cancel, zero_mul, Complex.exp_zero, one_mul]

/-- When `z` lies in the open half-plane centered at `c`, `halfPlaneAngle c z` lies in
`Set.Ioo (c - Real.pi / 2) (c + Real.pi / 2)`. -/
theorem halfPlaneAngle_mem_Ioo {c : ℝ} {z : ℂ}
    (hz : 0 < (Complex.exp (-Complex.I * c) * z).re) :
    halfPlaneAngle c z ∈ Set.Ioo (c - Real.pi / 2) (c + Real.pi / 2) := by
  have habs := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  rw [halfPlaneAngle_def]; exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

/-- Arctangent formula for `Matrix.halfPlaneAngle` on the open half-plane centered at `c`. -/
theorem halfPlaneAngle_eq_add_arctan {c : ℝ} {z : ℂ}
    (hz : 0 < (Complex.exp (-Complex.I * c) * z).re) :
    halfPlaneAngle c z = c + Real.arctan
      ((Complex.exp (-Complex.I * c) * z).im / (Complex.exp (-Complex.I * c) * z).re) := by
  have habs := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  rw [halfPlaneAngle_def, ← Complex.tan_arg _, Real.arctan_tan habs.1 habs.2]

/-- Convex-cone angle bounds for nonnegative weighted sums of unit-circle exponentials in the
open half-plane `(c - π/2, c + π/2)`. -/
theorem halfPlaneAngle_weighted_sum_bounds {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (θ : ι → ℝ) (c α β : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hw_pos : ∃ i ∈ s, 0 < w i)
    (hθ : ∀ i ∈ s, θ i ∈ Set.Ioo (c - Real.pi / 2) (c + Real.pi / 2))
    (hα : α ∈ Set.Ioo (c - Real.pi / 2) (c + Real.pi / 2))
    (hβ : β ∈ Set.Ioo (c - Real.pi / 2) (c + Real.pi / 2))
    (hsupp : ∀ i ∈ s, w i ≠ 0 → α ≤ θ i ∧ θ i ≤ β) :
    0 < (Complex.exp (-Complex.I * c) *
      ∑ i ∈ s, (w i : ℂ) * Complex.exp (Complex.I * θ i)).re ∧
    α ≤ halfPlaneAngle c (∑ i ∈ s, (w i : ℂ) * Complex.exp (Complex.I * θ i)) ∧
    halfPlaneAngle c (∑ i ∈ s, (w i : ℂ) * Complex.exp (Complex.I * θ i)) ≤ β := by
  set z : ℂ := ∑ i ∈ s, (w i : ℂ) * Complex.exp (Complex.I * θ i)
  have hrot : Complex.exp (-Complex.I * c) * z =
      ∑ i ∈ s, (w i : ℂ) * (Real.cos (θ i - c) + Real.sin (θ i - c) * Complex.I) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_left_comm, ← Complex.exp_add,
      show -Complex.I * c + Complex.I * (θ i : ℂ) = ((θ i - c : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hre : (Complex.exp (-Complex.I * c) * z).re = ∑ i ∈ s, w i * Real.cos (θ i - c) := by
    rw [hrot, Complex.re_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]; ring
  have him : (Complex.exp (-Complex.I * c) * z).im = ∑ i ∈ s, w i * Real.sin (θ i - c) := by
    rw [hrot, Complex.im_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]; ring
  have hcos_pos : ∀ i ∈ s, 0 < Real.cos (θ i - c) := fun i hi ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(hθ i hi).1], by linarith [(hθ i hi).2]⟩
  let p : ι → ℝ := fun i ↦ w i * Real.cos (θ i - c)
  have hp_nonneg : ∀ i ∈ s, 0 ≤ p i := fun i hi ↦ mul_nonneg (hw i hi) (hcos_pos i hi).le
  have hp_sum_pos : 0 < ∑ i ∈ s, p i := by
    obtain ⟨i₀, hi₀, hw₀⟩ := hw_pos
    exact Finset.sum_pos' hp_nonneg ⟨i₀, hi₀, mul_pos hw₀ (hcos_pos i₀ hi₀)⟩
  have hre_pos : 0 < (Complex.exp (-Complex.I * c) * z).re := by rwa [hre]
  refine ⟨hre_pos, ?_⟩
  have him_tan : ∑ i ∈ s, w i * Real.sin (θ i - c) = ∑ i ∈ s, p i * Real.tan (θ i - c) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [Real.tan_eq_sin_div_cos]; dsimp only [p]
      rw [mul_assoc, mul_div_cancel₀ _ (hcos_pos i hi).ne']
  have hsub_Ioo : ∀ x ∈ Set.Ioo (c - Real.pi / 2) (c + Real.pi / 2),
      x - c ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hlow_sum : (∑ i ∈ s, p i) * Real.tan (α - c) ≤ ∑ i ∈ s, p i * Real.tan (θ i - c) := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
    by_cases hwi : w i = 0
    · simp [p, hwi]
    · exact mul_le_mul_of_nonneg_left (Real.strictMonoOn_tan.monotoneOn (hsub_Ioo α hα)
        (hsub_Ioo (θ i) (hθ i hi)) (sub_le_sub_right (hsupp i hi hwi).1 c)) (hp_nonneg i hi)
  have hhigh_sum : ∑ i ∈ s, p i * Real.tan (θ i - c) ≤ (∑ i ∈ s, p i) * Real.tan (β - c) := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
    by_cases hwi : w i = 0
    · simp [p, hwi]
    · exact mul_le_mul_of_nonneg_left (Real.strictMonoOn_tan.monotoneOn
        (hsub_Ioo (θ i) (hθ i hi)) (hsub_Ioo β hβ) (sub_le_sub_right (hsupp i hi hwi).2 c))
        (hp_nonneg i hi)
  rw [halfPlaneAngle_eq_add_arctan hre_pos]
  have h1_div : Real.tan (α - c) ≤
      (Complex.exp (-Complex.I * c) * z).im / (Complex.exp (-Complex.I * c) * z).re := by
    rw [hre, him, him_tan]
    exact (le_div_iff₀ hp_sum_pos).mpr (by simpa only [mul_comm] using hlow_sum)
  have h2_div :
      (Complex.exp (-Complex.I * c) * z).im / (Complex.exp (-Complex.I * c) * z).re ≤
        Real.tan (β - c) := by
    rw [hre, him, him_tan]
    exact (div_le_iff₀ hp_sum_pos).mpr (by simpa only [mul_comm] using hhigh_sum)
  have h1 := Real.arctan_strictMono.monotone h1_div
  have h2 := Real.arctan_strictMono.monotone h2_div
  rw [Real.arctan_tan (hsub_Ioo α hα).1 (hsub_Ioo α hα).2] at h1
  rw [Real.arctan_tan (hsub_Ioo β hβ).1 (hsub_Ioo β hβ).2] at h2
  exact ⟨by linarith, by linarith⟩

end HalfPlaneAngle

section IsInHalfPlane

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Predicate expressing that `A.numericalRange` lies in the open half-plane centered at `c`. -/
def IsInHalfPlane (c : ℝ) (A : Matrix n n ℂ) : Prop :=
  ∀ z ∈ A.numericalRange, 0 < (Complex.exp (-Complex.I * c) * z).re

/-- Definitional expansion of `Matrix.IsInHalfPlane`. -/
theorem isInHalfPlane_def (c : ℝ) (A : Matrix n n ℂ) :
    IsInHalfPlane c A = ∀ z ∈ A.numericalRange, 0 < (Complex.exp (-Complex.I * c) * z).re := by
  rfl

/-- Characterization of `Matrix.IsInHalfPlane` via rotated numerical range real parts. -/
@[simp, grind =]
theorem isInHalfPlane_iff {c : ℝ} {A : Matrix n n ℂ} :
    IsInHalfPlane c A ↔ ∀ z ∈ A.numericalRange, 0 < (Complex.exp (-Complex.I * c) * z).re := by
  rfl

/-- Any matrix whose numerical range lies in an open half-plane is sectorial. -/
theorem IsInHalfPlane.isSectorial {c : ℝ} {A : Matrix n n ℂ} (hc : IsInHalfPlane c A) :
    A.IsSectorial := by
  rw [isSectorial_iff]; intro h0; have hpos := hc 0 h0; simp at hpos

/-- Quadratic-form characterization of `Matrix.IsInHalfPlane c A`. -/
theorem isInHalfPlane_iff_forall_dotProduct_pos {c : ℝ} {A : Matrix n n ℂ} :
    IsInHalfPlane c A ↔
      ∀ v : n → ℂ, v ≠ 0 →
        0 < (Complex.exp (-Complex.I * c) * (star v ⬝ᵥ A *ᵥ v)).re := by
  rw [isInHalfPlane_iff]
  refine ⟨fun h v hv ↦ ?_, fun h z hz ↦ ?_⟩
  · obtain ⟨u, hu, hquad⟩ := sectorial_normalize_dotProduct A hv
    have hnx : 0 < ‖WithLp.toLp 2 v‖ := norm_pos_iff.mpr fun h0 ↦ hv (congrArg WithLp.ofLp h0)
    rw [hquad, ← mul_assoc, mul_comm (Complex.exp (-Complex.I * c)) _, mul_assoc,
      Complex.re_ofReal_mul]
    exact mul_pos (sq_pos_of_pos hnx) (h _ (mem_numericalRange_iff.mpr ⟨u, hu, rfl⟩))
  · obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
    have hx0 : x.ofLp ≠ 0 := fun h0 ↦ by
      have hx' : x = 0 := WithLp.ofLp_injective 2 h0
      rw [hx', norm_zero] at hx; norm_num at hx
    rw [sectorial_inner_eq_dotProduct]; exact h x.ofLp hx0

/-- Invertible $*$-congruence preserves `Matrix.IsInHalfPlane`. -/
theorem IsInHalfPlane.conjTranspose_mul_mul {c : ℝ} {A Q : Matrix n n ℂ}
    (hc : IsInHalfPlane c A) (hQ : IsUnit Q) : IsInHalfPlane c (Qᴴ * A * Q) := by
  rw [isInHalfPlane_iff_forall_dotProduct_pos]; intro v hv
  have hQv : Q *ᵥ v ≠ 0 := fun h ↦
    hv (sectorial_mulVec_injective_of_isUnit hQ (by simpa using h))
  rw [show star v ⬝ᵥ (Qᴴ * A * Q) *ᵥ v = star (Q *ᵥ v) ⬝ᵥ A *ᵥ (Q *ᵥ v) by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_conjTranspose, star_star]]
  exact isInHalfPlane_iff_forall_dotProduct_pos.mp hc (Q *ᵥ v) hQv

/-- Invertible $*$-congruence equivalence for `Matrix.IsInHalfPlane`. -/
theorem isInHalfPlane_conjTranspose_mul_mul_iff {c : ℝ} {A Q : Matrix n n ℂ} (hQ : IsUnit Q) :
    IsInHalfPlane c (Qᴴ * A * Q) ↔ IsInHalfPlane c A :=
  ⟨fun h ↦ by simpa only [sectorial_conjTranspose_mul_mul_inv_eq hQ] using
    h.conjTranspose_mul_mul (isUnit_nonsing_inv_iff.mpr hQ), fun h ↦ h.conjTranspose_mul_mul hQ⟩

/-- Reindexing along an equivalence `e : n ≃ m` preserves `Matrix.IsInHalfPlane`. -/
theorem IsInHalfPlane.reindex {m : Type*} [Fintype m] [DecidableEq m] {c : ℝ} {A : Matrix n n ℂ}
    (hc : IsInHalfPlane c A) (e : n ≃ m) : IsInHalfPlane c (Matrix.reindex e e A) := by
  rw [isInHalfPlane_iff_forall_dotProduct_pos]; intro v hv
  have hv' : v ∘ e ≠ 0 := fun h ↦ hv (funext fun i ↦ by simpa using congrFun h (e.symm i))
  have hquad :
      star v ⬝ᵥ (Matrix.reindex e e A) *ᵥ v = star (v ∘ e) ⬝ᵥ A *ᵥ (v ∘ e) := by
    simp only [dotProduct, mulVec, reindex_apply, submatrix_apply, Pi.star_apply,
      Function.comp_apply]
    rw [← e.sum_comp (fun i ↦ star (v i) * ∑ j : m, A (e.symm i) (e.symm j) * v j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Equiv.symm_apply_apply]
    congr 1
    simpa only [Equiv.symm_apply_apply] using
      (e.sum_comp (fun j ↦ A i (e.symm j) * v j)).symm
  rw [hquad]; exact isInHalfPlane_iff_forall_dotProduct_pos.mp hc (v ∘ e) hv'

/-- Reindexing invariance of `Matrix.IsInHalfPlane`. -/
theorem isInHalfPlane_reindex_iff {m : Type*} [Fintype m] [DecidableEq m] {c : ℝ}
    {A : Matrix n n ℂ} (e : n ≃ m) :
    IsInHalfPlane c (Matrix.reindex e e A) ↔ IsInHalfPlane c A :=
  ⟨fun h ↦ by
    have hid : Matrix.reindex e.symm e.symm (Matrix.reindex e e A) = A := by ext i j; simp
    simpa only [hid] using h.reindex e.symm, fun h ↦ h.reindex e⟩

/-- Isometric compression (`Uᴴ * U = 1`) preserves `Matrix.IsInHalfPlane`. -/
theorem IsInHalfPlane.conjTranspose_mul_mul_of_isometry {m : Type*} [Fintype m] [DecidableEq m]
    {c : ℝ} {A : Matrix n n ℂ} (hc : IsInHalfPlane c A) {U : Matrix n m ℂ} (hU : Uᴴ * U = 1) :
    IsInHalfPlane c (Uᴴ * A * U) :=
  fun z hz ↦ hc z (numericalRange_conjTranspose_mul_mul_subset hU A hz)

/-- Full-column-rank compression (`C.rank = Fintype.card m`) preserves `Matrix.IsInHalfPlane`. -/
theorem IsInHalfPlane.conjTranspose_mul_mul_of_rank_eq {m : Type*} [Fintype m] [DecidableEq m]
    {c : ℝ} {A : Matrix n n ℂ} (hc : IsInHalfPlane c A) {C : Matrix n m ℂ}
    (hC : C.rank = Fintype.card m) : IsInHalfPlane c (Cᴴ * A * C) := by
  rw [isInHalfPlane_iff_forall_dotProduct_pos]; intro v hv
  have hCv : C *ᵥ v ≠ 0 := fun h ↦
    hv (sectorial_mulVec_injective_of_rank_eq hC (by simpa using h))
  rw [show star v ⬝ᵥ (Cᴴ * A * C) *ᵥ v = star (C *ᵥ v) ⬝ᵥ A *ᵥ (C *ᵥ v) by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_conjTranspose, star_star]]
  exact isInHalfPlane_iff_forall_dotProduct_pos.mp hc (C *ᵥ v) hCv

/-- A matrix congruent to `diagonal (fun a ↦ exp (I * θ a))` with all `θ a ∈ (c - π/2, c + π/2)`
lies in the open half-plane centered at `c`. -/
theorem sectorial_isInHalfPlane_of_decomp {c : ℝ} {A Q : Matrix n n ℂ} {θ : n → ℝ}
    (hQ : IsUnit Q) (hθ : ∀ a, θ a ∈ Set.Ioo (c - Real.pi / 2) (c + Real.pi / 2))
    (hA : A = Qᴴ * diagonal (fun a ↦ Complex.exp (Complex.I * θ a)) * Q) :
    IsInHalfPlane c A := by
  rw [isInHalfPlane_iff_forall_dotProduct_pos]; intro v hv
  have hQv : Q *ᵥ v ≠ 0 := fun h ↦
    hv (sectorial_mulVec_injective_of_isUnit hQ (by simpa using h))
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hQv
  have hne : (Finset.univ : Finset n).Nonempty := ⟨a₀, Finset.mem_univ a₀⟩
  let α : ℝ := Finset.univ.inf' hne θ
  let β : ℝ := Finset.univ.sup' hne θ
  obtain ⟨a₁, -, ha₁⟩ := Finset.exists_mem_eq_inf' hne θ
  obtain ⟨a₂, -, ha₂⟩ := Finset.exists_mem_eq_sup' hne θ
  have hα : α ∈ Set.Ioo (c - Real.pi / 2) (c + Real.pi / 2) := by
    dsimp only [α]; rw [ha₁]; exact hθ a₁
  have hβ : β ∈ Set.Ioo (c - Real.pi / 2) (c + Real.pi / 2) := by
    dsimp only [β]; rw [ha₂]; exact hθ a₂
  rw [sectorial_dotProduct_conjTranspose_diagonal_mul hA v]
  exact (halfPlaneAngle_weighted_sum_bounds Finset.univ (fun a ↦ Complex.normSq ((Q *ᵥ v) a)) θ
    c α β (fun a _ ↦ Complex.normSq_nonneg _)
    ⟨a₀, Finset.mem_univ a₀, Complex.normSq_pos.mpr ha₀⟩
    (fun a _ ↦ hθ a) hα hβ
    (fun a ha _ ↦ ⟨Finset.inf'_le θ ha, Finset.le_sup' θ ha⟩)).1

end IsInHalfPlane

end Matrix
