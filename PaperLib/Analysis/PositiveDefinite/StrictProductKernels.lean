/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PositiveDefinite.StrictPosDef

import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov

/-!
# Hadamard and Tensor-Product Permanence of Strict Positive Definiteness

This file establishes Hadamard-product and finite tensor-product permanence of strict positive
definiteness over any `RCLike` scalar field `𝕜`:

1. **Hadamard strictness (`Matrix.IsStrictlyPosDef.hadamard`)**:
   The pointwise product `K₁ x y * K₂ x y` of two strictly positive-definite kernels on `X` is
   strictly positive definite (combining `Matrix.IsStrictlyPosDef.hadamard_posSemidef` with
   positivity of `K₂.re_diag_pos`).
2. **Tensor-product strict positive definiteness (`Matrix.IsStrictlyPosDef.prod`,
   `Matrix.IsStrictlyPosDef.finPi`, `Matrix.IsStrictlyPosDef.pi`)**:
   For strictly positive-definite kernels `K₁` on `X₁` and `K₂` on `X₂`, the product kernel
   `((x₁, x₂), (y₁, y₂)) ↦ K₁ x₁ y₁ * K₂ x₂ y₂` is strictly positive definite on `X₁ × X₂`. By
   induction on dimension `d` and reindexing, finite tensor products `∏ k, κ k (x k) (y k)` of
   strictly positive-definite coordinate kernels remain strictly positive definite.

## Main declarations

* `Matrix.IsStrictlyPosDef.hadamard`: entrywise product of two strictly positive-definite kernels
  on the same domain is strictly positive definite.
* `Matrix.IsStrictlyPosDef.prod`: tensor product of two strictly positive-definite kernels on
  `X₁ × X₂` is strictly positive definite.
* `Matrix.IsStrictlyPosDef.finPi`: `Fin d`-indexed finite tensor product of strictly
  positive-definite kernels is strictly positive definite.
* `Matrix.IsStrictlyPosDef.pi`: arbitrary `[Fintype ι]`-indexed finite tensor product of strictly
  positive-definite kernels is strictly positive definite.
-/

public section

open Matrix InnerProductSpace
open ComplexConjugate
open scoped BigOperators ComplexOrder InnerProductSpace Matrix

namespace Matrix
namespace IsStrictlyPosDef

/-- The pointwise product of two strictly positive-definite kernels on `X` over an `RCLike`
scalar field is strictly positive definite. -/
theorem hadamard {X 𝕜 : Type*} [RCLike 𝕜] {K₁ K₂ : X → X → 𝕜}
    (hK₁ : IsStrictlyPosDef K₁) (hK₂ : IsStrictlyPosDef K₂) :
    IsStrictlyPosDef fun x y ↦ K₁ x y * K₂ x y :=
  hK₁.hadamard_posSemidef hK₂.posSemidef hK₂.re_diag_pos

/-- The tensor product `(p, q) ↦ K₁ p.1 q.1 * K₂ p.2 q.2` of two strictly positive-definite
kernels over an `RCLike` scalar field is strictly positive definite on `X₁ × X₂`. -/
theorem prod {X₁ X₂ 𝕜 : Type*} [RCLike 𝕜] {K₁ : X₁ → X₁ → 𝕜} {K₂ : X₂ → X₂ → 𝕜}
    (hK₁ : IsStrictlyPosDef K₁) (hK₂ : IsStrictlyPosDef K₂) :
    IsStrictlyPosDef fun p q : X₁ × X₂ ↦ K₁ p.1 q.1 * K₂ p.2 q.2 := by
  classical
  have hsymm1 (a b : X₁) : conj (K₁ a b) = K₁ b a := by
    simpa only [RCLike.star_def, Matrix.of_apply] using hK₁.isHermitian.apply b a
  have hsymm2 (a b : X₂) : conj (K₂ a b) = K₂ b a := by
    simpa only [RCLike.star_def, Matrix.of_apply] using hK₂.isHermitian.apply b a
  refine isStrictlyPosDef_iff_sum_pos.mpr
    ⟨fun p q ↦ by simp only [map_mul, hsymm1 p.1 q.1, hsymm2 p.2 q.2], fun n x hx c hc ↦ ?_⟩
  let s : Finset X₁ := Finset.univ.image fun i : Fin n ↦ (x i).1
  let hk₂ : Matrix.PosSemidef (Matrix.of K₂) := hK₂.posSemidef
  let H₂ := hk₂.KolmogorovSpace
  let Φ : X₂ → H₂ := hk₂.kolmogorovFeature
  have hΦ (y₁ y₂ : X₂) : ⟪Φ y₁, Φ y₂⟫_𝕜 = K₂ y₁ y₂ := by
    rw [← inner_conj_symm, hk₂.inner_kolmogorovFeature, Matrix.of_apply, hsymm2]
  let F (a : s) : Finset (Fin n) := Finset.univ.filter fun i ↦ (x i).1 = a.1
  let v (a : s) : H₂ := ∑ i ∈ F a, c i • Φ (x i).2
  have hv_inner (a b : s) :
      ⟪v a, v b⟫_𝕜 = ∑ i ∈ F a, ∑ j ∈ F b, conj (c i) * K₂ (x i).2 (x j).2 * c j := by
    simp only [v, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hΦ, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  obtain ⟨i₀, hi₀⟩ : ∃ i, c i ≠ 0 := Function.ne_iff.mp hc
  let a₀ : s := ⟨(x i₀).1, Finset.mem_image_of_mem _ (Finset.mem_univ i₀)⟩
  have hva₀ : v a₀ ≠ 0 := by
    intro hv0
    let g : F a₀ → X₂ := fun i ↦ (x i.1).2
    have hg : Function.Injective g := fun i j hij ↦ Subtype.ext <| hx <| Prod.ext
      ((Finset.mem_filter.mp i.2).2.trans (Finset.mem_filter.mp j.2).2.symm) hij
    let c' : F a₀ → 𝕜 := fun i ↦ c i.1
    have hi₀_mem : i₀ ∈ F a₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩
    have hc' : c' ≠ 0 := fun h0 ↦ hi₀ (congrFun h0 ⟨i₀, hi₀_mem⟩)
    have hpos := (hK₂.posDef_submatrix hg).dotProduct_mulVec_pos hc'
    have hquad : star c' ⬝ᵥ ((Matrix.of fun i j : F a₀ ↦ K₂ (g i) (g j)) *ᵥ c') =
        ⟪v a₀, v a₀⟫_𝕜 := by
      rw [hv_inner a₀ a₀]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, RCLike.star_def,
        Finset.mul_sum, c', g]
      rw [← Finset.sum_coe_sort (F a₀)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_coe_sort (F a₀)]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hquad, hv0, inner_zero_left] at hpos
    exact lt_irrefl (0 : 𝕜) hpos
  let A : Matrix s s 𝕜 := Matrix.of fun a b : s ↦ K₁ a.1 b.1
  have hA : A.PosDef := hK₁.posDef_submatrix Subtype.val_injective
  obtain ⟨W, hW⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hA.posSemidef
  let u (r : s) : H₂ := ∑ a : s, W r a • v a
  have hu_ne : ∃ r : s, u r ≠ 0 := by
    by_contra! hu0
    let y : s → 𝕜 := fun a ↦ ⟪v a₀, v a⟫_𝕜
    have hy : y ≠ 0 := fun hy0 ↦ hva₀ <| inner_self_eq_zero.mp (congrFun hy0 a₀)
    have hWy : W *ᵥ y = 0 := funext fun r ↦ by
      have h0 : ⟪v a₀, u r⟫_𝕜 = 0 := by rw [hu0 r, inner_zero_right]
      simpa [u, y, inner_sum, inner_smul_right, Matrix.mulVec, dotProduct, mul_comm] using h0
    have hpos := hA.dotProduct_mulVec_pos hy
    have hzero : star y ⬝ᵥ (A *ᵥ y) = 0 := by
      rw [hW, ← Matrix.mulVec_mulVec, hWy, Matrix.mulVec_zero, dotProduct_zero]
    exact hpos.ne' hzero
  obtain ⟨r₀, hr₀⟩ := hu_ne
  have hsum_eq :
      (∑ i : Fin n, ∑ j : Fin n,
          conj (c i) * (K₁ (x i).1 (x j).1 * K₂ (x i).2 (x j).2) * c j) =
        ((∑ r : s, ‖u r‖ ^ 2 : ℝ) : 𝕜) := by
    have hfib1 :
        (∑ i : Fin n, ∑ j : Fin n,
            conj (c i) * (K₁ (x i).1 (x j).1 * K₂ (x i).2 (x j).2) * c j) =
          ∑ a : s, ∑ b : s, A a b * ⟪v a, v b⟫_𝕜 := by
      have hmaps : Set.MapsTo (fun i : Fin n ↦ (x i).1) (Finset.univ : Finset (Fin n)) s :=
        fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hinner (b : s) : A a b * ⟪v a, v b⟫_𝕜 =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (x i).1 = a.1),
            ∑ j ∈ F b, conj (c i) * (K₁ (x i).1 (x j).1 * K₂ (x i).2 (x j).2) * c j := by
        rw [hv_inner a b, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [A, Matrix.of_apply]
        rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2]
        ring
      simp_rw [hinner]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_coe_sort s]
    have hfib2 : (∑ a : s, ∑ b : s, A a b * ⟪v a, v b⟫_𝕜) = ((∑ r : s, ‖u r‖ ^ 2 : ℝ) : 𝕜) := by
      have hnorm (r : s) : ((‖u r‖ ^ 2 : ℝ) : 𝕜) =
          ∑ a : s, ∑ b : s, conj (W r a) * W r b * ⟪v a, v b⟫_𝕜 := by
        calc ((‖u r‖ ^ 2 : ℝ) : 𝕜) = (‖u r‖ : 𝕜) ^ 2 := by push_cast; rfl
          _ = ⟪u r, u r⟫_𝕜 := (inner_self_eq_norm_sq_to_K (u r)).symm
          _ = ∑ a : s, ∑ b : s, conj (W r a) * W r b * ⟪v a, v b⟫_𝕜 := by
            simp only [u, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      calc ∑ a : s, ∑ b : s, A a b * ⟪v a, v b⟫_𝕜
          = ∑ a : s, ∑ b : s, ∑ r : s, conj (W r a) * W r b * ⟪v a, v b⟫_𝕜 := by
            simp_rw [hW, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
              Finset.sum_mul]
        _ = ∑ a : s, ∑ r : s, ∑ b : s, conj (W r a) * W r b * ⟪v a, v b⟫_𝕜 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ r : s, ∑ a : s, ∑ b : s, conj (W r a) * W r b * ⟪v a, v b⟫_𝕜 := Finset.sum_comm
        _ = ((∑ r : s, ‖u r‖ ^ 2 : ℝ) : 𝕜) := by
            rw [RCLike.ofReal_sum]
            exact Finset.sum_congr rfl fun r _ ↦ (hnorm r).symm
    exact hfib1.trans hfib2
  rw [hsum_eq]
  exact RCLike.ofReal_pos.mpr <| Finset.sum_pos' (fun r _ ↦ sq_nonneg ‖u r‖)
    ⟨r₀, Finset.mem_univ r₀, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hr₀)⟩

/-- Finite `Fin d`-indexed tensor product of strictly positive-definite coordinate kernels over an
`RCLike` scalar field is strictly positive definite. -/
theorem finPi {d : ℕ} {D : Fin d → Type*} {𝕜 : Type*} [RCLike 𝕜] {κ : ∀ k, D k → D k → 𝕜}
    (hκ : ∀ k, IsStrictlyPosDef (κ k)) :
    IsStrictlyPosDef fun x y : ∀ k, D k ↦ ∏ k : Fin d, κ k (x k) (y k) := by
  induction d with
  | zero =>
    refine isStrictlyPosDef_iff_sum_pos.mpr ⟨fun _ _ ↦ by simp, fun n x hx c hc ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
    have hsub : ∀ i : Fin n, i = i₀ := fun i ↦ hx (Subsingleton.elim (x i) (x i₀))
    have hsum : (∑ i : Fin n, ∑ j : Fin n,
          conj (c i) * (∏ k : Fin 0, κ k (x i k) (x j k)) * c j) =
        ((‖c i₀‖ ^ 2 : ℝ) : 𝕜) := by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      rw [Fintype.sum_eq_single i₀ fun i hi ↦ False.elim (hi (hsub i)),
        Fintype.sum_eq_single i₀ fun i hi ↦ False.elim (hi (hsub i)), RCLike.conj_mul]
      push_cast; rfl
    rw [hsum]
    exact RCLike.ofReal_pos.mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi₀))
  | succ d ih =>
    let split : (∀ k : Fin (d + 1), D k) → D 0 × (∀ k : Fin d, D k.succ) :=
      fun x ↦ (x 0, fun k ↦ x k.succ)
    have hsplit : Function.Injective split := fun x y hxy ↦ funext fun k ↦
      Fin.cases (congrArg Prod.fst hxy) (fun j ↦ congrFun (congrArg Prod.snd hxy) j) k
    have hprod := (prod (hκ 0) (ih fun k ↦ hκ k.succ)).comp_injective hsplit
    convert hprod using 1
    ext x y
    exact Fin.prod_univ_succ fun k ↦ κ k (x k) (y k)

/-- Finite `[Fintype ι]`-indexed tensor product of strictly positive-definite coordinate kernels
over an `RCLike` scalar field is strictly positive definite. -/
theorem pi {ι : Type*} [Fintype ι] {D : ι → Type*} {𝕜 : Type*} [RCLike 𝕜]
    {κ : ∀ k, D k → D k → 𝕜} (hκ : ∀ k, IsStrictlyPosDef (κ k)) :
    IsStrictlyPosDef fun x y : ∀ k, D k ↦ ∏ k : ι, κ k (x k) (y k) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let g : (∀ k, D k) → ∀ j : Fin (Fintype.card ι), D (e.symm j) := fun x j ↦ x (e.symm j)
  have hg : Function.Injective g := fun x y hxy ↦ funext fun k ↦
    (congrArg (fun z : ι ↦ x z = y z) (e.symm_apply_apply k)).mp (congrFun hxy (e k))
  have hfin := (finPi fun j ↦ hκ (e.symm j)).comp_injective hg
  convert hfin using 1
  ext x y
  exact (Fintype.prod_equiv e.symm (fun j ↦ κ (e.symm j) (x (e.symm j)) (y (e.symm j)))
    (fun k ↦ κ k (x k) (y k)) fun _ ↦ rfl).symm

end IsStrictlyPosDef

end Matrix
