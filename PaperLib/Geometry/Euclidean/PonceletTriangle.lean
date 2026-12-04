/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Euclidean.ProjectiveConic

/-!
# Poncelet's Triangle Porism ($n = 3$) on Projective Conics

Over any field $K$ with $(2 : K) \ne 0$, if two nonsingular symmetric $3 \times 3$ projective
conics $M$ and $N$ admit one nondegenerate triangle $(p_0, p_1, p_2)$ inscribed in $M$ and
circumscribed to $N$, then every nondegenerate triangle $(q_0, q_1, q_2)$ inscribed in $M$ with
two sides $q_0 \times_3 q_1$ and $q_0 \times_3 q_2$ tangent to $N$ automatically has its third
side $q_1 \times_3 q_2$ tangent to $N$. All results in this module are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.EuclideanGeometry.poncelet_triangle_porism`: Poncelet's $n = 3$ closure theorem for
  arbitrary nonsingular symmetric projective conics over any field $K$ with $(2 : K) \ne 0$.
* `PaperLib.EuclideanGeometry.poncelet_triangle_nonporistic_circles_rat`: concrete rational
  concentric circles showing that two tangent sides from an inscribed vertex do not force
  tangency of the third side when no reference inscribed-circumscribed triangle exists.

## References

* V. Dragović and M. Radnović, *Poncelet Porisms and Beyond*, Frontiers in Mathematics,
  Springer Basel, 2011, doi:10.1007/978-3-0348-0015-0.
* M. Berger, *Geometry II*, Springer Berlin Heidelberg, 1987,
  doi:10.1007/978-3-540-93816-3.

## Tags

Poncelet porism, projective conic, dual conic, triangle closure
-/

public section

open Matrix
open scoped Matrix
open _root_.EuclideanGeometry

namespace PaperLib.EuclideanGeometry

/-! ### Projective covariance and coordinate-zero reduction helpers -/

section Helpers

variable {K : Type*} [Field K]

private lemma det_vec3 (u v w : Fin 3 → K) :
    Matrix.det ![u, v, w] =
      u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
        u 2 * (v 0 * w 1 - v 1 * w 0) := by
  change (Matrix.of ![u, v, w]).det = _
  rw [det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val]
  ring

private lemma mulVec_transpose_of_cols (P₀ P₁ P₂ : Fin 3 → K) (c₀ c₁ c₂ : K) :
    (Matrix.of ![P₀, P₁, P₂])ᵀ.mulVec ![c₀, c₁, c₂] = c₀ • P₀ + c₁ • P₁ + c₂ • P₂ := by
  ext i
  fin_cases i <;>
    simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    ring

private lemma isSymm_conj {M A : Matrix (Fin 3) (Fin 3) K} (hM : M.IsSymm) :
    (Aᵀ * M * A).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, hM.eq]
  simp only [Matrix.mul_assoc]

private lemma det_conj_ne_zero {M A : Matrix (Fin 3) (Fin 3) K} (hM : M.det ≠ 0)
    (hA : A.det ≠ 0) : (Aᵀ * M * A).det ≠ 0 := by
  simp only [Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero hA hM) hA

private lemma det_adjugate_ne_zero {M : Matrix (Fin 3) (Fin 3) K} (hM : M.det ≠ 0) :
    M.adjugate.det ≠ 0 := by
  rw [det_adjugate]
  simp only [Fintype.card_fin, Nat.add_one_sub_one]
  exact pow_ne_zero 2 hM

private lemma det_inv_ne_zero {A : Matrix (Fin 3) (Fin 3) K} (hA : A.det ≠ 0) : A⁻¹.det ≠ 0 := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact inv_ne_zero hA

private lemma isTangentToConic_mulVec_cross_iff {N S : Matrix (Fin 3) (Fin 3) K}
    (hS : S.det ≠ 0) (u v : Fin 3 → K) :
    IsTangentToConic N ((S.mulVec u) ⨯₃ (S.mulVec v)) ↔
      IsTangentToConic (Sᵀ * N * S) (u ⨯₃ v) := by
  have hadj : S.adjugateᵀ = S.det • (S⁻¹)ᵀ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.transpose_smul, smul_smul,
      mul_inv_cancel₀ hS, one_smul]
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS)
  have hcomp : (S⁻¹)ᵀ * (Sᵀ * N * S) * S⁻¹ = N := by
    calc (S⁻¹)ᵀ * (Sᵀ * N * S) * S⁻¹
        = (S * S⁻¹)ᵀ * N * (S * S⁻¹) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = N := by rw [hSSinv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  rw [crossProduct_mulVec, hadj, smul_mulVec, isTangentToConic_smul_iff hS]
  conv_lhs => rw [← hcomp]
  exact isTangentToConic_mulVec_transpose (det_inv_ne_zero hS) (u ⨯₃ v)

private lemma symmZeroDiag_cross_swap {A₀ B₀ C₀ : K} {u v : Fin 3 → K}
    (h : A₀ * (v ⨯₃ u) 1 * (v ⨯₃ u) 2 + B₀ * (v ⨯₃ u) 2 * (v ⨯₃ u) 0 +
      C₀ * (v ⨯₃ u) 0 * (v ⨯₃ u) 1 = 0) :
    A₀ * (u ⨯₃ v) 1 * (u ⨯₃ v) 2 + B₀ * (u ⨯₃ v) 2 * (u ⨯₃ v) 0 +
      C₀ * (u ⨯₃ v) 0 * (u ⨯₃ v) 1 = 0 := by
  have hvu : v ⨯₃ u = -(u ⨯₃ v) := neg_eq_iff_eq_neg.mp (cross_anticomm v u)
  rw [hvu] at h
  simp only [Pi.neg_apply] at h
  linear_combination h

private lemma isOnConic_symmZeroDiag_coord_iff (h2 : (2 : K) ≠ 0) {M : Matrix (Fin 3) (Fin 3) K}
    (hMsym : M.IsSymm) (hM00 : M 0 0 = 0) (hM11 : M 1 1 = 0) (hM22 : M 2 2 = 0) (l : Fin 3 → K) :
    IsOnConic M l ↔ M 1 2 * l 1 * l 2 + M 0 2 * l 2 * l 0 + M 0 1 * l 0 * l 1 = 0 := by
  have hs : ∀ i j, M j i = M i j := fun i j ↦ congrFun (congrFun hMsym i) j
  rw [isOnConic_iff]
  simp only [mulVec, dotProduct, Fin.sum_univ_three]
  rw [hM00, hM11, hM22, hs 0 1, hs 0 2, hs 1 2]
  constructor
  · intro h
    exact (mul_eq_zero.mp (by linear_combination h : 2 * (M 1 2 * l 1 * l 2 +
      M 0 2 * l 2 * l 0 + M 0 1 * l 0 * l 1) = 0)).resolve_left h2
  · intro h
    linear_combination 2 * h

private lemma symmZeroDiag_offDiag_ne_zero {M : Matrix (Fin 3) (Fin 3) K}
    (hMsym : M.IsSymm) (hMdet : M.det ≠ 0)
    (h00 : M 0 0 = 0) (h11 : M 1 1 = 0) (h22 : M 2 2 = 0) :
    M 1 2 ≠ 0 ∧ M 0 2 ≠ 0 ∧ M 0 1 ≠ 0 := by
  have hs : ∀ i j, M j i = M i j := fun i j ↦ congrFun (congrFun hMsym i) j
  have hprod : M 1 2 * M 0 2 * M 0 1 ≠ 0 := right_ne_zero_of_mul <|
    (show M.det = 2 * (M 1 2 * M 0 2 * M 0 1) by
      rw [det_fin_three, h00, h11, h22, hs 0 1, hs 0 2, hs 1 2]; ring) ▸ hMdet
  exact ⟨fun h ↦ hprod (by simp [h]), fun h ↦ hprod (by simp [h]),
    fun h ↦ hprod (by simp [h])⟩

private lemma zero_coord_pair_on_symmZeroDiag {a b c : K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {r : Fin 3 → K} (hr : a * r 1 * r 2 + b * r 2 * r 0 + c * r 0 * r 1 = 0)
    (hz : r 0 = 0 ∨ r 1 = 0 ∨ r 2 = 0) :
    (r 1 = 0 ∧ r 2 = 0) ∨ (r 0 = 0 ∧ r 2 = 0) ∨ (r 0 = 0 ∧ r 1 = 0) := by
  rcases hz with h0 | h1 | h2
  · have hr' : a * r 1 * r 2 = 0 := by linear_combination hr - (b * r 2 + c * r 1) * h0
    rcases mul_eq_zero.mp hr' with h01 | hr2
    · exact Or.inr (Or.inr ⟨h0, (mul_eq_zero.mp h01).resolve_left ha⟩)
    · exact Or.inr (Or.inl ⟨h0, hr2⟩)
  · have hr' : b * r 2 * r 0 = 0 := by linear_combination hr - (a * r 2 + c * r 0) * h1
    rcases mul_eq_zero.mp hr' with h02 | hr0
    · exact Or.inl ⟨h1, (mul_eq_zero.mp h02).resolve_left hb⟩
    · exact Or.inr (Or.inr ⟨hr0, h1⟩)
  · have hr' : c * r 0 * r 1 = 0 := by linear_combination hr - (a * r 1 + b * r 0) * h2
    rcases mul_eq_zero.mp hr' with h01 | hr1
    · exact Or.inr (Or.inl ⟨(mul_eq_zero.mp h01).resolve_left hc, h2⟩)
    · exact Or.inl ⟨hr1, h2⟩

private lemma cross_ne_zero_of_det_ne_zero_left {u v w : Fin 3 → K}
    (hdet : Matrix.det ![u, v, w] ≠ 0) : u ⨯₃ v ≠ 0 := by
  intro h
  have hc : ∀ i : Fin 3, (u ⨯₃ v) i = 0 := congrFun h
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2
  simp only [cross_apply, Matrix.cons_val] at h0 h1 h2
  apply hdet
  rw [det_vec3]
  linear_combination w 0 * h0 + w 1 * h1 + w 2 * h2

private lemma cross_ne_zero_of_det_ne_zero_right {u v w : Fin 3 → K}
    (hdet : Matrix.det ![u, v, w] ≠ 0) : u ⨯₃ w ≠ 0 := by
  intro h
  have hc : ∀ i : Fin 3, (u ⨯₃ w) i = 0 := congrFun h
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2
  simp only [cross_apply, Matrix.cons_val] at h0 h1 h2
  apply hdet
  rw [det_vec3]
  linear_combination -(v 0 * h0) - v 1 * h1 - v 2 * h2

private lemma cross_in_basis_span_of_two_zero_coords {u v : Fin 3 → K}
    (h : (u 1 = 0 ∧ u 2 = 0) ∨ (u 0 = 0 ∧ u 2 = 0) ∨ (u 0 = 0 ∧ u 1 = 0))
    (hv : (v 1 = 0 ∧ v 2 = 0) ∨ (v 0 = 0 ∧ v 2 = 0) ∨ (v 0 = 0 ∧ v 1 = 0)) :
    (∀ i ≠ (0 : Fin 3), (u ⨯₃ v) i = 0) ∨
    (∀ i ≠ (1 : Fin 3), (u ⨯₃ v) i = 0) ∨
    (∀ i ≠ (2 : Fin 3), (u ⨯₃ v) i = 0) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hv with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
  · exact Or.inl fun i hi ↦ by fin_cases i <;> simp_all [cross_apply]
  · exact Or.inr (Or.inr fun i hi ↦ by fin_cases i <;> simp_all [cross_apply])
  · exact Or.inr (Or.inl fun i hi ↦ by fin_cases i <;> simp_all [cross_apply])
  · exact Or.inr (Or.inr fun i hi ↦ by fin_cases i <;> simp_all [cross_apply])
  · exact Or.inr (Or.inl fun i hi ↦ by fin_cases i <;> simp_all [cross_apply])
  · exact Or.inl fun i hi ↦ by fin_cases i <;> simp_all [cross_apply]
  · exact Or.inr (Or.inl fun i hi ↦ by fin_cases i <;> simp_all [cross_apply])
  · exact Or.inl fun i hi ↦ by fin_cases i <;> simp_all [cross_apply]
  · exact Or.inr (Or.inr fun i hi ↦ by fin_cases i <;> simp_all [cross_apply])

private lemma false_of_two_zero_coords_and_all_nonzero {A₀ B₀ C₀ : K}
    (hA : A₀ ≠ 0) (hB : B₀ ≠ 0) (hC : C₀ ≠ 0) {u v : Fin 3 → K}
    (hu0 : u ≠ 0) (hu : (u 1 = 0 ∧ u 2 = 0) ∨ (u 0 = 0 ∧ u 2 = 0) ∨ (u 0 = 0 ∧ u 1 = 0))
    (hv0 : v 0 ≠ 0) (hv1 : v 1 ≠ 0) (hv2 : v 2 ≠ 0)
    (htan : A₀ * (u ⨯₃ v) 1 * (u ⨯₃ v) 2 + B₀ * (u ⨯₃ v) 2 * (u ⨯₃ v) 0 +
      C₀ * (u ⨯₃ v) 0 * (u ⨯₃ v) 1 = 0) : False := by
  rcases hu with ⟨h1, h2⟩ | ⟨h0, h2⟩ | ⟨h0, h1⟩
  · have hu0' : u 0 ≠ 0 := fun h0 ↦ hu0 (by ext i; fin_cases i <;> simp_all)
    have hprod : A₀ * u 0 ^ 2 * v 1 * v 2 = 0 := by
      have hc0 : (u ⨯₃ v) 0 = 0 := by simp [cross_apply, h1, h2]
      have hc1 : (u ⨯₃ v) 1 = -(u 0 * v 2) := by simp [cross_apply, h1, h2]
      have hc2 : (u ⨯₃ v) 2 = u 0 * v 1 := by simp [cross_apply, h1, h2]
      rw [hc0, hc1, hc2] at htan
      linear_combination -htan
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hA (pow_ne_zero 2 hu0')) hv1) hv2 hprod
  · have hu1' : u 1 ≠ 0 := fun h1 ↦ hu0 (by ext i; fin_cases i <;> simp_all)
    have hprod : B₀ * u 1 ^ 2 * v 0 * v 2 = 0 := by
      have hc1 : (u ⨯₃ v) 1 = 0 := by simp [cross_apply, h0, h2]
      have hc0 : (u ⨯₃ v) 0 = u 1 * v 2 := by simp [cross_apply, h0, h2]
      have hc2 : (u ⨯₃ v) 2 = -(u 1 * v 0) := by simp [cross_apply, h0, h2]
      rw [hc0, hc1, hc2] at htan
      linear_combination -htan
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hB (pow_ne_zero 2 hu1')) hv0) hv2 hprod
  · have hu2' : u 2 ≠ 0 := fun h2 ↦ hu0 (by ext i; fin_cases i <;> simp_all)
    have hprod : C₀ * u 2 ^ 2 * v 0 * v 1 = 0 := by
      have hc2 : (u ⨯₃ v) 2 = 0 := by simp [cross_apply, h0, h1]
      have hc0 : (u ⨯₃ v) 0 = -(u 2 * v 1) := by simp [cross_apply, h0, h1]
      have hc1 : (u ⨯₃ v) 1 = u 2 * v 0 := by simp [cross_apply, h0, h1]
      rw [hc0, hc1, hc2] at htan
      linear_combination -htan
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hC (pow_ne_zero 2 hu2')) hv0) hv1 hprod

private lemma zeroCoord_case_tangent_third_side {a b c A₀ B₀ C₀ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hA : A₀ ≠ 0) (hB : B₀ ≠ 0) (hC : C₀ ≠ 0)
    {r₀ r₁ r₂ : Fin 3 → K} (hdet : Matrix.det ![r₀, r₁, r₂] ≠ 0)
    (hr₀ : a * r₀ 1 * r₀ 2 + b * r₀ 2 * r₀ 0 + c * r₀ 0 * r₀ 1 = 0)
    (hr₁ : a * r₁ 1 * r₁ 2 + b * r₁ 2 * r₁ 0 + c * r₁ 0 * r₁ 1 = 0)
    (hr₂ : a * r₂ 1 * r₂ 2 + b * r₂ 2 * r₂ 0 + c * r₂ 0 * r₂ 1 = 0)
    (hl1 : A₀ * (r₀ ⨯₃ r₁) 1 * (r₀ ⨯₃ r₁) 2 + B₀ * (r₀ ⨯₃ r₁) 2 * (r₀ ⨯₃ r₁) 0 +
      C₀ * (r₀ ⨯₃ r₁) 0 * (r₀ ⨯₃ r₁) 1 = 0)
    (hl2 : A₀ * (r₀ ⨯₃ r₂) 1 * (r₀ ⨯₃ r₂) 2 + B₀ * (r₀ ⨯₃ r₂) 2 * (r₀ ⨯₃ r₂) 0 +
      C₀ * (r₀ ⨯₃ r₂) 0 * (r₀ ⨯₃ r₂) 1 = 0)
    (hz : (r₀ 0 = 0 ∨ r₀ 1 = 0 ∨ r₀ 2 = 0) ∨ (r₁ 0 = 0 ∨ r₁ 1 = 0 ∨ r₁ 2 = 0) ∨
      (r₂ 0 = 0 ∨ r₂ 1 = 0 ∨ r₂ 2 = 0)) :
    A₀ * (r₁ ⨯₃ r₂) 1 * (r₁ ⨯₃ r₂) 2 + B₀ * (r₁ ⨯₃ r₂) 2 * (r₁ ⨯₃ r₂) 0 +
      C₀ * (r₁ ⨯₃ r₂) 0 * (r₁ ⨯₃ r₂) 1 = 0 := by
  -- Step 1: Nondegeneracy forces each vertex `rᵢ ≠ 0`; tangency propagates two-zero coordinates.
  have ne0 : r₀ ≠ 0 := fun h ↦ hdet (by rw [det_vec3, h]; simp)
  have ne1 : r₁ ≠ 0 := fun h ↦ hdet (by rw [det_vec3, h]; simp)
  have ne2 : r₂ ≠ 0 := fun h ↦ hdet (by rw [det_vec3, h]; simp)
  have two_zeros_of_tan : ∀ {u v : Fin 3 → K}, u ≠ 0 →
      a * v 1 * v 2 + b * v 2 * v 0 + c * v 0 * v 1 = 0 →
      A₀ * (u ⨯₃ v) 1 * (u ⨯₃ v) 2 + B₀ * (u ⨯₃ v) 2 * (u ⨯₃ v) 0 +
        C₀ * (u ⨯₃ v) 0 * (u ⨯₃ v) 1 = 0 →
      ((u 1 = 0 ∧ u 2 = 0) ∨ (u 0 = 0 ∧ u 2 = 0) ∨ (u 0 = 0 ∧ u 1 = 0)) →
      (v 1 = 0 ∧ v 2 = 0) ∨ (v 0 = 0 ∧ v 2 = 0) ∨ (v 0 = 0 ∧ v 1 = 0) := by
    intro u v hu0 hv htan huz
    by_cases hvz : v 0 = 0 ∨ v 1 = 0 ∨ v 2 = 0
    · exact zero_coord_pair_on_symmZeroDiag ha hb hc hv hvz
    · push Not at hvz
      exact False.elim (false_of_two_zero_coords_and_all_nonzero hA hB hC hu0 huz
        hvz.1 hvz.2.1 hvz.2.2 htan)
  have two_zeros_of_tan_symm : ∀ {u v : Fin 3 → K}, v ≠ 0 →
      a * u 1 * u 2 + b * u 2 * u 0 + c * u 0 * u 1 = 0 →
      A₀ * (u ⨯₃ v) 1 * (u ⨯₃ v) 2 + B₀ * (u ⨯₃ v) 2 * (u ⨯₃ v) 0 +
        C₀ * (u ⨯₃ v) 0 * (u ⨯₃ v) 1 = 0 →
      ((v 1 = 0 ∧ v 2 = 0) ∨ (v 0 = 0 ∧ v 2 = 0) ∨ (v 0 = 0 ∧ v 1 = 0)) →
      (u 1 = 0 ∧ u 2 = 0) ∨ (u 0 = 0 ∧ u 2 = 0) ∨ (u 0 = 0 ∧ u 1 = 0) :=
    fun hv0 hu htan hvz ↦ two_zeros_of_tan hv0 hu (symmZeroDiag_cross_swap htan) hvz
  -- Step 2: Deduce `r₁` and `r₂` each have two zero coordinates, so `r₁ ⨯₃ r₂` does too.
  have h12z : ((r₁ 1 = 0 ∧ r₁ 2 = 0) ∨ (r₁ 0 = 0 ∧ r₁ 2 = 0) ∨ (r₁ 0 = 0 ∧ r₁ 1 = 0)) ∧
      ((r₂ 1 = 0 ∧ r₂ 2 = 0) ∨ (r₂ 0 = 0 ∧ r₂ 2 = 0) ∨ (r₂ 0 = 0 ∧ r₂ 1 = 0)) := by
    rcases hz with h0z | h1z | h2z
    · have hr0' := zero_coord_pair_on_symmZeroDiag ha hb hc hr₀ h0z
      exact ⟨two_zeros_of_tan ne0 hr₁ hl1 hr0', two_zeros_of_tan ne0 hr₂ hl2 hr0'⟩
    · have hr1' := zero_coord_pair_on_symmZeroDiag ha hb hc hr₁ h1z
      have hr0' := two_zeros_of_tan_symm ne1 hr₀ hl1 hr1'
      exact ⟨hr1', two_zeros_of_tan ne0 hr₂ hl2 hr0'⟩
    · have hr2' := zero_coord_pair_on_symmZeroDiag ha hb hc hr₂ h2z
      have hr0' := two_zeros_of_tan_symm ne2 hr₀ hl2 hr2'
      exact ⟨two_zeros_of_tan ne0 hr₁ hl1 hr0', hr2'⟩
  rcases cross_in_basis_span_of_two_zero_coords h12z.1 h12z.2 with hk | hk | hk
  · rw [hk 1 (by decide), hk 2 (by decide)]; ring
  · rw [hk 0 (by decide), hk 2 (by decide)]; ring
  · rw [hk 0 (by decide), hk 1 (by decide)]; ring

private lemma cross_zero_coord_false_of_symmZeroDiag_inscribed {a b c : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) {u v : Fin 3 → K}
    (hu : a * u 1 * u 2 + b * u 2 * u 0 + c * u 0 * u 1 = 0)
    (hv : a * v 1 * v 2 + b * v 2 * v 0 + c * v 0 * v 1 = 0)
    (huv : u ⨯₃ v ≠ 0) (hu0 : u 0 ≠ 0) (hu1 : u 1 ≠ 0) (hu2 : u 2 ≠ 0)
    (hv0 : v 0 ≠ 0) (hv1 : v 1 ≠ 0) (hv2 : v 2 ≠ 0) :
    (u ⨯₃ v) 0 ≠ 0 ∧ (u ⨯₃ v) 1 ≠ 0 ∧ (u ⨯₃ v) 2 ≠ 0 := by
  have h01 : a * u 1 * v 1 * (u ⨯₃ v) 1 = b * u 0 * v 0 * (u ⨯₃ v) 0 := by
    simp only [cross_apply, Matrix.cons_val]
    linear_combination v 0 * v 1 * hu - u 0 * u 1 * hv
  have h12 : b * u 2 * v 2 * (u ⨯₃ v) 2 = c * u 1 * v 1 * (u ⨯₃ v) 1 := by
    simp only [cross_apply, Matrix.cons_val]
    linear_combination v 1 * v 2 * hu - u 1 * u 2 * hv
  have h20 : c * u 0 * v 0 * (u ⨯₃ v) 0 = a * u 2 * v 2 * (u ⨯₃ v) 2 := by
    simp only [cross_apply, Matrix.cons_val]
    linear_combination v 2 * v 0 * hu - u 2 * u 0 * hv
  have ka : a * u 1 * v 1 ≠ 0 := mul_ne_zero (mul_ne_zero ha hu1) hv1
  have kb : b * u 2 * v 2 ≠ 0 := mul_ne_zero (mul_ne_zero hb hu2) hv2
  have kc : c * u 0 * v 0 ≠ 0 := mul_ne_zero (mul_ne_zero hc hu0) hv0
  have c0 : (u ⨯₃ v) 0 = 0 → False := fun h0 ↦ by
    have h1 : (u ⨯₃ v) 1 = 0 :=
      (mul_eq_zero.mp (by rw [h0, mul_zero] at h01; exact h01)).resolve_left ka
    have h2 : (u ⨯₃ v) 2 = 0 :=
      (mul_eq_zero.mp (by rw [h1, mul_zero] at h12; exact h12)).resolve_left kb
    exact huv (by ext i; fin_cases i <;> assumption)
  have c1 : (u ⨯₃ v) 1 = 0 → False := fun h1 ↦ by
    have h2 : (u ⨯₃ v) 2 = 0 :=
      (mul_eq_zero.mp (by rw [h1, mul_zero] at h12; exact h12)).resolve_left kb
    have h0 : (u ⨯₃ v) 0 = 0 :=
      (mul_eq_zero.mp (by rw [h2, mul_zero] at h20; exact h20)).resolve_left kc
    exact c0 h0
  have c2 : (u ⨯₃ v) 2 = 0 → False := fun h2 ↦ by
    have h0 : (u ⨯₃ v) 0 = 0 :=
      (mul_eq_zero.mp (by rw [h2, mul_zero] at h20; exact h20)).resolve_left kc
    exact c0 h0
  exact ⟨c0, c1, c2⟩

private lemma zeroDiag_proportional_of_two_lines {A₀ B₀ C₀ D₀ E₀ F₀ : K}
    {l₁ l₂ : Fin 3 → K}
    (hl1a : A₀ * l₁ 1 * l₁ 2 + B₀ * l₁ 2 * l₁ 0 + C₀ * l₁ 0 * l₁ 1 = 0)
    (hl2a : A₀ * l₂ 1 * l₂ 2 + B₀ * l₂ 2 * l₂ 0 + C₀ * l₂ 0 * l₂ 1 = 0)
    (hl1d : D₀ * l₁ 1 * l₁ 2 + E₀ * l₁ 2 * l₁ 0 + F₀ * l₁ 0 * l₁ 1 = 0)
    (hl2d : D₀ * l₂ 1 * l₂ 2 + E₀ * l₂ 2 * l₂ 0 + F₀ * l₂ 0 * l₂ 1 = 0)
    (hl1₀ : l₁ 0 ≠ 0) (hl2₀ : l₂ 0 ≠ 0) (hc₀ : (l₁ ⨯₃ l₂) 0 ≠ 0) :
    A₀ * E₀ = B₀ * D₀ ∧ A₀ * F₀ = C₀ * D₀ := by
  have hk0 : l₁ 0 * l₂ 0 * (l₁ 1 * l₂ 2 - l₁ 2 * l₂ 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hl1₀ hl2₀) hc₀
  have ha1 : A₀ * (l₁ 1 * l₂ 1 * (l₁ 2 * l₂ 0 - l₁ 0 * l₂ 2)) =
      B₀ * (l₁ 0 * l₂ 0 * (l₁ 1 * l₂ 2 - l₁ 2 * l₂ 1)) := by
    linear_combination l₂ 0 * l₂ 1 * hl1a - l₁ 0 * l₁ 1 * hl2a
  have hd1 : D₀ * (l₁ 1 * l₂ 1 * (l₁ 2 * l₂ 0 - l₁ 0 * l₂ 2)) =
      E₀ * (l₁ 0 * l₂ 0 * (l₁ 1 * l₂ 2 - l₁ 2 * l₂ 1)) := by
    linear_combination l₂ 0 * l₂ 1 * hl1d - l₁ 0 * l₁ 1 * hl2d
  have ha2 : A₀ * (l₁ 2 * l₂ 2 * (l₁ 0 * l₂ 1 - l₁ 1 * l₂ 0)) =
      C₀ * (l₁ 0 * l₂ 0 * (l₁ 1 * l₂ 2 - l₁ 2 * l₂ 1)) := by
    linear_combination -(l₂ 2 * l₂ 0 * hl1a) + l₁ 2 * l₁ 0 * hl2a
  have hd2 : D₀ * (l₁ 2 * l₂ 2 * (l₁ 0 * l₂ 1 - l₁ 1 * l₂ 0)) =
      F₀ * (l₁ 0 * l₂ 0 * (l₁ 1 * l₂ 2 - l₁ 2 * l₂ 1)) := by
    linear_combination -(l₂ 2 * l₂ 0 * hl1d) + l₁ 2 * l₁ 0 * hl2d
  refine ⟨?_, ?_⟩
  · have hmul : l₁ 0 * l₂ 0 * (l₁ 1 * l₂ 2 - l₁ 2 * l₂ 1) * (A₀ * E₀ - B₀ * D₀) = 0 := by
      linear_combination D₀ * ha1 - A₀ * hd1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hk0)
  · have hmul : l₁ 0 * l₂ 0 * (l₁ 1 * l₂ 2 - l₁ 2 * l₂ 1) * (A₀ * F₀ - C₀ * D₀) = 0 := by
      linear_combination D₀ * ha2 - A₀ * hd2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hk0)

private lemma nonzeroCoord_case_tangent_third_side (h2 : (2 : K) ≠ 0) {a b c A₀ B₀ C₀ : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {r₀ r₁ r₂ : Fin 3 → K} (hdet : Matrix.det ![r₀, r₁, r₂] ≠ 0)
    (hr₀ : a * r₀ 1 * r₀ 2 + b * r₀ 2 * r₀ 0 + c * r₀ 0 * r₀ 1 = 0)
    (hr₁ : a * r₁ 1 * r₁ 2 + b * r₁ 2 * r₁ 0 + c * r₁ 0 * r₁ 1 = 0)
    (hr₂ : a * r₂ 1 * r₂ 2 + b * r₂ 2 * r₂ 0 + c * r₂ 0 * r₂ 1 = 0)
    (hl1 : A₀ * (r₀ ⨯₃ r₁) 1 * (r₀ ⨯₃ r₁) 2 + B₀ * (r₀ ⨯₃ r₁) 2 * (r₀ ⨯₃ r₁) 0 +
      C₀ * (r₀ ⨯₃ r₁) 0 * (r₀ ⨯₃ r₁) 1 = 0)
    (hl2 : A₀ * (r₀ ⨯₃ r₂) 1 * (r₀ ⨯₃ r₂) 2 + B₀ * (r₀ ⨯₃ r₂) 2 * (r₀ ⨯₃ r₂) 0 +
      C₀ * (r₀ ⨯₃ r₂) 0 * (r₀ ⨯₃ r₂) 1 = 0)
    (hr00 : r₀ 0 ≠ 0) (hr01 : r₀ 1 ≠ 0) (hr02 : r₀ 2 ≠ 0)
    (hr10 : r₁ 0 ≠ 0) (hr11 : r₁ 1 ≠ 0) (hr12 : r₁ 2 ≠ 0)
    (hr20 : r₂ 0 ≠ 0) (hr21 : r₂ 1 ≠ 0) (hr22 : r₂ 2 ≠ 0) :
    A₀ * (r₁ ⨯₃ r₂) 1 * (r₁ ⨯₃ r₂) 2 + B₀ * (r₁ ⨯₃ r₂) 2 * (r₁ ⨯₃ r₂) 0 +
      C₀ * (r₁ ⨯₃ r₂) 0 * (r₁ ⨯₃ r₂) 1 = 0 := by
  -- Step 1: Verify the first coordinates of `r₀ ⨯₃ r₁`, `r₀ ⨯₃ r₂`, and their cross product.
  have hl1_ne : r₀ ⨯₃ r₁ ≠ 0 := cross_ne_zero_of_det_ne_zero_left hdet
  have hl2_ne : r₀ ⨯₃ r₂ ≠ 0 := cross_ne_zero_of_det_ne_zero_right hdet
  obtain ⟨hl1_0, -, -⟩ :=
    cross_zero_coord_false_of_symmZeroDiag_inscribed ha hb hc hr₀ hr₁ hl1_ne
      hr00 hr01 hr02 hr10 hr11 hr12
  obtain ⟨hl2_0, -, -⟩ :=
    cross_zero_coord_false_of_symmZeroDiag_inscribed ha hb hc hr₀ hr₂ hl2_ne
      hr00 hr01 hr02 hr20 hr21 hr22
  have hc0 : ((r₀ ⨯₃ r₁) ⨯₃ (r₀ ⨯₃ r₂)) 0 ≠ 0 := by
    have hc : ((r₀ ⨯₃ r₁) ⨯₃ (r₀ ⨯₃ r₂)) 0 = Matrix.det ![r₀, r₁, r₂] * r₀ 0 := by
      simp only [cross_apply, det_vec3, Matrix.cons_val]
      ring
    rw [hc]
    exact mul_ne_zero hdet hr00
  -- Step 2: Build the Poncelet–Chasles dual matrix `D` containing all three sidelines of `rᵢ`.
  set D := ponceletDualMatrix a b c r₀ r₁ r₂
  set D₀ := D 1 2
  set E₀ := D 0 2
  set F₀ := D 0 1
  have hsides := isOnConic_ponceletDualMatrix_sides hr₀ hr₁ hr₂
  have hD_iff := isOnConic_symmZeroDiag_coord_iff h2 (ponceletDualMatrix_isSymm a b c r₀ r₁ r₂)
    (by simp [ponceletDualMatrix_def]) (by simp [ponceletDualMatrix_def])
    (by simp [ponceletDualMatrix_def])
  have hl1D := (hD_iff _).mp hsides.2.2.2.1
  have hl3D := (hD_iff _).mp hsides.2.2.2.2.1
  have hl2D := symmZeroDiag_cross_swap ((hD_iff _).mp hsides.2.2.2.2.2)
  -- Step 3: Compare the zero-diagonal conics `A` and `D` at `r₀ ⨯₃ r₁` and `r₀ ⨯₃ r₂`.
  obtain ⟨hAE, hAF⟩ := zeroDiag_proportional_of_two_lines hl1 hl2 hl1D hl2D hl1_0 hl2_0 hc0
  have hD₀ : D₀ ≠ 0 := by
    change ponceletDualMatrix a b c r₀ r₁ r₂ 1 2 ≠ 0
    simp only [ponceletDualMatrix_def, Matrix.of_apply, Matrix.cons_val]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) (mul_ne_zero (mul_ne_zero hr01 hr11) hr21))
      (mul_ne_zero (mul_ne_zero hr02 hr12) hr22)
  have hmul : D₀ * (A₀ * (r₁ ⨯₃ r₂) 1 * (r₁ ⨯₃ r₂) 2 + B₀ * (r₁ ⨯₃ r₂) 2 * (r₁ ⨯₃ r₂) 0 +
      C₀ * (r₁ ⨯₃ r₂) 0 * (r₁ ⨯₃ r₂) 1) = 0 := by
    linear_combination (r₁ ⨯₃ r₂) 2 * (r₁ ⨯₃ r₂) 0 * (-hAE) +
      (r₁ ⨯₃ r₂) 0 * (r₁ ⨯₃ r₂) 1 * (-hAF) + A₀ * hl3D
  exact (mul_eq_zero.mp hmul).resolve_left hD₀

private lemma poncelet_triangle_porism_std (h2 : (2 : K) ≠ 0)
    {M N : Matrix (Fin 3) (Fin 3) K} (hMsym : M.IsSymm) (hMdet : M.det ≠ 0)
    (hNsym : N.IsSymm) (hNdet : N.det ≠ 0)
    (hM00 : M 0 0 = 0) (hM11 : M 1 1 = 0) (hM22 : M 2 2 = 0)
    (ht01 : IsTangentToConic N ![0, 0, 1]) (ht12 : IsTangentToConic N ![1, 0, 0])
    (ht20 : IsTangentToConic N ![0, 1, 0]) {r₀ r₁ r₂ : Fin 3 → K}
    (hrdet : Matrix.det ![r₀, r₁, r₂] ≠ 0)
    (hr₀ : IsOnConic M r₀) (hr₁ : IsOnConic M r₁) (hr₂ : IsOnConic M r₂)
    (hr01 : IsTangentToConic N (r₀ ⨯₃ r₁)) (hr02 : IsTangentToConic N (r₀ ⨯₃ r₂)) :
    IsTangentToConic N (r₁ ⨯₃ r₂) := by
  -- Step 1: Pass to the dual conic `A = N.adjugate`, which has zero diagonal and nonzero
  -- off-diagonal entries `A 1 2`, `A 0 2`, `A 0 1`.
  let A := N.adjugate
  have hAsym : A.IsSymm := hNsym.adjugate
  have hAdet : A.det ≠ 0 := det_adjugate_ne_zero hNdet
  have hA00 : A 0 0 = 0 := by
    simpa [A, isTangentToConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using ht12
  have hA11 : A 1 1 = 0 := by
    simpa [A, isTangentToConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using ht20
  have hA22 : A 2 2 = 0 := by
    simpa [A, isTangentToConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using ht01
  obtain ⟨ha, hb, hc⟩ := symmZeroDiag_offDiag_ne_zero hMsym hMdet hM00 hM11 hM22
  obtain ⟨hA₀, hB₀, hC₀⟩ := symmZeroDiag_offDiag_ne_zero hAsym hAdet hA00 hA11 hA22
  -- Step 2: Translate vertex incidence and side tangency to zero-diagonal quadratic equations.
  have hr₀' := (isOnConic_symmZeroDiag_coord_iff h2 hMsym hM00 hM11 hM22 r₀).mp hr₀
  have hr₁' := (isOnConic_symmZeroDiag_coord_iff h2 hMsym hM00 hM11 hM22 r₁).mp hr₁
  have hr₂' := (isOnConic_symmZeroDiag_coord_iff h2 hMsym hM00 hM11 hM22 r₂).mp hr₂
  have hl1' := (isOnConic_symmZeroDiag_coord_iff h2 hAsym hA00 hA11 hA22 (r₀ ⨯₃ r₁)).mp
    ((isTangentToConic_iff_isOnConic_adjugate N _).mp hr01)
  have hl2' := (isOnConic_symmZeroDiag_coord_iff h2 hAsym hA00 hA11 hA22 (r₀ ⨯₃ r₂)).mp
    ((isTangentToConic_iff_isOnConic_adjugate N _).mp hr02)
  rw [isTangentToConic_iff_isOnConic_adjugate]
  change IsOnConic A (r₁ ⨯₃ r₂)
  rw [isOnConic_symmZeroDiag_coord_iff h2 hAsym hA00 hA11 hA22]
  -- Step 3: Split according to whether any vertex has a vanishing coordinate.
  by_cases hz : (r₀ 0 = 0 ∨ r₀ 1 = 0 ∨ r₀ 2 = 0) ∨ (r₁ 0 = 0 ∨ r₁ 1 = 0 ∨ r₁ 2 = 0) ∨
      (r₂ 0 = 0 ∨ r₂ 1 = 0 ∨ r₂ 2 = 0)
  · exact zeroCoord_case_tangent_third_side ha hb hc hA₀ hB₀ hC₀ hrdet hr₀' hr₁' hr₂' hl1' hl2' hz
  · push Not at hz
    rcases hz with ⟨⟨hr00, hr01, hr02⟩, ⟨hr10, hr11, hr12⟩, ⟨hr20, hr21, hr22⟩⟩
    exact nonzeroCoord_case_tangent_third_side h2 ha hb hc hrdet hr₀' hr₁' hr₂' hl1' hl2'
      hr00 hr01 hr02 hr10 hr11 hr12 hr20 hr21 hr22

end Helpers

/-! ### Poncelet's triangle porism -/

section MainTheorem

variable {K : Type*} [Field K]

/-- **Poncelet Triangle Porism ($n = 3$)**: over any field $K$ with $(2 : K) \ne 0$, let $M, N$ be
nonsingular symmetric conics. If there exists one nondegenerate triangle $(p_0, p_1, p_2)$
inscribed in $M$ and circumscribed to $N$, then any nondegenerate triangle $(q_0, q_1, q_2)$
inscribed in $M$ with two sides $q_0 \times_3 q_1$ and $q_0 \times_3 q_2$ tangent to $N$
automatically has its third side $q_1 \times_3 q_2$ tangent to $N$. -/
theorem poncelet_triangle_porism (h2 : (2 : K) ≠ 0) {M N : Matrix (Fin 3) (Fin 3) K}
    (hMsym : M.IsSymm) (hMdet : M.det ≠ 0) (hNsym : N.IsSymm) (hNdet : N.det ≠ 0)
    {p₀ p₁ p₂ q₀ q₁ q₂ : Fin 3 → K}
    (hpdet : Matrix.det ![p₀, p₁, p₂] ≠ 0)
    (hp₀ : IsOnConic M p₀) (hp₁ : IsOnConic M p₁) (hp₂ : IsOnConic M p₂)
    (hp01 : IsTangentToConic N (p₀ ⨯₃ p₁))
    (hp12 : IsTangentToConic N (p₁ ⨯₃ p₂))
    (hp20 : IsTangentToConic N (p₂ ⨯₃ p₀))
    (hqdet : Matrix.det ![q₀, q₁, q₂] ≠ 0)
    (hq₀ : IsOnConic M q₀) (hq₁ : IsOnConic M q₁) (hq₂ : IsOnConic M q₂)
    (hq01 : IsTangentToConic N (q₀ ⨯₃ q₁))
    (hq02 : IsTangentToConic N (q₀ ⨯₃ q₂)) :
    IsTangentToConic N (q₁ ⨯₃ q₂) := by
  -- Step 1: Change projective coordinates via `S = [p₀, p₁, p₂]ᵀ`, sending `e₀, e₁, e₂` to
  -- `p₀, p₁, p₂`.
  let S : Matrix (Fin 3) (Fin 3) K := (Matrix.of ![p₀, p₁, p₂])ᵀ
  have hSdet : S.det ≠ 0 := by rw [Matrix.det_transpose]; exact hpdet
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hSdet)
  have hS : ∀ c₀ c₁ c₂ : K, S.mulVec ![c₀, c₁, c₂] = c₀ • p₀ + c₁ • p₁ + c₂ • p₂ :=
    mulVec_transpose_of_cols p₀ p₁ p₂
  have hSp : ∀ r : Fin 3 → K, S.mulVec (S⁻¹.mulVec r) = r := fun r ↦ by
    rw [mulVec_mulVec, hSSinv, one_mulVec]
  let M' : Matrix (Fin 3) (Fin 3) K := Sᵀ * M * S
  let N' : Matrix (Fin 3) (Fin 3) K := Sᵀ * N * S
  -- Step 2: Check that `(e₀, e₁, e₂)` is inscribed in `M'` (so `M'` has zero diagonal) and
  -- circumscribed to `N'`.
  have hMdiag : ∀ (e : Fin 3 → K) (i : Fin 3),
      (∀ j, e j = if j = i then 1 else 0) → IsOnConic M' e → M' i i = 0 := by
    intro e i he hOn
    rw [isOnConic_iff] at hOn
    fin_cases i <;> simpa [mulVec, dotProduct, Fin.sum_univ_three, he] using hOn
  have ht01 : IsTangentToConic N' ![0, 0, 1] := by
    have hx : (![1, 0, 0] : Fin 3 → K) ⨯₃ ![0, 1, 0] = ![0, 0, 1] := by
      ext i; fin_cases i <;> simp [cross_apply]
    exact hx ▸ (isTangentToConic_mulVec_cross_iff hSdet _ _).mp (by simpa [hS] using hp01)
  have ht12 : IsTangentToConic N' ![1, 0, 0] := by
    have hx : (![0, 1, 0] : Fin 3 → K) ⨯₃ ![0, 0, 1] = ![1, 0, 0] := by
      ext i; fin_cases i <;> simp [cross_apply]
    exact hx ▸ (isTangentToConic_mulVec_cross_iff hSdet _ _).mp (by simpa [hS] using hp12)
  have ht20 : IsTangentToConic N' ![0, 1, 0] := by
    have hx : (![0, 0, 1] : Fin 3 → K) ⨯₃ ![1, 0, 0] = ![0, 1, 0] := by
      ext i; fin_cases i <;> simp [cross_apply]
    exact hx ▸ (isTangentToConic_mulVec_cross_iff hSdet _ _).mp (by simpa [hS] using hp20)
  -- Step 3: Pull `(q₀, q₁, q₂)` back via `S⁻¹`, apply the normalized porism, and push forward.
  have h3 : IsTangentToConic N' (S⁻¹.mulVec q₁ ⨯₃ S⁻¹.mulVec q₂) :=
    poncelet_triangle_porism_std h2 (isSymm_conj hMsym) (det_conj_ne_zero hMdet hSdet)
      (isSymm_conj hNsym) (det_conj_ne_zero hNdet hSdet)
      (hMdiag ![1, 0, 0] 0 (by intro j; fin_cases j <;> rfl)
        ((isOnConic_mulVec M S ![1, 0, 0]).mp (by simpa [hS] using hp₀)))
      (hMdiag ![0, 1, 0] 1 (by intro j; fin_cases j <;> rfl)
        ((isOnConic_mulVec M S ![0, 1, 0]).mp (by simpa [hS] using hp₁)))
      (hMdiag ![0, 0, 1] 2 (by intro j; fin_cases j <;> rfl)
        ((isOnConic_mulVec M S ![0, 0, 1]).mp (by simpa [hS] using hp₂)))
      ht01 ht12 ht20
      (by rw [det_mulVec_rows]; exact mul_ne_zero (det_inv_ne_zero hSdet) hqdet)
      ((isOnConic_mulVec M S _).mp (by rwa [hSp q₀]))
      ((isOnConic_mulVec M S _).mp (by rwa [hSp q₁]))
      ((isOnConic_mulVec M S _).mp (by rwa [hSp q₂]))
      ((isTangentToConic_mulVec_cross_iff hSdet _ _).mp (by rw [hSp q₀, hSp q₁]; exact hq01))
      ((isTangentToConic_mulVec_cross_iff hSdet _ _).mp (by rw [hSp q₀, hSp q₂]; exact hq02))
  have h3' := (isTangentToConic_mulVec_cross_iff hSdet (S⁻¹.mulVec q₁) (S⁻¹.mulVec q₂)).mpr h3
  rwa [hSp q₁, hSp q₂] at h3'

end MainTheorem

/-! ### Rational closure and sharpness witnesses -/

section Witnesses

private theorem poncelet_triangle_porism_witness_rat :
    let N : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![-1, 1, 1], ![1, -1, 1], ![1, 1, -1]]
    IsTangentToConic N ((![-2, 1, -2] : Fin 3 → ℚ) ⨯₃ ![1, -2, -2]) := by
  let M : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0]]
  let N : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![-1, 1, 1], ![1, -1, 1], ![1, 1, -1]]
  refine poncelet_triangle_porism (K := ℚ) (M := M) (N := N) (by norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    (by rw [det_fin_three]; simp only [M, Matrix.of_apply, Matrix.cons_val]; norm_num)
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    (by rw [det_fin_three]; simp only [N, Matrix.of_apply, Matrix.cons_val]; norm_num)
    (p₀ := ![1, 0, 0]) (p₁ := ![0, 1, 0]) (p₂ := ![0, 0, 1])
    (q₀ := ![2, 2, -1]) (q₁ := ![-2, 1, -2]) (q₂ := ![1, -2, -2])
    (by rw [det_vec3]; norm_num)
    ?_ ?_ ?_ ?_ ?_ ?_ (by rw [det_vec3]; norm_num) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [M, N, isOnConic_iff, isTangentToConic_iff, adjugate_fin_three, cross_apply,
      mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val] <;>
    norm_num

/-- Sharpness of the reference-triangle hypothesis in
`PaperLib.EuclideanGeometry.poncelet_triangle_porism`: for concentric circles
$x^2 + y^2 - z^2 = 0$ and $25(x^2 + y^2) - 9 z^2 = 0$ over $\mathbb{Q}$ (violating Chapple's
$r = R / 2$ condition), the nondegenerate inscribed triangle $(q_0, q_1, q_2)$ has both
$q_0 \times_3 q_1$ and $q_0 \times_3 q_2$ tangent to $N$, yet $q_1 \times_3 q_2$ is not tangent
to $N$. -/
theorem poncelet_triangle_nonporistic_circles_rat :
    let M : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, -1]]
    let N : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![25, 0, 0], ![0, 25, 0], ![0, 0, -9]]
    let q₀ : Fin 3 → ℚ := ![0, 25, 25]
    let q₁ : Fin 3 → ℚ := ![-24, -7, 25]
    let q₂ : Fin 3 → ℚ := ![24, -7, 25]
    M.IsSymm ∧ M.det ≠ 0 ∧ N.IsSymm ∧ N.det ≠ 0 ∧
      Matrix.det ![q₀, q₁, q₂] ≠ 0 ∧
      IsOnConic M q₀ ∧ IsOnConic M q₁ ∧ IsOnConic M q₂ ∧
      IsTangentToConic N (q₀ ⨯₃ q₁) ∧ IsTangentToConic N (q₀ ⨯₃ q₂) ∧
      ¬ IsTangentToConic N (q₁ ⨯₃ q₂) := by
  intro M N q₀ q₁ q₂
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl,
    by rw [det_fin_three]; simp only [M, Matrix.of_apply, Matrix.cons_val]; norm_num,
    by ext i j; fin_cases i <;> fin_cases j <;> rfl,
    by rw [det_fin_three]; simp only [N, Matrix.of_apply, Matrix.cons_val]; norm_num,
    by rw [det_vec3]; simp only [q₀, q₁, q₂, Matrix.cons_val]; norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [M, N, q₀, q₁, q₂, isOnConic_iff, isTangentToConic_iff, adjugate_fin_three,
      cross_apply, mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val] <;>
    norm_num

end Witnesses

end PaperLib.EuclideanGeometry

end
