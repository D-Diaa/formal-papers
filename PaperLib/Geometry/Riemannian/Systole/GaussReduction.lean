/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Gauss Lattice Reduction and Euclidean Isometry Rigidity in Dimension 2

This module develops two self-contained Euclidean plane lemmas used in systolic geometry:
1. **Gauss lattice reduction** (`PaperLib.Riemannian.exists_gauss_reduced_basis_of_discrete_span`):
   every discrete closed additive subgroup `Λ ⊆ EuclideanSpace ℝ (Fin 2)` whose `ℝ`-span is the
   whole plane admits a `ℤ`-basis `(e₁, e₂)` satisfying `0 < ‖e₁‖ ≤ ‖e₂‖` and
   `2 |⟪e₁, e₂⟫| ≤ ‖e₁‖²`, hence fundamental parallelogram area
   `|det(e₁, e₂)| ≥ (√3 / 2) ‖e₁‖²` (`PaperLib.Riemannian.parallelogram_area_ge_of_gauss_reduced`).
2. **Fixed-point-free orientation-preserving linear isometries of `ℝ²`**
   (`PaperLib.Riemannian.euclidean_two_linearIsometry_eq_refl_of_det_pos_of_no_fixed_add`):
   any orientation-preserving linear isometry
   `L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)`
   such that `z ↦ L z + v` has no fixed points must be the identity map `LinearIsometryEquiv.refl`.

## Main declarations

* `PaperLib.Riemannian.parallelogram_area_ge_of_gauss_reduced`: lower bound
  `(Real.sqrt 3 / 2) * ‖e₁‖ ^ 2 ≤ |e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0|` for a Gauss-reduced pair.
* `PaperLib.Riemannian.exists_gauss_reduced_basis_of_discrete_span`: existence of a Gauss-reduced
  `ℤ`-basis for any discrete closed full-rank additive subgroup of `EuclideanSpace ℝ (Fin 2)`.
* `PaperLib.Riemannian.euclidean_two_linearIsometry_eq_refl_of_det_pos_of_no_fixed_add`:
  triviality of the linear part of a fixed-point-free orientation-preserving affine isometry of
  `ℝ²`.

## References

* Mikhail G. Katz (2007), *Systolic Geometry and Topology*, American Mathematical Society,
  doi:10.1090/surv/137.
* Marcel Berger (2003), *A Panoramic View of Riemannian Geometry*, Springer-Verlag,
  doi:10.1007/978-3-642-18245-7.
* Jiří Matoušek (2002), *Lectures on Discrete Geometry*, Springer-Verlag,
  doi:10.1007/978-1-4613-0039-7.
-/

public section

open Filter Function Metric Module Set Topology
open scoped EuclideanSpace InnerProductSpace Matrix RealInnerProductSpace

namespace PaperLib.Riemannian

private abbrev Euc2 := EuclideanSpace ℝ (Fin 2)

private lemma lagrange_det_sq_two (e₁ e₂ : Euc2) :
    (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) ^ 2 =
      ‖e₁‖ ^ 2 * ‖e₂‖ ^ 2 - (inner ℝ e₁ e₂) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Fin.sum_univ_two, star_trivial, dotProduct]
  ring

/-- **Fundamental parallelogram area lower bound**: for any Gauss-reduced pair `(e₁, e₂)` in
`EuclideanSpace ℝ (Fin 2)` with `‖e₁‖ ≤ ‖e₂‖` and `2 * |inner ℝ e₁ e₂| ≤ ‖e₁‖ ^ 2`, the
parallelogram area `|e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0|` is at least `(Real.sqrt 3 / 2) * ‖e₁‖ ^ 2`. -/
theorem parallelogram_area_ge_of_gauss_reduced {e₁ e₂ : EuclideanSpace ℝ (Fin 2)}
    (hle : ‖e₁‖ ≤ ‖e₂‖) (hred : 2 * |inner ℝ e₁ e₂| ≤ ‖e₁‖ ^ 2) :
    (Real.sqrt 3 / 2) * ‖e₁‖ ^ 2 ≤ |e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0| := by
  have h1_nonneg : 0 ≤ ‖e₁‖ ^ 2 := sq_nonneg _
  have hinner_sq : (inner ℝ e₁ e₂) ^ 2 ≤ (1 / 4 : ℝ) * ‖e₁‖ ^ 4 := by
    have habs : |inner ℝ e₁ e₂| ≤ (1 / 2 : ℝ) * ‖e₁‖ ^ 2 := by linarith
    have hsq : |inner ℝ e₁ e₂| ^ 2 ≤ ((1 / 2 : ℝ) * ‖e₁‖ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hsq
    linarith [show ((1 / 2 : ℝ) * ‖e₁‖ ^ 2) ^ 2 = (1 / 4 : ℝ) * ‖e₁‖ ^ 4 by ring]
  have hnorm_sq : ‖e₁‖ ^ 4 ≤ ‖e₁‖ ^ 2 * ‖e₂‖ ^ 2 := by
    have hsq2 : ‖e₁‖ ^ 2 ≤ ‖e₂‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    calc
      ‖e₁‖ ^ 4 = ‖e₁‖ ^ 2 * ‖e₁‖ ^ 2 := by ring
      _ ≤ ‖e₁‖ ^ 2 * ‖e₂‖ ^ 2 := mul_le_mul_of_nonneg_left hsq2 h1_nonneg
  have hdet_sq : ((Real.sqrt 3 / 2) * ‖e₁‖ ^ 2) ^ 2 ≤ (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) ^ 2 := by
    rw [lagrange_det_sq_two]
    have hsqrt3 : ((Real.sqrt 3 / 2) * ‖e₁‖ ^ 2) ^ 2 = (3 / 4 : ℝ) * ‖e₁‖ ^ 4 := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      calc
        ((Real.sqrt 3 / 2) * ‖e₁‖ ^ 2) ^ 2 = (Real.sqrt 3 ^ 2 / 4) * ‖e₁‖ ^ 4 := by ring
        _ = (3 / 4 : ℝ) * ‖e₁‖ ^ 4 := by rw [h3]
    linarith
  have h_lhs_nonneg : 0 ≤ (Real.sqrt 3 / 2) * ‖e₁‖ ^ 2 :=
    mul_nonneg (by positivity) h1_nonneg
  have h_abs_eq : |e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0| = Real.sqrt ((e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) ^ 2) :=
    (Real.sqrt_sq_eq_abs _).symm
  calc
    (Real.sqrt 3 / 2) * ‖e₁‖ ^ 2 = Real.sqrt (((Real.sqrt 3 / 2) * ‖e₁‖ ^ 2) ^ 2) :=
      (Real.sqrt_sq h_lhs_nonneg).symm
    _ ≤ Real.sqrt ((e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) ^ 2) := Real.sqrt_le_sqrt hdet_sq
    _ = |e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0| := h_abs_eq.symm

private lemma norm_le_abs_zero_add_abs_one (v : Euc2) :
    ‖v‖ ≤ |v 0| + |v 1| := by
  have hsq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_two, star_trivial]
    ring
  have h1 : v 0 ^ 2 + v 1 ^ 2 ≤ (|v 0| + |v 1|) ^ 2 := by
    nlinarith [sq_abs (v 0), sq_abs (v 1), abs_nonneg (v 0), abs_nonneg (v 1)]
  nlinarith [norm_nonneg v, abs_nonneg (v 0), abs_nonneg (v 1)]

private lemma finrank_le_two_of_discrete_addSubgroup
    (Λ : AddSubgroup Euc2) (hΛ_disc : DiscreteTopology Λ) :
    Module.finrank ℤ Λ ≤ 2 := by
  by_contra hlt
  push Not at hlt
  have hlt' : 3 ≤ Module.finrank ℤ Λ := hlt
  obtain ⟨w, hw_li⟩ := exists_linearIndependent_of_le_finrank hlt'
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp (isOpen_discrete ({(0 : Λ)} : Set Λ))
    (0 : Λ) (mem_singleton 0)
  have hδ_zero : ∀ x : Λ, ‖(x : Euc2)‖ < δ → x = 0 := by
    intro x hx
    have hmem : x ∈ Metric.ball (0 : Λ) δ := by
      simpa [Metric.mem_ball, Subtype.dist_eq, dist_zero_right] using hx
    exact mem_singleton_iff.mp (hδ_ball hmem)
  let C : ℝ := ‖(w 0 : Euc2)‖ + ‖(w 1 : Euc2)‖ + ‖(w 2 : Euc2)‖ + 1
  have hC_pos : 0 < C := by positivity
  let K : ℕ := ⌈4 * C / δ⌉₊ + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_real_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  have hK_gt : 4 * C / δ < K := by
    have hceil : 4 * C / δ ≤ (⌈4 * C / δ⌉₊ : ℝ) := Nat.le_ceil _
    have hcast : (K : ℝ) = (⌈4 * C / δ⌉₊ : ℝ) + 1 := by simp [K]
    linarith
  have hbox_lt : 2 * C / (K : ℝ) < δ / 2 := by
    rw [div_lt_div_iff₀ hK_real_pos (by norm_num)]
    have hmul : 4 * C < (K : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hK_gt
    linarith
  let N : ℕ := 5 * K ^ 2
  let D : Finset (ℕ × ℕ × ℕ) :=
    Finset.range (N + 1) ×ˢ (Finset.range (N + 1) ×ˢ Finset.range (N + 1))
  let B : Finset (ℤ × ℤ) :=
    Finset.Icc (-(N * K : ℤ)) (N * K : ℤ) ×ˢ Finset.Icc (-(N * K : ℤ)) (N * K : ℤ)
  let pt : ℕ × ℕ × ℕ → Λ := fun t ↦
    (t.1 : ℤ) • w 0 + (t.2.1 : ℤ) • w 1 + (t.2.2 : ℤ) • w 2
  let scale : ℝ := (K : ℝ) / (2 * C)
  have hscale_pos : 0 < scale := div_pos hK_real_pos (by positivity)
  let box : ℕ × ℕ × ℕ → ℤ × ℤ := fun t ↦
    (⌊(pt t : Euc2) 0 * scale⌋, ⌊(pt t : Euc2) 1 * scale⌋)
  have hmaps : ∀ t ∈ D, box t ∈ B := by
    intro t ht
    simp only [D, Finset.mem_product, Finset.mem_range] at ht
    obtain ⟨ha, hb, hc⟩ := ht
    have hnorm : ‖(pt t : Euc2)‖ ≤ (N : ℝ) * C := by
      have ha' : (t.1 : ℝ) ≤ N := Nat.cast_le.mpr (Nat.le_of_lt_succ ha)
      have hb' : (t.2.1 : ℝ) ≤ N := Nat.cast_le.mpr (Nat.le_of_lt_succ hb)
      have hc' : (t.2.2 : ℝ) ≤ N := Nat.cast_le.mpr (Nat.le_of_lt_succ hc)
      have hpt_coe : (pt t : Euc2) =
          (t.1 : ℝ) • (w 0 : Euc2) + (t.2.1 : ℝ) • (w 1 : Euc2) + (t.2.2 : ℝ) • (w 2 : Euc2) := by
        dsimp only [pt]
        rw [AddSubgroup.coe_add, AddSubgroup.coe_add, AddSubgroup.coe_zsmul,
          AddSubgroup.coe_zsmul, AddSubgroup.coe_zsmul, natCast_zsmul, natCast_zsmul,
          natCast_zsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
          ← Nat.cast_smul_eq_nsmul ℝ]
      calc
        ‖(pt t : Euc2)‖ ≤ ‖(t.1 : ℝ) • (w 0 : Euc2)‖ + ‖(t.2.1 : ℝ) • (w 1 : Euc2)‖ +
            ‖(t.2.2 : ℝ) • (w 2 : Euc2)‖ := by
          rw [hpt_coe]
          exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        _ = (t.1 : ℝ) * ‖(w 0 : Euc2)‖ + (t.2.1 : ℝ) * ‖(w 1 : Euc2)‖ +
            (t.2.2 : ℝ) * ‖(w 2 : Euc2)‖ := by
          simp [norm_smul]
        _ ≤ (N : ℝ) * ‖(w 0 : Euc2)‖ + (N : ℝ) * ‖(w 1 : Euc2)‖ +
            (N : ℝ) * ‖(w 2 : Euc2)‖ := by gcongr
        _ ≤ (N : ℝ) * C := by dsimp only [C]; nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have hcoord : ∀ i : Fin 2, |(pt t : Euc2) i * scale| ≤ ((N * K : ℤ) : ℝ) := by
      intro i
      have hi : |(pt t : Euc2) i| ≤ ‖(pt t : Euc2)‖ := by
        have h := PiLp.norm_apply_le (pt t : Euc2) i
        rwa [Real.norm_eq_abs] at h
      rw [abs_mul, abs_of_pos hscale_pos]
      have hprod : |(pt t : Euc2) i| * scale ≤ ((N : ℝ) * C) * scale :=
        mul_le_mul_of_nonneg_right (hi.trans hnorm) hscale_pos.le
      have hsimpl : ((N : ℝ) * C) * scale = (N : ℝ) * (K : ℝ) / 2 := by
        dsimp only [scale]
        have hC0 : C ≠ 0 := hC_pos.ne'
        field_simp
      have hhalf : (N : ℝ) * (K : ℝ) / 2 ≤ ((N * K : ℤ) : ℝ) := by
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) N, hK_real_pos]
      linarith
    have hc0 := abs_le.mp (hcoord 0)
    have hc1 := abs_le.mp (hcoord 1)
    push_cast at hc0 hc1
    simp only [B, box, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact Int.le_floor.mpr (by push_cast; linarith [hc0.1])
    · exact Int.floor_le_iff.mpr (by push_cast; linarith [hc0.2])
    · exact Int.le_floor.mpr (by push_cast; linarith [hc1.1])
    · exact Int.floor_le_iff.mpr (by push_cast; linarith [hc1.2])
  have hcard_lt : B.card < D.card := by
    have hD : D.card = (N + 1) ^ 3 := by
      simp [D, Finset.card_product, pow_succ, mul_assoc]
    have hB : B.card = (2 * (N * K) + 1) ^ 2 := by
      have hIcc : (Finset.Icc (-(N * K : ℤ)) (N * K : ℤ)).card = 2 * (N * K) + 1 := by
        rw [Int.card_Icc]
        omega
      simp [B, Finset.card_product, hIcc, sq]
    rw [hD, hB]
    dsimp only [N]
    have hK1 : 1 ≤ K := hK_pos
    nlinarith [sq_nonneg K, sq_nonneg (K ^ 2)]
  obtain ⟨t₁, ht₁, t₂, ht₂, hne, hbox_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
  have hdiff_coord : ∀ i : Fin 2, |((pt t₁ - pt t₂ : Λ) : Euc2) i| < δ / 2 := by
    intro i
    have hfl : ⌊(pt t₁ : Euc2) i * scale⌋ = ⌊(pt t₂ : Euc2) i * scale⌋ := by
      fin_cases i
      · exact (Prod.mk.inj hbox_eq).1
      · exact (Prod.mk.inj hbox_eq).2
    have h1 := Int.floor_le ((pt t₁ : Euc2) i * scale)
    have h2 := Int.lt_floor_add_one ((pt t₁ : Euc2) i * scale)
    have h3 := Int.floor_le ((pt t₂ : Euc2) i * scale)
    have h4 := Int.lt_floor_add_one ((pt t₂ : Euc2) i * scale)
    rw [hfl] at h1 h2
    have habs_s : |((pt t₁ : Euc2) i - (pt t₂ : Euc2) i)| * scale < 1 := by
      rw [← abs_of_pos hscale_pos, ← abs_mul, sub_mul, abs_lt]
      constructor <;> linarith
    have habs_lt : |((pt t₁ - pt t₂ : Λ) : Euc2) i| < 2 * C / (K : ℝ) := by
      rw [AddSubgroup.coe_sub, PiLp.sub_apply]
      rw [lt_div_iff₀ hK_real_pos]
      have hmul : |((pt t₁ : Euc2) i - (pt t₂ : Euc2) i)| * (K : ℝ) < 2 * C := by
        have h' : |((pt t₁ : Euc2) i - (pt t₂ : Euc2) i)| * ((K : ℝ) / (2 * C)) < 1 := habs_s
        rwa [mul_div_assoc', div_lt_one (by positivity)] at h'
      exact hmul
    exact habs_lt.trans hbox_lt
  have hnorm_diff : ‖((pt t₁ - pt t₂ : Λ) : Euc2)‖ < δ := by
    have hsum_le := norm_le_abs_zero_add_abs_one ((pt t₁ - pt t₂ : Λ) : Euc2)
    linarith [hdiff_coord 0, hdiff_coord 1]
  have hpt_eq : pt t₁ = pt t₂ := sub_eq_zero.mp (hδ_zero _ hnorm_diff)
  have hcomb :
      ((t₁.1 : ℤ) - (t₂.1 : ℤ)) • w 0 +
      ((t₁.2.1 : ℤ) - (t₂.2.1 : ℤ)) • w 1 +
      ((t₁.2.2 : ℤ) - (t₂.2.2 : ℤ)) • w 2 = 0 := by
    have hsub : pt t₁ - pt t₂ = 0 := sub_eq_zero.mpr hpt_eq
    dsimp only [pt] at hsub
    simp only [sub_smul]
    calc
      ((t₁.1 : ℤ) • w 0 - (t₂.1 : ℤ) • w 0) +
          ((t₁.2.1 : ℤ) • w 1 - (t₂.2.1 : ℤ) • w 1) +
          ((t₁.2.2 : ℤ) • w 2 - (t₂.2.2 : ℤ) • w 2) =
        ((t₁.1 : ℤ) • w 0 + (t₁.2.1 : ℤ) • w 1 + (t₁.2.2 : ℤ) • w 2) -
          ((t₂.1 : ℤ) • w 0 + (t₂.2.1 : ℤ) • w 1 + (t₂.2.2 : ℤ) • w 2) := by abel
      _ = 0 := hsub
  have hlin := Fintype.linearIndependent_iff.mp hw_li
    ![(t₁.1 : ℤ) - (t₂.1 : ℤ), (t₁.2.1 : ℤ) - (t₂.2.1 : ℤ), (t₁.2.2 : ℤ) - (t₂.2.2 : ℤ)]
    (by simpa [Fin.sum_univ_three, add_assoc] using hcomb)
  have ha_eq : t₁.1 = t₂.1 := Int.ofNat.inj (sub_eq_zero.mp (hlin 0))
  have hb_eq : t₁.2.1 = t₂.2.1 := Int.ofNat.inj (sub_eq_zero.mp (hlin 1))
  have hc_eq : t₁.2.2 = t₂.2.2 := Int.ofNat.inj (sub_eq_zero.mp (hlin 2))
  exact hne (Prod.ext ha_eq (Prod.ext hb_eq hc_eq))

/-- **Gauss lattice reduction in `ℝ²`**: every discrete closed additive subgroup `Λ` of
`EuclideanSpace ℝ (Fin 2)` whose `ℝ`-span is the whole plane admits a `ℤ`-basis `(e₁, e₂)` such
that `0 < ‖e₁‖ ≤ ‖e₂‖` and `2 * |inner ℝ e₁ e₂| ≤ ‖e₁‖ ^ 2`. -/
theorem exists_gauss_reduced_basis_of_discrete_span
    (Λ : AddSubgroup (EuclideanSpace ℝ (Fin 2)))
    (hΛ_closed : IsClosed (Λ : Set (EuclideanSpace ℝ (Fin 2))))
    (hΛ_disc : DiscreteTopology Λ)
    (hΛ_span : Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin 2))) = ⊤) :
    ∃ e₁ e₂ : EuclideanSpace ℝ (Fin 2),
      e₁ ∈ Λ ∧ e₂ ∈ Λ ∧
      (∀ w ∈ Λ, ∃ a b : ℤ, w = a • e₁ + b • e₂) ∧
      LinearIndependent ℝ ![e₁, e₂] ∧
      0 < ‖e₁‖ ∧ ‖e₁‖ ≤ ‖e₂‖ ∧ 2 * |inner ℝ e₁ e₂| ≤ ‖e₁‖ ^ 2 := by
  have hfin_ball : ∀ R : ℝ, ((Λ : Set Euc2) ∩ Metric.closedBall (0 : Euc2) R).Finite := by
    intro R
    have hcomp : IsCompact ((Λ : Set Euc2) ∩ Metric.closedBall (0 : Euc2) R) :=
      (isCompact_closedBall (0 : Euc2) R).inter_left hΛ_closed
    have hdisc : IsDiscrete ((Λ : Set Euc2) ∩ Metric.closedBall (0 : Euc2) R) :=
      (isDiscrete_iff_discreteTopology.mpr hΛ_disc).mono Set.inter_subset_left
    exact hcomp.finite hdisc
  obtain ⟨b_set, hb_sub, hb_span_raw, hb_li_raw⟩ :=
    exists_linearIndependent ℝ (Λ : Set Euc2)
  have hspan_top : Submodule.span ℝ b_set = ⊤ :=
    hb_span_raw.trans hΛ_span
  have instFin : Finite b_set := hb_li_raw.finite
  let instFintype : Fintype b_set := Fintype.ofFinite b_set
  have hcard_b : Fintype.card b_set = 2 := by
    rw [← finrank_eq_card_basis
        (Module.Basis.mk hb_li_raw (by rw [Subtype.range_coe]; exact hspan_top.ge)),
      finrank_euclideanSpace_fin]
  let e_idx : Fin 2 ≃ b_set := (Fintype.equivFinOfCardEq hcard_b).symm
  let v₁ : Euc2 := (e_idx 0).1
  let v₂ : Euc2 := (e_idx 1).1
  have hv₁Λ : v₁ ∈ Λ := hb_sub (e_idx 0).2
  have hv₂Λ : v₂ ∈ Λ := hb_sub (e_idx 1).2
  have hv_li : LinearIndependent ℝ ![v₁, v₂] := by
    have hcomp : ![v₁, v₂] = Subtype.val ∘ ⇑e_idx := by
      ext i j
      fin_cases i <;> rfl
    rw [hcomp]
    exact hb_li_raw.comp ⇑e_idx e_idx.injective
  let bℝ : Module.Basis (Fin 2) ℝ Euc2 :=
    basisOfLinearIndependentOfCardEqFinrank hv_li (by simp)
  have hb0 : bℝ 0 = v₁ := by simp [bℝ, basisOfLinearIndependentOfCardEqFinrank]
  have hb1 : bℝ 1 = v₂ := by simp [bℝ, basisOfLinearIndependentOfCardEqFinrank]
  let P₀ : Set Euc2 := {z | bℝ.repr z 0 ∈ Set.Icc 0 1 ∧ bℝ.repr z 1 ∈ Set.Icc 0 1}
  have hP₀_bd : Bornology.IsBounded P₀ := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ p.1 • v₁ + p.2 • v₂) := by fun_prop
    have himg : P₀ ⊆ (fun p : ℝ × ℝ ↦ p.1 • v₁ + p.2 • v₂) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
      intro z hz
      refine ⟨(bℝ.repr z 0, bℝ.repr z 1), ⟨hz.1, hz.2⟩, ?_⟩
      have hsum := bℝ.sum_repr z
      rw [Fin.sum_univ_two, hb0, hb1] at hsum
      exact hsum
    exact ((isCompact_Icc.prod isCompact_Icc).image hcont).isBounded.subset himg
  obtain ⟨R₀, hR₀⟩ := hP₀_bd.subset_closedBall 0
  let F_set : Set Euc2 := (Λ : Set Euc2) ∩ Metric.closedBall (0 : Euc2) R₀
  have hF_fin : F_set.Finite := hfin_ball R₀
  let S_gen : Set Euc2 := insert v₁ (insert v₂ F_set)
  have hS_fin : S_gen.Finite := (hF_fin.insert v₂).insert v₁
  let S_sub : Finset Λ := hS_fin.toFinset.preimage Subtype.val Set.injOn_subtype_val
  have hΛ_fg : ∃ s : Finset Λ, AddSubgroup.closure (s : Set Λ) = ⊤ := by
    refine ⟨S_sub, ?_⟩
    ext x
    simp only [AddSubgroup.mem_top, iff_true]
    rcases x with ⟨w, hwΛ⟩
    let a₀ : ℤ := ⌊bℝ.repr w 0⌋
    let a₁ : ℤ := ⌊bℝ.repr w 1⌋
    let r : Euc2 := w - (a₀ • v₁ + a₁ • v₂)
    have hrΛ : r ∈ Λ := Λ.sub_mem hwΛ (Λ.add_mem (Λ.zsmul_mem hv₁Λ a₀) (Λ.zsmul_mem hv₂Λ a₁))
    have hr_repr0 : bℝ.repr r 0 = bℝ.repr w 0 - a₀ := by
      simp [r, ← hb0, ← hb1]
    have hr_repr1 : bℝ.repr r 1 = bℝ.repr w 1 - a₁ := by
      simp [r, ← hb0, ← hb1]
    have hr_P₀ : r ∈ P₀ := by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [hr_repr0]; exact sub_nonneg.mpr (Int.floor_le _)
      · rw [hr_repr0]; linarith [Int.lt_floor_add_one (bℝ.repr w 0)]
      · rw [hr_repr1]; exact sub_nonneg.mpr (Int.floor_le _)
      · rw [hr_repr1]; linarith [Int.lt_floor_add_one (bℝ.repr w 1)]
    have hr_S : r ∈ S_gen := Or.inr (Or.inr ⟨hrΛ, hR₀ hr_P₀⟩)
    have hr_mem : (⟨r, hrΛ⟩ : Λ) ∈ AddSubgroup.closure (S_sub : Set Λ) :=
      AddSubgroup.subset_closure (by
        rw [Finset.mem_coe, Finset.mem_preimage, hS_fin.mem_toFinset]
        exact hr_S)
    have hv₁_mem : (⟨v₁, hv₁Λ⟩ : Λ) ∈ AddSubgroup.closure (S_sub : Set Λ) :=
      AddSubgroup.subset_closure (by
        rw [Finset.mem_coe, Finset.mem_preimage, hS_fin.mem_toFinset]
        exact Or.inl rfl)
    have hv₂_mem : (⟨v₂, hv₂Λ⟩ : Λ) ∈ AddSubgroup.closure (S_sub : Set Λ) :=
      AddSubgroup.subset_closure (by
        rw [Finset.mem_coe, Finset.mem_preimage, hS_fin.mem_toFinset]
        exact Or.inr (Or.inl rfl))
    have hw_eq : (⟨w, hwΛ⟩ : Λ) =
        ⟨r, hrΛ⟩ + (a₀ • (⟨v₁, hv₁Λ⟩ : Λ) + a₁ • (⟨v₂, hv₂Λ⟩ : Λ)) := by
      ext
      simp [r]
    rw [hw_eq]
    exact (AddSubgroup.closure (S_sub : Set Λ)).add_mem hr_mem
      ((AddSubgroup.closure (S_sub : Set Λ)).add_mem
        ((AddSubgroup.closure (S_sub : Set Λ)).zsmul_mem hv₁_mem a₀)
        ((AddSubgroup.closure (S_sub : Set Λ)).zsmul_mem hv₂_mem a₁))
  have instModFin : Module.Finite ℤ Λ := by
    rw [Module.finite_def]
    obtain ⟨s, hs⟩ := hΛ_fg
    refine ⟨s, eq_top_iff.mpr fun x _ ↦ ?_⟩
    have hx : x ∈ AddSubgroup.closure (s : Set Λ) := by
      rw [hs]
      exact AddSubgroup.mem_top x
    exact AddSubgroup.closure_induction (p := fun y _ ↦ y ∈ Submodule.span ℤ (s : Set Λ))
      (fun y hy ↦ Submodule.subset_span hy) (Submodule.zero_mem _)
      (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      (fun _ _ ha ↦ Submodule.neg_mem _ ha) hx
  have instTF : Module.IsTorsionFree ℤ Λ :=
    Module.isTorsionFree_iff_smul_eq_zero.mpr fun a x hax ↦ by
      have h0 : (a : ℝ) • (x : Euc2) = 0 := by
        simpa only [AddSubgroup.coe_zsmul, AddSubgroup.coe_zero, Int.cast_smul_eq_zsmul ℝ]
          using congrArg Subtype.val hax
      exact (smul_eq_zero.mp h0).imp Int.cast_eq_zero.mp Subtype.ext
  have hrank_ge : 2 ≤ Module.finrank ℤ Λ := by
    let φ : (Fin 2 →₀ ℤ) →ₗ[ℤ] Λ :=
      Finsupp.linearCombination ℤ (![(⟨v₁, hv₁Λ⟩ : Λ), (⟨v₂, hv₂Λ⟩ : Λ)])
    have hinj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      rw [LinearMap.mem_ker] at hc
      have hcE : (c 0 : ℝ) • v₁ + (c 1 : ℝ) • v₂ = 0 := by
        have hval : (c 0 : ℤ) • v₁ + (c 1 : ℤ) • v₂ = 0 := by
          have h0 := congrArg Subtype.val hc
          simpa [φ, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_two]
            using h0
        simpa only [Int.cast_smul_eq_zsmul ℝ] using hval
      have hlin := Fintype.linearIndependent_iff.mp hv_li ![((c 0 : ℤ) : ℝ), ((c 1 : ℤ) : ℝ)]
        (by simpa [Fin.sum_univ_two] using hcE)
      ext i
      fin_cases i
      · exact Int.cast_eq_zero.mp (hlin 0)
      · exact Int.cast_eq_zero.mp (hlin 1)
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simpa using hle
  have hrank_le : Module.finrank ℤ Λ ≤ 2 := finrank_le_two_of_discrete_addSubgroup Λ hΛ_disc
  have hrank_eq : Module.finrank ℤ Λ = 2 := le_antisymm hrank_le hrank_ge
  let bΛ : Module.Basis (Fin 2) ℤ Λ := Module.finBasisOfFinrankEq ℤ Λ hrank_eq
  let u₀₁ : Euc2 := (bΛ 0 : Euc2)
  let u₀₂ : Euc2 := (bΛ 1 : Euc2)
  let M₀ : ℝ := max ‖u₀₁‖ ‖u₀₂‖
  let B_set : Set Euc2 := (Λ : Set Euc2) ∩ Metric.closedBall (0 : Euc2) M₀
  have hB_fin : B_set.Finite := hfin_ball M₀
  let B_fin : Finset Euc2 := hB_fin.toFinset
  let IsZBasis : Euc2 × Euc2 → Prop := fun p ↦
    p.1 ∈ Λ ∧ p.2 ∈ Λ ∧ (∀ w ∈ Λ, ∃ a b : ℤ, w = a • p.1 + b • p.2) ∧
    LinearIndependent ℝ ![p.1, p.2]
  classical
  let Cand : Finset (Euc2 × Euc2) := (B_fin ×ˢ B_fin).filter IsZBasis
  have hu₀_basis : IsZBasis (u₀₁, u₀₂) := by
    refine ⟨(bΛ 0).2, (bΛ 1).2, ?_, ?_⟩
    · intro w hw
      refine ⟨bΛ.repr ⟨w, hw⟩ 0, bΛ.repr ⟨w, hw⟩ 1, ?_⟩
      have hsum := bΛ.sum_repr ⟨w, hw⟩
      rw [Fin.sum_univ_two] at hsum
      have hval := congrArg Subtype.val hsum
      simpa [u₀₁, u₀₂] using hval.symm
    · have hspan_top' : Submodule.span ℝ (Set.range ![u₀₁, u₀₂]) = ⊤ := by
        rw [eq_top_iff, ← hΛ_span, Submodule.span_le]
        intro w hw
        obtain ⟨a, b, rfl⟩ : ∃ a b : ℤ, w = a • u₀₁ + b • u₀₂ := by
          refine ⟨bΛ.repr ⟨w, hw⟩ 0, bΛ.repr ⟨w, hw⟩ 1, ?_⟩
          have hsum := bΛ.sum_repr ⟨w, hw⟩
          rw [Fin.sum_univ_two] at hsum
          have hval := congrArg Subtype.val hsum
          simpa [u₀₁, u₀₂] using hval.symm
        have hu₀₁_mem : u₀₁ ∈ Submodule.span ℝ (Set.range ![u₀₁, u₀₂]) :=
          Submodule.subset_span ⟨0, rfl⟩
        have hu₀₂_mem : u₀₂ ∈ Submodule.span ℝ (Set.range ![u₀₁, u₀₂]) :=
          Submodule.subset_span ⟨1, rfl⟩
        rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hu₀₁_mem)
          (Submodule.smul_mem _ _ hu₀₂_mem)
      exact linearIndependent_of_top_le_span_of_card_eq_finrank hspan_top'.ge (by simp)
  have hu₀_mem : (u₀₁, u₀₂) ∈ Cand := by
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨?_, ?_⟩, hu₀_basis⟩
    · rw [hB_fin.mem_toFinset]
      exact ⟨(bΛ 0).2, by simp [M₀, u₀₁]⟩
    · rw [hB_fin.mem_toFinset]
      exact ⟨(bΛ 1).2, by simp [M₀, u₀₂]⟩
  obtain ⟨⟨e₁, e₂⟩, he_mem, he_min⟩ :=
    Finset.exists_min_image Cand (fun p : Euc2 × Euc2 ↦ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ⟨_, hu₀_mem⟩
  rw [Finset.mem_filter, Finset.mem_product] at he_mem
  obtain ⟨⟨he₁_B, he₂_B⟩, he₁Λ, he₂Λ, he_gen, he_li⟩ := he_mem
  have he₁_M₀ : ‖e₁‖ ≤ M₀ := by
    rw [hB_fin.mem_toFinset] at he₁_B
    simpa [mem_closedBall, dist_zero_right] using he₁_B.2
  have he₂_M₀ : ‖e₂‖ ≤ M₀ := by
    rw [hB_fin.mem_toFinset] at he₂_B
    simpa [mem_closedBall, dist_zero_right] using he₂_B.2
  have he₁_ne : e₁ ≠ 0 := he_li.ne_zero 0
  have he₂_ne : e₂ ≠ 0 := he_li.ne_zero 1
  have h1_pos : 0 < ‖e₁‖ := norm_pos_iff.mpr he₁_ne
  have h2_pos : 0 < ‖e₂‖ := norm_pos_iff.mpr he₂_ne
  suffices h_reduced : ∀ f₁ f₂ : Euc2,
      f₁ ∈ Λ → f₂ ∈ Λ →
      (∀ w ∈ Λ, ∃ a b : ℤ, w = a • f₁ + b • f₂) →
      LinearIndependent ℝ ![f₁, f₂] →
      ‖f₁‖ ≤ M₀ → ‖f₂‖ ≤ M₀ →
      (∀ p ∈ Cand, ‖f₁‖ ^ 2 + ‖f₂‖ ^ 2 ≤ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) →
      ‖f₁‖ ≤ ‖f₂‖ →
      2 * |inner ℝ f₁ f₂| ≤ ‖f₁‖ ^ 2 by
    by_cases h12 : ‖e₁‖ ≤ ‖e₂‖
    · exact ⟨e₁, e₂, he₁Λ, he₂Λ, he_gen, he_li, h1_pos, h12,
        h_reduced e₁ e₂ he₁Λ he₂Λ he_gen he_li he₁_M₀ he₂_M₀ he_min h12⟩
    · push Not at h12
      have hswap_gen : ∀ w ∈ Λ, ∃ a b : ℤ, w = a • e₂ + b • e₁ := fun w hw ↦
        let ⟨a, b, hab⟩ := he_gen w hw; ⟨b, a, by rw [hab, add_comm]⟩
      have hswap_li : LinearIndependent ℝ ![e₂, e₁] := by
        have hperm : ![e₂, e₁] = ![e₁, e₂] ∘ Equiv.swap 0 1 := by
          ext i j; fin_cases i <;> rfl
        rw [hperm]
        exact he_li.comp _ (Equiv.injective _)
      have hswap_min : ∀ p ∈ Cand, ‖e₂‖ ^ 2 + ‖e₁‖ ^ 2 ≤ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := fun p hp ↦ by
        linarith [he_min p hp]
      exact ⟨e₂, e₁, he₂Λ, he₁Λ, hswap_gen, hswap_li, h2_pos, h12.le,
        h_reduced e₂ e₁ he₂Λ he₁Λ hswap_gen hswap_li he₂_M₀ he₁_M₀ hswap_min h12.le⟩
  intro f₁ f₂ hf₁Λ hf₂Λ hf_gen hf_li hf₁_M₀ hf₂_M₀ hf_min hf12
  have hf1_pos : 0 < ‖f₁‖ := norm_pos_iff.mpr (hf_li.ne_zero 0)
  have hf1_ne : ‖f₁‖ ≠ 0 := hf1_pos.ne'
  have hf1_sq_pos : 0 < ‖f₁‖ ^ 2 := sq_pos_of_pos hf1_pos
  by_contra hnot
  push Not at hnot
  let q : ℝ := inner ℝ f₁ f₂ / ‖f₁‖ ^ 2
  let m : ℤ := round q
  let f₂' : Euc2 := f₂ - m • f₁
  have hm_bound : |(m : ℝ) - q| ≤ 1 / 2 := by
    rw [abs_sub_comm]
    exact abs_sub_round q
  have hnorm_f₂' : ‖f₂'‖ ^ 2 =
      ‖f₂‖ ^ 2 - (inner ℝ f₁ f₂) ^ 2 / ‖f₁‖ ^ 2 + ((m : ℝ) - q) ^ 2 * ‖f₁‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    dsimp only [f₂', q]
    rw [← Int.cast_smul_eq_zsmul ℝ, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, real_inner_comm f₂ f₁]
    simp only [conj_trivial, real_inner_self_eq_norm_sq]
    field_simp
    ring
  have hinner_gt : (1 / 4 : ℝ) * ‖f₁‖ ^ 4 < (inner ℝ f₁ f₂) ^ 2 := by
    have habs : (1 / 2 : ℝ) * ‖f₁‖ ^ 2 < |inner ℝ f₁ f₂| := by linarith
    have hsq : ((1 / 2 : ℝ) * ‖f₁‖ ^ 2) ^ 2 < |inner ℝ f₁ f₂| ^ 2 :=
      pow_lt_pow_left₀ habs (by positivity) (by decide : 2 ≠ 0)
    rw [sq_abs] at hsq
    linarith [show ((1 / 2 : ℝ) * ‖f₁‖ ^ 2) ^ 2 = (1 / 4 : ℝ) * ‖f₁‖ ^ 4 by ring]
  have hdiv_gt : (1 / 4 : ℝ) * ‖f₁‖ ^ 2 < (inner ℝ f₁ f₂) ^ 2 / ‖f₁‖ ^ 2 := by
    rw [lt_div_iff₀ hf1_sq_pos]
    linarith [show (1 / 4 : ℝ) * ‖f₁‖ ^ 2 * ‖f₁‖ ^ 2 = (1 / 4 : ℝ) * ‖f₁‖ ^ 4 by ring]
  have hm_sq_le : ((m : ℝ) - q) ^ 2 * ‖f₁‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖f₁‖ ^ 2 := by
    have h1 : ((m : ℝ) - q) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hm_bound 2
    nlinarith
  have hf₂'_lt_sq : ‖f₂'‖ ^ 2 < ‖f₂‖ ^ 2 := by linarith
  have hf₂'_lt : ‖f₂'‖ < ‖f₂‖ := by
    nlinarith [norm_nonneg f₂', norm_nonneg f₂]
  have hf₂'_Cand : (f₁, f₂') ∈ Cand := by
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨?_, ?_⟩, hf₁Λ, Λ.sub_mem hf₂Λ (Λ.zsmul_mem hf₁Λ m), ?_, ?_⟩
    · rw [hB_fin.mem_toFinset]
      exact ⟨hf₁Λ, by simpa [mem_closedBall, dist_zero_right] using hf₁_M₀⟩
    · rw [hB_fin.mem_toFinset]
      exact ⟨Λ.sub_mem hf₂Λ (Λ.zsmul_mem hf₁Λ m), by
        simpa [mem_closedBall, dist_zero_right] using (hf₂'_lt.le.trans hf₂_M₀)⟩
    · intro w hw
      obtain ⟨a, b, rfl⟩ := hf_gen w hw
      refine ⟨a + b * m, b, ?_⟩
      simp only [f₂', smul_sub, add_smul, mul_smul]
      abel
    · rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_two] at hc
      have hc' : (c 0 - c 1 * (m : ℝ)) • f₁ + c 1 • f₂ = 0 := by
        have hc0 : c 0 • f₁ + c 1 • (f₂ - (m : ℝ) • f₁) = 0 := by
          simpa only [f₂', ← Int.cast_smul_eq_zsmul ℝ, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.head_cons] using hc
        calc
          (c 0 - c 1 * (m : ℝ)) • f₁ + c 1 • f₂ =
              c 0 • f₁ + c 1 • (f₂ - (m : ℝ) • f₁) := by module
          _ = 0 := hc0
      have hlin := Fintype.linearIndependent_iff.mp hf_li ![c 0 - c 1 * (m : ℝ), c 1]
        (by simpa [Fin.sum_univ_two] using hc')
      have hc1 : c 1 = 0 := hlin 1
      have hc0 : c 0 = 0 := by
        have h0 := hlin 0
        simp only [Matrix.cons_val_zero, hc1, zero_mul, sub_zero] at h0
        exact h0
      intro i
      fin_cases i
      · exact hc0
      · exact hc1
  linarith [hf_min (f₁, f₂') hf₂'_Cand]

/-- **Fixed-point-free orientation-preserving affine isometries of `ℝ²` are translations**:
if `L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)` has positive determinant and
`z ↦ L z + v` has no fixed points, then `L = LinearIsometryEquiv.refl ℝ _`. -/
theorem euclidean_two_linearIsometry_eq_refl_of_det_pos_of_no_fixed_add
    (L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2))
    (hdet : 0 < LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)))
    (hnofix : ∀ z : EuclideanSpace ℝ (Fin 2), L z + v ≠ z) :
    L = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let M : Matrix (Fin 2) (Fin 2) ℝ := LinearMap.toMatrix b b (L : Euc2 →ₗ[ℝ] Euc2)
  have hbi : ∀ k r : Fin 2, b k r = if k = r then 1 else 0 := fun k r ↦ by
    simp [b, EuclideanSpace.basisFun_apply, eq_comm]
  have hLbi : ∀ k r : Fin 2, L (b k) r = M r k := fun k r ↦ by
    have h1 := LinearMap.toMatrix_apply b b (L : Euc2 →ₗ[ℝ] Euc2) r k
    change M r k = b.repr (L (b k)) r at h1
    rw [h1]
    simp [b]
  have hM_det : M.det = 1 := by
    have horth : Mᵀ * M = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      have hinner : inner ℝ (L (b i)) (L (b j)) = inner ℝ (b i) (b j) := L.inner_map_map _ _
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        at hinner
      fin_cases i <;> fin_cases j <;>
        simp [dotProduct, Fin.sum_univ_two, hbi, hLbi] at hinner ⊢ <;>
        linarith
    have hdet_sq : M.det ^ 2 = 1 := by
      have h1 := congrArg Matrix.det horth
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
      linarith [sq M.det]
    have hdet_pos : 0 < M.det := by
      rwa [LinearMap.det_toMatrix]
    nlinarith
  have hcol0 : M 0 0 ^ 2 + M 1 0 ^ 2 = 1 := by
    have hinner := L.inner_map_map (b 0) (b 0)
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simp only [dotProduct, Fin.sum_univ_two, hbi, hLbi, star_trivial, ↓reduceIte,
      zero_ne_one] at hinner
    linarith
  have hcol1 : M 0 1 ^ 2 + M 1 1 ^ 2 = 1 := by
    have hinner := L.inner_map_map (b 1) (b 1)
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simp only [dotProduct, Fin.sum_univ_two, hbi, hLbi, star_trivial, ↓reduceIte,
      one_ne_zero] at hinner
    linarith
  have hdet_expand : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    rw [Matrix.det_fin_two] at hM_det
    exact hM_det
  have hsym : (M 0 0 - M 1 1) ^ 2 + (M 0 1 + M 1 0) ^ 2 = 0 := by nlinarith
  have h00_11 : M 0 0 = M 1 1 := by
    nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 0 1 + M 1 0)]
  have h01_10 : M 0 1 = -M 1 0 := by
    nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 0 1 + M 1 0)]
  have h00_eq_one : M 0 0 = 1 := by
    by_contra hne1
    let D : Euc2 →ₗ[ℝ] Euc2 := LinearMap.id - (L : Euc2 →ₗ[ℝ] Euc2)
    have hD_det : LinearMap.det D ≠ 0 := by
      rw [← LinearMap.det_toMatrix b D]
      have hMD : LinearMap.toMatrix b b D = 1 - M := by
        simp [D, map_sub, M]
      rw [hMD, Matrix.det_fin_two]
      simp only [Matrix.sub_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
        Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
      rw [h00_11, h01_10]
      simp only [zero_sub, sub_neg_eq_add, zero_add]
      have hsq : M 1 1 ^ 2 + M 1 0 ^ 2 = 1 := by rwa [← h00_11]
      have h2 : (1 - M 1 1) * (1 - M 1 1) - M 1 0 * (-M 1 0) = 2 * (1 - M 1 1) := by nlinarith
      rw [h2]
      intro h0
      exact hne1 (by linarith)
    let eD : Euc2 ≃ₗ[ℝ] Euc2 := D.equivOfDetNeZero hD_det
    let z₀ : Euc2 := eD.symm v
    have hz₀ : D z₀ = v := eD.apply_symm_apply v
    have hfix : L z₀ + v = z₀ := by
      have hsub : z₀ - L z₀ = v := hz₀
      rw [← hsub, add_sub_cancel]
    exact hnofix z₀ hfix
  have h10_zero : M 1 0 = 0 := by nlinarith
  have h01_zero : M 0 1 = 0 := by linarith
  have h11_one : M 1 1 = 1 := by linarith
  have hM_one : M = 1 := by
    ext r c
    fin_cases r <;> fin_cases c <;> simp [h00_eq_one, h01_zero, h10_zero, h11_one]
  have hL_id : (L : Euc2 →ₗ[ℝ] Euc2) = LinearMap.id := by
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_id]
    exact hM_one
  refine LinearIsometryEquiv.ext fun x ↦ ?_
  exact congrFun (congrArg DFunLike.coe hL_id) x

end PaperLib.Riemannian
