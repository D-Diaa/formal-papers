/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrix.SymmetricEntryLaw
public import PaperLib.Probability.RandomMatrix.CompressibleInvertibility
public import PaperLib.Probability.RandomMatrix.SubspaceSmallBall

import PaperLib.Probability.AntiConcentration.LeastCommonDenom
import PaperLib.Probability.EmpiricalProcess.Shattering
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Normed.Lp.PiLp

/-!
# Rudelson--Vershynin No-Gaps Eigenvector Delocalization for Real Symmetric Matrices

This module proves the Rudelson--Vershynin *no-gaps delocalization* theorem for real symmetric
sub-Gaussian random matrices (`A ~ Sym_n(μ)`, `μ ∈ Γ_B`), building on the subspace Gaussian
Fourier small-ball inequality and decoupled bipartite-complement projection in
`PaperLib.Probability.RandomMatrix.SubspaceSmallBall`:
1. **No-gaps approximate-eigenvector delocalization**
   (`ProbabilityTheory.exists_noGaps_approx_eigenvector_delocalization_all`,
   `ProbabilityTheory.exists_noGaps_approx_eigenvector_delocalization`): uniform coordinate-mass
   lower bounds `∑ j ∈ J, v_j² ≥ (c₂ * c₁) ^ 12` across all unit approximate eigenvectors and all
   subsets `J` of size `≥ c₁ n`.
2. **Simultaneous unit-eigenvector no-gaps delocalization**
   (`ProbabilityTheory.exists_noGaps_eigenvector_delocalization_all`,
   `ProbabilityTheory.exists_noGaps_eigenvector_delocalization`): every unit eigenvector of `A ω`
   has at least `(1 - c₁) * n` coordinates `≥ (c₂ * c₁) ^ 6 / √n`.
3. **Hypothesis sharpness and non-vacuity** (`ProbabilityTheory.counterexample_noGaps_large_c1`,
   `ProbabilityTheory.exists_nontrivial_noGaps_delocalization_witness`).

## Main declarations

* `ProbabilityTheory.exists_noGaps_approx_eigenvector_delocalization_all`
* `ProbabilityTheory.exists_noGaps_approx_eigenvector_delocalization`
* `ProbabilityTheory.exists_noGaps_eigenvector_delocalization_all`
* `ProbabilityTheory.exists_noGaps_eigenvector_delocalization`
* `ProbabilityTheory.counterexample_noGaps_large_c1`
* `ProbabilityTheory.exists_nontrivial_noGaps_delocalization_witness`
-/

public section
noncomputable section

open Filter Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal Topology Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### 1. Combinatorial, net, and incompressible spread-coordinate helpers -/

section Helpers

private lemma choose_le_exp_mul_div_pow {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (Nat.choose n k : ℝ) ≤ (Real.exp 1 * n / k) ^ k :=
  (Finset.single_le_sum (f := fun i ↦ (n.choose i : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (sum_choose_le_exp_mul_div_pow hk hkn)

private lemma sum_finset_eq_sum_orderEmbOfFin {α : Type*} [LinearOrder α] (S : Finset α)
    {m : ℕ} (hm : S.card = m) (g : α → ℝ) :
    ∑ x ∈ S, g x = ∑ i : Fin m, g (S.orderEmbOfFin hm i) := by
  rw [← Finset.sum_coe_sort S g, ← (S.orderIsoOfFin hm).toEquiv.sum_comp (fun x : S ↦ g x.1)]
  rfl

private lemma exists_grid_idx_abs_le {M₀ step s : ℝ} (hstep : 0 < step) (hs : |s| ≤ M₀) :
    ∃ j ∈ Finset.range (Nat.floor (2 * M₀ / step) + 1),
      |s - (-M₀ + (j : ℝ) * step)| ≤ step ∧ |-M₀ + (j : ℝ) * step| ≤ M₀ + step := by
  have hlo : 0 ≤ (s + M₀) / step := div_nonneg (by linarith [(abs_le.mp hs).1]) hstep.le
  have hhi : (s + M₀) / step ≤ 2 * M₀ / step :=
    div_le_div_of_nonneg_right (by linarith [(abs_le.mp hs).2]) hstep.le
  let j : ℕ := Nat.floor ((s + M₀) / step)
  have hfl_le : (j : ℝ) * step ≤ s + M₀ := (le_div_iff₀ hstep).mp (Nat.floor_le hlo)
  have hfl_lt : s + M₀ ≤ ((j : ℝ) + 1) * step := (div_le_iff₀ hstep).mp
    (by simpa [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one ((s + M₀) / step)).le)
  have hj_nn : 0 ≤ (j : ℝ) * step := by positivity
  exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hhi)),
    abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp hs).2]⟩⟩

private lemma card_spread_coords_compl_ge {n : ℕ} {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ incompressibleVectors n δ ρ)
    {J : Finset (Fin n)} (hJ : (J.card : ℝ) ≤ (1 / 4) * δ * n) :
    (1 / 4) * δ * n ≤ (((Finset.univ \ J).filter fun i : Fin n ↦
      ρ / Real.sqrt (2 * n) ≤ |v.ofLp i| ∧
        |v.ofLp i| ≤ Real.sqrt (2 / (δ * n))).card : ℝ) := by
  let P_sp : Fin n → Prop := fun i ↦
    ρ / Real.sqrt (2 * n) ≤ |v.ofLp i| ∧ |v.ofLp i| ≤ Real.sqrt (2 / (δ * n))
  have hall := card_spread_coords_of_mem_incompressible hδ hρ hv
  have hsub : Finset.univ.filter P_sp ⊆ J ∪ (Finset.univ \ J).filter P_sp := fun i hi ↦ by
    by_cases hiJ : i ∈ J
    · exact Finset.mem_union_left _ hiJ
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiJ⟩, (Finset.mem_filter.mp hi).2⟩)
  have hcard : ((Finset.univ.filter P_sp).card : ℝ) ≤
      (J.card : ℝ) + (((Finset.univ \ J).filter P_sp).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  linarith

private lemma exists_net_subset_closedBall {k : ℕ} {S : Set (EuclideanSpace ℝ (Fin k))}
    (hS : ∀ x ∈ S, ‖x‖ ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ Net : Finset (EuclideanSpace ℝ (Fin k)),
      (∀ y ∈ Net, y ∈ S) ∧ (∀ x ∈ S, ∃ y ∈ Net, ‖x - y‖ ≤ η) ∧
      (Net.card : ℝ) ≤ (1 + 4 / η) ^ k := by
  classical
  obtain ⟨N₀, _, hcov, hcard⟩ := exists_net_closedBall_euclidean k zero_lt_one (half_pos hη)
  let Near : EuclideanSpace ℝ (Fin k) → Prop := fun z ↦ ∃ y ∈ S, ‖y - z‖ ≤ η / 2
  let pick : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
    fun z ↦ if h : Near z then h.choose else 0
  let N₁ := N₀.filter Near
  refine ⟨N₁.image pick, ?_, ?_, ?_⟩
  · intro y hy; rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    have hz_near : Near z := (Finset.mem_filter.mp hz).2
    simpa [pick, hz_near] using hz_near.choose_spec.1
  · intro x hx; obtain ⟨z, hz, hxz⟩ := hcov x (hS x hx)
    have hz_near : Near z := ⟨x, hx, hxz⟩
    have hpick : ‖pick z - z‖ ≤ η / 2 := by simpa [pick, hz_near] using hz_near.choose_spec.2
    refine ⟨pick z, Finset.mem_image_of_mem pick (Finset.mem_filter.mpr ⟨hz, hz_near⟩), ?_⟩
    have htri : ‖x - pick z‖ ≤ ‖x - z‖ + ‖z - pick z‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - z) (z - pick z)
    rw [norm_sub_rev z (pick z)] at htri; linarith
  · have hcast : ((N₁.image pick).card : ℝ) ≤ (N₀.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_image_le.trans (Finset.card_filter_le _ _))
    rw [show (1 + 2 * 1 / (η / 2) : ℝ) = 1 + 4 / η by field_simp [hη.ne']; ring] at hcard
    exact hcast.trans hcard

private lemma submatrix_mulVec_norm_le {n N m : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin N ↪ Fin n) (g : Fin m ↪ Fin n) (x : Fin m → ℝ) :
    ‖WithLp.toLp 2 ((M.submatrix f g) *ᵥ x)‖ ≤ ‖M‖ * ‖WithLp.toLp 2 x‖ := by
  let x₀ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 x
  let x_ext : EuclideanSpace ℝ (Fin n) := LinearIsometry.piLpExtendByZero 2 ℝ ℝ g x₀
  have hmul (a : Fin N) : ((M.submatrix f g) *ᵥ x) a = (M.toEuclideanLin x_ext).ofLp (f a) := by
    simpa only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, x_ext,
      x₀, mul_comm] using (LinearIsometry.sum_mul_piLpExtendByZero g x₀ (M (f a))).symm
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow,
    ← (LinearIsometry.piLpExtendByZero 2 ℝ ℝ g).norm_map x₀]
  calc ∑ a : Fin N, ‖((M.submatrix f g) *ᵥ x) a‖ ^ 2
      = ∑ j ∈ Finset.univ.image f, ‖(M.toEuclideanLin x_ext).ofLp j‖ ^ 2 := by
        rw [Finset.sum_image fun _ _ _ _ h ↦ f.injective h]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [hmul a]
    _ ≤ ‖M.toEuclideanLin x_ext‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    _ ≤ ‖M‖ ^ 2 * ‖x_ext‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (M.l2_opNorm_mulVec x_ext) 2

end Helpers

/-! ### 2. Deterministic block reduction and Rudelson--Vershynin no-gaps delocalization -/

section NoGapsDelocalization

private lemma noGaps_deterministic_reduction {n m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (h2m : 2 * m ≤ n) {C_op δ₀ ρ₀ ε η : ℝ} (hCop : 0 < C_op) (hδ₀ : 0 < δ₀)
    (hρ₀ : 0 < ρ₀) (hε : 0 < ε) (hε1 : ε ≤ 1) (hm_δ : (m : ℝ) ≤ (1 / 4) * δ₀ * n)
    {A₀ : Matrix (Fin n) (Fin n) ℝ} (hA₀ : ‖A₀‖ ≤ C_op * Real.sqrt n)
    {lam₀ : ℝ} (hlam₀ : |lam₀| ≤ (C_op + 1) * Real.sqrt n)
    {J : Finset (Fin n)} (hJ_card : J.card = m) {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ incompressibleVectors n δ₀ ρ₀)
    (hAv : ‖(A₀ - lam₀ • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v‖ ≤
      2 * ε ^ 7 * Real.sqrt n)
    (hvJ : ∑ j ∈ J, (v.ofLp j) ^ 2 < ε ^ 12) :
    ∃ (I : Finset (Fin n)) (hI : I.card = k) (hIc : (Iᶜ).card = n - k)
      (hR : ((I ∪ J)ᶜ).card = n - k - m),
      ∃ u : EuclideanSpace ℝ (Fin k), ‖u‖ = 1 ∧
        (∀ b : Fin k, |u.ofLp b| ≤ (2 / (ρ₀ * Real.sqrt δ₀)) / Real.sqrt k) ∧
        ∀ u₀ : EuclideanSpace ℝ (Fin k), ‖u - u₀‖ ≤ η →
          ∃ w : Fin (n - k - m) → ℝ,
            ‖WithLp.toLp 2 ((A₀.submatrix ((Iᶜ).orderEmbOfFin hIc).toEmbedding
                (I.orderEmbOfFin hI).toEmbedding) *ᵥ u₀.ofLp +
              ((A₀ - lam₀ • 1).submatrix ((Iᶜ).orderEmbOfFin hIc).toEmbedding
                (((I ∪ J)ᶜ).orderEmbOfFin hR).toEmbedding) *ᵥ w)‖ ≤
              ((2 * C_op + 3) * ε ^ 6 / ρ₀) * (n * Real.sqrt (2 / k)) +
                C_op * Real.sqrt n * η := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  let S_sp := (Finset.univ \ J).filter fun i : Fin n ↦
    ρ₀ / Real.sqrt (2 * n) ≤ |v.ofLp i| ∧ |v.ofLp i| ≤ Real.sqrt (2 / (δ₀ * n))
  obtain ⟨I, hI_sub, hI⟩ := Finset.exists_subset_card_eq (Nat.cast_le.mp
    ((Nat.cast_le.mpr hkm).trans (hm_δ.trans
      (card_spread_coords_compl_ge hδ₀ hρ₀ hv (hJ_card ▸ hm_δ)))))
  have hIJ_disj : Disjoint I J := Finset.disjoint_left.mpr fun i hiI hiJ ↦
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hI_sub hiI)).1).2 hiJ
  have hIc : (Iᶜ).card = n - k := by rw [Finset.card_compl, Fintype.card_fin, hI]
  have hR : ((I ∪ J)ᶜ).card = n - k - m := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hIJ_disj, hI, hJ_card,
      Nat.sub_sub]
  let fI := (I.orderEmbOfFin hI).toEmbedding
  let fIc := ((Iᶜ).orderEmbOfFin hIc).toEmbedding
  let fR := (((I ∪ J)ᶜ).orderEmbOfFin hR).toEmbedding
  let fJ := (J.orderEmbOfFin hJ_card).toEmbedding
  have hdisj : ∀ a b, Iᶜ.orderEmbOfFin hIc a ≠ I.orderEmbOfFin hI b := fun a b hEq ↦
    (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Iᶜ hIc a))
      (hEq ▸ Finset.orderEmbOfFin_mem I hI b)
  let vI : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun b ↦ v.ofLp (fI b)
  have hvI_bounds (b : Fin k) :
      ρ₀ / Real.sqrt (2 * n) ≤ |vI.ofLp b| ∧ |vI.ofLp b| ≤ Real.sqrt (2 / (δ₀ * n)) :=
    (Finset.mem_filter.mp (hI_sub (Finset.orderEmbOfFin_mem I hI b))).2
  have hvI_ge : ρ₀ * Real.sqrt (k / (2 * n)) ≤ ‖vI‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
    calc ρ₀ ^ 2 * (k / (2 * n)) = ∑ _b : Fin k, (ρ₀ / Real.sqrt (2 * n)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
            Real.sq_sqrt (by positivity)]; ring
      _ ≤ ∑ b : Fin k, ‖vI.ofLp b‖ ^ 2 := Finset.sum_le_sum fun b _ ↦ by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (by positivity) (hvI_bounds b).1 2
  have hvI_pos : 0 < ‖vI‖ := lt_of_lt_of_le (by positivity) hvI_ge
  let u : EuclideanSpace ℝ (Fin k) := ‖vI‖⁻¹ • vI
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvI_pos.le), inv_mul_cancel₀ hvI_pos.ne']
  have hu_inf (b : Fin k) : |u.ofLp b| ≤ (2 / (ρ₀ * Real.sqrt δ₀)) / Real.sqrt k := by
    change |‖vI‖⁻¹ * vI.ofLp b| ≤ _
    rw [abs_mul, abs_of_pos (inv_pos.mpr hvI_pos), inv_mul_eq_div]
    refine (div_le_div₀ (Real.sqrt_nonneg _) (hvI_bounds b).2 (by positivity) hvI_ge).trans_eq ?_
    rw [Real.sqrt_div two_pos.le, Real.sqrt_mul hδ₀.le, Real.sqrt_div hk_pos.le,
      Real.sqrt_mul two_pos.le]
    field_simp [hρ₀.ne', (Real.sqrt_pos.mpr hδ₀).ne', (Real.sqrt_pos.mpr hk_pos).ne',
      (Real.sqrt_pos.mpr hn_pos).ne', (Real.sqrt_pos.mpr two_pos).ne']
    rw [Real.sq_sqrt two_pos.le]
  refine ⟨I, hI, hIc, hR, u, hu_norm, hu_inf, fun u₀ hu₀ ↦ ?_⟩
  let B₀ : Matrix (Fin n) (Fin n) ℝ := A₀ - lam₀ • 1
  have hB₀_norm : ‖B₀‖ ≤ (2 * C_op + 1) * Real.sqrt n := by
    have hsm : ‖lam₀ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ |lam₀| := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_one_le (n := Fin n) (𝕜 := ℝ))
        (abs_nonneg lam₀)).trans_eq (mul_one _)
    linarith [norm_sub_le A₀ (lam₀ • (1 : Matrix (Fin n) (Fin n) ℝ))]
  have hpart (a : Fin (n - k)) : (B₀ *ᵥ v.ofLp) (fIc a) =
      ((A₀.submatrix fIc fI) *ᵥ vI.ofLp) a +
      ((B₀.submatrix fIc fR) *ᵥ fun c ↦ v.ofLp (fR c)) a +
      ((B₀.submatrix fIc fJ) *ᵥ fun d ↦ v.ofLp (fJ d)) a := by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    rw [(Finset.union_compl (I ∪ J)).symm, Finset.sum_union disjoint_compl_right,
      Finset.sum_union hIJ_disj, sum_finset_eq_sum_orderEmbOfFin I hI,
      sum_finset_eq_sum_orderEmbOfFin (I ∪ J)ᶜ hR, sum_finset_eq_sum_orderEmbOfFin J hJ_card]
    have hI_eq :
        ∑ i : Fin k, B₀ (fIc a) (I.orderEmbOfFin hI i) * v.ofLp (I.orderEmbOfFin hI i) =
          ∑ i : Fin k, A₀ (fIc a) (fI i) * vI.ofLp i :=
      Finset.sum_congr rfl fun b _ ↦ by
        have hne : fIc a ≠ I.orderEmbOfFin hI b := hdisj a b
        simp [B₀, fI, vI, hne]
    rw [hI_eq]; dsimp [fR, fJ]; ring
  have hB₀_Ic :
      ‖WithLp.toLp 2 fun a ↦ (B₀ *ᵥ v.ofLp) (fIc a)‖ ≤ 2 * ε ^ 7 * Real.sqrt n := by
    refine (le_of_sq_le_sq ?_ (norm_nonneg _)).trans hAv
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← Finset.sum_image (f := fun j ↦ ‖(B₀ *ᵥ v.ofLp) j‖ ^ 2)
        fun _ _ _ _ h ↦ fIc.injective h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  have hvJ_norm : ‖WithLp.toLp 2 fun d ↦ v.ofLp (fJ d)‖ ≤ ε ^ 6 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
    change (∑ x : Fin m, v.ofLp (J.orderEmbOfFin hJ_card x) ^ 2) ≤ (ε ^ 6) ^ 2
    rw [← sum_finset_eq_sum_orderEmbOfFin J hJ_card (fun x ↦ v.ofLp x ^ 2)]
    linarith [hvJ, show (ε ^ 6) ^ 2 = ε ^ 12 by ring]
  have hJ_term : ‖WithLp.toLp 2 ((B₀.submatrix fIc fJ) *ᵥ fun d ↦ v.ofLp (fJ d))‖ ≤
      (2 * C_op + 1) * ε ^ 6 * Real.sqrt n :=
    ((submatrix_mulVec_norm_le B₀ fIc fJ _).trans
      (mul_le_mul hB₀_norm hvJ_norm (norm_nonneg _) (by positivity))).trans_eq (by ring)
  let raw : EuclideanSpace ℝ (Fin (n - k)) := WithLp.toLp 2
    ((A₀.submatrix fIc fI) *ᵥ vI.ofLp + (B₀.submatrix fIc fR) *ᵥ fun c ↦ v.ofLp (fR c))
  have hraw : ‖raw‖ ≤ (2 * C_op + 3) * ε ^ 6 * Real.sqrt n := by
    have heq : raw = (WithLp.toLp 2 fun a ↦ (B₀ *ᵥ v.ofLp) (fIc a)) -
        WithLp.toLp 2 ((B₀.submatrix fIc fJ) *ᵥ fun d ↦ v.ofLp (fJ d)) := by
      apply WithLp.ofLp_injective 2; ext a; simp [raw, hpart a]
    have htri := (heq ▸ norm_sub_le _ _).trans (add_le_add hB₀_Ic hJ_term)
    have hε76 : 2 * ε ^ 7 ≤ 2 * ε ^ 6 := by nlinarith [pow_nonneg hε.le 6]
    nlinarith [Real.sqrt_nonneg n]
  refine ⟨fun c ↦ ‖vI‖⁻¹ * v.ofLp (fR c), ?_⟩
  let scaled : EuclideanSpace ℝ (Fin (n - k)) := WithLp.toLp 2
    ((A₀.submatrix fIc fI) *ᵥ u.ofLp +
      (B₀.submatrix fIc fR) *ᵥ fun c ↦ ‖vI‖⁻¹ * v.ofLp (fR c))
  have hscaled_eq : scaled = ‖vI‖⁻¹ • raw := by
    apply WithLp.ofLp_injective 2; ext a
    simp only [scaled, raw, u, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hscaled_le :
      ‖scaled‖ ≤ ((2 * C_op + 3) * ε ^ 6 / ρ₀) * (n * Real.sqrt (2 / k)) := by
    rw [hscaled_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvI_pos.le), inv_mul_eq_div]
    refine (div_le_div₀ (by positivity) hraw (by positivity) hvI_ge).trans_eq ?_
    rw [Real.sqrt_div hk_pos.le, Real.sqrt_mul two_pos.le, Real.sqrt_div two_pos.le]
    field_simp [hρ₀.ne', (Real.sqrt_pos.mpr hk_pos).ne', (Real.sqrt_pos.mpr hn_pos).ne',
      (Real.sqrt_pos.mpr two_pos).ne']
    rw [Real.sq_sqrt hn_pos.le]
  let diff_u : EuclideanSpace ℝ (Fin (n - k)) :=
    WithLp.toLp 2 ((A₀.submatrix fIc fI) *ᵥ (u₀ - u).ofLp)
  have hdiff_le : ‖diff_u‖ ≤ C_op * Real.sqrt n * η := by
    refine (submatrix_mulVec_norm_le A₀ fIc fI (u₀ - u).ofLp).trans ?_
    rw [show WithLp.toLp 2 (u₀ - u).ofLp = u₀ - u from rfl, norm_sub_rev]
    exact mul_le_mul hA₀ hu₀ (norm_nonneg _) (by positivity)
  have hsum_v : WithLp.toLp 2 ((A₀.submatrix fIc fI) *ᵥ u₀.ofLp +
      (B₀.submatrix fIc fR) *ᵥ fun c ↦ ‖vI‖⁻¹ * v.ofLp (fR c)) = scaled + diff_u := by
    apply WithLp.ofLp_injective 2; ext a
    simp only [scaled, diff_u, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_sub,
      Matrix.mulVec_sub, Pi.sub_apply]
    ring
  rw [hsum_v]; exact (norm_add_le _ _).trans (add_le_add hscaled_le hdiff_le)

private def noGapsBlockEvent {Ω : Type*} {n k : ℕ} (m : ℕ) (A : Ω → Matrix (Fin n) (Fin n) ℝ)
    (lam τ : ℝ) (J I : Finset (Fin n)) (u₀ : EuclideanSpace ℝ (Fin k)) : Set Ω :=
  if h : I.card = k ∧ (Iᶜ).card = n - k ∧ ((I ∪ J)ᶜ).card = n - k - m then
    {ω | ∃ w : Fin (n - k - m) → ℝ,
      ‖WithLp.toLp 2 (((A ω).submatrix ((Iᶜ).orderEmbOfFin h.2.1).toEmbedding
          (I.orderEmbOfFin h.1).toEmbedding) *ᵥ u₀.ofLp +
        ((A ω - lam • 1).submatrix ((Iᶜ).orderEmbOfFin h.2.1).toEmbedding
          (((I ∪ J)ᶜ).orderEmbOfFin h.2.2).toEmbedding) *ᵥ w)‖ ≤ τ}
  else ∅

private lemma noGaps_combinatorial_tail_le {n m k N K Kg : ℕ} {c₁' C_op s η M_g : ℝ}
    (hc₁_pos : 0 < c₁') (hc₁_lt : c₁' ≤ 1 / 4) (hCop_ge : 1 ≤ C_op)
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hMg : M_g = 4 / s)
    (hη : η = (s / (4 * C_op)) * Real.sqrt c₁')
    (hm_ge_c1 : c₁' * n ≤ m) (h2m : 2 * m ≤ n) (hk_eq : k = m / 3) (hm6 : 6 ≤ m)
    (hKk : K ≤ k) (hN_eq : N = n - k)
    (hbase_le : 174960 * C_op * s / ((c₁') ^ 4 * Real.sqrt c₁') ≤ 1 / 324)
    (hk_big : 3 * Nat.ceil (12 * ((Kg : ℝ) + 1) * (3 / c₁') ^ 2 * 9 *
      (4 / c₁') ^ K * (K.factorial : ℝ)) ≤ k) :
    ((Kg : ℝ) + 1) * (Nat.choose n m : ℝ) * (Nat.choose n k : ℝ) * (1 + 4 / η) ^ k *
      ((6 * Real.exp (-M_g ^ 2 / 4)) ^ m + (Nat.choose N K : ℝ) * 3 ^ m * s ^ (m - K)) ≤
      (1 / 6 : ℝ) * Real.exp (-c₁' * n) := by
  have hCop_pos : 0 < C_op := by linarith
  have hk1 : 1 ≤ k := by omega
  have hm_le_4k : m ≤ 4 * k := by omega
  have hKN : K ≤ N := by omega
  have hexp1_lt3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have htermA : (6 * Real.exp (-M_g ^ 2 / 4)) ^ m ≤
      (Nat.choose N K : ℝ) * 3 ^ m * s ^ (m - K) := by
    have hexp_neg : Real.exp (-M_g ^ 2 / 4) ≤ s ^ 2 / 4 := by
      rw [hMg, show -(4 / s) ^ 2 / 4 = -(4 / s ^ 2) by field_simp [hs0.ne'], Real.exp_neg]
      have h1 : 4 / s ^ 2 ≤ Real.exp (4 / s ^ 2) :=
        (by linarith : 4 / s ^ 2 ≤ 4 / s ^ 2 + 1).trans (Real.add_one_le_exp _)
      exact (inv_anti₀ (by positivity) h1).trans_eq (by field_simp [hs0.ne'])
    have h6_le : 6 * Real.exp (-M_g ^ 2 / 4) ≤ 3 * s := by nlinarith [hs0, hs1]
    have hpow1 : (6 * Real.exp (-M_g ^ 2 / 4)) ^ m ≤ 3 ^ m * s ^ m :=
      (pow_le_pow_left₀ (by positivity) h6_le m).trans_eq (mul_pow 3 s m)
    have hNK_ge1 : (1 : ℝ) ≤ (Nat.choose N K : ℝ) := by exact_mod_cast Nat.choose_pos hKN
    have hsm : s ^ m ≤ s ^ (m - K) := pow_le_pow_of_le_one hs0.le hs1 (Nat.sub_le m K)
    calc (6 * Real.exp (-M_g ^ 2 / 4)) ^ m ≤ 1 * (3 ^ m * s ^ m) := by linarith
      _ ≤ (Nat.choose N K : ℝ) * (3 ^ m * s ^ (m - K)) := by gcongr
      _ = (Nat.choose N K : ℝ) * 3 ^ m * s ^ (m - K) := by ring
  let r₀ : ℕ := m % 3
  have hm_decomp : m = 3 * k + r₀ := by omega
  have hr₀_le : r₀ ≤ 2 := by omega
  have hexp_n : Real.exp 1 * (n : ℝ) * c₁' ≤ 3 * m := by
    nlinarith [mul_le_mul_of_nonneg_right hexp1_lt3 (by positivity : 0 ≤ c₁' * n)]
  have hchoose_m : (Nat.choose n m : ℝ) ≤ (3 / c₁') ^ 2 * (27 / (c₁') ^ 3) ^ k := by
    have hdiv : Real.exp 1 * n / m ≤ 3 / c₁' := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < m) hc₁_pos]; linarith
    have h3c_ge1 : 1 ≤ 3 / c₁' := by rw [le_div_iff₀ hc₁_pos]; linarith
    calc (Nat.choose n m : ℝ) ≤ (3 / c₁') ^ m :=
          (choose_le_exp_mul_div_pow (by omega) (by omega)).trans
            (pow_le_pow_left₀ (by positivity) hdiv m)
      _ = (3 / c₁') ^ r₀ * ((3 / c₁') ^ 3) ^ k := by rw [hm_decomp, pow_add, pow_mul]; ring
      _ ≤ (3 / c₁') ^ 2 * (27 / (c₁') ^ 3) ^ k :=
          mul_le_mul (pow_le_pow_right₀ h3c_ge1 hr₀_le) (by rw [div_pow]; norm_num)
            (by positivity) (by positivity)
  have hm4k_r : (m : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hm_le_4k
  have hchoose_k : (Nat.choose n k : ℝ) ≤ (12 / c₁') ^ k := by
    refine (choose_le_exp_mul_div_pow hk1 (by omega)).trans
      (pow_le_pow_left₀ (by positivity) ?_ k)
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < k) hc₁_pos]; linarith
  have hη_pos : 0 < η := by rw [hη]; positivity
  have hnet_k : (1 + 4 / η) ^ k ≤ (20 * C_op / (s * Real.sqrt c₁')) ^ k := by
    refine pow_le_pow_left₀ (by positivity) ?_ k
    have hη_le1 : η ≤ 1 := by
      rw [hη]
      have hsc : Real.sqrt c₁' ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      have hsCop : s / (4 * C_op) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      nlinarith [Real.sqrt_nonneg c₁']
    have h5η : 1 + 4 / η ≤ 5 / η := by
      rw [le_div_iff₀ hη_pos]; field_simp [hη_pos.ne']; linarith
    exact h5η.trans_eq (by
      rw [hη]; field_simp [hs0.ne', hCop_pos.ne', (Real.sqrt_pos.mpr hc₁_pos).ne']; ring)
  have h3m_le : (3 : ℝ) ^ m ≤ 9 * 27 ^ k := by
    rw [hm_decomp, pow_add, pow_mul]
    have hr : (3 : ℝ) ^ r₀ ≤ 3 ^ 2 := pow_le_pow_right₀ (by norm_num) hr₀_le
    norm_num at hr ⊢; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 27) k]
  have hs_le : s ^ (m - K) ≤ s ^ k * s ^ k := by
    rw [← pow_add, ← two_mul]; exact pow_le_pow_of_le_one hs0.le hs1 (by omega)
  have hNK_le : (Nat.choose N K : ℝ) ≤ (4 / c₁') ^ K * (K.factorial : ℝ) * 3 ^ k := by
    have h1_nat : N.choose K ≤ n ^ K :=
      ((Finset.single_le_sum (f := fun i ↦ N.choose i) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_self K))).trans
        (sum_choose_le_add_one_pow N K)).trans (Nat.pow_le_pow_left (by omega) K)
    have h1 : (Nat.choose N K : ℝ) ≤ (n : ℝ) ^ K := by exact_mod_cast h1_nat
    have hn_le_4k : (n : ℝ) ≤ (4 / c₁') * k := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₁_pos]; linarith
    have hfac_pos : (0 : ℝ) < K.factorial := Nat.cast_pos.mpr (Nat.factorial_pos K)
    have hexp_k : (k : ℝ) ^ K / (K.factorial : ℝ) ≤ 3 ^ k :=
      ((Finset.single_le_sum (fun _ _ ↦ by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_self K))).trans
        (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (K + 1))).trans
        (by rw [show (k : ℝ) = (k : ℕ) * (1 : ℝ) by simp, Real.exp_nat_mul]
            exact pow_le_pow_left₀ (Real.exp_nonneg 1) hexp1_lt3 k)
    have hpow_k : (k : ℝ) ^ K ≤ (K.factorial : ℝ) * 3 ^ k := by
      rw [div_le_iff₀ hfac_pos] at hexp_k; linarith
    calc (Nat.choose N K : ℝ) ≤ ((4 / c₁') * k) ^ K :=
          h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le_4k K)
      _ = (4 / c₁') ^ K * (k : ℝ) ^ K := mul_pow _ _ _
      _ ≤ (4 / c₁') ^ K * ((K.factorial : ℝ) * 3 ^ k) := by gcongr
      _ = (4 / c₁') ^ K * (K.factorial : ℝ) * 3 ^ k := by ring
  let C_pre : ℝ :=
    2 * ((Kg : ℝ) + 1) * (3 / c₁') ^ 2 * 9 * (4 / c₁') ^ K * (K.factorial : ℝ)
  have hprod_k : (27 / (c₁') ^ 3) ^ k * (12 / c₁') ^ k *
      (20 * C_op / (s * Real.sqrt c₁')) ^ k * 27 ^ k * (s ^ k * s ^ k) * 3 ^ k ≤
      (3 / 4 : ℝ) ^ k * (1 / 81 : ℝ) ^ k := by
    have hcomb : (27 / (c₁') ^ 3) ^ k * (12 / c₁') ^ k *
        (20 * C_op / (s * Real.sqrt c₁')) ^ k * 27 ^ k * (s ^ k * s ^ k) * 3 ^ k =
        (3 * (174960 * C_op * s / ((c₁') ^ 4 * Real.sqrt c₁'))) ^ k := by
      simp only [← mul_pow]; congr 1
      field_simp [hc₁_pos.ne', (Real.sqrt_pos.mpr hc₁_pos).ne', hs0.ne']; ring
    rw [hcomb, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) k
  have h81_exp : (1 / 81 : ℝ) ^ k ≤ Real.exp (-c₁' * n) := by
    have h3_exp : Real.exp 4 ≤ 81 := by
      rw [show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (Real.exp_nonneg 1) hexp1_lt3 4).trans_eq (by norm_num)
    have hinv : (1 / 81 : ℝ) ≤ Real.exp (-4) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 4) h3_exp
    exact ((pow_le_pow_left₀ (by norm_num) hinv k).trans_eq (Real.exp_nat_mul _ _).symm).trans
      (Real.exp_le_exp.mpr (by linarith))
  have hpre_34 : C_pre * (3 / 4 : ℝ) ^ k ≤ 1 / 6 := by
    have hC_pos : 0 < C_pre := by dsimp [C_pre]; positivity
    have hbern : 6 * C_pre ≤ (4 / 3 : ℝ) ^ k := by
      have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 3) k
      have h6_eq : 6 * C_pre =
          12 * ((Kg : ℝ) + 1) * (3 / c₁') ^ 2 * 9 * (4 / c₁') ^ K * (K.factorial : ℝ) := by
        dsimp [C_pre]; ring
      have hceil := Nat.le_ceil (6 * C_pre)
      have hk_cast : (3 : ℝ) * (Nat.ceil (6 * C_pre) : ℝ) ≤ (k : ℝ) := by
        rw [h6_eq]; simpa only [Nat.cast_mul, Nat.cast_ofNat] using
          (Nat.cast_le (α := ℝ)).mpr hk_big
      rw [show (1 + 1 / 3 : ℝ) = 4 / 3 by norm_num] at h1; linarith
    have hinv : (3 / 4 : ℝ) ^ k ≤ 1 / (6 * C_pre) := by
      rw [show (3 / 4 : ℝ) ^ k = ((4 / 3 : ℝ) ^ k)⁻¹ by rw [← inv_pow]; norm_num, one_div]
      exact inv_anti₀ (by positivity) hbern
    exact (mul_le_mul_of_nonneg_left hinv hC_pos.le).trans_eq (by field_simp [hC_pos.ne'])
  have hsum2 : (6 * Real.exp (-M_g ^ 2 / 4)) ^ m +
      (Nat.choose N K : ℝ) * 3 ^ m * s ^ (m - K) ≤
      2 * ((4 / c₁') ^ K * (K.factorial : ℝ) * 3 ^ k) * (9 * 27 ^ k) * (s ^ k * s ^ k) :=
    (by linarith : (6 * Real.exp (-M_g ^ 2 / 4)) ^ m +
      (Nat.choose N K : ℝ) * 3 ^ m * s ^ (m - K) ≤
      2 * (Nat.choose N K : ℝ) * 3 ^ m * s ^ (m - K)).trans (by gcongr)
  calc ((Kg : ℝ) + 1) * (Nat.choose n m : ℝ) * (Nat.choose n k : ℝ) * (1 + 4 / η) ^ k *
        ((6 * Real.exp (-M_g ^ 2 / 4)) ^ m + (Nat.choose N K : ℝ) * 3 ^ m * s ^ (m - K))
      ≤ ((Kg : ℝ) + 1) * ((3 / c₁') ^ 2 * (27 / (c₁') ^ 3) ^ k) * (12 / c₁') ^ k *
          (20 * C_op / (s * Real.sqrt c₁')) ^ k *
          (2 * ((4 / c₁') ^ K * (K.factorial : ℝ) * 3 ^ k) * (9 * 27 ^ k) *
            (s ^ k * s ^ k)) := by
        gcongr
    _ = C_pre * ((27 / (c₁') ^ 3) ^ k * (12 / c₁') ^ k *
          (20 * C_op / (s * Real.sqrt c₁')) ^ k * 27 ^ k * (s ^ k * s ^ k) * 3 ^ k) := by
        dsimp [C_pre]; ring
    _ ≤ C_pre * ((3 / 4 : ℝ) ^ k * (1 / 81 : ℝ) ^ k) := by
        have hC_nn : 0 ≤ C_pre := by dsimp [C_pre]; positivity
        gcongr
    _ = (C_pre * (3 / 4 : ℝ) ^ k) * (1 / 81 : ℝ) ^ k := by ring
    _ ≤ (1 / 6 : ℝ) * Real.exp (-c₁' * n) := by gcongr

private lemma noGaps_single_scale_net_prob_le {Ω : Type*} [MeasurableSpace Ω]
    {n m k K Kg : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω}
    {B C_op C_flat ρ₀ c₁' ε s : ℝ} (hA : HasSymmEntryLaw A μ P)
    (hμ : IsSubgaussianUnitVar id μ B) (hCop_ge1 : 1 ≤ C_op) (hCflat : 0 < C_flat)
    (hρ₀ : 0 < ρ₀) (hc₁'_pos : 0 < c₁') (hc₁'_le_q : c₁' ≤ 1 / 4) (hε_pos : 0 < ε)
    (hs_pos : 0 < s) (hs_le1 : s ≤ 1)
    (hCs_eq : s = (16 * (2 * C_op + 3) / ρ₀) * ε ^ 6 / c₁')
    (hm_ge_c1 : c₁' * n ≤ m) (h2m : 2 * m ≤ n) (hk_eq : k = m / 3) (hm6 : 6 ≤ m)
    (hK_def : K = Nat.floor (73728 * B ^ 6 * C_flat ^ 2 / s ^ 4))
    (hKk : K ≤ k) (hbase : 174960 * C_op * s / ((c₁') ^ 4 * Real.sqrt c₁') ≤ 1 / 324)
    (hk_big : 3 * Nat.ceil (12 * ((Kg : ℝ) + 1) * (3 / c₁') ^ 2 * 9 *
      (4 / c₁') ^ K * (K.factorial : ℝ)) ≤ k)
    (g_lam : ℕ → ℝ) {Net : Finset (EuclideanSpace ℝ (Fin k))}
    (hNet_mem : ∀ u₀ ∈ Net, ‖u₀‖ = 1 ∧ ∀ b, |u₀.ofLp b| ≤ C_flat / Real.sqrt k)
    (hNet_card : (Net.card : ℝ) ≤ (1 + 4 / ((s / (4 * C_op)) * Real.sqrt c₁')) ^ k) :
    let τ := ((2 * C_op + 3) * ε ^ 6 / ρ₀) * (n * Real.sqrt (2 / k)) +
      C_op * Real.sqrt n * ((s / (4 * C_op)) * Real.sqrt c₁')
    P.real (⋃ j ∈ Finset.range (Kg + 1),
      ⋃ J ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
      ⋃ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ⋃ u₀ ∈ Net,
        noGapsBlockEvent m A (g_lam j) τ J I u₀) ≤
      (1 / 6 : ℝ) * Real.exp (-c₁' * n) := by
  intro τ
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  have hB_pos : 0 < B := hμ.pos_bound
  have hCop_pos : 0 < C_op := by linarith
  have hk1 : 1 ≤ k := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  let η : ℝ := (s / (4 * C_op)) * Real.sqrt c₁'
  let α : ℝ := C_flat / Real.sqrt k
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hτ_pos : 0 < τ := by dsimp [τ]; positivity
  have h2τ_le : 2 * τ ≤ s * Real.sqrt m := by
    have hm4k : (m : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast (by omega : m ≤ 4 * k)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hnk_le : n * Real.sqrt (2 / k) ≤ (3 / c₁') * Real.sqrt m := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (Nat.cast_nonneg m), div_pow]
      have hn2 : (n : ℝ) ^ 2 ≤ m ^ 2 / (c₁') ^ 2 := by
        simpa [div_pow] using pow_le_pow_left₀ (Nat.cast_nonneg n)
          ((le_div_iff₀ hc₁'_pos).mpr (by linarith)) 2
      have h2k : (2 : ℝ) / k ≤ 8 / m := by
        rw [div_le_div_iff₀ (by positivity) hm_pos]; linarith
      calc (n : ℝ) ^ 2 * (2 / k) ≤ (m ^ 2 / (c₁') ^ 2) * (8 / m) := by gcongr
        _ = 8 * m / (c₁') ^ 2 := by field_simp [hc₁'_pos.ne', hm_pos.ne']
        _ ≤ 3 ^ 2 / (c₁') ^ 2 * m := by
            rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right
              (by linarith [Nat.cast_nonneg (α := ℝ) m]) (sq_nonneg _)
    have ht1 : ((2 * C_op + 3) * ε ^ 6 / ρ₀) * (n * Real.sqrt (2 / k)) ≤
        (3 / 16 : ℝ) * s * Real.sqrt m :=
      (mul_le_mul_of_nonneg_left hnk_le (by positivity)).trans_eq
        (by rw [hCs_eq]; field_simp [hρ₀.ne', hc₁'_pos.ne'])
    have ht2 : C_op * Real.sqrt n * η ≤ (1 / 4 : ℝ) * s * Real.sqrt m := by
      have hsq_le : Real.sqrt c₁' * Real.sqrt n ≤ Real.sqrt m := by
        rw [← Real.sqrt_mul hc₁'_pos.le]; exact Real.sqrt_le_sqrt hm_ge_c1
      calc C_op * Real.sqrt n * η = (s / 4) * (Real.sqrt c₁' * Real.sqrt n) := by
            dsimp [η]; field_simp [hCop_pos.ne']
        _ ≤ (1 / 4 : ℝ) * s * Real.sqrt m := by nlinarith
    dsimp [τ]; change 2 * (_ + C_op * Real.sqrt n * η) ≤ _; linarith
  let M_g : ℝ := 4 / s
  have hsingle (j : ℕ) (J I : Finset (Fin n))
      (u₀ : EuclideanSpace ℝ (Fin k)) (hu₀ : u₀ ∈ Net) :
      P.real (noGapsBlockEvent m A (g_lam j) τ J I u₀) ≤ (6 * Real.exp (-M_g ^ 2 / 4)) ^ m +
        (Nat.choose (n - k) K : ℝ) * 3 ^ m * s ^ (m - K) := by
    dsimp only [noGapsBlockEvent]; split_ifs with h
    · obtain ⟨hI, hIc, hR⟩ := h
      have hdisj : ∀ a b, (Iᶜ.orderEmbOfFin hIc).toEmbedding a ≠
          (I.orderEmbOfFin hI).toEmbedding b := fun a b hEq ↦
        (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Iᶜ hIc a))
          (hEq ▸ Finset.orderEmbOfFin_mem I hI b)
      have hfR : ∀ c, ∃ a, (Iᶜ.orderEmbOfFin hIc).toEmbedding a =
          (((I ∪ J)ᶜ).orderEmbOfFin hR).toEmbedding c := fun c ↦ by
        have hc_mem : ((I ∪ J)ᶜ).orderEmbOfFin hR c ∈ Iᶜ := Finset.mem_compl.mpr fun hiI ↦
          (Finset.mem_compl.mp (Finset.orderEmbOfFin_mem _ hR c)) (Finset.mem_union_left _ hiI)
        exact ⟨((Iᶜ).orderIsoOfFin hIc).symm ⟨_, hc_mem⟩,
          congrArg Subtype.val (((Iᶜ).orderIsoOfFin hIc).apply_symm_apply ⟨_, hc_mem⟩)⟩
      have hK_thresh : 2 * M_g ^ 2 * (m : ℝ) <
          ((K : ℝ) + 1) * s ^ 2 * (1 / (24 * B ^ 3 * α)) ^ 2 := by
        have hfl : 73728 * B ^ 6 * C_flat ^ 2 / s ^ 4 < (K : ℝ) + 1 := by
          rw [hK_def]; exact Nat.lt_floor_add_one _
        have hR_sq : (1 / (24 * B ^ 3 * α)) ^ 2 = (k : ℝ) / (576 * B ^ 6 * C_flat ^ 2) := by
          dsimp [α]; rw [div_pow, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
          field_simp [hB_pos.ne', hCflat.ne', (by positivity : (0 : ℝ) < k).ne']; ring
        rw [hR_sq]
        have hm4k : (m : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast (by omega : m ≤ 4 * k)
        have hmul := mul_lt_mul_of_pos_right hfl
          (by positivity : 0 < s ^ 2 * (k : ℝ) / (576 * B ^ 6 * C_flat ^ 2))
        have hL : (73728 * B ^ 6 * C_flat ^ 2 / s ^ 4) *
            (s ^ 2 * (k : ℝ) / (576 * B ^ 6 * C_flat ^ 2)) = 128 * (k : ℝ) / s ^ 2 := by
          field_simp [hs_pos.ne', hB_pos.ne', hCflat.ne']; ring
        have hMg_m : 2 * M_g ^ 2 * (m : ℝ) ≤ 128 * (k : ℝ) / s ^ 2 := by
          dsimp [M_g]; rw [div_pow, show 2 * (4 ^ 2 / s ^ 2) * (m : ℝ) =
            32 * (m : ℝ) / s ^ 2 by ring]
          exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg s)
        calc 2 * M_g ^ 2 * (m : ℝ) ≤ 128 * (k : ℝ) / s ^ 2 := hMg_m
          _ = (73728 * B ^ 6 * C_flat ^ 2 / s ^ 4) *
                (s ^ 2 * (k : ℝ) / (576 * B ^ 6 * C_flat ^ 2)) := hL.symm
          _ < ((K : ℝ) + 1) * (s ^ 2 * (k : ℝ) / (576 * B ^ 6 * C_flat ^ 2)) := hmul
          _ = ((K : ℝ) + 1) * s ^ 2 * ((k : ℝ) / (576 * B ^ 6 * C_flat ^ 2)) := by ring
      obtain ⟨hu₀_norm, hu₀_inf⟩ := hNet_mem u₀ hu₀
      exact ProbabilityTheory.HasSymmEntryLaw.measureReal_exists_vec_block_add_le
        hA hμ hα_pos hs_pos hs_le1 (by positivity) hτ_pos
        (by omega) (by omega) hK_thresh h2τ_le _ _ _ hdisj hfR (g_lam j) hu₀_norm hu₀_inf
    · rw [measureReal_empty]; positivity
  let PJ := (Finset.univ : Finset (Fin n)).powersetCard m
  let PI := (Finset.univ : Finset (Fin n)).powersetCard k
  have hunion : P.real (⋃ j ∈ Finset.range (Kg + 1), ⋃ J ∈ PJ, ⋃ I ∈ PI, ⋃ u₀ ∈ Net,
      noGapsBlockEvent m A (g_lam j) τ J I u₀) ≤
      ((Kg : ℝ) + 1) * (Nat.choose n m : ℝ) * (Nat.choose n k : ℝ) * (Net.card : ℝ) *
      ((6 * Real.exp (-M_g ^ 2 / 4)) ^ m +
        (Nat.choose (n - k) K : ℝ) * 3 ^ m * s ^ (m - K)) := by
    refine ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ ↦
      (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun J _ ↦
        (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun I _ ↦
          (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun u₀ hu₀ ↦
            hsingle j J I u₀ hu₀))))).trans_eq ?_
    simp only [PJ, PI, Finset.sum_const, Finset.card_range, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  exact (hunion.trans (by gcongr)).trans
    (noGaps_combinatorial_tail_le hc₁'_pos hc₁'_le_q hCop_ge1
      hs_pos hs_le1 rfl rfl hm_ge_c1 h2m hk_eq hm6 hKk rfl hbase hk_big)

private lemma noGaps_bad_event_subset {Ω : Type*} {n m k Kg : ℕ}
    (A : Ω → Matrix (Fin n) (Fin n) ℝ) {C_op δ₀ ρ₀ τ₀ c₁ c₁' c₂ ε η : ℝ}
    (hn1 : 1 ≤ n) (hm6 : 6 ≤ m) (h2m : 2 * m ≤ n) (hk_eq : k = m / 3)
    (hCop : 0 < C_op) (hδ₀ : 0 < δ₀) (hρ₀ : 0 < ρ₀) (hε_pos : 0 < ε)
    (hε_le1 : ε ≤ 1) (hε_τ : 2 * ε ≤ τ₀) (hm_δ : (m : ℝ) ≤ (1 / 4) * δ₀ * n)
    (hc₁_ge : c₁' ≤ c₁) (hm_ceil : m = Nat.ceil (c₁' * n))
    (hc₂c₁_nn : 0 ≤ c₂ * c₁) (hc₂c₁_le_ε : c₂ * c₁ ≤ ε)
    (hKg : Kg = Nat.floor (2 * C_op / ε ^ 7)) {Net : Finset (EuclideanSpace ℝ (Fin k))}
    (hNet_cov : ∀ u ∈ {u : EuclideanSpace ℝ (Fin k) |
      ‖u‖ = 1 ∧ ∀ b, |u.ofLp b| ≤ (2 / (ρ₀ * Real.sqrt δ₀)) / Real.sqrt k},
      ∃ u₀ ∈ Net, ‖u - u₀‖ ≤ η) :
    let g_lam : ℕ → ℝ := fun j ↦ (-C_op + (j : ℝ) * ε ^ 7) * Real.sqrt n
    let τ : ℝ :=
      ((2 * C_op + 3) * ε ^ 6 / ρ₀) * (n * Real.sqrt (2 / k)) + C_op * Real.sqrt n * η
    {ω | ∃ (v : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (J : Finset (Fin n)),
      ‖v‖ = 1 ∧ |lam| ≤ C_op * Real.sqrt n ∧
      ‖(A ω - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v‖ ≤
        (c₂ * c₁) ^ 7 * Real.sqrt n ∧
      c₁ * n ≤ (J.card : ℝ) ∧ ∑ j ∈ J, (v.ofLp j) ^ 2 < (c₂ * c₁) ^ 12} ⊆
    {ω | C_op * Real.sqrt n < ‖A ω‖} ∪
      ((⋃ j ∈ Finset.range (Kg + 1), {ω | ∃ v ∈ compressibleVectors n δ₀ ρ₀,
          ‖(A ω - (g_lam j) • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v‖ ≤
            τ₀ * Real.sqrt n}) ∪
        (⋃ j ∈ Finset.range (Kg + 1), ⋃ J ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          ⋃ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ⋃ u₀ ∈ Net,
            noGapsBlockEvent m A (g_lam j) τ J I u₀)) := by
  intro g_lam τ ω ⟨v, lam, J_big, hv_norm, hlam, hAv, hJ_big, hvJ_big⟩
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
  by_cases hop : C_op * Real.sqrt n < ‖A ω‖
  · exact Or.inl hop
  · push Not at hop
    have hlam_div : |lam / Real.sqrt n| ≤ C_op := by
      rwa [abs_div, abs_of_pos hsqrt_pos, div_le_iff₀ hsqrt_pos]
    obtain ⟨j, hj_mem, hclose, hgj_le⟩ := exists_grid_idx_abs_le (pow_pos hε_pos 7) hlam_div
    rw [← hKg] at hj_mem
    have hgj_abs : |g_lam j| ≤ (C_op + 1) * Real.sqrt n := by
      dsimp [g_lam]; rw [abs_mul, abs_of_pos hsqrt_pos]
      exact mul_le_mul_of_nonneg_right
        (hgj_le.trans (by linarith [pow_le_one₀ hε_pos.le hε_le1 (n := 7)])) hsqrt_pos.le
    have hAv_gj : ‖(A ω - (g_lam j) • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v‖ ≤
        2 * ε ^ 7 * Real.sqrt n := by
      have hAv_ε := hAv.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hc₂c₁_nn hc₂c₁_le_ε 7) hsqrt_pos.le)
      have hdiff : |lam - g_lam j| ≤ ε ^ 7 * Real.sqrt n := by
        rw [show lam - g_lam j = (lam / Real.sqrt n - (-C_op + (j : ℝ) * ε ^ 7)) * Real.sqrt n
          by dsimp [g_lam]; field_simp [hsqrt_pos.ne'], abs_mul, abs_of_pos hsqrt_pos]
        exact mul_le_mul_of_nonneg_right hclose hsqrt_pos.le
      have heq : (A ω - (g_lam j) • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v =
          (A ω - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v +
            (lam - g_lam j) • v := by
        apply WithLp.ofLp_injective 2; ext i; simp [Matrix.toLpLin_apply]; ring
      have htri := norm_add_le ((A ω - lam • 1).toEuclideanLin v) ((lam - g_lam j) • v)
      rw [← heq, norm_smul, Real.norm_eq_abs, hv_norm, mul_one] at htri; linarith
    by_cases hcomp : v ∈ compressibleVectors n δ₀ ρ₀
    · refine Or.inr (Or.inl (Set.mem_iUnion₂.mpr ⟨j, hj_mem, v, hcomp, hAv_gj.trans ?_⟩))
      exact mul_le_mul_of_nonneg_right
        (by linarith [pow_le_of_le_one hε_pos.le hε_le1 (by omega : 7 ≠ 0)]) hsqrt_pos.le
    · refine Or.inr (Or.inr ?_)
      have hv_inc : v ∈ incompressibleVectors n δ₀ ρ₀ := by
        rw [incompressibleVectors_def]; exact ⟨by simp [hv_norm], hcomp⟩
      obtain ⟨J, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq (hm_ceil ▸ Nat.ceil_le.mpr
        ((mul_le_mul_of_nonneg_right hc₁_ge (Nat.cast_nonneg n)).trans hJ_big))
      have hvJ_ε : ∑ j ∈ J, (v.ofLp j) ^ 2 < ε ^ 12 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hJ_sub fun _ _ _ ↦ sq_nonneg _).trans_lt
          (hvJ_big.trans_le (pow_le_pow_left₀ hc₂c₁_nn hc₂c₁_le_ε 12))
      obtain ⟨I, hI, hIc, hR, u, hu_norm, hu_inf, hred⟩ :=
        noGaps_deterministic_reduction (η := η) (by omega) (hk_eq ▸ Nat.div_le_self m 3) h2m
          hCop hδ₀ hρ₀ hε_pos hε_le1 hm_δ hop hgj_abs hJ_card hv_inc hAv_gj hvJ_ε
      obtain ⟨u₀, hu₀_mem, hu₀_dist⟩ := hNet_cov u ⟨hu_norm, hu_inf⟩
      refine Set.mem_iUnion₂.mpr ⟨j, hj_mem, Set.mem_iUnion₂.mpr
        ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJ_card⟩,
          Set.mem_iUnion₂.mpr ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI⟩,
            Set.mem_iUnion₂.mpr ⟨u₀, hu₀_mem, ?_⟩⟩⟩⟩
      have hcond : I.card = k ∧ (Iᶜ).card = n - k ∧ ((I ∪ J)ᶜ).card = n - k - m :=
        ⟨hI, hIc, hR⟩
      simp only [noGapsBlockEvent, hcond]; exact hred u₀ hu₀_dist

private lemma exists_noGaps_approx_half_tail {B : ℝ} (hB : 0 < B) :
    ∃ c₀ > 0, c₀ < 1 / 2 ∧ ∃ c₂ > 0,
      ∀ c₁ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ n₀ : ℕ, 16 ≤ n₀ ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {μ : Measure ℝ} (n : ℕ),
          n₀ ≤ n → ∀ (A : Ω → Matrix (Fin n) (Fin n) ℝ),
            HasSymmEntryLaw A μ P → IsSubgaussianUnitVar id μ B →
              P.real {ω | ∃ (v : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (J : Finset (Fin n)),
                ‖v‖ = 1 ∧ |lam| ≤ (64 * B) * Real.sqrt n ∧
                ‖(A ω - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v‖ ≤
                  (c₂ * c₁) ^ 7 * Real.sqrt n ∧
                c₁ * n ≤ (J.card : ℝ) ∧
                ∑ j ∈ J, (v.ofLp j) ^ 2 < (c₂ * c₁) ^ 12} ≤
                (1 / 2 : ℝ) * Real.exp (-min c₀ c₁ * n) := by
  let C_op : ℝ := 64 * B
  have hCop_pos : 0 < C_op := by positivity
  obtain ⟨δ₀, hδ₀, _, ρ₀, hρ₀, _, τ₀, hτ₀, c_comp, hc_comp, hcomp_inv⟩ :=
    exists_compressible_invertibility_of_subgaussian_symm (Real.toNNReal (32 * B ^ 2))
      (Real.toNNReal_pos.mpr (by positivity)) (by positivity : 0 ≤ C_op + 1)
  let c₀ : ℝ := min (1 / 4) (min (δ₀ / 8) (c_comp / 2))
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hc₀_le_q : c₀ ≤ 1 / 4 := min_le_left _ _
  let C_flat : ℝ := 2 / (ρ₀ * Real.sqrt δ₀)
  let C_s : ℝ := 16 * (2 * C_op + 3) / ρ₀
  have hCs_pos : 0 < C_s := by positivity
  let c₃ : ℝ := min 1 (min (τ₀ / 2)
    (min (1 / (C_s + 1)) (1 / (324 * 174960 * (C_op + 1) * C_s + 1))))
  have hc₃_pos : 0 < c₃ := lt_min zero_lt_one (lt_min (by positivity)
    (lt_min (by positivity) (by positivity)))
  let c₂ : ℝ := 2 * c₀ * c₃
  refine ⟨c₀, hc₀_pos, hc₀_le_q.trans_lt (by norm_num), c₂, by positivity,
    fun c₁ hc₁ ↦ ?_⟩
  have hc₁_pos : 0 < c₁ := hc₁.1
  let c₁' : ℝ := min c₀ c₁
  have hc₁'_pos : 0 < c₁' := lt_min hc₀_pos hc₁_pos
  have hc₁'_le_q : c₁' ≤ 1 / 4 := (min_le_left _ _).trans hc₀_le_q
  let ε : ℝ := c₃ * c₁'
  have hε_pos : 0 < ε := by positivity
  have hc₃_le1 : c₃ ≤ 1 := min_le_left _ _
  have hε_le1 : ε ≤ 1 := by dsimp [ε]; nlinarith [hc₁'_le_q]
  have hc₂c₁_le_ε : c₂ * c₁ ≤ ε := by
    dsimp [c₂, ε, c₁']; rcases le_total c₀ c₁ with hle | hle
    · rw [min_eq_left hle]
      exact (by ring : 2 * c₀ * c₃ * c₁ = c₃ * (2 * c₀ * c₁)).trans_le
        (mul_le_mul_of_nonneg_left (by nlinarith [hc₁.2, hc₀_pos]) hc₃_pos.le)
    · rw [min_eq_right hle]
      exact (by ring : 2 * c₀ * c₃ * c₁ = c₃ * (2 * c₀ * c₁)).trans_le
        (mul_le_mul_of_nonneg_left (by nlinarith [hc₀_le_q, hc₁_pos]) hc₃_pos.le)
  let s : ℝ := C_s * c₃ ^ 6 * (c₁') ^ 5
  have hs_pos : 0 < s := by positivity
  have hs_le1 : s ≤ 1 := by
    have hc₃_Cs : c₃ ≤ 1 / (C_s + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h1 : C_s * c₃ ≤ 1 := ((mul_le_mul_of_nonneg_left hc₃_Cs hCs_pos.le).trans_eq
      (mul_one_div C_s _)).trans ((div_le_one (by positivity)).mpr (by linarith))
    have hc3_6 : c₃ ^ 6 ≤ c₃ := pow_le_of_le_one hc₃_pos.le hc₃_le1 (by omega)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hc3_6 hCs_pos.le)
      (pow_le_one₀ hc₁'_pos.le (by linarith)) (by positivity) (by positivity)).trans
      (by linarith)
  let Kg : ℕ := Nat.floor (2 * C_op / ε ^ 7)
  let K : ℕ := Nat.floor (73728 * B ^ 6 * C_flat ^ 2 / s ^ 4)
  let k_req : ℕ := max (K + 2) (3 * Nat.ceil (12 * ((Kg : ℝ) + 1) * (3 / c₁') ^ 2 * 9 *
    (4 / c₁') ^ K * (K.factorial : ℝ)))
  let n₀ : ℕ := max 16 (max (Nat.ceil (8 / δ₀))
    (max (Nat.ceil (24 * ((Kg : ℝ) + 1) / c_comp))
      (Nat.ceil ((3 * (k_req : ℝ) + 6) / c₁'))))
  refine ⟨n₀, le_max_left _ _, fun {Ω} _ P {μ} n hn A hA hμ ↦ ?_⟩
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  have hn16_nat : 16 ≤ n := (le_max_left 16 _).trans hn
  have hCop_ge1 : 1 ≤ C_op := by
    have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h1 := (div_le_iff₀ (Real.sqrt_pos.mpr two_pos)).mp hμ.one_div_sqrt_two_le
    dsimp [C_op]; nlinarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  let m : ℕ := Nat.ceil (c₁' * n)
  let k : ℕ := m / 3
  have hm_ge_c1 : c₁' * n ≤ m := Nat.le_ceil _
  have hc₁n_ge : 3 * (k_req : ℝ) + 6 ≤ c₁' * n := by
    have h1 := (div_le_iff₀ hc₁'_pos).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr
      ((((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn))))
    linarith
  have hm6 : 6 ≤ m := by
    have hkr_nn : (0 : ℝ) ≤ 3 * (k_req : ℝ) := by positivity
    exact_mod_cast (by linarith : (6 : ℝ) ≤ m)
  have hk_ge_req : k_req ≤ k := by
    have h3k_m : 3 * k_req ≤ m := by exact_mod_cast (by linarith : (3 * k_req : ℝ) ≤ m)
    omega
  have h2m : 2 * m ≤ n := by
    have hm_lt : (m : ℝ) < c₁' * n + 1 := Nat.ceil_lt_add_one (by positivity)
    have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast hn16_nat
    have hc1n_q : c₁' * n ≤ (1 / 4) * n := mul_le_mul_of_nonneg_right hc₁'_le_q hn_pos.le
    exact_mod_cast (by linarith : (2 * m : ℝ) ≤ n)
  have hm_δ : (m : ℝ) ≤ (1 / 4) * δ₀ * n := by
    have hm_lt : (m : ℝ) < c₁' * n + 1 := Nat.ceil_lt_add_one (by positivity)
    have hc₁_δ : c₁' ≤ δ₀ / 8 :=
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hn_δ : 8 / δ₀ ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr
      (((le_max_left _ _).trans (le_max_right _ _)).trans hn))
    have h1 : 1 ≤ (δ₀ / 8) * n := by have hd := (div_le_iff₀ hδ₀).mp hn_δ; linarith
    have h2 : c₁' * n ≤ (δ₀ / 8) * n := mul_le_mul_of_nonneg_right hc₁_δ hn_pos.le
    linarith
  let g_lam : ℕ → ℝ := fun j ↦ (-C_op + (j : ℝ) * ε ^ 7) * Real.sqrt n
  let η : ℝ := (s / (4 * C_op)) * Real.sqrt c₁'
  let S_flat : Set (EuclideanSpace ℝ (Fin k)) :=
    {u | ‖u‖ = 1 ∧ ∀ b, |u.ofLp b| ≤ C_flat / Real.sqrt k}
  obtain ⟨Net, hNet_mem, hNet_cov, hNet_card⟩ :=
    exists_net_subset_closedBall (S := S_flat) (fun _ hu ↦ hu.1.le) (by positivity : 0 < η)
  have hε_τ : 2 * ε ≤ τ₀ := by
    have hc₃_τ : c₃ ≤ τ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h1 := (mul_le_of_le_one_right hc₃_pos.le (by linarith [hc₁'_le_q] : c₁' ≤ 1)).trans hc₃_τ
    linarith
  have hsub_all := noGaps_bad_event_subset A (by omega) hm6 h2m rfl hCop_pos hδ₀ hρ₀ hε_pos
    hε_le1 hε_τ hm_δ (min_le_right c₀ c₁) rfl (by positivity) hc₂c₁_le_ε rfl hNet_cov
  have hbase : 174960 * C_op * s / ((c₁') ^ 4 * Real.sqrt c₁') ≤ 1 / 324 := by
    have hrew : 174960 * C_op * s / ((c₁') ^ 4 * Real.sqrt c₁') =
        (174960 * C_op * C_s) * (c₃ ^ 6 * Real.sqrt c₁') := by
      dsimp [s]; rw [show (c₁') ^ 5 = (c₁') ^ 4 * (Real.sqrt c₁' * Real.sqrt c₁') by
        rw [Real.mul_self_sqrt hc₁'_pos.le]; ring]
      field_simp [hc₁'_pos.ne', (Real.sqrt_pos.mpr hc₁'_pos).ne']
    rw [hrew]
    have hc₃_b : c₃ ≤ 1 / (324 * 174960 * (C_op + 1) * C_s + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hp1 : c₃ ^ 6 * Real.sqrt c₁' ≤ c₃ :=
      (mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.mpr (by linarith))).trans
        (pow_le_of_le_one hc₃_pos.le hc₃_le1 (by omega))
    refine ((mul_le_mul_of_nonneg_left hp1 (by positivity)).trans
      (mul_le_mul_of_nonneg_left hc₃_b (by positivity))).trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hCs_nn : 0 ≤ 324 * 174960 * C_s := by positivity
    linarith [show 174960 * C_op * C_s * 324 + 324 * 174960 * C_s =
      324 * 174960 * (C_op + 1) * C_s by ring]
  have hEnet_le := noGaps_single_scale_net_prob_le hA hμ hCop_ge1 (by positivity) hρ₀ hc₁'_pos
    hc₁'_le_q hε_pos hs_pos hs_le1 (by dsimp [s, C_s, ε]; field_simp [hc₁'_pos.ne'])
    hm_ge_c1 h2m rfl hm6 rfl ((Nat.le_succ_of_le (Nat.le_succ K)).trans
      ((le_max_left _ _).trans hk_ge_req)) hbase ((le_max_right _ _).trans hk_ge_req)
    g_lam hNet_mem hNet_card
  have hEop_le :
      P.real {ω | C_op * Real.sqrt n < ‖A ω‖} ≤ (1 / 6 : ℝ) * Real.exp (-c₁' * n) := by
    have h64 : P.real {ω | C_op * Real.sqrt n < ‖A ω‖} ≤
        2 * Real.exp (-(1 / 1024 : ℝ) * 64 ^ 2 * (n : ℝ)) := by
      simpa [C_op] using hA.measureReal_l2_opNorm_gt_le hμ (le_rfl : (64 : ℝ) ≤ 64)
    refine h64.trans ?_
    have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast hn16_nat
    have h1 : c₁' * n ≤ (1 / 4) * n := mul_le_mul_of_nonneg_right hc₁'_le_q hn_pos.le
    have hexp12 : 2 * Real.exp (-12) ≤ 1 / 6 := by
      rw [Real.exp_neg]; have he12 := Real.add_one_le_exp 12
      have h13 : (13 : ℝ) ≤ Real.exp 12 := by linarith
      linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 13) h13]
    calc 2 * Real.exp (-(1 / 1024 : ℝ) * 64 ^ 2 * (n : ℝ))
        ≤ 2 * Real.exp (-12 + (-c₁' * n)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) zero_le_two
      _ = (2 * Real.exp (-12)) * Real.exp (-c₁' * n) := by rw [Real.exp_add]; ring
      _ ≤ (1 / 6 : ℝ) * Real.exp (-c₁' * n) := by gcongr
  let E_comp_set : Set Ω := ⋃ j ∈ Finset.range (Kg + 1), {ω |
    ∃ v ∈ compressibleVectors n δ₀ ρ₀,
      ‖(A ω - (g_lam j) • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v‖ ≤
        τ₀ * Real.sqrt n}
  have hEcomp_le : P.real E_comp_set ≤ (1 / 6 : ℝ) * Real.exp (-c₁' * n) := by
    have hgj_abs (j : ℕ) (hj : j ∈ Finset.range (Kg + 1)) :
        |g_lam j| ≤ (C_op + 1) * Real.sqrt n := by
      have hj_le : (j : ℝ) ≤ Kg := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hfl : (Kg : ℝ) * ε ^ 7 ≤ 2 * C_op :=
        (le_div_iff₀ (pow_pos hε_pos 7)).mp (Nat.floor_le (by positivity))
      have hj_step := (mul_le_mul_of_nonneg_right hj_le (pow_nonneg hε_pos.le 7)).trans hfl
      have hj_nn : 0 ≤ (j : ℝ) * ε ^ 7 := by positivity
      have hε7 : ε ^ 7 ≤ 1 := pow_le_one₀ hε_pos.le hε_le1
      dsimp [g_lam]; rw [abs_mul, abs_of_pos hsqrt_pos]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hsqrt_pos.le
    have hunion : P.real E_comp_set ≤ 2 * ((Kg : ℝ) + 1) * Real.exp (-c_comp * n) := by
      refine ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j hj ↦
        hcomp_inv P n (by omega) A
          (ProbabilityTheory.HasSymmEntryLaw.isCenteredUnitVarSubgaussianSymmMatrix hA hμ)
          (g_lam j) (hgj_abs j hj))).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
    have hc₁_c : c₁' ≤ c_comp / 2 :=
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hn_c : 24 * ((Kg : ℝ) + 1) / c_comp ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr
      (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hn))
    have h12 : 12 * ((Kg : ℝ) + 1) ≤ (c_comp / 2) * n := by
      have hc_mul := (div_le_iff₀ hc_comp).mp hn_c; linarith
    have hexp_Kg : 2 * ((Kg : ℝ) + 1) * Real.exp (-(c_comp / 2) * n) ≤ 1 / 6 := by
      rw [show -(c_comp / 2) * n = -((c_comp / 2) * n) by ring, Real.exp_neg]
      have hge : 12 * ((Kg : ℝ) + 1) ≤ Real.exp ((c_comp / 2) * n) :=
        h12.trans ((by linarith : (c_comp / 2) * n ≤ (c_comp / 2) * n + 1).trans
          (Real.add_one_le_exp _))
      exact (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hge) (by positivity)).trans_eq
        (by field_simp [(by positivity : (0 : ℝ) < (Kg : ℝ) + 1).ne']; ring)
    have hcn_le : c₁' * n ≤ (c_comp / 2) * n := mul_le_mul_of_nonneg_right hc₁_c hn_pos.le
    calc P.real E_comp_set
        ≤ 2 * ((Kg : ℝ) + 1) * Real.exp (-(c_comp / 2) * n + (-c₁' * n)) :=
          hunion.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
            (by positivity))
      _ = (2 * ((Kg : ℝ) + 1) * Real.exp (-(c_comp / 2) * n)) * Real.exp (-c₁' * n) := by
          rw [Real.exp_add]; ring
      _ ≤ (1 / 6 : ℝ) * Real.exp (-c₁' * n) := by gcongr
  exact ((measureReal_mono hsub_all (measure_ne_top P _)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))).trans
    (by linarith)

/-- **Rudelson--Vershynin No-Gaps Approximate-Eigenvector Delocalization (`c₁ ∈ (0, 1 / 2)`)**:
for any `B > 0`, there exist `c₀ ∈ (0, 1 / 2)`, `c₂ > 0`, and `C_op > 0` such that for every
`c₁ ∈ (0, 1 / 2)` and all `n ≥ n₀(B, c₁)`, every `A ~ Sym_n(μ)` (`μ ∈ Γ_B`) satisfies
coordinate-mass delocalization `∑ j ∈ J, v_j² ≥ (c₂ * c₁) ^ 12` across all unit approximate
eigenvectors `‖(A - λ I) v‖₂ ≤ (c₂ * c₁) ^ 7 * √n` (`|λ| ≤ C_op √n`) and all subsets `J` of size
`≥ c₁ n`, outside an event of probability at most `exp(-min c₀ c₁ * n)`. -/
theorem exists_noGaps_approx_eigenvector_delocalization_all {B : ℝ} (hB : 0 < B) :
    ∃ c₀ > 0, c₀ < 1 / 2 ∧ ∃ c₂ > 0, ∃ C_op > 0,
      ∀ c₁ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ n₀ : ℕ, 1 ≤ n₀ ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {μ : Measure ℝ} (n : ℕ),
          n₀ ≤ n → ∀ (A : Ω → Matrix (Fin n) (Fin n) ℝ),
            HasSymmEntryLaw A μ P → IsSubgaussianUnitVar id μ B →
              P.real {ω | ∃ (v : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (J : Finset (Fin n)),
                ‖v‖ = 1 ∧ |lam| ≤ C_op * Real.sqrt n ∧
                ‖(A ω - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v‖ ≤
                  (c₂ * c₁) ^ 7 * Real.sqrt n ∧
                c₁ * n ≤ (J.card : ℝ) ∧
                ∑ j ∈ J, (v.ofLp j) ^ 2 < (c₂ * c₁) ^ 12} ≤
                Real.exp (-min c₀ c₁ * n) := by
  obtain ⟨c₀, hc₀, hc₀_lt, c₂, hc₂, hmain⟩ := exists_noGaps_approx_half_tail hB
  refine ⟨c₀, hc₀, hc₀_lt, c₂, hc₂, 64 * B, by positivity, fun c₁ hc₁ ↦ ?_⟩
  obtain ⟨n₀, hn₀, htail⟩ := hmain c₁ hc₁
  exact ⟨n₀, by omega, fun {Ω} _ P {μ} n hn A hA hμ ↦
    (htail P n hn A hA hμ).trans (by linarith [Real.exp_nonneg (-min c₀ c₁ * n)])⟩

/-- **Rudelson--Vershynin No-Gaps Approximate-Eigenvector Delocalization (`c₁ ∈ (0, c₀)`)**:
for sufficiently small `c₁ ∈ (0, c₀(B))`, the failure probability of uniform
approximate-eigenvector delocalization is at most `exp(-c₁ * n)`. -/
theorem exists_noGaps_approx_eigenvector_delocalization {B : ℝ} (hB : 0 < B) :
    ∃ c₀ > 0, c₀ < 1 / 2 ∧ ∃ c₂ > 0, ∃ C_op > 0,
      ∀ c₁ ∈ Set.Ioo (0 : ℝ) c₀, ∃ n₀ : ℕ, 1 ≤ n₀ ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {μ : Measure ℝ} (n : ℕ),
          n₀ ≤ n → ∀ (A : Ω → Matrix (Fin n) (Fin n) ℝ),
            HasSymmEntryLaw A μ P → IsSubgaussianUnitVar id μ B →
              P.real {ω | ∃ (v : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (J : Finset (Fin n)),
                ‖v‖ = 1 ∧ |lam| ≤ C_op * Real.sqrt n ∧
                ‖(A ω - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v‖ ≤
                  (c₂ * c₁) ^ 7 * Real.sqrt n ∧
                c₁ * n ≤ (J.card : ℝ) ∧
                ∑ j ∈ J, (v.ofLp j) ^ 2 < (c₂ * c₁) ^ 12} ≤
                Real.exp (-c₁ * n) := by
  obtain ⟨c₀, hc₀, hc₀_lt, c₂, hc₂, C_op, hCop, hmain⟩ :=
    exists_noGaps_approx_eigenvector_delocalization_all hB
  refine ⟨c₀, hc₀, hc₀_lt, c₂, hc₂, C_op, hCop, fun c₁ hc₁ ↦ ?_⟩
  obtain ⟨n₀, hn₀, htail⟩ := hmain c₁ ⟨hc₁.1, hc₁.2.trans hc₀_lt⟩
  exact ⟨n₀, hn₀, fun {Ω} _ P {μ} n hn A hA hμ ↦ by
    simpa [min_eq_right hc₁.2.le] using htail P n hn A hA hμ⟩

/-- **Rudelson--Vershynin Simultaneous Eigenvector No-Gaps Delocalization (`c₁ ∈ (0, 1 / 2)`)**:
outside an event of probability at most `exp(-min c₀ c₁ * n)`, every unit eigenvector `v` of `A ω`
has at least `(1 - c₁) * n` coordinates satisfying `|v_j| ≥ (c₂ * c₁) ^ 6 / √n`. -/
theorem exists_noGaps_eigenvector_delocalization_all {B : ℝ} (hB : 0 < B) :
    ∃ c₀ > 0, c₀ < 1 / 2 ∧ ∃ c₂ > 0,
      ∀ c₁ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ n₀ : ℕ, 1 ≤ n₀ ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {μ : Measure ℝ} (n : ℕ),
          n₀ ≤ n → ∀ (A : Ω → Matrix (Fin n) (Fin n) ℝ),
            HasSymmEntryLaw A μ P → IsSubgaussianUnitVar id μ B →
              P.real {ω | ∃ (v : EuclideanSpace ℝ (Fin n)) (lam : ℝ),
                ‖v‖ = 1 ∧ (A ω).toEuclideanLin v = lam • v ∧
                ((Finset.univ.filter fun j : Fin n ↦
                  (c₂ * c₁) ^ 6 / Real.sqrt n ≤ |v.ofLp j|).card : ℝ) < (1 - c₁) * n} ≤
                Real.exp (-min c₀ c₁ * n) := by
  obtain ⟨c₀, hc₀, hc₀_lt, c₂, hc₂, hmain⟩ := exists_noGaps_approx_half_tail hB
  refine ⟨c₀, hc₀, hc₀_lt, c₂, hc₂, fun c₁ hc₁ ↦ ?_⟩
  obtain ⟨n₀, hn₀16, htail⟩ := hmain c₁ hc₁
  refine ⟨n₀, by omega, fun {Ω} _ P {μ} n hn A hA hμ ↦ ?_⟩
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  have hn16_nat : 16 ≤ n := hn₀16.trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let E_op : Set Ω := {ω | (64 * B) * Real.sqrt n < ‖A ω‖}
  let E_ap : Set Ω := {ω | ∃ (v : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (J : Finset (Fin n)),
    ‖v‖ = 1 ∧ |lam| ≤ (64 * B) * Real.sqrt n ∧
    ‖(A ω - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v‖ ≤
      (c₂ * c₁) ^ 7 * Real.sqrt n ∧
    c₁ * n ≤ (J.card : ℝ) ∧ ∑ j ∈ J, (v.ofLp j) ^ 2 < (c₂ * c₁) ^ 12}
  have hsub : {ω | ∃ (v : EuclideanSpace ℝ (Fin n)) (lam : ℝ),
      ‖v‖ = 1 ∧ (A ω).toEuclideanLin v = lam • v ∧
      ((Finset.univ.filter fun j : Fin n ↦
        (c₂ * c₁) ^ 6 / Real.sqrt n ≤ |v.ofLp j|).card : ℝ) <
          (1 - c₁) * n} ⊆ E_op ∪ E_ap := by
    rintro ω ⟨v, lam, hv_norm, heig, hcard⟩
    by_cases hop : (64 * B) * Real.sqrt n < ‖A ω‖
    · exact Or.inl hop
    · push Not at hop; refine Or.inr ⟨v, lam, ?_⟩
      let S_lg :=
        Finset.univ.filter fun j : Fin n ↦ (c₂ * c₁) ^ 6 / Real.sqrt n ≤ |v.ofLp j|
      let J := S_lgᶜ
      have hJ_card : c₁ * n < (J.card : ℝ) := by
        have hsum : (S_lg.card : ℝ) + (J.card : ℝ) = n := by
          exact_mod_cast (Finset.card_add_card_compl S_lg).trans (Fintype.card_fin n)
        linarith
      have hJ_ne : J.Nonempty := Finset.card_pos.mp
        ((Nat.cast_pos (α := ℝ)).mp ((mul_pos hc₁.1 hn_pos).trans hJ_card))
      have hlam_le : |lam| ≤ (64 * B) * Real.sqrt n := by
        have h1 : |lam| = ‖(A ω).toEuclideanLin v‖ := by
          rw [heig, norm_smul, Real.norm_eq_abs, hv_norm, mul_one]
        exact h1.trans_le (((A ω).l2_opNorm_mulVec v).trans
          (by rw [hv_norm, mul_one]; exact hop))
      have hAv0 : ‖(A ω - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v‖ = 0 := by
        have hlin : (A ω - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin v =
            (A ω).toEuclideanLin v - lam • v := by
          apply WithLp.ofLp_injective 2; ext i; simp [Matrix.toLpLin_apply]
        rw [hlin, heig, sub_self, norm_zero]
      have hc₂c₁_pos : 0 < c₂ * c₁ := mul_pos hc₂ hc₁.1
      refine ⟨J, hv_norm, hlam_le, hAv0 ▸ by positivity, hJ_card.le, ?_⟩
      have hsum_lt : ∑ j ∈ J, (v.ofLp j) ^ 2 < ∑ _j ∈ J, ((c₂ * c₁) ^ 12 / n) := by
        refine Finset.sum_lt_sum_of_nonempty hJ_ne fun j hj ↦ ?_
        have hlt : |v.ofLp j| < (c₂ * c₁) ^ 6 / Real.sqrt n := by simpa [J, S_lg] using hj
        exact ((sq_abs (v.ofLp j)).symm.trans_lt
          (pow_lt_pow_left₀ hlt (abs_nonneg _) two_ne_zero)).trans_eq
          (by rw [div_pow, Real.sq_sqrt hn_pos.le]; ring)
      have hJ_le_n : (J.card : ℝ) ≤ n := by
        exact_mod_cast J.card_le_univ.trans_eq (Fintype.card_fin n)
      refine hsum_lt.trans_le ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hJ_le_n (by positivity)).trans_eq
        (by field_simp [hn_pos.ne'])
  have hEop_le : P.real E_op ≤ (1 / 2 : ℝ) * Real.exp (-min c₀ c₁ * n) := by
    have h64 : P.real E_op ≤ 2 * Real.exp (-(1 / 1024 : ℝ) * 64 ^ 2 * (n : ℝ)) := by
      simpa [E_op] using hA.measureReal_l2_opNorm_gt_le hμ (le_rfl : (64 : ℝ) ≤ 64)
    refine h64.trans ?_
    have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast hn16_nat
    have hmin_lt : min c₀ c₁ ≤ 1 / 2 := (min_le_right _ _).trans hc₁.2.le
    have hexp4 : 2 * Real.exp (-4) ≤ 1 / 2 := by
      rw [Real.exp_neg]; have he4 := Real.add_one_le_exp 4
      linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 5) (by linarith : (5 : ℝ) ≤ Real.exp 4)]
    calc 2 * Real.exp (-(1 / 1024 : ℝ) * 64 ^ 2 * (n : ℝ))
        ≤ 2 * Real.exp (-4 + (-min c₀ c₁ * n)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) zero_le_two
      _ = (2 * Real.exp (-4)) * Real.exp (-min c₀ c₁ * n) := by rw [Real.exp_add]; ring
      _ ≤ (1 / 2 : ℝ) * Real.exp (-min c₀ c₁ * n) := by gcongr
  exact ((measureReal_mono hsub (measure_ne_top P _)).trans
    (measureReal_union_le _ _)).trans (by linarith [htail P n hn A hA hμ])

/-- **Rudelson--Vershynin Simultaneous Eigenvector No-Gaps Delocalization (`c₁ ∈ (0, c₀)`)**:
for `B > 0`, there exist `c₀ ∈ (0, 1 / 2)` and `c₂ > 0` such that for all `c₁ ∈ (0, c₀)` and
`n ≥ n₀(B, c₁)`, every unit eigenvector of `A ~ Sym_n(μ)` (`μ ∈ Γ_B`) has at least `(1 - c₁) * n`
coordinates `≥ (c₂ * c₁) ^ 6 / √n` outside an event of probability `≤ exp(-c₁ * n)`. -/
theorem exists_noGaps_eigenvector_delocalization {B : ℝ} (hB : 0 < B) :
    ∃ c₀ > 0, c₀ < 1 / 2 ∧ ∃ c₂ > 0,
      ∀ c₁ ∈ Set.Ioo (0 : ℝ) c₀, ∃ n₀ : ℕ, 1 ≤ n₀ ∧
        ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {μ : Measure ℝ} (n : ℕ),
          n₀ ≤ n → ∀ (A : Ω → Matrix (Fin n) (Fin n) ℝ),
            HasSymmEntryLaw A μ P → IsSubgaussianUnitVar id μ B →
              P.real {ω | ∃ (v : EuclideanSpace ℝ (Fin n)) (lam : ℝ),
                ‖v‖ = 1 ∧ (A ω).toEuclideanLin v = lam • v ∧
                ((Finset.univ.filter fun j : Fin n ↦
                  (c₂ * c₁) ^ 6 / Real.sqrt n ≤ |v.ofLp j|).card : ℝ) < (1 - c₁) * n} ≤
                Real.exp (-c₁ * n) := by
  obtain ⟨c₀, hc₀, hc₀_lt, c₂, hc₂, hmain⟩ :=
    exists_noGaps_eigenvector_delocalization_all hB
  refine ⟨c₀, hc₀, hc₀_lt, c₂, hc₂, fun c₁ hc₁ ↦ ?_⟩
  obtain ⟨n₀, hn₀, htail⟩ := hmain c₁ ⟨hc₁.1, hc₁.2.trans hc₀_lt⟩
  exact ⟨n₀, hn₀, fun {Ω} _ P {μ} n hn A hA hμ ↦ by
    simpa [min_eq_right hc₁.2.le] using htail P n hn A hA hμ⟩

end NoGapsDelocalization

/-! ### 3. Hypothesis-sharpness counterexample and `[Nontrivial]` non-vacuity witness -/

section SharpnessAndWitness

/-- **Hypothesis-sharpness counterexample for large `c₁`**: the lazy-Rademacher law
`μ = 0.99 δ_0 + 0.005 (δ_{10} + δ_{-10})` satisfies `IsSubgaussianUnitVar id μ 10`, yet on the
canonical product model `A ~ Sym_n(μ)` for every `n ≥ 2` and every threshold `θ > 0`, the event
that `A` possesses a unit eigenvector with fewer than `(1 - 1 / 4) * n` coordinates `≥ θ / √n`
has probability strictly exceeding `exp(-(1 / 4) * n)`. -/
theorem counterexample_noGaps_large_c1 :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ IsSubgaussianUnitVar id μ 10 ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (θ : ℝ), 0 < θ →
        let P := Measure.pi fun _ : {ij : Fin n × Fin n // ij.1 ≤ ij.2} ↦ μ
        Real.exp (-(1 / 4 : ℝ) * n) <
          P.real {u | ∃ (v : EuclideanSpace ℝ (Fin n)) (lam : ℝ),
            ‖v‖ = 1 ∧ (symmMatrixOfUpperTri u).toEuclideanLin v = lam • v ∧
            ((Finset.univ.filter fun j : Fin n ↦ θ / Real.sqrt n ≤ |v.ofLp j|).card : ℝ) <
              (1 - 1 / 4) * n} := by
  let μ : Measure ℝ := ENNReal.ofReal (99 / 100) • Measure.dirac 0 +
    (ENNReal.ofReal (1 / 200) • Measure.dirac 10 +
      ENNReal.ofReal (1 / 200) • Measure.dirac (-10))
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hint_eval (f : ℝ → ℝ) : Integrable f μ ∧
      ∫ x, f x ∂μ = (99 / 100) * f 0 + ((1 / 200) * f 10 + (1 / 200) * f (-10)) := by
    have hi (a c : ℝ) : Integrable f (ENNReal.ofReal c • Measure.dirac a) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    refine ⟨(hi 0 _).add_measure ((hi 10 _).add_measure (hi (-10) _)), ?_⟩
    rw [integral_add_measure (hi 0 _) ((hi 10 _).add_measure (hi (-10) _)),
      integral_add_measure (hi 10 _) (hi (-10) _), integral_smul_measure, integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac, integral_dirac]
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  have hμ_subg : IsSubgaussianUnitVar id μ 10 := by
    refine (isSubgaussianUnitVar_iff id μ 10).mpr ⟨(isSubgaussianMomentBounded_iff id μ 10).mpr
      ⟨by norm_num, fun p hp ↦
        ⟨MemLp.of_bound aestronglyMeasurable_id 10 (ae_iff.mpr ?_), ?_⟩⟩,
      by rw [(hint_eval id).2]; norm_num, by rw [(hint_eval fun x ↦ id x ^ 2).2]; norm_num⟩
    · simp [μ]
    · have hp_pos : 0 < p := zero_lt_one.trans_le hp
      have hle : ∫ x, |id x| ^ p ∂μ ≤ 10 ^ p := by
        rw [(hint_eval fun x ↦ |id x| ^ p).2]; simp only [id_eq]
        rw [abs_zero, Real.zero_rpow hp_pos.ne', abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_neg,
          abs_of_pos (by norm_num : (0 : ℝ) < 10)]
        nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 10) p]
      have h10 : ((10 : ℝ) ^ p) ^ (1 / p) = 10 := by
        rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      exact (Real.rpow_le_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) p) hle
        (by positivity)).trans (h10.trans_le (by
          simpa using mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr hp)
            (by norm_num : (0 : ℝ) ≤ 10)))
  refine ⟨μ, hprob, hμ_subg, fun n hn2 θ hθ ↦ ?_⟩
  intro P
  have : IsProbabilityMeasure P := inferInstance
  let UT := {ij : Fin n × Fin n // ij.1 ≤ ij.2}
  let i0 : Fin n := ⟨0, by omega⟩
  have hi0_le (k : Fin n) : i0 ≤ k := Nat.zero_le k.val
  let s_box : UT → Set ℝ := fun p ↦ if p.1.1 = i0 then {0} else Set.univ
  let E0 : Set (UT → ℝ) := Set.univ.pi s_box
  have hsub : E0 ⊆ {u | ∃ (v : EuclideanSpace ℝ (Fin n)) (lam : ℝ),
      ‖v‖ = 1 ∧ (symmMatrixOfUpperTri u).toEuclideanLin v = lam • v ∧
      ((Finset.univ.filter fun j : Fin n ↦ θ / Real.sqrt n ≤ |v.ofLp j|).card : ℝ) <
        (1 - 1 / 4) * n} := by
    intro u hu
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i0 (1 : ℝ))
    have hv_norm : ‖v‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [v, Pi.single_apply]
    have hAv0 : (symmMatrixOfUpperTri u).toEuclideanLin v = (0 : ℝ) • v := by
      apply WithLp.ofLp_injective 2; ext k
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, v, WithLp.ofLp_toLp,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, zero_smul, WithLp.ofLp_zero, Pi.zero_apply]
      rw [(isSymm_symmMatrixOfUpperTri u).apply i0 k,
        symmMatrixOfUpperTri_apply_of_le u (hi0_le k)]
      exact Set.mem_singleton_iff.mp (by simpa [s_box] using hu ⟨(i0, k), hi0_le k⟩ trivial)
    have hcard_le1 :
        (Finset.univ.filter fun j : Fin n ↦ θ / Real.sqrt n ≤ |v.ofLp j|).card ≤ 1 := by
      refine (Finset.card_le_card (s := _) (t := {i0}) fun j hj ↦ ?_).trans_eq (by simp)
      by_contra hnot
      have hne : j ≠ i0 := by simpa using hnot
      have hle := (Finset.mem_filter.mp hj).2
      rw [show v.ofLp j = 0 from Pi.single_eq_of_ne hne 1, abs_zero] at hle
      exact (div_pos hθ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))).not_ge hle
    refine ⟨v, 0, hv_norm, hAv0, ?_⟩
    have h1 : ((Finset.univ.filter fun j : Fin n ↦
        θ / Real.sqrt n ≤ |v.ofLp j|).card : ℝ) ≤ 1 := by exact_mod_cast hcard_le1
    have hn2_r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have hP_E0 : (99 / 100 : ℝ) ^ n ≤ P.real E0 := by
    have hpi : P E0 = ∏ p : UT, μ (s_box p) := Measure.pi_pi _ _
    have hμ0 : ENNReal.ofReal (99 / 100) ≤ μ {0} := by
      simp only [μ, add_apply, smul_apply, smul_eq_mul]
      rw [Measure.dirac_apply' 0 (measurableSet_singleton 0)]; simp
    let row0 : Finset UT := Finset.univ.filter fun p : UT ↦ p.1.1 = i0
    have hcard_row0 : row0.card = n :=
      (Finset.card_bij (fun (j : Fin n) _ ↦ (⟨(i0, j), hi0_le j⟩ : UT))
        (fun _ _ ↦ by simp [row0]) (fun _ _ _ _ h ↦ by simpa using h)
        (fun p hp ↦ ⟨p.1.2, Finset.mem_univ _, Subtype.ext (Prod.ext
          (Finset.mem_filter.mp hp).2.symm rfl)⟩)).symm.trans (by simp)
    have hprod_ge : ENNReal.ofReal ((99 / 100 : ℝ) ^ n) ≤ ∏ p : UT, μ (s_box p) := by
      calc ENNReal.ofReal ((99 / 100 : ℝ) ^ n)
          = ∏ _p ∈ row0, ENNReal.ofReal (99 / 100) := by
            rw [ENNReal.ofReal_pow (by norm_num), ← hcard_row0, Finset.prod_const]
        _ ≤ ∏ p ∈ row0, μ (s_box p) := Finset.prod_le_prod fun p hp ↦ by
            simpa [s_box, (Finset.mem_filter.mp hp).2] using hμ0
        _ = ∏ p : UT, μ (s_box p) := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : UT ↦ p.1.1 = i0)]
            have hrest :
                (∏ p ∈ Finset.univ.filter (fun p : UT ↦ ¬p.1.1 = i0), μ (s_box p)) = 1 :=
              Finset.prod_eq_one fun p hp ↦ by simp [s_box, (Finset.mem_filter.mp hp).2]
            dsimp [row0]; rw [hrest, mul_one]
    rw [measureReal_def, hpi]
    exact (ENNReal.toReal_ofReal (by positivity)).symm.trans_le
      (ENNReal.toReal_mono (by rw [← hpi]; exact measure_ne_top P E0) hprod_ge)
  have hexp_lt : Real.exp (-(1 / 4 : ℝ) * n) < (99 / 100 : ℝ) ^ n := by
    rw [show -(1 / 4 : ℝ) * n = (n : ℕ) * (-(1 / 4 : ℝ)) by ring, Real.exp_nat_mul]
    have he4 : Real.exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
      rw [Real.exp_neg]
      exact (inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 4 : ℝ)] :
        (5 / 4 : ℝ) ≤ Real.exp (1 / 4))).trans_eq (by norm_num)
    exact (pow_le_pow_left₀ (Real.exp_nonneg _) he4 n).trans_lt
      (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega))
  exact hexp_lt.trans_le (hP_E0.trans (measureReal_mono hsub (measure_ne_top P _)))

/-- **`[Nontrivial]` non-vacuity witness for Rudelson--Vershynin no-gaps delocalization**:
on the canonical symmetric Rademacher ensemble (`μ = rademacherMeasure ∈ Γ_1`), for sufficiently
large `n ≥ 2` there exists a `[Nontrivial]` probability space carrying `A ~ Sym_n(μ)` whose unit
eigenvectors simultaneously satisfy coordinatewise no-gaps delocalization with probability
strictly greater than `1 / 2`. -/
theorem exists_nontrivial_noGaps_delocalization_witness :
    ∃ (n : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (A : Ω → Matrix (Fin n) (Fin n) ℝ) (θ : ℝ),
      2 ≤ n ∧ 0 < θ ∧ HasSymmEntryLaw A TauCeti.Probability.rademacherMeasure P ∧
      (1 / 2 : ℝ) < P.real {ω | ∀ (v : EuclideanSpace ℝ (Fin n)) (lam : ℝ),
        ‖v‖ = 1 → (A ω).toEuclideanLin v = lam • v →
          (3 / 4 : ℝ) * n ≤ ((Finset.univ.filter fun j : Fin n ↦
            θ / Real.sqrt n ≤ |v.ofLp j|).card : ℝ)} := by
  obtain ⟨c₀, hc₀, _, c₂, hc₂, hmain⟩ :=
    exists_noGaps_eigenvector_delocalization_all (B := 1) zero_lt_one
  let c₁ : ℝ := 1 / 4
  obtain ⟨n₀, _, htail⟩ := hmain c₁ ⟨by norm_num, by norm_num⟩
  let n : ℕ := max (max n₀ 2) (Nat.ceil (2 / min c₀ c₁))
  let UT := {ij : Fin n × Fin n // ij.1 ≤ ij.2}
  let Ω := UT → ℝ
  let P : Measure Ω := Measure.pi fun _ : UT ↦ TauCeti.Probability.rademacherMeasure
  have hnt : Nontrivial Ω := ⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦
    zero_ne_one (congrFun h ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), le_rfl⟩)⟩
  have hA :=
    hasSymmEntryLaw_symmMatrixOfUpperTri_pi (n := n) TauCeti.Probability.rademacherMeasure
  let Bad : Set Ω := {ω | ∃ (v : EuclideanSpace ℝ (Fin n)) (lam : ℝ),
    ‖v‖ = 1 ∧ (symmMatrixOfUpperTri ω).toEuclideanLin v = lam • v ∧
    ((Finset.univ.filter fun j : Fin n ↦
      (c₂ * c₁) ^ 6 / Real.sqrt n ≤ |v.ofLp j|).card : ℝ) < (1 - c₁) * n}
  have hBad_lt : P.real Bad < 1 / 2 := by
    have h1 := htail P n ((le_max_left _ _).trans (le_max_left _ _))
      symmMatrixOfUpperTri hA isSubgaussianUnitVar_rademacherMeasure
    have hmin_pos : 0 < min c₀ c₁ := lt_min hc₀ (by norm_num)
    have hceil_le : 2 / min c₀ c₁ ≤ (n : ℝ) :=
      (Nat.le_ceil (2 / min c₀ c₁)).trans (Nat.cast_le.mpr (le_max_right (max n₀ 2) _))
    have hn_ge : 2 ≤ min c₀ c₁ * n := by linarith [(div_le_iff₀ hmin_pos).mp hceil_le]
    have hle : Real.exp (-min c₀ c₁ * n) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg] at hle
    have he2 : (2 : ℝ) < Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    exact h1.trans_lt (hle.trans_lt
      ((inv_lt_inv₀ (Real.exp_pos 2) two_pos).mpr he2 |>.trans_eq (by norm_num)))
  refine ⟨n, Ω, inferInstance, hnt, P, inferInstance, symmMatrixOfUpperTri, (c₂ * c₁) ^ 6,
    (le_max_right _ _).trans (le_max_left _ _), by positivity, hA, ?_⟩
  let Good : Set Ω := {ω | ∀ (v : EuclideanSpace ℝ (Fin n)) (lam : ℝ),
    ‖v‖ = 1 → (symmMatrixOfUpperTri ω).toEuclideanLin v = lam • v →
      (3 / 4 : ℝ) * n ≤ ((Finset.univ.filter fun j : Fin n ↦
        (c₂ * c₁) ^ 6 / Real.sqrt n ≤ |v.ofLp j|).card : ℝ)}
  have huniv : (Set.univ : Set Ω) ⊆ Bad ∪ Good := fun ω _ ↦ by
    by_cases h : ω ∈ Bad
    · exact Or.inl h
    · refine Or.inr fun v lam hv heig ↦ le_of_not_gt fun hlt ↦ h ⟨v, lam, hv, heig, ?_⟩
      dsimp [c₁]; linarith
  have hsum := (probReal_univ (μ := P) ▸ measureReal_mono huniv (measure_ne_top P _)).trans
    (measureReal_union_le Bad Good)
  linarith

end SharpnessAndWitness

end ProbabilityTheory

end
