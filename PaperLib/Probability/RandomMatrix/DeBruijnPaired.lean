/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.DeBruijnIntegration

import PaperLib.LinearAlgebra.Determinant.PfaffianPath
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Paired Zero-Diagonal de Bruijn Integration Identities

Algebraic finite-sum and general `SigmaFinite` product-measure paired de Bruijn integration
identities for a zero-diagonal (`A = B = 0`) skew-symmetric block kernel coupling two ensembles
`(x₁, …, xₙ)` and `(y₁, …, yₙ)` via `det[S(xᵣ, yₛ)]`, in both interleaved and stacked block-row
conventions:

* `ProbabilityTheory.isAlternating_deBruijnPairSumGram`,
  `ProbabilityTheory.isAlternating_deBruijnPairIntegralGram`
* `ProbabilityTheory.sum_det_pair_mul_det_eq_factorial_sq_mul_pfaffian`,
  `ProbabilityTheory.sum_det_stacked_pair_mul_det_eq_factorial_sq_mul_pfaffian`
* `ProbabilityTheory.integrable_det_pair_mul_det_measure`,
  `ProbabilityTheory.integral_det_pair_mul_det_measure`,
  `ProbabilityTheory.deBruijn_paired_zero_diag_eq_pfaffian_measure`,
  `ProbabilityTheory.deBruijn_paired_stacked_eq_pfaffian_measure`
-/

public section

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators

namespace ProbabilityTheory

/-! ### 1. Alternating Paired Gram Matrices -/

section AlternatingHelpers

/-- The discrete paired `A = B = 0` Gram matrix
`(∑ a b, u a * v b * (f i a * S a b * g j b - g i b * S a b * f j a))_{i,j}` is alternating
over every commutative ring `R`. -/
theorem isAlternating_deBruijnPairSumGram {R ι₁ ι₂ : Type*} [CommRing R]
    [Fintype ι₁] [Fintype ι₂] {n : ℕ} (u : ι₁ → R) (v : ι₂ → R)
    (f : Fin n → ι₁ → R) (g : Fin n → ι₂ → R) (S : ι₁ → ι₂ → R) :
    (Matrix.of fun i j : Fin n ↦
      ∑ a : ι₁, ∑ b : ι₂,
        u a * v b * (f i a * S a b * g j b - g i b * S a b * f j a)).IsAlternating := by
  refine isAlternating_iff.mpr ⟨?_, fun i ↦ ?_⟩
  · ext i j
    simp only [transpose_apply, Matrix.neg_apply, of_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  · simp only [of_apply]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by ring

/-- The integral paired `A = B = 0` Gram matrix
`(∫ p, (f i p.1 * S p.1 p.2 * g j p.2 - g i p.2 * S p.1 p.2 * f j p.1) ∂(μ.prod ν))_{i,j}` is
alternating for arbitrary measures `μ` and `ν`. -/
theorem isAlternating_deBruijnPairIntegralGram {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) {n : ℕ}
    (f : Fin n → α → ℝ) (g : Fin n → β → ℝ) (S : α → β → ℝ) :
    (Matrix.of fun i j : Fin n ↦
      ∫ p : α × β, (f i p.1 * S p.1 p.2 * g j p.2 - g i p.2 * S p.1 p.2 * f j p.1)
        ∂(μ.prod ν)).IsAlternating := by
  refine isAlternating_iff.mpr ⟨?_, fun i ↦ ?_⟩
  · ext i j; simp only [transpose_apply, Matrix.neg_apply, of_apply, ← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by dsimp only; ring)
  · simp only [of_apply]
    calc ∫ p : α × β, (f i p.1 * S p.1 p.2 * g i p.2 - g i p.2 * S p.1 p.2 * f i p.1)
          ∂(μ.prod ν)
        = ∫ _ : α × β, (0 : ℝ) ∂(μ.prod ν) :=
          integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by dsimp only; ring)
      _ = 0 := integral_zero _ _

end AlternatingHelpers

/-! ### 2. Private Interleave and `MeasurePreserving` Helpers -/

section PairedHelpers

private lemma pfaffian_submatrix_perm_commRing {R : Type*} [CommRing R] {m : ℕ}
    {M : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hM : M.IsAlternating)
    (σ : Equiv.Perm (Fin (2 * m))) :
    (hM.submatrix σ).pfaffian = (Equiv.Perm.sign σ : R) * hM.pfaffian := by
  let P : Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
    (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) R).submatrix id σ
  have hcong : Pᵀ * M * P = M.submatrix σ σ := by
    ext i j; simp [P, Matrix.mul_apply, Matrix.one_apply]
  have hdet : P.det = (Equiv.Perm.sign σ : R) := by
    simpa [P] using Matrix.det_permute' σ (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
  rw [Matrix.IsAlternating.pfaffian_eq_of_eq (hM.submatrix σ) (hM.congr P) rfl
    (fun i j ↦ congrFun (congrFun hcong.symm i) j), hM.pfaffian_congr P, hdet]

private lemma sign_mul_sign_commRing {R : Type*} [CommRing R] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private def pairFinTwoEquiv (N : ℕ) : Fin N × Fin 2 ≃ Fin (2 * N) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun k := (⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, by omega⟩)
  left_inv p := by ext <;> dsimp only <;> have := p.1.isLt <;> have := p.2.isLt <;> omega
  right_inv k := by ext; dsimp only; omega

private lemma prod_univ_pairFinTwo {R : Type*} [CommMonoid R] {N : ℕ} (h : Fin (2 * N) → R) :
    ∏ k : Fin (2 * N), h k =
      ∏ r : Fin N, h ⟨2 * r.1, by omega⟩ * h ⟨2 * r.1 + 1, by omega⟩ := by
  rw [← (pairFinTwoEquiv N).prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun r _ ↦ ?_; rw [Fin.prod_univ_two]; rfl

private def evenSlotEmb (N : ℕ) : Fin N ↪ Fin (2 * N) :=
  ⟨fun r ↦ ⟨2 * r.1, by omega⟩,
    fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

private def oddSlotEmb (N : ℕ) : Fin N ↪ Fin (2 * N) :=
  ⟨fun r ↦ ⟨2 * r.1 + 1, by omega⟩,
    fun _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

private lemma evenSlotEmb_ne_oddSlotEmb (N : ℕ) (r s : Fin N) :
    evenSlotEmb N r ≠ oddSlotEmb N s := fun h ↦ by
  have hv := congrArg Fin.val h; change 2 * r.1 = 2 * s.1 + 1 at hv; omega

private lemma evenSlotEmb_notMem_range_oddSlotEmb (N : ℕ) (r : Fin N) :
    evenSlotEmb N r ∉ Set.range (oddSlotEmb N) :=
  fun ⟨s, hs⟩ ↦ evenSlotEmb_ne_oddSlotEmb N r s hs.symm

private def interleavedToStackedEquiv (N : ℕ) : Fin (2 * N) ≃ Fin (2 * N) where
  toFun i := if i.1 % 2 = 0 then ⟨i.1 / 2, by omega⟩ else ⟨i.1 / 2 + N, by omega⟩
  invFun j := if hj : j.1 < N then ⟨2 * j.1, by omega⟩ else ⟨2 * (j.1 - N) + 1, by omega⟩
  left_inv i := by
    have := i.isLt; dsimp only
    split_ifs <;> first | exact Fin.ext (by dsimp only; omega) | (exfalso; dsimp only at *; omega)
  right_inv j := by
    have := j.isLt; dsimp only
    split_ifs <;> first | exact Fin.ext (by dsimp only; omega) | (exfalso; dsimp only at *; omega)

private lemma sign_interleavedToStackedEquiv {R : Type*} [CommRing R] (N : ℕ) :
    (Equiv.Perm.sign (interleavedToStackedEquiv N) : R) = (-1 : R) ^ (N * (N - 1) / 2) := by
  have hZ : (Equiv.Perm.sign (interleavedToStackedEquiv N) : ℤ) =
      (-1 : ℤ) ^ (N * (N - 1) / 2) := by
    have hsub : (PaperLib.Matrix.symplecticSplit ℤ N).submatrix
        (interleavedToStackedEquiv N) (interleavedToStackedEquiv N) =
        Matrix.symplecticBlockDiag N ℤ := by
      ext i j; have hiLt := i.isLt; have hjLt := j.isLt
      simp only [Matrix.submatrix_apply, PaperLib.Matrix.symplecticSplit_apply,
        Matrix.symplecticBlockDiag_apply, interleavedToStackedEquiv, Equiv.coe_fn_mk]
      rcases Nat.mod_two_eq_zero_or_one i.1 with hi | hi <;>
        rcases Nat.mod_two_eq_zero_or_one j.1 with hj | hj <;>
        simp only [hi, hj, ↓reduceIte, one_ne_zero, zero_ne_one, and_false, and_true,
          Fin.val_mk] <;> split_ifs <;> first | rfl | omega
    have hpf := pfaffian_submatrix_perm_commRing
      (PaperLib.Matrix.isAlternating_symplecticSplit ℤ N) (interleavedToStackedEquiv N)
    rw [Matrix.IsAlternating.pfaffian_eq_of_eq _ (Matrix.isAlternating_symplecticBlockDiag N ℤ) rfl
        (fun a b ↦ congrFun (congrFun hsub a) b),
      Matrix.pfaffian_symplecticBlockDiag, PaperLib.Matrix.pfaffian_symplecticSplit] at hpf
    have hmul := congrArg (· * (-1 : ℤ) ^ (N * (N - 1) / 2)) hpf.symm
    simp only [one_mul, mul_assoc, ← pow_add] at hmul
    rwa [show N * (N - 1) / 2 + N * (N - 1) / 2 = 2 * (N * (N - 1) / 2) by omega,
      pow_mul, neg_one_sq, one_pow, mul_one] at hmul
  simpa using congrArg (Int.cast : ℤ → R) hZ

private lemma det_interleaved_comp_perm {R α β : Type*} [CommRing R] {N : ℕ}
    (f : Fin (2 * N) → α → R) (g : Fin (2 * N) → β → R)
    (x : Fin N → α) (y : Fin N → β) (π : Equiv.Perm (Fin N)) :
    (Matrix.of fun i j : Fin (2 * N) ↦
        if (i : ℕ) % 2 = 0 then f j (x ⟨(i : ℕ) / 2, by omega⟩)
        else g j (y (π⁻¹ ⟨(i : ℕ) / 2, by omega⟩))).det =
      (Equiv.Perm.sign π : R) *
        (Matrix.of fun i j : Fin (2 * N) ↦
          if (i : ℕ) % 2 = 0 then f j (x ⟨(i : ℕ) / 2, by omega⟩)
          else g j (y ⟨(i : ℕ) / 2, by omega⟩)).det := by
  let σ : Equiv.Perm (Fin (2 * N)) := π⁻¹.viaFintypeEmbedding (oddSlotEmb N)
  have hmat :
      (Matrix.of fun i j : Fin (2 * N) ↦
        if (i : ℕ) % 2 = 0 then f j (x ⟨(i : ℕ) / 2, by omega⟩)
        else g j (y (π⁻¹ ⟨(i : ℕ) / 2, by omega⟩))) =
      (Matrix.of fun i j : Fin (2 * N) ↦
        if (i : ℕ) % 2 = 0 then f j (x ⟨(i : ℕ) / 2, by omega⟩)
        else g j (y ⟨(i : ℕ) / 2, by omega⟩)).submatrix σ id := by
    ext i j; rcases Nat.mod_two_eq_zero_or_one i.1 with hi | hi
    · let r : Fin N := ⟨i.1 / 2, by omega⟩
      have hri : i = evenSlotEmb N r := Fin.ext (show i.1 = 2 * r.1 by dsimp [r]; omega)
      have hσ : σ i = i := by
        rw [hri]; exact Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _
          (evenSlotEmb_notMem_range_oddSlotEmb N r)
      simp [Matrix.submatrix_apply, hσ, hi]
    · let r : Fin N := ⟨i.1 / 2, by omega⟩
      have hri : i = oddSlotEmb N r := Fin.ext (show i.1 = 2 * r.1 + 1 by dsimp [r]; omega)
      have hσ : σ i = oddSlotEmb N (π⁻¹ r) := by
        rw [hri]; exact Equiv.Perm.viaFintypeEmbedding_apply_image _ _ r
      have hval : (σ i : ℕ) = 2 * (π⁻¹ r).1 + 1 := by rw [hσ]; rfl
      have hmod : (σ i : ℕ) % 2 ≠ 0 := by omega
      have hdiv : (σ i : ℕ) / 2 = (π⁻¹ r).1 := by omega
      simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, hi, one_ne_zero, ↓reduceIte,
        hmod, hdiv]; rfl
  rw [hmat, Matrix.det_permute, show Equiv.Perm.sign σ = Equiv.Perm.sign π by
    rw [Equiv.Perm.viaFintypeEmbedding_sign, Equiv.Perm.sign_inv]]

private lemma det_stacked_eq_sign_mul_interleaved {R α β : Type*} [CommRing R] {N : ℕ}
    (f : Fin (2 * N) → α → R) (g : Fin (2 * N) → β → R)
    (x : Fin N → α) (y : Fin N → β) :
    (Matrix.of fun i j : Fin (2 * N) ↦
        if hi : (i : ℕ) < N then f j (x ⟨(i : ℕ), hi⟩)
        else g j (y ⟨(i : ℕ) - N, by omega⟩)).det =
      (-1 : R) ^ (N * (N - 1) / 2) *
        (Matrix.of fun i j : Fin (2 * N) ↦
          if (i : ℕ) % 2 = 0 then f j (x ⟨(i : ℕ) / 2, by omega⟩)
          else g j (y ⟨(i : ℕ) / 2, by omega⟩)).det := by
  let Ms : Matrix (Fin (2 * N)) (Fin (2 * N)) R := Matrix.of fun i j : Fin (2 * N) ↦
    if hi : (i : ℕ) < N then f j (x ⟨(i : ℕ), hi⟩) else g j (y ⟨(i : ℕ) - N, by omega⟩)
  let Mi : Matrix (Fin (2 * N)) (Fin (2 * N)) R := Matrix.of fun i j : Fin (2 * N) ↦
    if (i : ℕ) % 2 = 0 then f j (x ⟨(i : ℕ) / 2, by omega⟩) else g j (y ⟨(i : ℕ) / 2, by omega⟩)
  have hsub : Mi = Ms.submatrix (interleavedToStackedEquiv N) id := by
    ext i j; have hi := i.isLt; rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm
    · have hev : (interleavedToStackedEquiv N i : ℕ) = i.1 / 2 := by
        simp [interleavedToStackedEquiv, hm]
      simp [Mi, Ms, hm, hev, show i.1 / 2 < N by omega]
    · have hod : (interleavedToStackedEquiv N i : ℕ) = i.1 / 2 + N := by
        simp [interleavedToStackedEquiv, hm]
      simp [Mi, Ms, hm, hod, show ¬ (i.1 / 2 + N < N) by omega]
  have hdet : Mi.det = (-1 : R) ^ (N * (N - 1) / 2) * Ms.det := by
    rw [hsub, Matrix.det_permute, sign_interleavedToStackedEquiv]
  calc Ms.det = ((-1 : R) ^ (N * (N - 1) / 2) * (-1 : R) ^ (N * (N - 1) / 2)) * Ms.det := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    _ = (-1 : R) ^ (N * (N - 1) / 2) * Mi.det := by rw [mul_assoc, ← hdet]

private def swapPairProdPermMeasEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {N : ℕ} (π : Equiv.Perm (Fin N)) : (Fin N → α × β) ≃ᵐ (Fin N → α) × (Fin N → β) :=
  (MeasurableEquiv.arrowProdEquivProdArrow α β (Fin N)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Fin N → α))
      (MeasurableEquiv.piCongrLeft (fun _ : Fin N ↦ β) π))

private lemma swapPairProdPermMeasEquiv_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {N : ℕ} (π : Equiv.Perm (Fin N)) (z : Fin N → α × β) (r : Fin N) :
    (swapPairProdPermMeasEquiv π z).2 (π r) = (z r).2 := by
  change (Equiv.piCongrLeft (fun _ : Fin N ↦ β) π (fun s ↦ (z s).2)) (π r) = (z r).2
  rw [Equiv.piCongrLeft_apply_apply]

private lemma measurePreserving_swapPairProdPermMeasEquiv {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν]
    {N : ℕ} (π : Equiv.Perm (Fin N)) :
    MeasurePreserving (swapPairProdPermMeasEquiv π) (Measure.pi fun _ : Fin N ↦ μ.prod ν)
      ((Measure.pi fun _ : Fin N ↦ μ).prod (Measure.pi fun _ : Fin N ↦ ν)) :=
  ((MeasurePreserving.id (Measure.pi fun _ : Fin N ↦ μ)).prod
    (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin N ↦ ν) π)).comp
    (MeasureTheory.measurePreserving_arrowProdEquivProdArrow α β (Fin N)
      (fun _ : Fin N ↦ μ) (fun _ : Fin N ↦ ν))

private lemma det_interleaved_mul_det_S_eq {R α β : Type*} [CommRing R] {N : ℕ}
    (f : Fin (2 * N) → α → R) (g : Fin (2 * N) → β → R) (S : α → β → R)
    (p : (Fin N → α) × (Fin N → β)) :
    (Matrix.of fun i j : Fin (2 * N) ↦
        if (i : ℕ) % 2 = 0 then f j (p.1 ⟨(i : ℕ) / 2, by omega⟩)
        else g j (p.2 ⟨(i : ℕ) / 2, by omega⟩)).det *
        (Matrix.of fun r s : Fin N ↦ S (p.1 r) (p.2 s)).det =
      ∑ π : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin (2 * N)),
        (Equiv.Perm.sign τ : R) *
          ∏ r : Fin N, f (τ ⟨2 * r.1, by omega⟩) (p.1 r) *
            S (p.1 r) (p.2 (π r)) * g (τ ⟨2 * r.1 + 1, by omega⟩) (p.2 (π r)) := by
  have hS : (Matrix.of fun r s : Fin N ↦ S (p.1 r) (p.2 s)).det =
      ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : R) * ∏ r : Fin N, S (p.1 r) (p.2 (π r)) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun π _ ↦ ?_; simp [Units.smul_def, zsmul_eq_mul]
  rw [hS, Finset.mul_sum]; refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hdet :
      (Matrix.of fun i j : Fin (2 * N) ↦
          if (i : ℕ) % 2 = 0 then f j (p.1 ⟨(i : ℕ) / 2, by omega⟩)
          else g j (p.2 ⟨(i : ℕ) / 2, by omega⟩)).det =
        (Equiv.Perm.sign π : R) *
          (Matrix.of fun i j : Fin (2 * N) ↦
            if (i : ℕ) % 2 = 0 then f j (p.1 ⟨(i : ℕ) / 2, by omega⟩)
            else g j (p.2 (π ⟨(i : ℕ) / 2, by omega⟩))).det := by
    simpa [Equiv.Perm.inv_def] using det_interleaved_comp_perm f g p.1 (fun r ↦ p.2 (π r)) π
  rw [hdet, mul_mul_mul_comm, sign_mul_sign_commRing, one_mul, ← Matrix.det_transpose,
    Matrix.det_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [Units.smul_def, zsmul_eq_mul, transpose_apply, of_apply, mul_assoc]
  congr 1; rw [prod_univ_pairFinTwo, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  simp only [Nat.mul_mod_right, ↓reduceIte, show (2 * r.1 + 1) % 2 ≠ 0 by omega]
  have h0 : (⟨2 * r.1 / 2, by omega⟩ : Fin N) = r := Fin.ext (by dsimp only; omega)
  have h1 : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin N) = r := Fin.ext (by dsimp only; omega)
  rw [h0, h1]; ring

end PairedHelpers

/-! ### 3. Discrete Paired Zero-Diagonal de Bruijn Identities -/

section DiscretePairedDeBruijn

/-- **Discrete paired zero-diagonal (`A = B = 0`) de Bruijn identity.** Over any commutative
ring `R`, finite types `ι₁, ι₂`, weights `u, v`, features `f, g`, and kernel `S : ι₁ → ι₂ → R`,
summing `(∏ r, u (x r) * v (y r)) * det[interleaved f(x), g(y)] * det[S(x_r, y_s)]` yields
`(N!)^2 * Pf[∑ a b, u a v b (f_i a S a b g_j b - g_i b S a b f_j a)]`. -/
theorem sum_det_pair_mul_det_eq_factorial_sq_mul_pfaffian
    {R ι₁ ι₂ : Type*} [CommRing R] [Fintype ι₁] [Fintype ι₂] {N : ℕ}
    (u : ι₁ → R) (v : ι₂ → R) (f : Fin (2 * N) → ι₁ → R)
    (g : Fin (2 * N) → ι₂ → R) (S : ι₁ → ι₂ → R) :
    ∑ p : (Fin N → ι₁) × (Fin N → ι₂),
        (∏ r : Fin N, u (p.1 r) * v (p.2 r)) *
          (Matrix.of fun i j : Fin (2 * N) ↦
            if (i : ℕ) % 2 = 0 then f j (p.1 ⟨(i : ℕ) / 2, by omega⟩)
            else g j (p.2 ⟨(i : ℕ) / 2, by omega⟩)).det *
          (Matrix.of fun r s : Fin N ↦ S (p.1 r) (p.2 s)).det =
      ((N.factorial : R) ^ 2) *
        (isAlternating_deBruijnPairSumGram u v f g S).pfaffian := by
  have h1 (p : (Fin N → ι₁) × (Fin N → ι₂)) :
      (∏ r : Fin N, u (p.1 r) * v (p.2 r)) *
          (Matrix.of fun i j : Fin (2 * N) ↦
            if (i : ℕ) % 2 = 0 then f j (p.1 ⟨(i : ℕ) / 2, by omega⟩)
            else g j (p.2 ⟨(i : ℕ) / 2, by omega⟩)).det *
          (Matrix.of fun r s : Fin N ↦ S (p.1 r) (p.2 s)).det =
        ∑ π : Equiv.Perm (Fin N), (∏ r : Fin N, u (p.1 r) * v (p.2 r)) *
          ∑ τ : Equiv.Perm (Fin (2 * N)), (Equiv.Perm.sign τ : R) *
            ∏ r : Fin N, f (τ ⟨2 * r.1, by omega⟩) (p.1 r) *
              S (p.1 r) (p.2 (π r)) * g (τ ⟨2 * r.1 + 1, by omega⟩) (p.2 (π r)) := by
    rw [mul_assoc, det_interleaved_mul_det_S_eq, Finset.mul_sum]
  simp_rw [h1]; rw [Finset.sum_comm]
  have hπ (π : Equiv.Perm (Fin N)) :
      ∑ p : (Fin N → ι₁) × (Fin N → ι₂),
          (∏ r : Fin N, u (p.1 r) * v (p.2 r)) *
            ∑ τ : Equiv.Perm (Fin (2 * N)), (Equiv.Perm.sign τ : R) *
              ∏ r : Fin N, f (τ ⟨2 * r.1, by omega⟩) (p.1 r) *
                S (p.1 r) (p.2 (π r)) * g (τ ⟨2 * r.1 + 1, by omega⟩) (p.2 (π r)) =
        (N.factorial : R) * (isAlternating_deBruijnPairSumGram u v f g S).pfaffian := by
    let K : Matrix (Fin (2 * N)) (Fin (2 * N)) R := Matrix.of fun i j ↦
      ∑ a : ι₁, ∑ b : ι₂, u a * v b * f i a * S a b * g j b
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hτ (τ : Equiv.Perm (Fin (2 * N))) :
        ∑ p : (Fin N → ι₁) × (Fin N → ι₂),
            (∏ r : Fin N, u (p.1 r) * v (p.2 r)) *
              ((Equiv.Perm.sign τ : R) *
                ∏ r : Fin N, f (τ ⟨2 * r.1, by omega⟩) (p.1 r) *
                  S (p.1 r) (p.2 (π r)) * g (τ ⟨2 * r.1 + 1, by omega⟩) (p.2 (π r))) =
          (Equiv.Perm.sign τ : R) *
            ∏ r : Fin N, K (τ ⟨2 * r.1, by omega⟩) (τ ⟨2 * r.1 + 1, by omega⟩) := by
      let eπ : (Fin N → ι₁ × ι₂) ≃ (Fin N → ι₁) × (Fin N → ι₂) :=
        (Equiv.arrowProdEquivProdArrow (Fin N) (fun _ ↦ ι₁) (fun _ ↦ ι₂)).trans
          (Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrLeft (fun _ : Fin N ↦ ι₂) π))
      rw [(Fintype.sum_equiv eπ
        (fun z : Fin N → ι₁ × ι₂ ↦ (Equiv.Perm.sign τ : R) * ∏ r : Fin N,
          u (z r).1 * v (z r).2 * f (τ ⟨2 * r.1, by omega⟩) (z r).1 *
            S (z r).1 (z r).2 * g (τ ⟨2 * r.1 + 1, by omega⟩) (z r).2)
        (fun p : (Fin N → ι₁) × (Fin N → ι₂) ↦ (∏ r : Fin N, u (p.1 r) * v (p.2 r)) *
          ((Equiv.Perm.sign τ : R) * ∏ r : Fin N,
            f (τ ⟨2 * r.1, by omega⟩) (p.1 r) * S (p.1 r) (p.2 (π r)) *
              g (τ ⟨2 * r.1 + 1, by omega⟩) (p.2 (π r)))) fun z ↦ ?_).symm]
      · rw [← Finset.mul_sum]; congr 1
        rw [← Fintype.prod_sum (fun (r : Fin N) (q : ι₁ × ι₂) ↦
          u q.1 * v q.2 * f (τ ⟨2 * r.1, by omega⟩) q.1 * S q.1 q.2 *
            g (τ ⟨2 * r.1 + 1, by omega⟩) q.2)]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        dsimp only [K]; simp only [Fintype.sum_prod_type, Matrix.of_apply]
      · have hz1 : (eπ z).1 = fun r ↦ (z r).1 := rfl
        have hz2 (r : Fin N) : (eπ z).2 (π r) = (z r).2 := by
          change (Equiv.piCongrLeft (fun _ ↦ ι₂) π (fun s ↦ (z s).2)) (π r) = (z r).2
          rw [Equiv.piCongrLeft_apply_apply]
        have hv : ∏ r : Fin N, v ((eπ z).2 r) = ∏ r : Fin N, v ((z r).2) :=
          (Fintype.prod_equiv π (fun r ↦ v (z r).2) (fun s ↦ v ((eπ z).2 s))
            fun r ↦ (congrArg v (hz2 r)).symm).symm
        have huv : ∏ r : Fin N, u (z r).1 * v ((eπ z).2 r) =
            ∏ r : Fin N, u (z r).1 * v (z r).2 := by
          simp only [Finset.prod_mul_distrib, hv]
        have hSprod : ∏ r : Fin N, f (τ ⟨2 * r.1, by omega⟩) (z r).1 *
              S (z r).1 ((eπ z).2 (π r)) * g (τ ⟨2 * r.1 + 1, by omega⟩) ((eπ z).2 (π r)) =
            ∏ r : Fin N, f (τ ⟨2 * r.1, by omega⟩) (z r).1 *
              S (z r).1 (z r).2 * g (τ ⟨2 * r.1 + 1, by omega⟩) (z r).2 :=
          Finset.prod_congr rfl fun r _ ↦ by rw [hz2 r]
        rw [hz1, hSprod, huv, mul_left_comm _ ((Equiv.Perm.sign τ : R)),
          ← Finset.prod_mul_distrib]
        congr 1; refine Finset.prod_congr rfl fun r _ ↦ by ring
    simp_rw [hτ]; rw [sum_perm_prod_pair_eq_factorial_mul_pfaffian K]; congr 1
    refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun i j ↦ ?_
    have hsub : (K - Kᵀ) i j = K i j - K j i := rfl
    rw [hsub]; dsimp only [K]; simp only [Matrix.of_apply, Fin.cast_refl, id_eq]
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun b _ ↦ by ring
  simp_rw [hπ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, ← sq]

/-- **Discrete stacked paired zero-diagonal (`A = B = 0`) de Bruijn identity.** Same setting as
`sum_det_pair_mul_det_eq_factorial_sq_mul_pfaffian` with the `2N × 2N` feature matrix ordered in
stacked blocks (`f(x)` on the first `N` rows, `g(y)` on the last `N` rows), introducing the
interleave permutation sign `(-1) ^ (N * (N - 1) / 2)`. -/
theorem sum_det_stacked_pair_mul_det_eq_factorial_sq_mul_pfaffian
    {R ι₁ ι₂ : Type*} [CommRing R] [Fintype ι₁] [Fintype ι₂] {N : ℕ}
    (u : ι₁ → R) (v : ι₂ → R) (f : Fin (2 * N) → ι₁ → R)
    (g : Fin (2 * N) → ι₂ → R) (S : ι₁ → ι₂ → R) :
    ∑ p : (Fin N → ι₁) × (Fin N → ι₂),
        (∏ r : Fin N, u (p.1 r) * v (p.2 r)) *
          (Matrix.of fun i j : Fin (2 * N) ↦
            if hi : (i : ℕ) < N then f j (p.1 ⟨(i : ℕ), hi⟩)
            else g j (p.2 ⟨(i : ℕ) - N, by omega⟩)).det *
          (Matrix.of fun r s : Fin N ↦ S (p.1 r) (p.2 s)).det =
      (-1 : R) ^ (N * (N - 1) / 2) * ((N.factorial : R) ^ 2) *
        (isAlternating_deBruijnPairSumGram u v f g S).pfaffian := by
  have hterm (p : (Fin N → ι₁) × (Fin N → ι₂)) :
      (∏ r : Fin N, u (p.1 r) * v (p.2 r)) *
          (Matrix.of fun i j : Fin (2 * N) ↦
            if hi : (i : ℕ) < N then f j (p.1 ⟨(i : ℕ), hi⟩)
            else g j (p.2 ⟨(i : ℕ) - N, by omega⟩)).det *
          (Matrix.of fun r s : Fin N ↦ S (p.1 r) (p.2 s)).det =
        (-1 : R) ^ (N * (N - 1) / 2) *
          ((∏ r : Fin N, u (p.1 r) * v (p.2 r)) *
            (Matrix.of fun i j : Fin (2 * N) ↦
              if (i : ℕ) % 2 = 0 then f j (p.1 ⟨(i : ℕ) / 2, by omega⟩)
              else g j (p.2 ⟨(i : ℕ) / 2, by omega⟩)).det *
            (Matrix.of fun r s : Fin N ↦ S (p.1 r) (p.2 s)).det) := by
    rw [det_stacked_eq_sign_mul_interleaved]; ring
  simp_rw [hterm, ← Finset.mul_sum,
    sum_det_pair_mul_det_eq_factorial_sq_mul_pfaffian u v f g S, mul_assoc]

end DiscretePairedDeBruijn

/-! ### 4. Paired Zero-Diagonal (`A = B = 0`) Measure Integration Identities -/

section PairedMeasureDeBruijn

private lemma integrable_perm_pair_term {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν] {N : ℕ}
    {f : Fin (2 * N) → α → ℝ} {g : Fin (2 * N) → β → ℝ} {S : α → β → ℝ}
    (hInt : ∀ i j, Integrable (fun p : α × β ↦ f i p.1 * S p.1 p.2 * g j p.2) (μ.prod ν))
    (π : Equiv.Perm (Fin N)) (τ : Equiv.Perm (Fin (2 * N))) :
    Integrable (fun p : (Fin N → α) × (Fin N → β) ↦
      (Equiv.Perm.sign τ : ℝ) *
        ∏ r : Fin N, f (τ ⟨2 * r.1, by omega⟩) (p.1 r) *
          S (p.1 r) (p.2 (π r)) * g (τ ⟨2 * r.1 + 1, by omega⟩) (p.2 (π r)))
      ((Measure.pi fun _ : Fin N ↦ μ).prod (Measure.pi fun _ : Fin N ↦ ν)) := by
  let G : (Fin N → α) × (Fin N → β) → ℝ := fun p ↦ (Equiv.Perm.sign τ : ℝ) *
    ∏ r : Fin N, f (τ ⟨2 * r.1, by omega⟩) (p.1 r) *
      S (p.1 r) (p.2 (π r)) * g (τ ⟨2 * r.1 + 1, by omega⟩) (p.2 (π r))
  let F : Fin N → α × β → ℝ := fun r q ↦
    f (τ ⟨2 * r.1, by omega⟩) q.1 * S q.1 q.2 * g (τ ⟨2 * r.1 + 1, by omega⟩) q.2
  have hF : Integrable (fun z : Fin N → α × β ↦
        (Equiv.Perm.sign τ : ℝ) * ∏ r : Fin N, F r (z r))
      (Measure.pi fun _ : Fin N ↦ μ.prod ν) :=
    (Integrable.fintype_prod (f := F) fun r ↦ hInt (τ ⟨2 * r.1, by omega⟩)
      (τ ⟨2 * r.1 + 1, by omega⟩)).const_mul _
  have hcomp : (fun z : Fin N → α × β ↦ G (swapPairProdPermMeasEquiv π z)) =
      fun z : Fin N → α × β ↦ (Equiv.Perm.sign τ : ℝ) * ∏ r : Fin N, F r (z r) := by
    funext z; dsimp only [G, F]; congr 1; refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [swapPairProdPermMeasEquiv_snd]; rfl
  refine ((measurePreserving_swapPairProdPermMeasEquiv μ ν π).integrable_comp_emb
    (swapPairProdPermMeasEquiv π).measurableEmbedding).mp ?_
  change Integrable (fun z : Fin N → α × β ↦ G (swapPairProdPermMeasEquiv π z))
    (Measure.pi fun _ : Fin N ↦ μ.prod ν)
  rw [hcomp]; exact hF

/-- **Integrability of the paired zero-diagonal de Bruijn integrand.** Under `SigmaFinite`
measures `μ` and `ν`, if `f_i(x) S(x, y) g_j(y) ∈ L¹(μ × ν)` for all `i, j`, then
`(x, y) ↦ det[interleaved f(x), g(y)] * det[S(x_r, y_s)]` is integrable on `μ^N × ν^N`. -/
theorem integrable_det_pair_mul_det_measure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν] {N : ℕ}
    {f : Fin (2 * N) → α → ℝ} {g : Fin (2 * N) → β → ℝ} {S : α → β → ℝ}
    (hInt : ∀ i j, Integrable (fun p : α × β ↦ f i p.1 * S p.1 p.2 * g j p.2) (μ.prod ν)) :
    Integrable (fun p : (Fin N → α) × (Fin N → β) ↦
      (Matrix.of fun i j : Fin (2 * N) ↦
        if (i : ℕ) % 2 = 0 then f j (p.1 ⟨(i : ℕ) / 2, by omega⟩)
        else g j (p.2 ⟨(i : ℕ) / 2, by omega⟩)).det *
        (Matrix.of fun r s : Fin N ↦ S (p.1 r) (p.2 s)).det)
      ((Measure.pi fun _ : Fin N ↦ μ).prod (Measure.pi fun _ : Fin N ↦ ν)) := by
  rw [show (fun p : (Fin N → α) × (Fin N → β) ↦
      (Matrix.of fun i j : Fin (2 * N) ↦
        if (i : ℕ) % 2 = 0 then f j (p.1 ⟨(i : ℕ) / 2, by omega⟩)
        else g j (p.2 ⟨(i : ℕ) / 2, by omega⟩)).det *
        (Matrix.of fun r s : Fin N ↦ S (p.1 r) (p.2 s)).det) = _ from
    funext (det_interleaved_mul_det_S_eq f g S)]
  exact integrable_finsetSum _ fun π _ ↦ integrable_finsetSum _ fun τ _ ↦
    integrable_perm_pair_term hInt π τ

/-- **Unnormalized paired zero-diagonal (`A = B = 0`) de Bruijn integration identity**:
`∫ det[interleaved f(x), g(y)] * det[S(x_r, y_s)] ∂(μ^N × ν^N) = (N!)^2 * Pf(Pair)`. -/
theorem integral_det_pair_mul_det_measure {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν] {N : ℕ}
    {f : Fin (2 * N) → α → ℝ} {g : Fin (2 * N) → β → ℝ} {S : α → β → ℝ}
    (hInt : ∀ i j, Integrable (fun p : α × β ↦ f i p.1 * S p.1 p.2 * g j p.2) (μ.prod ν)) :
    ∫ p : (Fin N → α) × (Fin N → β),
        (Matrix.of fun i j : Fin (2 * N) ↦
          if (i : ℕ) % 2 = 0 then f j (p.1 ⟨(i : ℕ) / 2, by omega⟩)
          else g j (p.2 ⟨(i : ℕ) / 2, by omega⟩)).det *
          (Matrix.of fun r s : Fin N ↦ S (p.1 r) (p.2 s)).det
        ∂((Measure.pi fun _ : Fin N ↦ μ).prod (Measure.pi fun _ : Fin N ↦ ν)) =
      (N.factorial : ℝ) ^ 2 * (isAlternating_deBruijnPairIntegralGram μ ν f g S).pfaffian := by
  rw [show (fun p : (Fin N → α) × (Fin N → β) ↦
      (Matrix.of fun i j : Fin (2 * N) ↦
        if (i : ℕ) % 2 = 0 then f j (p.1 ⟨(i : ℕ) / 2, by omega⟩)
        else g j (p.2 ⟨(i : ℕ) / 2, by omega⟩)).det *
        (Matrix.of fun r s : Fin N ↦ S (p.1 r) (p.2 s)).det) = _ from
      funext (det_interleaved_mul_det_S_eq f g S),
    integral_finsetSum _ fun π _ ↦ integrable_finsetSum _ fun τ _ ↦
      integrable_perm_pair_term hInt π τ]
  let K : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ := Matrix.of fun i j ↦
    ∫ q : α × β, f i q.1 * S q.1 q.2 * g j q.2 ∂(μ.prod ν)
  have hterm (π : Equiv.Perm (Fin N)) (τ : Equiv.Perm (Fin (2 * N))) :
      ∫ p : (Fin N → α) × (Fin N → β),
          (Equiv.Perm.sign τ : ℝ) *
            ∏ r : Fin N, f (τ ⟨2 * r.1, by omega⟩) (p.1 r) *
              S (p.1 r) (p.2 (π r)) * g (τ ⟨2 * r.1 + 1, by omega⟩) (p.2 (π r))
          ∂((Measure.pi fun _ : Fin N ↦ μ).prod (Measure.pi fun _ : Fin N ↦ ν)) =
        (Equiv.Perm.sign τ : ℝ) *
          ∏ r : Fin N, K (τ ⟨2 * r.1, by omega⟩) (τ ⟨2 * r.1 + 1, by omega⟩) := by
    let F : Fin N → α × β → ℝ := fun r q ↦
      f (τ ⟨2 * r.1, by omega⟩) q.1 * S q.1 q.2 * g (τ ⟨2 * r.1 + 1, by omega⟩) q.2
    let hfun : (Fin N → α) × (Fin N → β) → ℝ := fun p ↦ ∏ r : Fin N,
      f (τ ⟨2 * r.1, by omega⟩) (p.1 r) * S (p.1 r) (p.2 (π r)) *
        g (τ ⟨2 * r.1 + 1, by omega⟩) (p.2 (π r))
    rw [integral_const_mul,
      ← (measurePreserving_swapPairProdPermMeasEquiv μ ν π).integral_comp' hfun]
    have hcomp : (fun z : Fin N → α × β ↦ hfun (swapPairProdPermMeasEquiv π z)) =
        fun z : Fin N → α × β ↦ ∏ r : Fin N, F r (z r) := by
      funext z; dsimp only [hfun, F]; refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [swapPairProdPermMeasEquiv_snd]; rfl
    rw [hcomp, MeasureTheory.integral_fintype_prod_eq_prod F]; rfl
  have hπ (π : Equiv.Perm (Fin N)) :
      ∫ p : (Fin N → α) × (Fin N → β),
          ∑ τ : Equiv.Perm (Fin (2 * N)), (Equiv.Perm.sign τ : ℝ) *
            ∏ r : Fin N, f (τ ⟨2 * r.1, by omega⟩) (p.1 r) *
              S (p.1 r) (p.2 (π r)) * g (τ ⟨2 * r.1 + 1, by omega⟩) (p.2 (π r))
          ∂((Measure.pi fun _ : Fin N ↦ μ).prod (Measure.pi fun _ : Fin N ↦ ν)) =
        (N.factorial : ℝ) * (isAlternating_deBruijnPairIntegralGram μ ν f g S).pfaffian := by
    rw [integral_finsetSum _ fun τ _ ↦ integrable_perm_pair_term hInt π τ]
    simp_rw [hterm]; rw [sum_perm_prod_pair_eq_factorial_mul_pfaffian K]; congr 1
    refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun i j ↦ ?_
    have hsub : (K - Kᵀ) i j = K i j - K j i := rfl
    rw [hsub]; dsimp only [K]; simp only [Matrix.of_apply, Fin.cast_refl, id_eq]
    have hji : Integrable (fun q : α × β ↦ g i q.2 * S q.1 q.2 * f j q.1) (μ.prod ν) :=
      (hInt j i).congr (Filter.Eventually.of_forall fun q ↦ by dsimp only; ring)
    have hji_eq : (∫ q : α × β, f j q.1 * S q.1 q.2 * g i q.2 ∂(μ.prod ν)) =
        ∫ q : α × β, g i q.2 * S q.1 q.2 * f j q.1 ∂(μ.prod ν) :=
      integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by dsimp only; ring)
    rw [hji_eq, ← integral_sub (hInt i j) hji]
  simp_rw [hπ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, ← sq]

/-- **Paired zero-diagonal (`A = B = 0`) de Bruijn integration identity**:
`(N!)⁻¹ ^ 2 * ∫ det[interleaved f(x), g(y)] * det[S(x_r, y_s)] ∂(μ^N × ν^N) = Pf(Pair)`. -/
theorem deBruijn_paired_zero_diag_eq_pfaffian_measure {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    {N : ℕ} {f : Fin (2 * N) → α → ℝ} {g : Fin (2 * N) → β → ℝ} {S : α → β → ℝ}
    (hInt : ∀ i j, Integrable (fun p : α × β ↦ f i p.1 * S p.1 p.2 * g j p.2) (μ.prod ν)) :
    ((N.factorial : ℝ)⁻¹) ^ 2 *
        ∫ p : (Fin N → α) × (Fin N → β),
          (Matrix.of fun i j : Fin (2 * N) ↦
            if (i : ℕ) % 2 = 0 then f j (p.1 ⟨(i : ℕ) / 2, by omega⟩)
            else g j (p.2 ⟨(i : ℕ) / 2, by omega⟩)).det *
            (Matrix.of fun r s : Fin N ↦ S (p.1 r) (p.2 s)).det
          ∂((Measure.pi fun _ : Fin N ↦ μ).prod (Measure.pi fun _ : Fin N ↦ ν)) =
      (isAlternating_deBruijnPairIntegralGram μ ν f g S).pfaffian := by
  rw [integral_det_pair_mul_det_measure hInt, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)), one_pow, one_mul]

/-- **Stacked paired zero-diagonal (`A = B = 0`) de Bruijn integration identity**: same setting as
`deBruijn_paired_zero_diag_eq_pfaffian_measure` with stacked `2N × 2N` feature rows
(`f(x)` on rows `0, …, N - 1` and `g(y)` on rows `N, …, 2N - 1`), introducing the interleave sign
`(-1) ^ (N * (N - 1) / 2)`. -/
theorem deBruijn_paired_stacked_eq_pfaffian_measure {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    {N : ℕ} {f : Fin (2 * N) → α → ℝ} {g : Fin (2 * N) → β → ℝ} {S : α → β → ℝ}
    (hInt : ∀ i j, Integrable (fun p : α × β ↦ f i p.1 * S p.1 p.2 * g j p.2) (μ.prod ν)) :
    ((N.factorial : ℝ)⁻¹) ^ 2 *
        ∫ p : (Fin N → α) × (Fin N → β),
          (Matrix.of fun i j : Fin (2 * N) ↦
            if hi : (i : ℕ) < N then f j (p.1 ⟨(i : ℕ), hi⟩)
            else g j (p.2 ⟨(i : ℕ) - N, by omega⟩)).det *
            (Matrix.of fun r s : Fin N ↦ S (p.1 r) (p.2 s)).det
          ∂((Measure.pi fun _ : Fin N ↦ μ).prod (Measure.pi fun _ : Fin N ↦ ν)) =
      (-1 : ℝ) ^ (N * (N - 1) / 2) *
        (isAlternating_deBruijnPairIntegralGram μ ν f g S).pfaffian := by
  have hfun :
      (fun p : (Fin N → α) × (Fin N → β) ↦
        (Matrix.of fun i j : Fin (2 * N) ↦
          if hi : (i : ℕ) < N then f j (p.1 ⟨(i : ℕ), hi⟩)
          else g j (p.2 ⟨(i : ℕ) - N, by omega⟩)).det *
          (Matrix.of fun r s : Fin N ↦ S (p.1 r) (p.2 s)).det) =
      fun p : (Fin N → α) × (Fin N → β) ↦
        (-1 : ℝ) ^ (N * (N - 1) / 2) *
          ((Matrix.of fun i j : Fin (2 * N) ↦
            if (i : ℕ) % 2 = 0 then f j (p.1 ⟨(i : ℕ) / 2, by omega⟩)
            else g j (p.2 ⟨(i : ℕ) / 2, by omega⟩)).det *
            (Matrix.of fun r s : Fin N ↦ S (p.1 r) (p.2 s)).det) :=
    funext fun p ↦ by rw [det_stacked_eq_sign_mul_interleaved]; ring
  rw [hfun, integral_const_mul, mul_left_comm, deBruijn_paired_zero_diag_eq_pfaffian_measure hInt]

end PairedMeasureDeBruijn

end ProbabilityTheory

end

end
