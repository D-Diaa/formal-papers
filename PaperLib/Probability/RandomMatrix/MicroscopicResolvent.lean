/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.SymmetricEntryLaw
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.SingularValues

import PaperLib.Probability.Concentration.HansonWright.Decoupling
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-!
# Microscopic Resolvent Stability, Schur Interlacing, and Fiber Concentration

Deterministic and single-row fiber-concentration tools for microscopic random matrix analysis:

1. **Symmetric singular-value and eigenvalue counting**:
   `Matrix.IsSymm.card_eigenvalues₀_abs_lt_eq_card_singularValues_lt`,
   `Matrix.singularValues_sub_lt_iff_le_card`, and Cauchy interlacing
   `Matrix.IsSymm.card_singularValues_lt_le_succAbove_add_one`.
2. **Deterministic resolvent identities and Poisson counting**:
   the $M = 8$ Poisson-kernel counting bound `Matrix.IsSymm.im_trace_inv_map_ofReal_sub_I_smul_le`
   and `Fin.succAbove` minor resolvent identities
   `ProbabilityTheory.submatrix_succAbove_resolvent_eq`.
3. **Sub-Gaussian fiber concentration for Schur complements**:
   `ProbabilityTheory.IndepFun.measureReal_inter_le`,
   `ProbabilityTheory.HasColEntryLaw.measureReal_schurQuad_sub_minorTrace_gt_le`, and
   `ProbabilityTheory.HasColEntryLaw.measureReal_schurDiag_gt_le`.

## Main declarations

* `Matrix.IsSymm.card_eigenvalues₀_abs_lt_eq_card_singularValues_lt`,
  `Matrix.singularValues_sub_lt_iff_le_card`,
  `Matrix.IsSymm.card_singularValues_lt_le_succAbove_add_one`.
* `Matrix.IsSymm.im_trace_inv_map_ofReal_sub_I_smul_le`,
  `ProbabilityTheory.submatrix_succAbove_resolvent_eq`.
* `ProbabilityTheory.IndepFun.measureReal_inter_le`,
  `ProbabilityTheory.HasColEntryLaw.measureReal_schurQuad_sub_minorTrace_gt_le`,
  `ProbabilityTheory.HasColEntryLaw.measureReal_schurDiag_gt_le`.
-/

public section
noncomputable section

open PaperLib.ProbabilityTheory
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix NNReal Matrix.Norms.L2Operator

/-! ### 1. Symmetric eigenvalue-count and singular-value equivalences -/

namespace Matrix

private def permMat {n : ℕ} (e : Fin n ≃ Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b ↦ if a = e b then 1 else 0

private lemma permMat_mem_unitaryGroup {n : ℕ} (e : Fin n ≃ Fin n) :
    permMat e ∈ Matrix.unitaryGroup (Fin n) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff]; ext a b
  simp only [permMat, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm b)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one]
  · intro k _ hk; simp [show b ≠ e k from fun h ↦ hk (e.symm_apply_eq.mpr h).symm]
  · intro hb; exact absurd (Finset.mem_univ _) hb

private lemma permMat_conj_diagonal {n : ℕ} (e : Fin n ≃ Fin n) (f : Fin n → ℝ) :
    permMat e * Matrix.diagonal (fun j ↦ f (e j)) * star (permMat e) = Matrix.diagonal f := by
  ext a b
  rw [show permMat e * Matrix.diagonal (fun j ↦ f (e j)) =
      Matrix.of fun i k ↦ permMat e i k * f (e k) by ext i k; simp [Matrix.mul_diagonal]]
  simp only [permMat, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (e.symm b)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one]; by_cases hab : a = b <;> simp [hab]
  · intro k _ hk; simp [show b ≠ e k from fun h ↦ hk (e.symm_apply_eq.mpr h).symm]
  · intro hb; exact absurd (Finset.mem_univ _) hb

/-- **Symmetric eigenvalue-count and singular-value count identity**: for a real symmetric
$n \times n$ matrix $A$ and any $t \in \mathbb{R}$, the number of sorted eigenvalues with
$|\lambda_i(A)| < t$ equals the number of singular values $\sigma_i(A) < t$. -/
theorem IsSymm.card_eigenvalues₀_abs_lt_eq_card_singularValues_lt {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (t : ℝ) :
    (Finset.filter (fun i : Fin (Fintype.card (Fin n)) ↦
        |(Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues₀ i| < t) Finset.univ).card =
      (Finset.filter (fun i : Fin n ↦ A.toEuclideanLin.singularValues i < t) Finset.univ).card := by
  let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let perm : Fin n ≃ Fin n := Tuple.sort (fun j : Fin n ↦ -|hH.eigenvalues j|)
  let d : Fin n → ℝ := fun i ↦ |hH.eigenvalues (perm i)|
  have hd_anti : Antitone d := fun i₁ i₂ hij ↦ by
    have hm := Tuple.monotone_sort (fun j : Fin n ↦ -|hH.eigenvalues j|) hij
    dsimp only [Function.comp_def] at hm; dsimp only [d]; linarith
  let sgn : Fin n → ℝ := fun j ↦ if 0 ≤ hH.eigenvalues j then 1 else -1
  have hsgn_mul (j : Fin n) : sgn j * |hH.eigenvalues j| = hH.eigenvalues j := by
    dsimp only [sgn]; split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.mp h)]; ring
  let S : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal sgn
  have hS_mem : S ∈ Matrix.unitaryGroup (Fin n) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext a b
    by_cases hab : a = b
    · subst hab
      simp only [S, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        star_trivial, Matrix.diagonal_apply, Matrix.one_apply_eq]
      rw [Finset.sum_eq_single a (fun k _ hk ↦ by simp [hk.symm])
        (fun ha ↦ absurd (Finset.mem_univ a) ha)]
      simp only [↓reduceIte]; dsimp only [sgn]; split_ifs <;> norm_num
    · simp only [S, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        star_trivial, Matrix.diagonal_apply, Matrix.one_apply_ne hab]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hka : a = k <;> [subst hka; skip] <;> simp [*]
  let Pperm : Matrix.unitaryGroup (Fin n) ℝ := ⟨permMat perm, permMat_mem_unitaryGroup perm⟩
  let U₁ : Matrix.unitaryGroup (Fin n) ℝ := hH.eigenvectorUnitary * ⟨S, hS_mem⟩ * Pperm
  let V₁ : Matrix.unitaryGroup (Fin n) ℝ := star Pperm * star hH.eigenvectorUnitary
  have hP_diag : (Pperm : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal d *
      star (Pperm : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun j ↦ |hH.eigenvalues j|) :=
    permMat_conj_diagonal perm (fun j ↦ |hH.eigenvalues j|)
  have hA_eq : A = (U₁ : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal d *
      (V₁ : Matrix (Fin n) (Fin n) ℝ) := by
    have hspec := hH.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] at hspec
    change A = (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal hH.eigenvalues * star (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
      at hspec
    have hSd : S * Matrix.diagonal (fun j ↦ |hH.eigenvalues j|) = Matrix.diagonal hH.eigenvalues :=
      by simp only [S, Matrix.diagonal_mul_diagonal]; congr 1; ext j; exact hsgn_mul j
    rw [← hSd, ← hP_diag] at hspec
    exact hspec.trans (by
      dsimp only [U₁, V₁]; simp only [Submonoid.coe_mul, Unitary.coe_star, mul_assoc])
  have hsv_eq (i : Fin n) : A.toEuclideanLin.singularValues i = d i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary A d
        (fun j ↦ abs_nonneg _) hd_anti U₁ V₁ hA_eq i
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    perm.trans (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  symm
  refine Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun j hj ↦ ⟨e.symm j, ?_, e.apply_symm_apply j⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; rw [hsv_eq i] at hi
    simpa only [d, e, Equiv.trans_apply, Matrix.IsHermitian.eigenvalues, Function.comp_apply]
      using hi
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; rw [hsv_eq]
    simpa only [d, e, Matrix.IsHermitian.eigenvalues, Function.comp_apply, Equiv.symm_trans_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.symm_apply_apply] using hj

private lemma card_filter_val_ge (n c : ℕ) :
    (Finset.filter (fun i : Fin n ↦ c ≤ i.val) Finset.univ).card = n - c := by
  rw [show (Finset.filter (fun i : Fin n ↦ c ≤ i.val) Finset.univ).card =
      (Finset.Ico c n).card from Finset.card_bij (fun i _ ↦ i.val)
    (fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun j hj ↦ ⟨⟨j, (Finset.mem_Ico.mp hj).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hj).1⟩, rfl⟩),
    Nat.card_Ico]

/-- Order-statistic equivalence for decreasing singular values: for $1 \le k \le n$,
$\sigma_{n - k}(A) < t$ if and only if at least $k$ singular values of $A$ are strictly below $t$.
-/
theorem singularValues_sub_lt_iff_le_card {m n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (t : ℝ) :
    A.toEuclideanLin.singularValues (n - k) < t ↔
      k ≤ (Finset.filter (fun i : Fin n ↦ A.toEuclideanLin.singularValues i < t)
        Finset.univ).card := by
  constructor
  · intro hlt
    have hsub : Finset.filter (fun i : Fin n ↦ n - k ≤ i.val) Finset.univ ⊆
        Finset.filter (fun i : Fin n ↦ A.toEuclideanLin.singularValues i < t) Finset.univ :=
      fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (A.toEuclideanLin.singularValues_antitone (Finset.mem_filter.mp hi).2).trans_lt hlt⟩
    have hc := card_filter_val_ge n (n - k)
    exact (by omega : k ≤ n - (n - k)).trans (hc ▸ Finset.card_le_card hsub)
  · intro hcard; by_contra hge; push Not at hge
    have hsub : Finset.filter (fun i : Fin n ↦ A.toEuclideanLin.singularValues i < t) Finset.univ ⊆
        Finset.filter (fun i : Fin n ↦ n - k + 1 ≤ i.val) Finset.univ := fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hle; exact (not_lt_of_ge (hge.trans
        (A.toEuclideanLin.singularValues_antitone (by omega : i.val ≤ n - k)))) hi
    have hle_k := (Finset.card_le_card hsub).trans_eq (card_filter_val_ge n (n - k + 1))
    omega

/-- **Cauchy singular-value interlacing along `Fin.succAbove`**: deleting row and column $k$ of a
real symmetric matrix can decrease the count of singular values below $t$ by at most $1$. -/
theorem IsSymm.card_singularValues_lt_le_succAbove_add_one {d : ℕ}
    {H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hH : H.IsSymm) (k : Fin (d + 1)) (t : ℝ) :
    (Finset.filter (fun i : Fin (d + 1) ↦ H.toEuclideanLin.singularValues i < t)
        Finset.univ).card ≤
      (Finset.filter (fun j : Fin d ↦
        (H.submatrix k.succAbove k.succAbove).toEuclideanLin.singularValues j < t)
        Finset.univ).card + 1 := by
  rcases eq_or_ne d 0 with rfl | hd
  · exact (Finset.card_le_univ _).trans (by simp)
  · let hHH : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hH
    have hsubSymm : (H.submatrix k.succAbove k.succAbove).IsSymm := hH.submatrix _
    rw [← hH.card_eigenvalues₀_abs_lt_eq_card_singularValues_lt t,
      ← hsubSymm.card_eigenvalues₀_abs_lt_eq_card_singularValues_lt t]
    set S := Finset.filter (fun i ↦ |hHH.eigenvalues₀ i| < t) Finset.univ
    set T := Finset.filter (fun j ↦ |(hHH.submatrix k.succAboveEmb).eigenvalues₀ j| < t) Finset.univ
    change S.card ≤ T.card + 1
    rcases S.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Finset.card_empty]; omega
    · let i₀ := S.min' hne
      rw [← Finset.card_erase_add_one (S.min'_mem hne)]
      refine Nat.add_le_add_right ?_ 1
      let f : Fin (Fintype.card (Fin (d + 1))) → Fin (Fintype.card (Fin d)) := fun i ↦
        ⟨i.val - 1, by
          have := i.isLt; have := Fintype.card_fin d; have := Fintype.card_fin (d + 1); omega⟩
      refine Finset.card_le_card_of_injOn f (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ hfeq ↦ ?_)
      · have hi₀_lt : i₀ < i := lt_of_le_of_ne (S.min'_le i (Finset.mem_erase.mp hi).2)
          (Finset.mem_erase.mp hi).1.symm
        have hhi_abs := abs_lt.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
        have hhi₀_abs := abs_lt.mp (Finset.mem_filter.mp (S.min'_mem hne)).2
        have hup := hHH.eigenvalues₀_submatrix_le k.succAboveEmb (f i)
        have hlo := hHH.eigenvalues₀_le_eigenvalues₀_submatrix k.succAboveEmb (f i)
        have hcast_hi : (Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_embedding k.succAboveEmb))
            ((f i).addNat (Fintype.card (Fin (d + 1)) - Fintype.card (Fin d)))) = i := by
          ext; simp only [f, Fintype.card_fin, Fin.val_cast, Fin.val_addNat]
          have : i₀.val < i.val := hi₀_lt; omega
        rw [hcast_hi] at hlo
        have hle_i₀ : i₀ ≤ Fin.castLE (Fintype.card_le_of_embedding k.succAboveEmb) (f i) := by
          change i₀.val ≤ i.val - 1; have : i₀.val < i.val := hi₀_lt; omega
        have hanti := hHH.eigenvalues₀_antitone hle_i₀
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, abs_lt.mpr ⟨by linarith, by linarith⟩⟩)
      · have h1 : i₀ < i₁ := lt_of_le_of_ne (S.min'_le i₁ (Finset.mem_erase.mp hi₁).2)
          (Finset.mem_erase.mp hi₁).1.symm
        have h2 : i₀ < i₂ := lt_of_le_of_ne (S.min'_le i₂ (Finset.mem_erase.mp hi₂).2)
          (Finset.mem_erase.mp hi₂).1.symm
        have hv : i₁.val - 1 = i₂.val - 1 := Fin.mk.inj hfeq
        have h1v : i₀.val < i₁.val := h1; have h2v : i₀.val < i₂.val := h2
        exact Fin.ext (by omega)

end Matrix

/-! ### 2. Deterministic resolvent stability, Stieltjes doubling, and Poisson bounds -/

namespace ProbabilityTheory

section DeterministicResolvent

open Complex MeasureTheory TauCeti.Probability

private lemma map_ofReal_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext a b; simp [Matrix.mul_apply]

private def unitaryConjDiag {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℝ) (g : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal g * star (U : Matrix (Fin d) (Fin d) ℝ)

private lemma unitaryConjDiag_isSymm {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℝ) (g : Fin d → ℝ) :
    (unitaryConjDiag U g).IsSymm := by
  rw [← Matrix.isHermitian_iff_isSymm, Matrix.IsHermitian]; dsimp only [unitaryConjDiag]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← Matrix.star_eq_conjTranspose,
    star_star, Matrix.diagonal_conjTranspose, star_trivial, Matrix.star_eq_conjTranspose, mul_assoc]

private lemma unitaryConjDiag_trace {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℝ) (g : Fin d → ℝ) :
    (unitaryConjDiag U g).trace = ∑ a : Fin d, g a := by
  dsimp only [unitaryConjDiag]
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self U, one_mul, Matrix.trace_diagonal]

private lemma unitaryConjDiag_sum_sq {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℝ) (g : Fin d → ℝ) :
    ∑ a : Fin d, ∑ b : Fin d, (unitaryConjDiag U g a b) ^ 2 = ∑ a : Fin d, g a ^ 2 := by
  set M := unitaryConjDiag U g
  have htr1 : ∑ a : Fin d, ∑ b : Fin d, M a b ^ 2 = (M * M).trace := by
    calc ∑ a : Fin d, ∑ b : Fin d, M a b ^ 2
        = ∑ a : Fin d, ∑ b : Fin d, Mᵀ b a * M a b :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            rw [Matrix.transpose_apply, sq]
      _ = (Mᵀ * M).trace := by
          rw [Finset.sum_comm]; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      _ = (M * M).trace := by rw [show Mᵀ = M from unitaryConjDiag_isSymm U g]
  have hM2 : M * M = unitaryConjDiag U (fun a ↦ g a ^ 2) := by
    dsimp only [M, unitaryConjDiag]
    calc (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal g * star (U : Matrix (Fin d) (Fin d) ℝ) *
            ((U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal g *
              star (U : Matrix (Fin d) (Fin d) ℝ))
        = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal g *
            (star (U : Matrix (Fin d) (Fin d) ℝ) * (U : Matrix (Fin d) (Fin d) ℝ)) *
            Matrix.diagonal g * star (U : Matrix (Fin d) (Fin d) ℝ) := by simp only [mul_assoc]
      _ = (U : Matrix (Fin d) (Fin d) ℝ) * (Matrix.diagonal g * Matrix.diagonal g) *
            star (U : Matrix (Fin d) (Fin d) ℝ) := by
              rw [Unitary.coe_star_mul_self U, mul_one]; simp only [mul_assoc]
      _ = unitaryConjDiag U (fun a ↦ g a ^ 2) := by
            dsimp only [unitaryConjDiag]; rw [Matrix.diagonal_mul_diagonal]
            rw [show (fun i ↦ g i * g i) = fun a ↦ g a ^ 2 from funext fun a ↦ (sq (g a)).symm]
  rw [htr1, hM2, unitaryConjDiag_trace]

private lemma unitaryConjDiag_opNorm_le {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℝ) (g : Fin d → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hg : ∀ a : Fin d, |g a| ≤ C) : ‖unitaryConjDiag U g‖ ≤ C := by
  dsimp only [unitaryConjDiag]
  rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg hC).mpr fun a ↦ by simpa [Real.norm_eq_abs] using hg a

private lemma unitaryConjDiag_quad {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℝ) (g : Fin d → ℝ)
    (v : Fin d → ℝ) :
    ∑ a : Fin d, ∑ b : Fin d, unitaryConjDiag U g a b * v a * v b =
      ∑ k : Fin d, g k * (∑ a : Fin d, (U : Matrix (Fin d) (Fin d) ℝ) a k * v a) ^ 2 := by
  have hentry (a b : Fin d) : unitaryConjDiag U g a b =
      ∑ k : Fin d, (U : Matrix (Fin d) (Fin d) ℝ) a k * g k *
        (U : Matrix (Fin d) (Fin d) ℝ) b k := by
    dsimp only [unitaryConjDiag]
    rw [show (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal g =
        Matrix.of fun i k ↦ (U : Matrix (Fin d) (Fin d) ℝ) i k * g k by
        ext i k; simp [Matrix.mul_diagonal], Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  calc ∑ a : Fin d, ∑ b : Fin d, unitaryConjDiag U g a b * v a * v b
      = ∑ a : Fin d, ∑ b : Fin d, ∑ k : Fin d,
          g k * ((U : Matrix (Fin d) (Fin d) ℝ) a k * v a) *
            ((U : Matrix (Fin d) (Fin d) ℝ) b k * v b) :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
          rw [hentry a b, Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ k : Fin d, ∑ a : Fin d, ∑ b : Fin d,
          g k * ((U : Matrix (Fin d) (Fin d) ℝ) a k * v a) *
            ((U : Matrix (Fin d) (Fin d) ℝ) b k * v b) :=
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    _ = ∑ k : Fin d, g k * (∑ a : Fin d, (U : Matrix (Fin d) (Fin d) ℝ) a k * v a) ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [sq, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring

private def symmResRe {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm) (η : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  let hH : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
  unitaryConjDiag hH.eigenvectorUnitary (fun a ↦ hH.eigenvalues a / (hH.eigenvalues a ^ 2 + η ^ 2))

private def symmResIm {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm) (η : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  let hH : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
  unitaryConjDiag hH.eigenvectorUnitary (fun a ↦ η / (hH.eigenvalues a ^ 2 + η ^ 2))

private def symmLowProj {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm) (s : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  let hH : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
  unitaryConjDiag hH.eigenvectorUnitary (fun a ↦ if |hH.eigenvalues a| < s then 1 else 0)

private lemma inv_map_ofReal_sub_I_smul_eq {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.IsSymm) {η : ℝ} (hη : 0 < η) :
    ((B.map Complex.ofReal) - (((η : ℂ) * Complex.I) • (1 : Matrix (Fin d) (Fin d) ℂ)))⁻¹ =
      (symmResRe hB η).map Complex.ofReal + Complex.I • (symmResIm hB η).map Complex.ofReal := by
  let hH : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
  let U : Matrix (Fin d) (Fin d) ℝ := hH.eigenvectorUnitary
  let Uℂ : Matrix (Fin d) (Fin d) ℂ := U.map Complex.ofReal
  let Utℂ : Matrix (Fin d) (Fin d) ℂ := (star U).map Complex.ofReal
  have hU_Ut : Uℂ * Utℂ = 1 := by
    dsimp only [Uℂ, Utℂ]; rw [← map_ofReal_mul, show U * star U = 1 from
      Unitary.coe_mul_star_self hH.eigenvectorUnitary]
    ext a b; by_cases hab : a = b <;> simp [hab, Matrix.one_apply]
  have hUt_U : Utℂ * Uℂ = 1 := by
    dsimp only [Uℂ, Utℂ]; rw [← map_ofReal_mul, show star U * U = 1 from
      Unitary.coe_star_mul_self hH.eigenvectorUnitary]
    ext a b; by_cases hab : a = b <;> simp [hab, Matrix.one_apply]
  have hmap (g : Fin d → ℝ) : (unitaryConjDiag hH.eigenvectorUnitary g).map Complex.ofReal =
      Uℂ * Matrix.diagonal (fun a ↦ (g a : ℂ)) * Utℂ := by
    dsimp only [unitaryConjDiag, Uℂ, Utℂ, U]; rw [map_ofReal_mul, map_ofReal_mul]
    congr 2; ext a b; by_cases hab : a = b <;> simp [hab]
  have hB_eq : B.map Complex.ofReal =
      Uℂ * Matrix.diagonal (fun a ↦ (hH.eigenvalues a : ℂ)) * Utℂ := by
    have hspec := hH.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] at hspec
    change B = unitaryConjDiag hH.eigenvectorUnitary hH.eigenvalues at hspec
    exact (congrArg (Matrix.map · Complex.ofReal) hspec).trans (hmap hH.eigenvalues)
  let D₁ : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal fun a ↦ (hH.eigenvalues a : ℂ) - (η : ℂ) * Complex.I
  let D₂ : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun a ↦
    ((hH.eigenvalues a / (hH.eigenvalues a ^ 2 + η ^ 2) : ℝ) : ℂ) +
      Complex.I * ((η / (hH.eigenvalues a ^ 2 + η ^ 2) : ℝ) : ℂ)
  have hU_diag (f : Fin d → ℂ) (a b : Fin d) :
      (Uℂ * Matrix.diagonal f * Utℂ) a b = ∑ k : Fin d, Uℂ a k * f k * Utℂ k b := by
    rw [show Uℂ * Matrix.diagonal f = Matrix.of fun i k ↦ Uℂ i k * f k by
      ext i k; simp [Matrix.mul_diagonal], Matrix.mul_apply]; rfl
  have hL : (B.map Complex.ofReal) - (((η : ℂ) * Complex.I) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      Uℂ * D₁ * Utℂ := by
    conv_lhs => rw [hB_eq, show (1 : Matrix (Fin d) (Fin d) ℂ) = Uℂ * Matrix.diagonal (fun _ ↦ 1) *
      Utℂ by rw [Matrix.diagonal_one, mul_one, hU_Ut]]
    ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hU_diag, D₁,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hR : (symmResRe hB η).map Complex.ofReal + Complex.I • (symmResIm hB η).map Complex.ofReal =
      Uℂ * D₂ * Utℂ := by
    dsimp only [symmResRe, symmResIm]; rw [hmap, hmap]; ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hU_diag, D₂, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine Matrix.inv_eq_right_inv ?_; rw [hL, hR]
  have hD : D₁ * D₂ = 1 := by
    dsimp only [D₁, D₂]; rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one using 2
    ext a; have hpos : 0 < hH.eigenvalues a ^ 2 + η ^ 2 := by positivity
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.one_re, Complex.one_im] <;> field_simp [hpos.ne'] <;> ring
  calc Uℂ * D₁ * Utℂ * (Uℂ * D₂ * Utℂ)
      = Uℂ * D₁ * (Utℂ * Uℂ) * D₂ * Utℂ := by simp only [mul_assoc]
    _ = Uℂ * (D₁ * D₂) * Utℂ := by rw [hUt_U, mul_one]; simp only [mul_assoc]
    _ = 1 := by rw [hD, mul_one, hU_Ut]

private lemma trace_inv_map_ofReal_sub_I_smul {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.IsSymm) {η : ℝ} (hη : 0 < η) :
    (((B.map Complex.ofReal) - (((η : ℂ) * Complex.I) • (1 : Matrix (Fin d) (Fin d) ℂ)))⁻¹).trace =
      ((symmResRe hB η).trace : ℂ) + Complex.I * ((symmResIm hB η).trace : ℂ) := by
  rw [inv_map_ofReal_sub_I_smul_eq hB hη]
  simp [Matrix.trace, Matrix.diag, Finset.sum_add_distrib, Finset.mul_sum]

private lemma dotProduct_inv_map_ofReal_sub_I_smul {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.IsSymm) {η : ℝ} (hη : 0 < η) (v : Fin d → ℝ) :
    star (fun j ↦ (v j : ℂ)) ⬝ᵥ
        ((((B.map Complex.ofReal) - (((η : ℂ) * Complex.I) • (1 : Matrix (Fin d) (Fin d) ℂ)))⁻¹) *ᵥ
          fun j ↦ (v j : ℂ)) =
      ((∑ a : Fin d, ∑ b : Fin d, symmResRe hB η a b * v a * v b : ℝ) : ℂ) +
        Complex.I * ((∑ a : Fin d, ∑ b : Fin d, symmResIm hB η a b * v a * v b : ℝ) : ℂ) := by
  rw [inv_map_ofReal_sub_I_smul_eq hB hη]
  simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
    Pi.star_apply, Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
  push_cast; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma symmRes_bounds {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm)
    {η : ℝ} (hη : 0 < η) :
    ‖symmResRe hB η‖ ≤ η⁻¹ ∧ ‖symmResIm hB η‖ ≤ η⁻¹ ∧
      (∑ a : Fin d, ∑ b : Fin d, (symmResRe hB η a b) ^ 2) ≤ (symmResIm hB η).trace / η ∧
      (∑ a : Fin d, ∑ b : Fin d, (symmResIm hB η a b) ^ 2) ≤ (symmResIm hB η).trace / η ∧
      0 ≤ (symmResIm hB η).trace := by
  let hH : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
  have h1 : ‖symmResRe hB η‖ ≤ η⁻¹ := unitaryConjDiag_opNorm_le _ _ (inv_nonneg.mpr hη.le) fun a ↦
    by rw [abs_div, abs_of_pos (by positivity : 0 < hH.eigenvalues a ^ 2 + η ^ 2), inv_eq_one_div,
         div_le_div_iff₀ (by positivity) hη]
       nlinarith [sq_nonneg (|hH.eigenvalues a| - η), sq_abs (hH.eigenvalues a)]
  have h2 : ‖symmResIm hB η‖ ≤ η⁻¹ := unitaryConjDiag_opNorm_le _ _ (inv_nonneg.mpr hη.le) fun a ↦
    by rw [abs_of_pos (by positivity), inv_eq_one_div, div_le_div_iff₀ (by positivity) hη]
       nlinarith [sq_nonneg (hH.eigenvalues a)]
  have htr : (symmResIm hB η).trace = ∑ a : Fin d, η / (hH.eigenvalues a ^ 2 + η ^ 2) :=
    unitaryConjDiag_trace _ _
  have h3 : (∑ a : Fin d, ∑ b : Fin d, (symmResRe hB η a b) ^ 2) ≤ (symmResIm hB η).trace / η := by
    rw [htr, symmResRe, unitaryConjDiag_sum_sq, Finset.sum_div]; refine Finset.sum_le_sum fun a _ ↦
      ?_
    have hd : 0 < hH.eigenvalues a ^ 2 + η ^ 2 := by positivity
    rw [div_pow, div_div, show η / ((hH.eigenvalues a ^ 2 + η ^ 2) * η) =
      1 / (hH.eigenvalues a ^ 2 + η ^ 2) by field_simp [hη.ne', hd.ne'],
      div_le_div_iff₀ (pow_pos hd 2) hd]; nlinarith [sq_nonneg (hH.eigenvalues a)]
  have h4 : (∑ a : Fin d, ∑ b : Fin d, (symmResIm hB η a b) ^ 2) ≤ (symmResIm hB η).trace / η := by
    rw [htr, symmResIm, unitaryConjDiag_sum_sq, Finset.sum_div]; refine Finset.sum_le_sum fun a _ ↦
      ?_
    have hd : 0 < hH.eigenvalues a ^ 2 + η ^ 2 := by positivity
    rw [div_pow, div_div, show η / ((hH.eigenvalues a ^ 2 + η ^ 2) * η) =
      1 / (hH.eigenvalues a ^ 2 + η ^ 2) by field_simp [hη.ne', hd.ne'],
      div_le_div_iff₀ (pow_pos hd 2) hd]; nlinarith [sq_nonneg (hH.eigenvalues a)]
  exact ⟨h1, h2, h3, h4, htr ▸ Finset.sum_nonneg fun _ _ ↦ by positivity⟩

private lemma symmLowProj_props {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm)
    {η s : ℝ} (hη : 0 < η) (hηs : η ≤ s) :
    (symmLowProj hB s).trace =
      ((Finset.filter (fun i : Fin d ↦ B.toEuclideanLin.singularValues i < s)
        Finset.univ).card : ℝ) ∧
    (∑ a : Fin d, ∑ b : Fin d, (symmLowProj hB s a b) ^ 2) = (symmLowProj hB s).trace ∧
    ‖symmLowProj hB s‖ ≤ 1 ∧
    ∀ v : Fin d → ℝ,
      (η / (2 * s ^ 2)) * (∑ a : Fin d, ∑ b : Fin d, symmLowProj hB s a b * v a * v b) ≤
        ∑ a : Fin d, ∑ b : Fin d, symmResIm hB η a b * v a * v b := by
  let hH : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
  have hs_pos : 0 < s := hη.trans_le hηs
  have htr : (symmLowProj hB s).trace = ((Finset.filter
      (fun i : Fin d ↦ B.toEuclideanLin.singularValues i < s) Finset.univ).card : ℝ) := by
    rw [symmLowProj, unitaryConjDiag_trace, ← hB.card_eigenvalues₀_abs_lt_eq_card_singularValues_lt
      s, show (∑ a : Fin d, if |hH.eigenvalues a| < s then (1 : ℝ) else 0) =
        ((Finset.filter (fun a : Fin d ↦ |hH.eigenvalues a| < s) Finset.univ).card : ℝ) by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]]
    norm_cast
    let e : Fin d ≃ Fin (Fintype.card (Fin d)) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
    refine Finset.card_bij (fun a _ ↦ e a) (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      (fun j hj ↦ ⟨e.symm j, ?_, e.apply_symm_apply j⟩) <;>
    · rw [Finset.mem_filter] at *; exact ⟨Finset.mem_univ _, by simpa [e,
        Matrix.IsHermitian.eigenvalues] using ‹_ ∧ _›.2⟩
  refine ⟨htr, by rw [symmLowProj, unitaryConjDiag_sum_sq, unitaryConjDiag_trace]
                  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> norm_num,
    unitaryConjDiag_opNorm_le _ _ zero_le_one fun _ ↦ by split_ifs <;> norm_num, fun v ↦ ?_⟩
  rw [symmLowProj, symmResIm, unitaryConjDiag_quad, unitaryConjDiag_quad, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_; split_ifs with hlt
  · rw [one_mul]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hlam2 : hH.eigenvalues k ^ 2 < s ^ 2 := by
      rw [← sq_abs]; exact pow_lt_pow_left₀ hlt (abs_nonneg _) two_ne_zero
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_left (by nlinarith : hH.eigenvalues k ^ 2 + η ^ 2 ≤ 2 * s ^ 2) hη.le
  · rw [zero_mul, mul_zero]; positivity

private lemma trace_symmResIm_poisson_eight {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm)
    {η : ℝ} (hη : 0 < η) :
    (symmResIm hB η).trace ≤
      ((Finset.filter (fun i : Fin d ↦ B.toEuclideanLin.singularValues i < 8 * η)
        Finset.univ).card : ℝ) / η + (1 / 4 : ℝ) * (symmResIm hB (8 * η)).trace := by
  let hH : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB
  rw [← (symmLowProj_props hB hη (by linarith : η ≤ 8 * η)).1, symmLowProj, symmResIm, symmResIm,
    unitaryConjDiag_trace, unitaryConjDiag_trace, unitaryConjDiag_trace, Finset.sum_div,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hd1 : 0 < hH.eigenvalues a ^ 2 + η ^ 2 := by positivity
  split_ifs with hlt
  · have h1 : η / (hH.eigenvalues a ^ 2 + η ^ 2) ≤ 1 / η := by
      rw [div_le_div_iff₀ hd1 hη]; nlinarith [sq_nonneg (hH.eigenvalues a)]
    linarith [show 0 ≤ (1 / 4 : ℝ) * (8 * η / (hH.eigenvalues a ^ 2 + (8 * η) ^ 2)) by positivity]
  · rw [zero_div, zero_add, show (1 / 4 : ℝ) * (8 * η / (hH.eigenvalues a ^ 2 + (8 * η) ^ 2)) =
      2 * η / (hH.eigenvalues a ^ 2 + 64 * η ^ 2) by ring, div_le_div_iff₀ hd1 (by positivity)]
    have hsq : 64 * η ^ 2 ≤ hH.eigenvalues a ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) (not_lt.mp hlt) 2; rw [sq_abs] at this; linarith
    exact (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg η] :
      hH.eigenvalues a ^ 2 + 64 * η ^ 2 ≤ 2 * (hH.eigenvalues a ^ 2 + η ^ 2)) hη.le).trans_eq
      (by ring)

/-- **$M = 8$ Poisson-kernel resolvent trace bound**: for any real symmetric matrix $B$ and
$\eta > 0$, $\mathrm{Im} \mathrm{tr}((B - i \eta I)^{-1}) \le
\#\{\sigma_i(B) < 8\eta\} / \eta +
\frac{1}{4}\mathrm{Im} \mathrm{tr}((B - 8 i \eta I)^{-1})$.
-/
theorem _root_.Matrix.IsSymm.im_trace_inv_map_ofReal_sub_I_smul_le {d : ℕ}
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm) {η : ℝ} (hη : 0 < η) :
    ((((B.map Complex.ofReal) -
        (((η : ℂ) * Complex.I) • (1 : Matrix (Fin d) (Fin d) ℂ)))⁻¹).trace).im ≤
      ((Finset.filter (fun i : Fin d ↦ B.toEuclideanLin.singularValues i < 8 * η)
        Finset.univ).card : ℝ) / η +
        (1 / 4 : ℝ) * ((((B.map Complex.ofReal) -
          ((((8 * η : ℝ) : ℂ) * Complex.I) •
            (1 : Matrix (Fin d) (Fin d) ℂ)))⁻¹).trace).im := by
  rw [trace_inv_map_ofReal_sub_I_smul hB hη,
    trace_inv_map_ofReal_sub_I_smul hB (by linarith : 0 < 8 * η)]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add]
  exact trace_symmResIm_poisson_eight hB hη

private def succAboveEquiv {d : ℕ} (k : Fin (d + 1)) : Fin d ≃ {a : Fin (d + 1) // a ≠ k} :=
  Equiv.ofBijective (fun j ↦ ⟨k.succAbove j, Fin.succAbove_ne k j⟩)
    ⟨fun _ _ h ↦ Fin.succAbove_right_injective (Subtype.mk.inj h),
      fun a ↦ (Fin.exists_succAbove_eq a.2).imp fun _ hj ↦ Subtype.ext hj⟩

/-- Reindexing the `Fin.succAbove` minor resolvent trace and Schur quadratic form onto the
subtype `{a // a ≠ k}` used by `TauCeti` leave-one-out identities. -/
theorem submatrix_succAbove_resolvent_eq {d : ℕ} (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) (k : Fin (d + 1)) :
    (((A.submatrix k.succAbove k.succAbove) - z • 1)⁻¹).trace =
      (((A.submatrix (↑) (↑) : Matrix {a // a ≠ k} {a // a ≠ k} ℂ) - z • 1)⁻¹).trace ∧
    star (fun j : Fin d ↦ A (k.succAbove j) k) ⬝ᵥ
        ((((A.submatrix k.succAbove k.succAbove) - z • 1)⁻¹) *ᵥ
          fun j : Fin d ↦ A (k.succAbove j) k) =
      star (fun a : {a // a ≠ k} ↦ A a.1 k) ⬝ᵥ
        ((((A.submatrix (↑) (↑) : Matrix {a // a ≠ k} {a // a ≠ k} ℂ) - z • 1)⁻¹) *ᵥ
          fun a : {a // a ≠ k} ↦ A a.1 k) := by
  let e := succAboveEquiv k
  have he_val (j : Fin d) : (e j).1 = k.succAbove j :=
    congrArg Subtype.val (Equiv.ofBijective_apply _ _ j)
  let M : Matrix {a // a ≠ k} {a // a ≠ k} ℂ :=
    (A.submatrix (↑) (↑) : Matrix {a // a ≠ k} {a // a ≠ k} ℂ) - z • 1
  have hM_unit : IsUnit M :=
    (hA.submatrix ((↑) : {a // a ≠ k} → Fin (d + 1))).isUnit_sub_smul_one_of_im_ne_zero
      (by simpa using hz.ne')
  have hsub_eq : (A.submatrix k.succAbove k.succAbove) - z • 1 = M.submatrix e e := by
    ext i j; simp [M, Matrix.one_apply, e.injective.eq_iff, he_val]
  have hinv_sub : (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := by
    refine Matrix.inv_eq_right_inv ?_; ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv M
      ((Matrix.isUnit_iff_isUnit_det M).mp hM_unit)) (e i)) (e j)
    rw [Matrix.mul_apply, Matrix.one_apply] at hmul
    refine (Equiv.sum_comp e (fun c ↦ M (e i) c * M⁻¹ c (e j))).trans (hmul.trans ?_)
    by_cases hij : i = j <;> simp [hij, e.injective.eq_iff]
  rw [hsub_eq, hinv_sub]
  refine ⟨by simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
             exact Equiv.sum_comp e (fun c ↦ M⁻¹ c c), ?_⟩
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Pi.star_apply, ← he_val]
  calc ∑ j : Fin d, star (A (e j).1 k) * ∑ l : Fin d, M⁻¹ (e j) (e l) * A (e l).1 k
      = ∑ j : Fin d, star (A (e j).1 k) * ∑ b : {a // a ≠ k}, M⁻¹ (e j) b * A b.1 k :=
        Finset.sum_congr rfl fun j _ ↦ by
          congr 1; exact Equiv.sum_comp e (fun b ↦ M⁻¹ (e j) b * A b.1 k)
    _ = ∑ a : {a // a ≠ k}, star (A a.1 k) * ∑ b : {a // a ≠ k}, M⁻¹ a b * A b.1 k :=
        Equiv.sum_comp e (fun a ↦ star (A a.1 k) * ∑ b : {a // a ≠ k}, M⁻¹ a b * A b.1 k)

end DeterministicResolvent

/-! ### 3. Independent fiber conditioning and sub-Gaussian row/projection tails -/

section RowAndProjConcentration

open Complex MeasureTheory TauCeti.Probability

private abbrev complexRes {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (η : ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  (B.map Complex.ofReal) - (((η : ℂ) * Complex.I) • (1 : Matrix (Fin d) (Fin d) ℂ))

private abbrev minorQuad {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (η : ℝ) (v : Fin d → ℝ) : ℂ :=
  star (fun j : Fin d ↦ (v j : ℂ)) ⬝ᵥ (((complexRes B η)⁻¹) *ᵥ fun j : Fin d ↦ (v j : ℂ))

/-- **Fiber conditioning for independent random elements**: if $Y$ and $Z$ are independent under a
probability measure $P$ and every fiber $y \in E_1$ satisfies $P(\{(y, Z) \in E_2\}) \le b$, then
$P(\{Y \in E_1 \land (Y, Z) \in E_2\}) \le b$. -/
theorem IndepFun.measureReal_inter_le {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → α} {Z : Ω → β}
    (hY : Measurable Y) (hZ : Measurable Z) (hind : IndepFun Y Z P)
    {E₁ : Set α} (hE₁ : MeasurableSet E₁) {E₂ : Set (α × β)} (hE₂ : MeasurableSet E₂)
    {b : ℝ} (hb : 0 ≤ b) (hfiber : ∀ y ∈ E₁, P.real {ω | (y, Z ω) ∈ E₂} ≤ b) :
    P.real {ω | Y ω ∈ E₁ ∧ (Y ω, Z ω) ∈ E₂} ≤ b := by
  let S : Set (α × β) := (E₁ ×ˢ Set.univ) ∩ E₂
  have hS : MeasurableSet S := (hE₁.prod MeasurableSet.univ).inter hE₂
  have hPY_prob : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hPZ_prob : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have hmeas_le : P {ω | Y ω ∈ E₁ ∧ (Y ω, Z ω) ∈ E₂} ≤ ENNReal.ofReal b := by
    rw [show {ω | Y ω ∈ E₁ ∧ (Y ω, Z ω) ∈ E₂} = (fun ω ↦ (Y ω, Z ω)) ⁻¹' S by ext; simp [S],
      ← Measure.map_apply (hY.prodMk hZ) hS,
      hind.map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable,
      Measure.prod_apply hS]
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal b) fun y ↦ ?_).trans_eq ?_
    · by_cases hy : y ∈ E₁
      · rw [show Prod.mk y ⁻¹' S = Prod.mk y ⁻¹' E₂ by ext z; simp [S, hy],
          Measure.map_apply hZ (measurable_prodMk_left hE₂),
          ← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal (hfiber y hy)
      · rw [show Prod.mk y ⁻¹' S = ∅ by ext z; simp [S, hy], measure_empty]; simp
    · rw [lintegral_const, measure_univ, mul_one]
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq (ENNReal.toReal_ofReal hb)

/-- **Sub-Gaussian quadratic-form concentration around the resolvent minor trace**: for a fixed real
symmetric matrix $B_{\min}$ with
$n^{-1} \mathrm{Im} \mathrm{tr}((B_{\min} - i\eta I)^{-1}) \le 4$
and an independent sub-Gaussian column $X \sim \mathrm{col}_d(\mu)$ ($\mu \in \Gamma_B$), the
quadratic form $(n^{-1/2} X)^* (B_{\min} - i\eta I)^{-1} (n^{-1/2} X)$ deviates from the normalized
trace by more than $\delta \in (0, 1]$ with probability at most
$4 \exp(-(\delta^2 / (16416 (32 B^2)^2)) n\eta)$. -/
theorem HasColEntryLaw.measureReal_schurQuad_sub_minorTrace_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {d n : ℕ} (hn : 1 ≤ n) {X : Ω → Fin d → ℝ} {μ : Measure ℝ} {P : Measure Ω} {B : ℝ}
    (hX : HasColEntryLaw X μ P) (hμ : IsSubgaussianUnitVar id μ B)
    {B_min : Matrix (Fin d) (Fin d) ℝ} (hB_symm : B_min.IsSymm)
    {η δ : ℝ} (hη : 0 < η) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (him_le : ((n : ℝ)⁻¹) * ((((B_min.map Complex.ofReal) -
      (((η : ℂ) * Complex.I) • (1 : Matrix (Fin d) (Fin d) ℂ)))⁻¹).trace).im ≤ 4) :
    P.real {ω | δ < ‖star (fun j : Fin d ↦ (((Real.sqrt n)⁻¹ * X ω j : ℝ) : ℂ)) ⬝ᵥ
        ((((B_min.map Complex.ofReal) -
          (((η : ℂ) * Complex.I) • (1 : Matrix (Fin d) (Fin d) ℂ)))⁻¹) *ᵥ
            fun j : Fin d ↦ (((Real.sqrt n)⁻¹ * X ω j : ℝ) : ℂ)) -
        ((n : ℂ)⁻¹) * (((B_min.map Complex.ofReal) -
          (((η : ℂ) * Complex.I) • (1 : Matrix (Fin d) (Fin d) ℂ)))⁻¹).trace‖} ≤
      4 * Real.exp (-(δ ^ 2 / (16416 * (32 * B ^ 2) ^ 2)) * ((n : ℝ) * η)) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hB_pos : 0 < B := hμ.pos_bound
  have hB2_ge : (1 / 2 : ℝ) ≤ B ^ 2 := by
    have h1 := (div_le_iff₀ (Real.sqrt_pos.mpr two_pos)).mp hμ.one_div_sqrt_two_le
    nlinarith [Real.sq_sqrt two_pos.le]
  set K : ℝ≥0 := ⟨32 * B ^ 2, by positivity⟩
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by change 1 ≤ 32 * B ^ 2; linarith
  have hcoord_var (j : Fin d) : IsSubgaussianUnitVar (fun ω ↦ X ω j) P B :=
    (HasLaw.isSubgaussianUnitVar_iff (hX.hasLaw j)).mpr hμ
  have hcoord_subg (j : Fin d) : HasSubgaussianMGF (fun ω ↦ X ω j) K P :=
    (hcoord_var j).hasSubgaussianMGF
  have hquad_part (M : Matrix (Fin d) (Fin d) ℝ)
      (hM_op : ‖M‖ ≤ η⁻¹) (hM_frob : (∑ a : Fin d, ∑ b : Fin d, M a b ^ 2) ≤ 4 * (n : ℝ) / η) :
      P.real {ω | δ / 2 ≤ |((n : ℝ)⁻¹) * quadForm M (fun j ω' ↦ X ω' j) ω -
          ((n : ℝ)⁻¹) * M.trace|} ≤
        2 * Real.exp (-(δ ^ 2 / (16416 * (32 * B ^ 2) ^ 2)) * ((n : ℝ) * η)) := by
    by_cases hM0 : M = 0
    · subst hM0
      have hempty : {ω : Ω | δ / 2 ≤ |((n : ℝ)⁻¹) *
          quadForm (0 : Matrix (Fin d) (Fin d) ℝ) (fun j ω' ↦ X ω' j) ω -
          ((n : ℝ)⁻¹) * (0 : Matrix (Fin d) (Fin d) ℝ).trace|} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le,
          quadForm_def, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero,
          Matrix.trace_zero, sub_zero, abs_zero]; positivity
      rw [hempty, measureReal_empty]; positivity
    · let Mn : Matrix (Fin d) (Fin d) ℝ := ((n : ℝ)⁻¹) • M
      have hMn0 : Mn ≠ 0 := smul_ne_zero (inv_ne_zero hn_pos.ne') hM0
      have hMn_mean : ∫ ω', quadForm Mn (fun j ω'' ↦ X ω'' j) ω' ∂P = ((n : ℝ)⁻¹) * M.trace := by
        rw [integral_quadForm_eq_sum_diag Mn hX.iIndepFun (fun j ↦ (hcoord_var j).integrable)
          (fun j ↦ (hcoord_var j).memLp_two.integrable_sq)
          (fun j ↦ (hcoord_var j).integral_eq_zero)]
        simp only [Mn, Matrix.smul_apply, smul_eq_mul, (fun j ↦ (hcoord_var j).integral_sq_eq_one),
          mul_one, ← Finset.mul_sum, Matrix.trace, Matrix.diag]
      have hMn_quad (ω : Ω) :
          quadForm Mn (fun j ω' ↦ X ω' j) ω = ((n : ℝ)⁻¹) * quadForm M (fun j ω' ↦ X ω' j) ω := by
        simp only [Mn, quadForm_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [show {ω | δ / 2 ≤ |((n : ℝ)⁻¹) * quadForm M (fun j ω' ↦ X ω' j) ω -
            ((n : ℝ)⁻¹) * M.trace|} = {ω | δ / 2 ≤ |quadForm Mn (fun j ω' ↦ X ω' j) ω -
            ∫ ω', quadForm Mn (fun j ω'' ↦ X ω'' j) ω' ∂P|} by
          ext ω; simp only [Set.mem_ofPred_eq]; rw [hMn_mean, hMn_quad ω]]
      refine (hX.iIndepFun.measureReal_abs_quadForm_sub_integral_ge_le hcoord_subg Mn
        (by positivity)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
      have hMn_frob : ∑ i : Fin d, ∑ j : Fin d, Mn i j ^ 2 ≤ 4 / ((n : ℝ) * η) := by
        rw [show ∑ i : Fin d, ∑ j : Fin d, Mn i j ^ 2 =
          ((n : ℝ)⁻¹) ^ 2 * ∑ a : Fin d, ∑ b : Fin d, M a b ^ 2 by
          simp only [Mn, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]]
        exact (mul_le_mul_of_nonneg_left hM_frob (sq_nonneg _)).trans_eq
          (by field_simp [hn_pos.ne', hη.ne'])
      have hMn_op : ‖Mn‖ ≤ 1 / ((n : ℝ) * η) := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
        exact (mul_le_mul_of_nonneg_left hM_op (inv_nonneg.mpr hn_pos.le)).trans_eq
          (by field_simp [hn_pos.ne', hη.ne'])
      set u := (K : ℝ) ^ 2 / ((n : ℝ) * η)
      have hden_le : 2 * (512 * (K : ℝ) ^ 2 * (∑ i : Fin d, ∑ j : Fin d, Mn i j ^ 2) +
            8 * (K : ℝ) * ‖Mn‖ * (δ / 2)) ≤ 4104 * u := by
        have h1 : 512 * (K : ℝ) ^ 2 * (∑ i : Fin d, ∑ j : Fin d, Mn i j ^ 2) ≤ 2048 * u :=
          (mul_le_mul_of_nonneg_left hMn_frob (by positivity)).trans_eq (by dsimp [u]; ring)
        have hδK : δ ≤ (K : ℝ) := hδ_le.trans hK_ge1
        have h2 : 8 * (K : ℝ) * ‖Mn‖ * (δ / 2) ≤ 4 * u :=
          calc 8 * (K : ℝ) * ‖Mn‖ * (δ / 2) = 4 * ((K : ℝ) * δ) * ‖Mn‖ := by ring
            _ ≤ 4 * ((K : ℝ) * (K : ℝ)) * (1 / ((n : ℝ) * η)) :=
                mul_le_mul (by nlinarith) hMn_op (norm_nonneg _) (by positivity)
            _ = 4 * u := by dsimp [u]; ring
        linarith
      have hsum_pos : 0 < ∑ i : Fin d, ∑ j : Fin d, Mn i j ^ 2 := by
        by_contra hle; push Not at hle; apply hMn0; ext a b
        have ha := (Finset.sum_eq_zero_iff_of_nonneg
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp
          (le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
          a (Finset.mem_univ a)
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
          ha b (Finset.mem_univ b))
      have hden_pos : 0 < 2 * (512 * (K : ℝ) ^ 2 * (∑ i : Fin d, ∑ j : Fin d, Mn i j ^ 2) +
            8 * (K : ℝ) * ‖Mn‖ * (δ / 2)) := by
        have : 0 < (K : ℝ) ^ 2 * (∑ i : Fin d, ∑ j : Fin d, Mn i j ^ 2) :=
          mul_pos (pow_pos (zero_lt_one.trans_le hK_ge1) 2) hsum_pos
        linarith [show 0 ≤ (K : ℝ) * ‖Mn‖ * (δ / 2) by positivity]
      have hpos_ineq : (δ ^ 2 / (16416 * (32 * B ^ 2) ^ 2)) * ((n : ℝ) * η) ≤
          (δ / 2) ^ 2 / (2 * (512 * (K : ℝ) ^ 2 * (∑ i : Fin d, ∑ j : Fin d, Mn i j ^ 2) +
            8 * (K : ℝ) * ‖Mn‖ * (δ / 2))) := by
        refine (le_of_eq ?_).trans (div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le)
        change _ = (δ / 2) ^ 2 / (4104 * ((32 * B ^ 2) ^ 2 / ((n : ℝ) * η)))
        field_simp [hB_pos.ne', hn_pos.ne', hη.ne']; ring
      exact (neg_div _ _).trans_le ((neg_le_neg hpos_ineq).trans_eq (neg_mul _ _).symm)
  obtain ⟨hop_re, hop_im, hfrob_re, hfrob_im, _⟩ := symmRes_bounds hB_symm hη
  have him_symm : ((n : ℝ)⁻¹) * (symmResIm hB_symm η).trace ≤ 4 := by
    rw [trace_inv_map_ofReal_sub_I_smul hB_symm hη] at him_le
    simpa [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add] using him_le
  have htr_le : (symmResIm hB_symm η).trace ≤ 4 * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left him_symm hn_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at this; linarith
  have hdiv_le : (symmResIm hB_symm η).trace / η ≤ 4 * (n : ℝ) / η :=
    div_le_div_of_nonneg_right htr_le hη.le
  have hsub : {ω | δ < ‖minorQuad B_min η (fun j ↦ (Real.sqrt n)⁻¹ * X ω j) -
        ((n : ℂ)⁻¹) * ((complexRes B_min η)⁻¹).trace‖} ⊆
      {ω | δ / 2 ≤ |((n : ℝ)⁻¹) * quadForm (symmResRe hB_symm η) (fun j ω' ↦ X ω' j) ω -
          ((n : ℝ)⁻¹) * (symmResRe hB_symm η).trace|} ∪
      {ω | δ / 2 ≤ |((n : ℝ)⁻¹) * quadForm (symmResIm hB_symm η) (fun j ω' ↦ X ω' j) ω -
          ((n : ℝ)⁻¹) * (symmResIm hB_symm η).trace|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    dsimp only [minorQuad, complexRes] at hω
    rw [dotProduct_inv_map_ofReal_sub_I_smul hB_symm hη, trace_inv_map_ofReal_sub_I_smul hB_symm hη]
      at hω
    have hscale (M : Matrix (Fin d) (Fin d) ℝ) :
        (∑ a : Fin d, ∑ b : Fin d, M a b * ((Real.sqrt n)⁻¹ * X ω a) *
          ((Real.sqrt n)⁻¹ * X ω b)) = ((n : ℝ)⁻¹) * quadForm M (fun j ω' ↦ X ω' j) ω := by
      rw [quadForm_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hsq : ((Real.sqrt n)⁻¹) ^ 2 = (n : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hn_pos.le]
      rw [← hsq]; ring
    rw [hscale (symmResRe hB_symm η), hscale (symmResIm hB_symm η)] at hω
    set a_re := ((n : ℝ)⁻¹) * quadForm (symmResRe hB_symm η) (fun j ω' ↦ X ω' j) ω -
      ((n : ℝ)⁻¹) * (symmResRe hB_symm η).trace
    set a_im := ((n : ℝ)⁻¹) * quadForm (symmResIm hB_symm η) (fun j ω' ↦ X ω' j) ω -
      ((n : ℝ)⁻¹) * (symmResIm hB_symm η).trace
    rw [show (((n : ℝ)⁻¹ * quadForm (symmResRe hB_symm η) (fun j ω' ↦ X ω' j) ω : ℝ) : ℂ) +
        Complex.I * (((n : ℝ)⁻¹ * quadForm (symmResIm hB_symm η) (fun j ω' ↦ X ω' j) ω : ℝ) : ℂ) -
        ((n : ℂ)⁻¹ * (((symmResRe hB_symm η).trace : ℂ) +
          Complex.I * ((symmResIm hB_symm η).trace : ℂ))) =
        (a_re : ℂ) + Complex.I * (a_im : ℂ) by dsimp only [a_re, a_im]; push_cast; ring] at hω
    have htri : ‖(a_re : ℂ) + Complex.I * (a_im : ℂ)‖ ≤ |a_re| + |a_im| :=
      (norm_add_le _ _).trans (by simp [Real.norm_eq_abs])
    by_contra hnot; push Not at hnot; linarith
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    ((measureReal_union_le _ _).trans
      ((add_le_add (hquad_part _ hop_re (hfrob_re.trans hdiv_le))
        (hquad_part _ hop_im (hfrob_im.trans hdiv_le))).trans_eq (by ring)))

/-- **Sub-Gaussian projection lower-tail bound for Schur denominators**: if a fixed symmetric
matrix $B_{\min}$ has at least $n s / 32 \ge 1$ singular values strictly below $s \ge \eta > 0$,
then for $X \sim \mathrm{col}_d(\mu)$ ($\mu \in \Gamma_B$),
$\mathbb{P}\bigl((\eta + \mathrm{Im}((n^{-1/2} X)^* (B_{\min} - i\eta I)^{-1}
(n^{-1/2} X)))^{-1} > 128 (s / \eta)\bigr) \le 2\exp(-c_B n s)$. -/
theorem HasColEntryLaw.measureReal_schurDiag_gt_le {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
    (hn : 1 ≤ n) {X : Ω → Fin d → ℝ} {μ : Measure ℝ} {P : Measure Ω} {B : ℝ}
    (hX : HasColEntryLaw X μ P) (hμ : IsSubgaussianUnitVar id μ B)
    {B_min : Matrix (Fin d) (Fin d) ℝ} (hB_symm : B_min.IsSymm)
    {η s : ℝ} (hη : 0 < η) (hηs : η ≤ s) (hns : 32 ≤ (n : ℝ) * s)
    (hcard : (n : ℝ) * s / 32 ≤
      ((Finset.filter (fun j : Fin d ↦ B_min.toEuclideanLin.singularValues j < s)
        Finset.univ).card : ℝ)) :
    P.real {ω | 128 * (s / η) <
        (η + (star (fun j : Fin d ↦ (((Real.sqrt n)⁻¹ * X ω j : ℝ) : ℂ)) ⬝ᵥ
          ((((B_min.map Complex.ofReal) -
            (((η : ℂ) * Complex.I) • (1 : Matrix (Fin d) (Fin d) ℂ)))⁻¹) *ᵥ
              fun j : Fin d ↦ (((Real.sqrt n)⁻¹ * X ω j : ℝ) : ℂ))).im)⁻¹} ≤
      2 * Real.exp (-(1 / (132096 * (32 * B ^ 2) ^ 2)) * ((n : ℝ) * s)) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs_pos : 0 < s := hη.trans_le hηs
  have hB2_ge : (1 / 2 : ℝ) ≤ B ^ 2 := by
    have h1 := (div_le_iff₀ (Real.sqrt_pos.mpr two_pos)).mp hμ.one_div_sqrt_two_le
    nlinarith [Real.sq_sqrt two_pos.le]
  set K : ℝ≥0 := ⟨32 * B ^ 2, by positivity⟩
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by change 1 ≤ 32 * B ^ 2; linarith
  have hcoord_var (j : Fin d) : IsSubgaussianUnitVar (fun ω ↦ X ω j) P B :=
    (HasLaw.isSubgaussianUnitVar_iff (hX.hasLaw j)).mpr hμ
  have hcoord_subg (j : Fin d) : HasSubgaussianMGF (fun ω ↦ X ω j) K P :=
    (hcoord_var j).hasSubgaussianMGF
  obtain ⟨htr, hfrob, hop, hlow⟩ := symmLowProj_props hB_symm hη hηs
  set Pr := symmLowProj hB_symm s
  set M_rk : ℝ := Pr.trace
  have hM_ge : (n : ℝ) * s / 32 ≤ M_rk := htr.symm ▸ hcard
  have hM_ge1 : 1 ≤ M_rk := by linarith
  have hmean : ∫ ω', quadForm Pr (fun j ω'' ↦ X ω'' j) ω' ∂P = M_rk := by
    rw [integral_quadForm_eq_sum_diag Pr hX.iIndepFun (fun j ↦ (hcoord_var j).integrable)
      (fun j ↦ (hcoord_var j).memLp_two.integrable_sq) (fun j ↦ (hcoord_var j).integral_eq_zero)]
    simp [M_rk, Matrix.trace, Matrix.diag, (fun j ↦ (hcoord_var j).integral_sq_eq_one)]
  have hsub : {ω | 128 * (s / η) <
        (η + (minorQuad B_min η (fun j ↦ (Real.sqrt n)⁻¹ * X ω j)).im)⁻¹} ⊆
      {ω | M_rk / 2 ≤ |quadForm Pr (fun j ω' ↦ X ω' j) ω -
        ∫ ω', quadForm Pr (fun j ω'' ↦ X ω'' j) ω' ∂P|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
    dsimp only [minorQuad, complexRes] at hω
    rw [dotProduct_inv_map_ofReal_sub_I_smul hB_symm hη] at hω; rw [hmean]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add] at hω
    have hq_im : (η / (2 * s ^ 2)) * ((n : ℝ)⁻¹ * quadForm Pr (fun j ω' ↦ X ω' j) ω) ≤
        ∑ a : Fin d, ∑ b : Fin d, symmResIm hB_symm η a b *
          ((Real.sqrt n)⁻¹ * X ω a) * ((Real.sqrt n)⁻¹ * X ω b) :=
      calc (η / (2 * s ^ 2)) * ((n : ℝ)⁻¹ * quadForm Pr (fun j ω' ↦ X ω' j) ω)
          = (η / (2 * s ^ 2)) * ∑ a : Fin d, ∑ b : Fin d,
              Pr a b * ((Real.sqrt n)⁻¹ * X ω a) * ((Real.sqrt n)⁻¹ * X ω b) := by
            congr 1; rw [quadForm_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
            have hsq : ((Real.sqrt n)⁻¹) ^ 2 = (n : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hn_pos.le]
            rw [← hsq]; ring
        _ ≤ _ := hlow fun j ↦ (Real.sqrt n)⁻¹ * X ω j
    have hq_nn : 0 ≤ quadForm Pr (fun j ω' ↦ X ω' j) ω := by
      dsimp only [Pr, symmLowProj]; rw [quadForm_def, unitaryConjDiag_quad]
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by split_ifs <;> positivity) (sq_nonneg _)
    have him_nn : 0 ≤ ∑ a : Fin d, ∑ b : Fin d, symmResIm hB_symm η a b *
        ((Real.sqrt n)⁻¹ * X ω a) * ((Real.sqrt n)⁻¹ * X ω b) :=
      (mul_nonneg (by positivity : 0 ≤ η / (2 * s ^ 2))
        (mul_nonneg (inv_nonneg.mpr hn_pos.le) hq_nn)).trans hq_im
    have hlt_inv := (lt_inv_comm₀ (by positivity) (by linarith)).mp hω
    have hq_lt : quadForm Pr (fun j ω' ↦ X ω' j) ω < M_rk / 2 := by
      by_contra hge; push Not at hge
      have h1 : (n : ℝ) * s / 64 ≤ quadForm Pr (fun j ω' ↦ X ω' j) ω := by linarith
      have h2 : (128 * (s / η))⁻¹ ≤ (η / (2 * s ^ 2)) * ((n : ℝ)⁻¹ * ((n : ℝ) * s / 64)) := by
        field_simp [hη.ne', hs_pos.ne', hn_pos.ne']; linarith
      have h3 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hn_pos.le))
        (by positivity : 0 ≤ η / (2 * s ^ 2))
      linarith
    rw [abs_of_neg (by linarith)]; linarith
  refine (measureReal_mono hsub (measure_ne_top P _)).trans
    ((hX.iIndepFun.measureReal_abs_quadForm_sub_integral_ge_le hcoord_subg Pr
      (by positivity)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two))
  have hfrobK : 512 * (K : ℝ) ^ 2 * (∑ i : Fin d, ∑ j : Fin d, Pr i j ^ 2) =
      512 * (K : ℝ) ^ 2 * M_rk := congrArg (512 * (K : ℝ) ^ 2 * ·) hfrob
  have hden_pos : 0 < 2 * (512 * (K : ℝ) ^ 2 * (∑ i : Fin d, ∑ j : Fin d, Pr i j ^ 2) +
        8 * (K : ℝ) * ‖Pr‖ * (M_rk / 2)) := by
    have : 0 < (K : ℝ) ^ 2 * M_rk := by positivity
    linarith [hfrobK, show 0 ≤ (K : ℝ) * ‖Pr‖ * (M_rk / 2) by positivity]
  have hden_le : 2 * (512 * (K : ℝ) ^ 2 * (∑ i : Fin d, ∑ j : Fin d, Pr i j ^ 2) +
        8 * (K : ℝ) * ‖Pr‖ * (M_rk / 2)) ≤ 1032 * (K : ℝ) ^ 2 * M_rk := by
    have : (K : ℝ) * ‖Pr‖ ≤ (K : ℝ) * (K : ℝ) :=
      mul_le_mul_of_nonneg_left (hop.trans hK_ge1) (by positivity)
    nlinarith [hfrobK]
  have hpos_ineq : (1 / (132096 * (32 * B ^ 2) ^ 2)) * ((n : ℝ) * s) ≤
      (M_rk / 2) ^ 2 / (2 * (512 * (K : ℝ) ^ 2 * (∑ i : Fin d, ∑ j : Fin d, Pr i j ^ 2) +
        8 * (K : ℝ) * ‖Pr‖ * (M_rk / 2))) :=
    calc (1 / (132096 * (32 * B ^ 2) ^ 2)) * ((n : ℝ) * s)
        = (1 / (4128 * (K : ℝ) ^ 2)) * ((n : ℝ) * s / 32) := by
          change _ = (1 / (4128 * (32 * B ^ 2) ^ 2)) * _; ring
      _ ≤ (1 / (4128 * (K : ℝ) ^ 2)) * M_rk := mul_le_mul_of_nonneg_left hM_ge (by positivity)
      _ = (M_rk / 2) ^ 2 / (1032 * (K : ℝ) ^ 2 * M_rk) := by
          field_simp [(zero_lt_one.trans_le hK_ge1).ne', (zero_lt_one.trans_le hM_ge1).ne']; ring
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
  exact (neg_div _ _).trans_le ((neg_le_neg hpos_ineq).trans_eq (neg_mul _ _).symm)

end RowAndProjConcentration

end ProbabilityTheory
