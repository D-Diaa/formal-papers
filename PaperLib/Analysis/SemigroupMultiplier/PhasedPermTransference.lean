/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.DiscreteMellinCZ

import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Topology.Algebra.Monoid

/-!
# Phased-Permutation Decomposition and Matrix Coifman–Weiss Transference

This module proves Birkhoff-type phased-permutation decompositions for complex doubly
substochastic matrices and unweighted and weighted Coifman–Weiss transference bounds for the
total discrete Mellin kernel `mellinTotalKernel u N` ($1 < q \le 2$):

1. **Phased-permutation decomposition**: padding a complex $n \times n$ matrix $M$ with
   $\sum_j |M_{ij}| \le 1$ and $\sum_i |M_{ij}| \le 1$ into a real doubly stochastic block matrix
   on $n \oplus n$, applying `exists_eq_sum_perm_of_mem_doublyStochastic`, extending each partial
   match to a permutation $\pi \in \mathrm{Perm}(n)$, and splitting unmatched rows with $\pm 1$
   diagonal phases.
2. **Unweighted matrix Coifman–Weiss transference**: propagating a finite cocycle on
   $\mathrm{Fin}\,(R + N) \to \Gamma$, applying Jensen's inequality in $\ell^q$, and letting
   $R \to \infty$ transfers `eLpNorm_mellinTotalConv_le` to $\sum_{k=0}^N a_{u,N}(k) M^k$.
3. **Weighted matrix transference**: replicating rationalized positive weights $w_i > 0$ and
   passing to the limit $\delta \to 0^+$ extends the matrix bound to weighted $\ell^q(n, w)$.

## Main declarations

* `Matrix.exists_convex_phasedPerm_of_doublySubstochastic`: convex combination of phased
  permutation matrices representing any complex doubly substochastic matrix.
* `MeasureTheory.norm_pow_mellinTotalConv_matrix_le`: unweighted $\ell^q(n)$ polynomial bound for
  `mellinTotalKernel u N` ($1 < q \le 2$).
* `MeasureTheory.norm_pow_mellinTotalConv_weightedMatrix_le`: weighted $\ell^q(n, w)$ matrix
  polynomial bound ($1 < q \le 2$).

## Source correspondence

* Literature: R. R. Coifman and G. Weiss, *Transference Methods in Analysis*, CBMS Regional
  Conference Series in Mathematics, No. 31, AMS, 1977; M. G. Cowling (1983), *Ann. of Math.* (2)
  **117**, 267–283.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal BigOperators Matrix Topology
open Filter MeasureTheory Set

namespace Matrix

universe u

/-! ### 1. Phased-Permutation Decomposition of Complex Doubly Substochastic Matrices -/

section DoublySubstochastic

variable {n : Type*} [Fintype n] [DecidableEq n]

private def permExtendMatch (σ : Equiv.Perm (n ⊕ n)) : Finset n :=
  Finset.univ.filter fun i ↦ ∃ j : n, σ (Sum.inl i) = Sum.inl j

private def permExtendRaw (σ : Equiv.Perm (n ⊕ n)) (i : n) : n :=
  match σ (Sum.inl i) with
  | Sum.inl j => j
  | Sum.inr _ => i

private lemma permExtendRaw_injOn (σ : Equiv.Perm (n ⊕ n)) :
    Set.InjOn (permExtendRaw σ) (permExtendMatch σ : Set n) := by
  intro i₁ hi₁ i₂ hi₂ heq
  rw [Finset.mem_coe, permExtendMatch, Finset.mem_filter] at hi₁ hi₂
  rcases hi₁.2 with ⟨j₁, hj₁⟩
  rcases hi₂.2 with ⟨j₂, hj₂⟩
  have h1 : permExtendRaw σ i₁ = j₁ := by simp [permExtendRaw, hj₁]
  have h2 : permExtendRaw σ i₂ = j₂ := by simp [permExtendRaw, hj₂]
  have heq' : σ (Sum.inl i₁) = σ (Sum.inl i₂) := by
    rw [hj₁, hj₂, ← h1, ← h2, heq]
  exact Sum.inl.inj (σ.injective heq')

private def permExtendComplEquiv (σ : Equiv.Perm (n ⊕ n)) :
    {i : n // i ∉ permExtendMatch σ} ≃
      {j : n // j ∉ (permExtendMatch σ).image (permExtendRaw σ)} := by
  classical
  refine Fintype.equivOfCardEq ?_
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
    Fintype.card_coe, Finset.card_image_of_injOn (permExtendRaw_injOn σ)]

private def permExtendFun (σ : Equiv.Perm (n ⊕ n)) (i : n) : n :=
  if h : i ∈ permExtendMatch σ then permExtendRaw σ i else (permExtendComplEquiv σ ⟨i, h⟩).1

private lemma permExtendFun_injective (σ : Equiv.Perm (n ⊕ n)) :
    Function.Injective (permExtendFun σ) := by
  intro i₁ i₂ hfn
  dsimp only [permExtendFun] at hfn
  split_ifs at hfn with h₁ h₂ h₂
  · exact permExtendRaw_injOn σ h₁ h₂ hfn
  · exfalso
    have hmem : permExtendRaw σ i₁ ∈ (permExtendMatch σ).image (permExtendRaw σ) :=
      Finset.mem_image_of_mem _ h₁
    rw [hfn] at hmem
    exact (permExtendComplEquiv σ ⟨i₂, h₂⟩).2 hmem
  · exfalso
    have hmem : permExtendRaw σ i₂ ∈ (permExtendMatch σ).image (permExtendRaw σ) :=
      Finset.mem_image_of_mem _ h₂
    rw [← hfn] at hmem
    exact (permExtendComplEquiv σ ⟨i₁, h₁⟩).2 hmem
  · have heq : permExtendComplEquiv σ ⟨i₁, h₁⟩ = permExtendComplEquiv σ ⟨i₂, h₂⟩ :=
      Subtype.ext hfn
    exact congrArg Subtype.val ((permExtendComplEquiv σ).injective heq)

private def permExtend (σ : Equiv.Perm (n ⊕ n)) : Equiv.Perm n :=
  Equiv.ofBijective (permExtendFun σ)
    (Finite.injective_iff_bijective.mp (permExtendFun_injective σ))

private lemma permExtend_apply_of_mem {σ : Equiv.Perm (n ⊕ n)} {i : n}
    (hi : i ∈ permExtendMatch σ) : permExtend σ i = permExtendRaw σ i := by
  change permExtendFun σ i = permExtendRaw σ i
  simp [permExtendFun, hi]

private lemma permExtend_spec (σ : Equiv.Perm (n ⊕ n)) (i j : n) :
    σ.permMatrix ℝ (Sum.inl i) (Sum.inl j) =
      if i ∈ permExtendMatch σ ∧ permExtend σ i = j then 1 else 0 := by
  classical
  have hperm : σ.permMatrix ℝ (Sum.inl i) (Sum.inl j) =
      if σ (Sum.inl i) = Sum.inl j then (1 : ℝ) else 0 := by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]
  rw [hperm]
  by_cases hij : σ (Sum.inl i) = Sum.inl j
  · have hiS : i ∈ permExtendMatch σ := by
      rw [permExtendMatch, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, j, hij⟩
    have hpi : permExtend σ i = j := by
      rw [permExtend_apply_of_mem hiS, permExtendRaw, hij]
    simp [hij, hiS, hpi]
  · rw [ite_eq_right hij]
    by_cases hiS : i ∈ permExtendMatch σ
    · have hiS_mem := hiS
      rw [permExtendMatch, Finset.mem_filter] at hiS_mem
      rcases hiS_mem.2 with ⟨j', hj'⟩
      have hjne : j' ≠ j := fun h ↦ hij (h ▸ hj')
      have hpi : permExtend σ i = j' := by
        rw [permExtend_apply_of_mem hiS, permExtendRaw, hj']
      have hnot : ¬ (i ∈ permExtendMatch σ ∧ permExtend σ i = j) := by
        rintro ⟨_, h⟩
        exact hjne (hpi.symm.trans h)
      simp [hnot]
    · simp [hiS]

private lemma exists_convex_subperm_of_real_doublySubstochastic (A : Matrix n n ℝ)
    (hA0 : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j : n, A i j ≤ 1)
    (hcol : ∀ j, ∑ i : n, A i j ≤ 1) :
    ∃ (w : Equiv.Perm (n ⊕ n) → ℝ),
      (∀ σ, 0 ≤ w σ) ∧ (∑ σ, w σ = 1) ∧
        ∀ i j, A i j = ∑ σ, w σ *
          (if i ∈ permExtendMatch σ ∧ permExtend σ i = j then 1 else 0) := by
  let r : n → ℝ := fun i ↦ 1 - ∑ j, A i j
  let c : n → ℝ := fun j ↦ 1 - ∑ i, A i j
  let Ahat : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
    Matrix.fromBlocks A (Matrix.diagonal r) (Matrix.diagonal c) Aᵀ
  have hr0 : ∀ i, 0 ≤ r i := fun i ↦ sub_nonneg.mpr (hrow i)
  have hc0 : ∀ j, 0 ≤ c j := fun j ↦ sub_nonneg.mpr (hcol j)
  have hAhat : Ahat ∈ doublyStochastic ℝ (n ⊕ n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_, fun y ↦ ?_⟩
    · cases x with
      | inl i =>
        cases y with
        | inl j => exact hA0 i j
        | inr j =>
          dsimp only [Ahat, fromBlocks_apply₁₂, Matrix.diagonal_apply]
          split_ifs
          · exact hr0 i
          · exact le_rfl
      | inr i =>
        cases y with
        | inl j =>
          dsimp only [Ahat, fromBlocks_apply₂₁, Matrix.diagonal_apply]
          split_ifs
          · exact hc0 i
          · exact le_rfl
        | inr j => exact hA0 j i
    · cases x with
      | inl i =>
        simp only [Ahat, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
          Matrix.diagonal_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, r,
          add_sub_cancel]
      | inr j =>
        rw [Fintype.sum_sum_type]
        dsimp only [Ahat, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.diagonal_apply,
          Matrix.transpose_apply, c]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        ring
    · cases y with
      | inl j =>
        rw [Fintype.sum_sum_type]
        dsimp only [Ahat, fromBlocks_apply₁₁, fromBlocks_apply₂₁, Matrix.diagonal_apply, c]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      | inr i =>
        rw [Fintype.sum_sum_type]
        dsimp only [Ahat, fromBlocks_apply₁₂, fromBlocks_apply₂₂, Matrix.diagonal_apply,
          Matrix.transpose_apply, r]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
  obtain ⟨w, hw0, hw1, hsum⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hAhat
  refine ⟨w, hw0, hw1, fun i j ↦ ?_⟩
  have hij := congrArg (fun M : Matrix (n ⊕ n) (n ⊕ n) ℝ ↦ M (Sum.inl i) (Sum.inl j)) hsum
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Ahat, fromBlocks_apply₁₁] at hij
  rw [← hij]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [permExtend_spec]

private def unitPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / ((‖z‖ : ℝ) : ℂ)

private lemma norm_unitPhase (z : ℂ) : ‖unitPhase z‖ = 1 := by
  dsimp [unitPhase]
  split_ifs with hz
  · simp
  · have hpos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']

private lemma unitPhase_mul_norm (z : ℂ) : unitPhase z * ((‖z‖ : ℝ) : ℂ) = z := by
  dsimp [unitPhase]
  split_ifs with hz
  · subst hz; simp
  · have hne : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    exact div_mul_cancel₀ z hne

end DoublySubstochastic

/-- Any complex doubly substochastic matrix $M : \mathrm{Matrix}\, n\, n\, \mathbb{C}$ (with row
and column $\ell^1$ sums at most $1$) is a finite convex combination of phased permutation matrices
$\mathrm{diag}(\theta_s) P_{\pi_s}$ with $|\theta_s(i)| = 1$. -/
theorem exists_convex_phasedPerm_of_doublySubstochastic {n : Type u} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ)
    (hrow : ∀ i, ∑ j : n, ‖M i j‖ ≤ 1) (hcol : ∀ j, ∑ i : n, ‖M i j‖ ≤ 1) :
    ∃ (Γ : Type u) (_ : Fintype Γ) (_ : Nonempty Γ) (μ : Γ → ℝ) (π : Γ → Equiv.Perm n)
      (θ : Γ → n → ℂ),
      (∀ s, 0 ≤ μ s) ∧ (∑ s, μ s = 1) ∧ (∀ s i, ‖θ s i‖ = 1) ∧
        ∀ i j, M i j = ∑ s : Γ, (μ s : ℂ) * (θ s i * (if π s i = j then 1 else 0)) := by
  obtain ⟨w, hw0, hw1, hA⟩ := exists_convex_subperm_of_real_doublySubstochastic
    (Matrix.of fun i j ↦ ‖M i j‖) (fun i j ↦ norm_nonneg (M i j)) hrow hcol
  let Γ : Type u := Equiv.Perm (n ⊕ n) × Bool
  refine ⟨Γ, inferInstance, ⟨(1, true)⟩, fun s ↦ w s.1 / 2, fun s ↦ permExtend s.1,
    fun s i ↦ if i ∈ permExtendMatch s.1 then unitPhase (M i (permExtend s.1 i))
      else if s.2 then 1 else -1,
    fun s ↦ div_nonneg (hw0 s.1) zero_le_two, ?_, fun s i ↦ ?_, fun i j ↦ ?_⟩
  · simp only [Γ, Fintype.sum_prod_type, Fintype.sum_bool]
    calc ∑ σ : Equiv.Perm (n ⊕ n), (w σ / 2 + w σ / 2)
        = ∑ σ : Equiv.Perm (n ⊕ n), w σ := Finset.sum_congr rfl fun σ _ ↦ add_halves _
      _ = 1 := hw1
  · dsimp only
    split_ifs
    · exact norm_unitPhase _
    · simp
    · simp
  · simp only [Γ, Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    have hsplit : ∀ σ : Equiv.Perm (n ⊕ n),
        ((w σ / 2 : ℝ) : ℂ) *
            ((if i ∈ permExtendMatch σ then unitPhase (M i (permExtend σ i)) else 1) *
              (if permExtend σ i = j then (1 : ℂ) else 0)) +
          ((w σ / 2 : ℝ) : ℂ) *
            ((if i ∈ permExtendMatch σ then unitPhase (M i (permExtend σ i)) else -1) *
              (if permExtend σ i = j then (1 : ℂ) else 0)) =
        (w σ : ℂ) * (unitPhase (M i j) *
          (if i ∈ permExtendMatch σ ∧ permExtend σ i = j then (1 : ℂ) else 0)) := fun σ ↦ by
      by_cases hi : i ∈ permExtendMatch σ <;> by_cases hij : permExtend σ i = j
      · simp [hi, hij]; ring
      · simp [hi, hij]
      · simp [hi, hij]
      · simp [hi, hij]
    rw [Finset.sum_congr rfl fun σ _ ↦ hsplit σ]
    have hsum_c : (∑ σ : Equiv.Perm (n ⊕ n), (w σ : ℂ) *
        (if i ∈ permExtendMatch σ ∧ permExtend σ i = j then (1 : ℂ) else 0)) =
        ((‖M i j‖ : ℝ) : ℂ) := by
      have hreal := hA i j
      simp only [Matrix.of_apply] at hreal
      rw [hreal]
      push_cast
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      split_ifs <;> simp
    have hmul : (∑ σ : Equiv.Perm (n ⊕ n), (w σ : ℂ) *
        (unitPhase (M i j) *
          (if i ∈ permExtendMatch σ ∧ permExtend σ i = j then (1 : ℂ) else 0))) =
        unitPhase (M i j) * ((‖M i j‖ : ℝ) : ℂ) := by
      calc ∑ σ : Equiv.Perm (n ⊕ n), (w σ : ℂ) *
            (unitPhase (M i j) *
              (if i ∈ permExtendMatch σ ∧ permExtend σ i = j then (1 : ℂ) else 0))
          = ∑ σ : Equiv.Perm (n ⊕ n), unitPhase (M i j) * ((w σ : ℂ) *
              (if i ∈ permExtendMatch σ ∧ permExtend σ i = j then (1 : ℂ) else 0)) := by
            refine Finset.sum_congr rfl fun σ _ ↦ by ring
        _ = unitPhase (M i j) * ∑ σ : Equiv.Perm (n ⊕ n), (w σ : ℂ) *
              (if i ∈ permExtendMatch σ ∧ permExtend σ i = j then (1 : ℂ) else 0) :=
            (Finset.mul_sum _ _ _).symm
        _ = unitPhase (M i j) * ((‖M i j‖ : ℝ) : ℂ) := by rw [hsum_c]
    rw [hmul, unitPhase_mul_norm]

end Matrix

namespace MeasureTheory

/-! ### 2. Unweighted Finite Coifman–Weiss Shift Transference on `n → ℂ` -/

section FiniteMatrixTransference

private def phasedPermOp {n : Type*} (π : Equiv.Perm n) (θ : n → ℂ) (v : n → ℂ) (i : n) : ℂ :=
  θ i * v (π i)

private def phasedPermOpInv {n : Type*} (π : Equiv.Perm n) (θ : n → ℂ) (v : n → ℂ) (j : n) : ℂ :=
  starRingEnd ℂ (θ (π.symm j)) * v (π.symm j)

private lemma phasedPermOp_phasedPermOpInv {n : Type*} (π : Equiv.Perm n) {θ : n → ℂ}
    (hθ : ∀ i, ‖θ i‖ = 1) (v : n → ℂ) :
    phasedPermOp π θ (phasedPermOpInv π θ v) = v := by
  ext i
  simp only [phasedPermOp, phasedPermOpInv, Equiv.symm_apply_apply]
  have h1 : θ i * starRingEnd ℂ (θ i) = 1 := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, hθ i, one_pow, Complex.ofReal_one]
  calc θ i * (starRingEnd ℂ (θ i) * v i)
      = (θ i * starRingEnd ℂ (θ i)) * v i := by ring
    _ = 1 * v i := by rw [h1]
    _ = v i := one_mul _

private lemma phasedPermOp_add {n : Type*} (π : Equiv.Perm n) (θ : n → ℂ) (v w : n → ℂ) :
    phasedPermOp π θ (v + w) = phasedPermOp π θ v + phasedPermOp π θ w := by
  ext i; simp [phasedPermOp, mul_add]

private lemma phasedPermOp_smul {n : Type*} (π : Equiv.Perm n) (θ : n → ℂ) (c : ℂ) (v : n → ℂ) :
    phasedPermOp π θ (c • v) = c • phasedPermOp π θ v := by
  ext i; simp [phasedPermOp]; ring

private lemma sum_norm_rpow_phasedPermOp {n : Type*} [Fintype n] (π : Equiv.Perm n)
    {θ : n → ℂ} (hθ : ∀ i, ‖θ i‖ = 1) (q : ℝ) (v : n → ℂ) :
    ∑ i : n, ‖phasedPermOp π θ v i‖ ^ q = ∑ i : n, ‖v i‖ ^ q := by
  have hpt : ∀ i : n, ‖phasedPermOp π θ v i‖ ^ q = ‖v (π i)‖ ^ q := fun i ↦ by
    simp [phasedPermOp, hθ i]
  rw [Finset.sum_congr rfl fun i _ ↦ hpt i]
  exact Fintype.sum_equiv π _ _ (fun _ ↦ rfl)

private lemma sum_norm_rpow_phasedPermOpInv {n : Type*} [Fintype n] (π : Equiv.Perm n)
    {θ : n → ℂ} (hθ : ∀ i, ‖θ i‖ = 1) (q : ℝ) (v : n → ℂ) :
    ∑ i : n, ‖phasedPermOpInv π θ v i‖ ^ q = ∑ i : n, ‖v i‖ ^ q := by
  have hpt : ∀ i : n, ‖phasedPermOpInv π θ v i‖ ^ q = ‖v (π.symm i)‖ ^ q := fun i ↦ by
    simp [phasedPermOpInv, hθ]
  rw [Finset.sum_congr rfl fun i _ ↦ hpt i]
  exact Fintype.sum_equiv π.symm _ _ (fun _ ↦ rfl)

private lemma phasedPerm_sum_eq_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {Γ : Type*} [Fintype Γ] (M : Matrix n n ℂ) (μ : Γ → ℝ) (π : Γ → Equiv.Perm n)
    (θ : Γ → n → ℂ)
    (hM : ∀ i j, M i j = ∑ s : Γ, (μ s : ℂ) * (θ s i * (if π s i = j then 1 else 0)))
    (v : n → ℂ) :
    ∑ s : Γ, (μ s : ℂ) • phasedPermOp (π s) (θ s) v = M *ᵥ v := by
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, phasedPermOp, Matrix.mulVec, dotProduct]
  have h1 : ∀ s : Γ, θ s i * v (π s i) =
      ∑ j : n, (θ s i * (if π s i = j then 1 else 0)) * v j := fun s ↦ by
    simp
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h2 : ∀ s : Γ,
      (μ s : ℂ) * ((θ s i * (if π s i = j then 1 else 0)) * v j) =
      ((μ s : ℂ) * (θ s i * (if π s i = j then 1 else 0))) * v j := fun s ↦ by ring
  rw [Finset.sum_congr rfl fun s _ ↦ h2 s, ← Finset.sum_mul, ← hM i j]

private def stepChoice {Γ : Type*} {L : ℕ} (s₀ : Γ) (ω : Fin (L + 1) → Γ) (m : ℕ) : Γ :=
  if h : m < L + 1 then ω ⟨m, h⟩ else s₀

private def cocycleV {n Γ : Type*} {L : ℕ} (s₀ : Γ) (π : Γ → Equiv.Perm n) (θ : Γ → n → ℂ)
    (ω : Fin (L + 1) → Γ) : ℕ → (n → ℂ) → (n → ℂ)
  | 0, v => v
  | m + 1, v =>
    cocycleV s₀ π θ ω m (phasedPermOpInv (π (stepChoice s₀ ω m)) (θ (stepChoice s₀ ω m)) v)

private def cocycleVInv {n Γ : Type*} {L : ℕ} (s₀ : Γ) (π : Γ → Equiv.Perm n) (θ : Γ → n → ℂ)
    (ω : Fin (L + 1) → Γ) : ℕ → (n → ℂ) → (n → ℂ)
  | 0, v => v
  | m + 1, v =>
    phasedPermOp (π (stepChoice s₀ ω m)) (θ (stepChoice s₀ ω m)) (cocycleVInv s₀ π θ ω m v)

private def cocycleUProd {n Γ : Type*} {L : ℕ} (s₀ : Γ) (π : Γ → Equiv.Perm n) (θ : Γ → n → ℂ)
    (ω : Fin (L + 1) → Γ) (a : ℕ) : ℕ → (n → ℂ) → (n → ℂ)
  | 0, v => v
  | b + 1, v =>
    phasedPermOp (π (stepChoice s₀ ω (a + b))) (θ (stepChoice s₀ ω (a + b)))
      (cocycleUProd s₀ π θ ω a b v)

private lemma cocycleVInv_cocycleV {n Γ : Type*} {L : ℕ} (s₀ : Γ) (π : Γ → Equiv.Perm n)
    {θ : Γ → n → ℂ} (hθ : ∀ s i, ‖θ s i‖ = 1) (ω : Fin (L + 1) → Γ) (m : ℕ) (v : n → ℂ) :
    cocycleVInv s₀ π θ ω m (cocycleV s₀ π θ ω m v) = v := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih =>
    dsimp [cocycleVInv, cocycleV]
    rw [ih, phasedPermOp_phasedPermOpInv _ (hθ _)]

private lemma cocycleVInv_add_cocycleV {n Γ : Type*} {L : ℕ} (s₀ : Γ) (π : Γ → Equiv.Perm n)
    {θ : Γ → n → ℂ} (hθ : ∀ s i, ‖θ s i‖ = 1) (ω : Fin (L + 1) → Γ) (a b : ℕ) (v : n → ℂ) :
    cocycleVInv s₀ π θ ω (a + b) (cocycleV s₀ π θ ω a v) = cocycleUProd s₀ π θ ω a b v := by
  induction b with
  | zero => exact cocycleVInv_cocycleV s₀ π hθ ω a v
  | succ b ih =>
    rw [← Nat.add_assoc]
    dsimp [cocycleVInv, cocycleUProd]
    rw [ih]

private lemma cocycleVInv_add {n Γ : Type*} {L : ℕ} (s₀ : Γ) (π : Γ → Equiv.Perm n) (θ : Γ → n → ℂ)
    (ω : Fin (L + 1) → Γ) (m : ℕ) (v w : n → ℂ) :
    cocycleVInv s₀ π θ ω m (v + w) = cocycleVInv s₀ π θ ω m v + cocycleVInv s₀ π θ ω m w := by
  induction m with
  | zero => rfl
  | succ m ih => dsimp [cocycleVInv]; rw [ih, phasedPermOp_add]

private lemma cocycleVInv_smul {n Γ : Type*} {L : ℕ} (s₀ : Γ) (π : Γ → Equiv.Perm n) (θ : Γ → n → ℂ)
    (ω : Fin (L + 1) → Γ) (m : ℕ) (c : ℂ) (v : n → ℂ) :
    cocycleVInv s₀ π θ ω m (c • v) = c • cocycleVInv s₀ π θ ω m v := by
  induction m with
  | zero => rfl
  | succ m ih => dsimp [cocycleVInv]; rw [ih, phasedPermOp_smul]

private lemma cocycleVInv_sum {n Γ ι : Type*} {L : ℕ} (s₀ : Γ) (π : Γ → Equiv.Perm n)
    (θ : Γ → n → ℂ) (ω : Fin (L + 1) → Γ) (m : ℕ) (s : Finset ι) (f : ι → n → ℂ) :
    cocycleVInv s₀ π θ ω m (∑ k ∈ s, f k) = ∑ k ∈ s, cocycleVInv s₀ π θ ω m (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : (0 : n → ℂ) = (0 : ℂ) • (0 : n → ℂ) := (zero_smul ℂ _).symm
    conv_lhs => rw [h0, cocycleVInv_smul, zero_smul]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, cocycleVInv_add, ih, Finset.sum_insert ha]

private lemma sum_norm_rpow_cocycleV {n Γ : Type*} [Fintype n] {L : ℕ} (s₀ : Γ)
    (π : Γ → Equiv.Perm n) {θ : Γ → n → ℂ} (hθ : ∀ s i, ‖θ s i‖ = 1) (ω : Fin (L + 1) → Γ)
    (m : ℕ) (q : ℝ) (v : n → ℂ) :
    ∑ i : n, ‖cocycleV s₀ π θ ω m v i‖ ^ q = ∑ i : n, ‖v i‖ ^ q := by
  induction m generalizing v with
  | zero => rfl
  | succ m ih =>
    dsimp [cocycleV]
    rw [ih, sum_norm_rpow_phasedPermOpInv _ (hθ _)]

private lemma sum_norm_rpow_cocycleVInv {n Γ : Type*} [Fintype n] {L : ℕ} (s₀ : Γ)
    (π : Γ → Equiv.Perm n) {θ : Γ → n → ℂ} (hθ : ∀ s i, ‖θ s i‖ = 1) (ω : Fin (L + 1) → Γ)
    (m : ℕ) (q : ℝ) (v : n → ℂ) :
    ∑ i : n, ‖cocycleVInv s₀ π θ ω m v i‖ ^ q = ∑ i : n, ‖v i‖ ^ q := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp [cocycleVInv]
    rw [sum_norm_rpow_phasedPermOp _ (hθ _), ih]

private lemma cocycleUProd_insertNth_indep {n Γ : Type*} {L : ℕ} (s₀ : Γ) (π : Γ → Equiv.Perm n)
    (θ : Γ → n → ℂ) (a b : ℕ) (p : Fin (L + 1)) (hp : a + b ≤ p.1) (s₁ s₂ : Γ)
    (ω' : Fin L → Γ) (v : n → ℂ) :
    cocycleUProd s₀ π θ (Fin.insertNth p s₁ ω') a b v =
      cocycleUProd s₀ π θ (Fin.insertNth p s₂ ω') a b v := by
  induction b with
  | zero => rfl
  | succ b ih =>
    dsimp [cocycleUProd]
    have hp_lt : a + b < p.1 := by omega
    have hst : stepChoice s₀ (Fin.insertNth p s₁ ω') (a + b) =
        stepChoice s₀ (Fin.insertNth p s₂ ω') (a + b) := by
      have hlt : a + b < L + 1 := hp_lt.trans p.isLt
      dsimp only [stepChoice]
      split_ifs
      have hne : (⟨a + b, hlt⟩ : Fin (L + 1)) ≠ p :=
        fun h ↦ Nat.ne_of_lt hp_lt (congrArg Fin.val h)
      rcases Fin.exists_succAbove_eq hne with ⟨j, hj⟩
      rw [← hj, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    rw [hst, ih (Nat.le_of_lt hp_lt)]

private def finTupleSplitEquiv {Γ : Type*} {L : ℕ} (p : Fin (L + 1)) :
    (Fin (L + 1) → Γ) ≃ Γ × (Fin L → Γ) where
  toFun ω := (ω p, Fin.removeNth p ω)
  invFun x := Fin.insertNth p x.1 x.2
  left_inv ω := by simp
  right_inv x := by ext <;> simp

private lemma sum_prob_cocycleUProd {n Γ : Type*} [Fintype n] [DecidableEq n] [Fintype Γ]
    (s₀ : Γ) {L : ℕ} (M : Matrix n n ℂ) (μ : Γ → ℝ) (hμ1 : ∑ s : Γ, μ s = 1)
    (π : Γ → Equiv.Perm n) (θ : Γ → n → ℂ)
    (hM : ∀ i j, M i j = ∑ s : Γ, (μ s : ℂ) * (θ s i * (if π s i = j then 1 else 0)))
    (a b : ℕ) (hab : a + b ≤ L + 1) (v : n → ℂ) :
    ∑ ω : Fin (L + 1) → Γ,
      ((∏ t : Fin (L + 1), μ (ω t) : ℝ) : ℂ) • cocycleUProd s₀ π θ ω a b v =
      (M ^ b) *ᵥ v := by
  let P : (Fin (L + 1) → Γ) → ℝ := fun ω ↦ ∏ t : Fin (L + 1), μ (ω t)
  let Prest : (Fin L → Γ) → ℝ := fun ω' ↦ ∏ t : Fin L, μ (ω' t)
  have hP1 : ∑ ω : Fin (L + 1) → Γ, P ω = 1 := by
    change ∑ ω : Fin (L + 1) → Γ, ∏ t : Fin (L + 1), μ (ω t) = 1
    rw [← Fintype.prod_sum (fun _ s ↦ μ s)]
    simp [hμ1]
  induction b with
  | zero =>
    simp only [cocycleUProd, pow_zero, Matrix.one_mulVec, ← Finset.sum_smul]
    have hsum_c : (∑ ω : Fin (L + 1) → Γ, (P ω : ℂ)) = 1 := by
      have := congrArg Complex.ofReal hP1
      simpa using this
    change (∑ ω : Fin (L + 1) → Γ, (P ω : ℂ)) • v = v
    rw [hsum_c, one_smul]
  | succ b ih =>
    have hab' : a + b < L + 1 := by omega
    let p : Fin (L + 1) := ⟨a + b, hab'⟩
    let X : n → ℂ := ∑ ω' : Fin L → Γ,
      (Prest ω' : ℂ) • cocycleUProd s₀ π θ (Fin.insertNth p s₀ ω') a b v
    have hX : X = (M ^ b) *ᵥ v := by
      have h1 : ∀ s : Γ, X = ∑ ω' : Fin L → Γ,
          (Prest ω' : ℂ) • cocycleUProd s₀ π θ (Fin.insertNth p s ω') a b v := fun s ↦ by
        refine Finset.sum_congr rfl fun ω' _ ↦ ?_
        rw [cocycleUProd_insertNth_indep s₀ π θ a b p le_rfl s₀ s ω' v]
      have h2 : ∑ ω : Fin (L + 1) → Γ, (P ω : ℂ) • cocycleUProd s₀ π θ ω a b v = X := by
        have hsum_eq : ∑ ω : Fin (L + 1) → Γ, (P ω : ℂ) • cocycleUProd s₀ π θ ω a b v =
            ∑ x : Γ × (Fin L → Γ), (P (Fin.insertNth p x.1 x.2) : ℂ) •
              cocycleUProd s₀ π θ (Fin.insertNth p x.1 x.2) a b v := by
          refine Fintype.sum_equiv (finTupleSplitEquiv p) _ _ fun ω ↦ ?_
          have hω : Fin.insertNth p (ω p) (Fin.removeNth p ω) = ω :=
            (finTupleSplitEquiv p).left_inv ω
          change (P ω : ℂ) • cocycleUProd s₀ π θ ω a b v =
            (P (Fin.insertNth p (ω p) (Fin.removeNth p ω)) : ℂ) •
              cocycleUProd s₀ π θ (Fin.insertNth p (ω p) (Fin.removeNth p ω)) a b v
          rw [hω]
        rw [hsum_eq, Fintype.sum_prod_type]
        have hsplit : ∀ s : Γ, ∀ ω' : Fin L → Γ,
            P (Fin.insertNth p s ω') = μ s * Prest ω' := fun s ω' ↦ by
          dsimp [P, Prest]
          rw [Fin.prod_univ_succAbove _ p, Fin.insertNth_apply_same]
          congr 1
          exact Finset.prod_congr rfl fun t _ ↦ by rw [Fin.insertNth_apply_succAbove]
        have hinner : ∀ s : Γ,
            (∑ ω' : Fin L → Γ, (P (Fin.insertNth p s ω') : ℂ) •
              cocycleUProd s₀ π θ (Fin.insertNth p s ω') a b v) =
            (μ s : ℂ) • X := fun s ↦ by
          rw [h1 s, Finset.smul_sum]
          refine Finset.sum_congr rfl fun ω' _ ↦ ?_
          rw [hsplit s ω', smul_smul, Complex.ofReal_mul]
        simp_rw [hinner, ← Finset.sum_smul]
        have hμc : (∑ s : Γ, (μ s : ℂ)) = 1 := by
          have := congrArg Complex.ofReal hμ1
          simpa using this
        rw [hμc, one_smul]
      rw [← h2]
      exact ih hab'.le
    have hsum_eq' : ∑ ω : Fin (L + 1) → Γ, (P ω : ℂ) • cocycleUProd s₀ π θ ω a (b + 1) v =
        ∑ x : Γ × (Fin L → Γ), (P (Fin.insertNth p x.1 x.2) : ℂ) •
          cocycleUProd s₀ π θ (Fin.insertNth p x.1 x.2) a (b + 1) v := by
      refine Fintype.sum_equiv (finTupleSplitEquiv p) _ _ fun ω ↦ ?_
      have hω : Fin.insertNth p (ω p) (Fin.removeNth p ω) = ω :=
        (finTupleSplitEquiv p).left_inv ω
      change (P ω : ℂ) • cocycleUProd s₀ π θ ω a (b + 1) v =
        (P (Fin.insertNth p (ω p) (Fin.removeNth p ω)) : ℂ) •
          cocycleUProd s₀ π θ (Fin.insertNth p (ω p) (Fin.removeNth p ω)) a (b + 1) v
      rw [hω]
    rw [hsum_eq', Fintype.sum_prod_type]
    have hsplit : ∀ s : Γ, ∀ ω' : Fin L → Γ,
        P (Fin.insertNth p s ω') = μ s * Prest ω' := fun s ω' ↦ by
      dsimp [P, Prest]
      rw [Fin.prod_univ_succAbove _ p, Fin.insertNth_apply_same]
      congr 1
      exact Finset.prod_congr rfl fun t _ ↦ by rw [Fin.insertNth_apply_succAbove]
    have hstep_s : ∀ s : Γ,
        (∑ ω' : Fin L → Γ, (P (Fin.insertNth p s ω') : ℂ) •
          cocycleUProd s₀ π θ (Fin.insertNth p s ω') a (b + 1) v) =
        (μ s : ℂ) • phasedPermOp (π s) (θ s) X := fun s ↦ by
      have hstep : ∀ ω' : Fin L → Γ,
          (P (Fin.insertNth p s ω') : ℂ) •
            cocycleUProd s₀ π θ (Fin.insertNth p s ω') a (b + 1) v =
          (μ s : ℂ) • phasedPermOp (π s) (θ s)
            ((Prest ω' : ℂ) • cocycleUProd s₀ π θ (Fin.insertNth p s₀ ω') a b v) := fun ω' ↦ by
        dsimp [cocycleUProd]
        have hst : stepChoice s₀ (Fin.insertNth p s ω') (a + b) = s := by
          dsimp only [stepChoice]
          split_ifs
          simp [p]
        rw [hst, cocycleUProd_insertNth_indep s₀ π θ a b p le_rfl s s₀ ω' v]
        ext i
        simp only [phasedPermOp, Pi.smul_apply, Complex.real_smul, hsplit s ω']
        push_cast
        ring
      rw [Finset.sum_congr rfl fun ω' _ ↦ hstep ω', ← Finset.smul_sum]
      congr 1
      dsimp [X]
      ext i
      simp only [phasedPermOp, Finset.sum_apply, Pi.smul_apply, Finset.mul_sum]
    simp_rw [hstep_s]
    rw [hX, phasedPerm_sum_eq_mulVec M μ π θ hM, pow_succ', Matrix.mulVec_mulVec]

private lemma row_mellinTotalConv_cocycle_bound {n Γ : Type*} {R N : ℕ}
    (s₀ : Γ) (π : Γ → Equiv.Perm n) (θ : Γ → n → ℂ) (ω : Fin (R + N + 1) → Γ)
    {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) (u : ℝ) (v : n → ℂ) (i : n) :
    let G : ℤ → ℂ := fun z ↦
      if 0 ≤ z ∧ z < ((R + N + 1 : ℕ) : ℤ) then cocycleV s₀ π θ ω z.toNat v i else 0
    ∑ m ∈ Finset.Ico N (R + N + 1), ‖mellinTotalConv u N G (m : ℤ)‖ ^ q ≤
      mellinTotalConvConst q u ^ q *
        ∑ m ∈ Finset.range (R + N + 1), ‖cocycleV s₀ π θ ω m v i‖ ^ q := by
  intro G
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hc_pos : 0 < mellinTotalConvConst q u :=
    zero_lt_one.trans_le (one_le_mellinTotalConvConst q u)
  have hconv := eLpNorm_mellinTotalConv_le hq1 hq2 u N G
  let K₁ : Finset ℤ := Finset.Ico (0 : ℤ) ((R + N + 1 : ℕ) : ℤ)
  have hm_g : AEStronglyMeasurable G (Measure.count : Measure ℤ) :=
    (measurable_of_countable _).aestronglyMeasurable
  have hm_conv : AEStronglyMeasurable (mellinTotalConv u N G) (Measure.count : Measure ℤ) :=
    (measurable_of_countable _).aestronglyMeasurable
  have htsum_g : ∑' z : ℤ, ‖G z‖ₑ ^ q =
      ENNReal.ofReal (∑ m ∈ Finset.range (R + N + 1), ‖cocycleV s₀ π θ ω m v i‖ ^ q) := by
    have hsupp : ∀ z ∉ K₁, ‖G z‖ₑ ^ q = 0 := fun z hz ↦ by
      have hnot : ¬ (0 ≤ z ∧ z < ((R + N + 1 : ℕ) : ℤ)) := by
        rw [Finset.mem_Ico] at hz; exact hz
      have hGz : G z = 0 := by dsimp only [G]; split_ifs; rfl
      rw [hGz, eNorm_zero, ENNReal.zero_rpow_of_pos hq0]
    rw [tsum_eq_sum hsupp]
    have hIco : K₁ = (Finset.range (R + N + 1)).image (fun m : ℕ ↦ (m : ℤ)) := by
      ext z
      simp only [K₁, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hz; exact ⟨z.toNat, by omega, by omega⟩
      · rintro ⟨m, hm, rfl⟩; omega
    rw [hIco, Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective h),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hr : 0 ≤ (m : ℤ) ∧ (m : ℤ) < ((R + N + 1 : ℕ) : ℤ) := by omega
    have hGm : G (m : ℤ) = cocycleV s₀ π θ ω m v i := by
      have h1 : G (m : ℤ) = cocycleV s₀ π θ ω (m : ℤ).toNat v i := by
        dsimp only [G]; split_ifs; rfl
      simpa [Int.toNat_natCast] using h1
    rw [hGm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
  have htsum_conv_lt : ∑' z : ℤ, ‖mellinTotalConv u N G z‖ₑ ^ q ≤
      ENNReal.ofReal (mellinTotalConvConst q u ^ q *
        ∑ m ∈ Finset.range (R + N + 1), ‖cocycleV s₀ π θ ω m v i‖ ^ q) := by
    have hpq : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpq ENNReal.ofReal_ne_top hm_conv,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hpq ENNReal.ofReal_ne_top hm_g,
      ENNReal.toReal_ofReal hq0.le, lintegral_count, lintegral_count] at hconv
    have hpow := ENNReal.rpow_le_rpow hconv hq0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hc_pos.le hq0.le, htsum_g,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hc_pos.le q)] at hpow
    exact hpow
  have hsub : ENNReal.ofReal (∑ m ∈ Finset.Ico N (R + N + 1), ‖mellinTotalConv u N G (m : ℤ)‖ ^ q) ≤
      ∑' z : ℤ, ‖mellinTotalConv u N G z‖ₑ ^ q := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q)]
    have hinj : ∀ a ∈ Finset.Ico N (R + N + 1), ∀ b ∈ Finset.Ico N (R + N + 1),
        (a : ℤ) = (b : ℤ) → a = b := fun _ _ _ _ h ↦ Nat.cast_injective h
    calc ∑ m ∈ Finset.Ico N (R + N + 1), ENNReal.ofReal (‖mellinTotalConv u N G (m : ℤ)‖ ^ q)
        = ∑ z ∈ (Finset.Ico N (R + N + 1)).image (fun m : ℕ ↦ (m : ℤ)),
            ‖mellinTotalConv u N G z‖ₑ ^ q := by
          rw [Finset.sum_image hinj]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
      _ ≤ ∑' z : ℤ, ‖mellinTotalConv u N G z‖ₑ ^ q := sum_le_tsum _
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hc_pos.le q)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q))).mp
    (hsub.trans htsum_conv_lt)

private lemma finite_horizon_transference_bound {n Γ : Type*} [Fintype n] [DecidableEq n]
    [Fintype Γ] (s₀ : Γ) (M : Matrix n n ℂ) (μ : Γ → ℝ) (hμ0 : ∀ s, 0 ≤ μ s)
    (hμ1 : ∑ s : Γ, μ s = 1) (π : Γ → Equiv.Perm n) (θ : Γ → n → ℂ)
    (hθ : ∀ s i, ‖θ s i‖ = 1)
    (hM : ∀ i j, M i j = ∑ s : Γ, (μ s : ℂ) * (θ s i * (if π s i = j then 1 else 0)))
    {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) (u : ℝ) (N R : ℕ) (v : n → ℂ) :
    let y₀ := ∑ k ∈ Finset.range (N + 1), mellinTotalKernel u N (k : ℤ) • ((M ^ k) *ᵥ v)
    ((R + 1 : ℕ) : ℝ) * ∑ i : n, ‖y₀ i‖ ^ q ≤
      ((R + N + 1 : ℕ) : ℝ) * mellinTotalConvConst q u ^ q * ∑ i : n, ‖v i‖ ^ q := by
  intro y₀
  have hq0 : 0 < q := zero_lt_one.trans hq1
  let L : ℕ := R + N
  let P : (Fin (L + 1) → Γ) → ℝ := fun ω ↦ ∏ t : Fin (L + 1), μ (ω t)
  have hP0 : ∀ ω, 0 ≤ P ω := fun ω ↦ Finset.prod_nonneg fun t _ ↦ hμ0 (ω t)
  have hP1 : ∑ ω : Fin (L + 1) → Γ, P ω = 1 := by
    change ∑ ω : Fin (L + 1) → Γ, ∏ t : Fin (L + 1), μ (ω t) = 1
    rw [← Fintype.prod_sum (fun _ s ↦ μ s)]
    simp [hμ1]
  let G : (Fin (L + 1) → Γ) → ℤ → n → ℂ := fun ω m i ↦
    if 0 ≤ m ∧ m < ((R + N + 1 : ℕ) : ℤ) then cocycleV s₀ π θ ω m.toNat v i else 0
  let F : (Fin (L + 1) → Γ) → ℕ → n → ℂ := fun ω m ↦
    cocycleVInv s₀ π θ ω m (fun i ↦ mellinTotalConv u N (fun z ↦ G ω z i) (m : ℤ))
  have hF_avg : ∀ m ∈ Finset.Ico N (R + N + 1),
      ∑ ω : Fin (L + 1) → Γ, (P ω : ℂ) • F ω m = y₀ := fun m hm ↦ by
    rw [Finset.mem_Ico] at hm
    have hFm : ∀ ω : Fin (L + 1) → Γ, F ω m =
        ∑ k ∈ Finset.range (N + 1),
          mellinTotalKernel u N (k : ℤ) • cocycleUProd s₀ π θ ω (m - k) k v := fun ω ↦ by
      have hconv : (fun i ↦ mellinTotalConv u N (fun z ↦ G ω z i) (m : ℤ)) =
          ∑ k ∈ Finset.range (N + 1),
            mellinTotalKernel u N (k : ℤ) • cocycleV s₀ π θ ω (m - k) v := by
        ext i
        rw [mellinTotalConv_def, Finset.sum_apply]
        have hIcc : Finset.Icc (0 : ℤ) N =
            (Finset.range (N + 1)).image (fun k : ℕ ↦ (k : ℤ)) := by
          ext z
          simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · intro hz; exact ⟨z.toNat, by omega, by omega⟩
          · rintro ⟨k, hk, rfl⟩; omega
        rw [hIcc, Finset.sum_image (fun a _ b _ h ↦ Nat.cast_injective h)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        have hrange : 0 ≤ (m : ℤ) - (k : ℤ) ∧ (m : ℤ) - (k : ℤ) < ((R + N + 1 : ℕ) : ℤ) := by
          omega
        have htoNat : ((m : ℤ) - (k : ℤ)).toNat = m - k := by omega
        have hG : G ω ((m : ℤ) - (k : ℤ)) i = cocycleV s₀ π θ ω (m - k) v i := by
          have h1 : G ω ((m : ℤ) - (k : ℤ)) i =
              cocycleV s₀ π θ ω ((m : ℤ) - (k : ℤ)).toNat v i := by
            dsimp only [G]; split_ifs; rfl
          rw [h1, htoNat]
        rw [hG]
        rfl
      dsimp [F]
      rw [hconv, cocycleVInv_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hm_eq : m - k + k = m := by omega
      have hrec := cocycleVInv_add_cocycleV s₀ π hθ ω (m - k) k v
      rw [hm_eq] at hrec
      rw [cocycleVInv_smul, hrec]
    have hP_Fm : ∀ ω : Fin (L + 1) → Γ, (P ω : ℂ) • F ω m =
        ∑ k ∈ Finset.range (N + 1),
          (P ω : ℂ) • (mellinTotalKernel u N (k : ℤ) • cocycleUProd s₀ π θ ω (m - k) k v) :=
      fun ω ↦ by rw [hFm ω, Finset.smul_sum]
    rw [Finset.sum_congr rfl fun ω _ ↦ hP_Fm ω, Finset.sum_comm]
    dsimp [y₀]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    calc ∑ ω : Fin (L + 1) → Γ,
          (P ω : ℂ) • (mellinTotalKernel u N (k : ℤ) • cocycleUProd s₀ π θ ω (m - k) k v)
        = mellinTotalKernel u N (k : ℤ) • ∑ ω : Fin (L + 1) → Γ,
            (P ω : ℂ) • cocycleUProd s₀ π θ ω (m - k) k v := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          ext i
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
      _ = mellinTotalKernel u N (k : ℤ) • ((M ^ k) *ᵥ v) := by
          rw [sum_prob_cocycleUProd s₀ M μ hμ1 π θ hM (m - k) k (by dsimp [L]; omega) v]
  have hpt_jensen : ∀ m ∈ Finset.Ico N (R + N + 1), ∀ i : n,
      ‖y₀ i‖ ^ q ≤ ∑ ω : Fin (L + 1) → Γ, P ω * ‖F ω m i‖ ^ q := fun m hm i ↦ by
    rw [← hF_avg m hm, Finset.sum_apply]
    have htri : ‖∑ ω : Fin (L + 1) → Γ, ((P ω : ℂ) • F ω m) i‖ ≤
        ∑ ω : Fin (L + 1) → Γ, P ω * ‖F ω m i‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ω _ ↦ ?_)
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hP0 ω)]
    have hpow : ‖∑ ω : Fin (L + 1) → Γ, ((P ω : ℂ) • F ω m) i‖ ^ q ≤
        (∑ ω : Fin (L + 1) → Γ, P ω * ‖F ω m i‖) ^ q :=
      Real.rpow_le_rpow (norm_nonneg _) htri hq0.le
    exact hpow.trans (Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ P (fun ω ↦ ‖F ω m i‖)
      (fun ω _ ↦ hP0 ω) hP1 (fun ω _ ↦ norm_nonneg _) hq1.le)
  have hsum_m_bound : ∀ ω : Fin (L + 1) → Γ,
      ∑ m ∈ Finset.Ico N (R + N + 1), ∑ i : n, ‖F ω m i‖ ^ q ≤
        ((R + N + 1 : ℕ) : ℝ) * mellinTotalConvConst q u ^ q * ∑ i : n, ‖v i‖ ^ q := fun ω ↦ by
    have hF_iso : ∀ m : ℕ, ∑ i : n, ‖F ω m i‖ ^ q =
        ∑ i : n, ‖mellinTotalConv u N (fun z ↦ G ω z i) (m : ℤ)‖ ^ q := fun m ↦ by
      dsimp [F]
      exact sum_norm_rpow_cocycleVInv s₀ π hθ ω m q _
    rw [Finset.sum_congr rfl fun m _ ↦ hF_iso m, Finset.sum_comm]
    calc ∑ i : n, ∑ m ∈ Finset.Ico N (R + N + 1),
          ‖mellinTotalConv u N (fun z ↦ G ω z i) (m : ℤ)‖ ^ q
        ≤ ∑ i : n, mellinTotalConvConst q u ^ q *
            ∑ m ∈ Finset.range (R + N + 1), ‖cocycleV s₀ π θ ω m v i‖ ^ q :=
          Finset.sum_le_sum fun i _ ↦ row_mellinTotalConv_cocycle_bound s₀ π θ ω hq1 hq2 u v i
      _ = mellinTotalConvConst q u ^ q *
            ∑ m ∈ Finset.range (R + N + 1), ∑ i : n, ‖cocycleV s₀ π θ ω m v i‖ ^ q := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = mellinTotalConvConst q u ^ q *
            ∑ _m ∈ Finset.range (R + N + 1), ∑ i : n, ‖v i‖ ^ q := by
          congr 1
          refine Finset.sum_congr rfl fun m _ ↦ sum_norm_rpow_cocycleV s₀ π hθ ω m q v
      _ = ((R + N + 1 : ℕ) : ℝ) * mellinTotalConvConst q u ^ q * ∑ i : n, ‖v i‖ ^ q := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hcard : (Finset.Ico N (R + N + 1)).card = R + 1 := by
    rw [Nat.card_Ico]; omega
  have hswap :
      ∑ m ∈ Finset.Ico N (R + N + 1), ∑ i : n, ∑ ω : Fin (L + 1) → Γ, P ω * ‖F ω m i‖ ^ q =
      ∑ ω : Fin (L + 1) → Γ, P ω * ∑ m ∈ Finset.Ico N (R + N + 1), ∑ i : n, ‖F ω m i‖ ^ q := by
    calc ∑ m ∈ Finset.Ico N (R + N + 1), ∑ i : n, ∑ ω : Fin (L + 1) → Γ, P ω * ‖F ω m i‖ ^ q
        = ∑ m ∈ Finset.Ico N (R + N + 1), ∑ ω : Fin (L + 1) → Γ, ∑ i : n, P ω * ‖F ω m i‖ ^ q :=
          Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
      _ = ∑ ω : Fin (L + 1) → Γ, ∑ m ∈ Finset.Ico N (R + N + 1), ∑ i : n, P ω * ‖F ω m i‖ ^ q :=
          Finset.sum_comm
      _ = ∑ ω : Fin (L + 1) → Γ, P ω * ∑ m ∈ Finset.Ico N (R + N + 1), ∑ i : n, ‖F ω m i‖ ^ q := by
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          simp_rw [← Finset.mul_sum]
  calc ((R + 1 : ℕ) : ℝ) * ∑ i : n, ‖y₀ i‖ ^ q
      = ∑ _m ∈ Finset.Ico N (R + N + 1), ∑ i : n, ‖y₀ i‖ ^ q := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ ≤ ∑ m ∈ Finset.Ico N (R + N + 1), ∑ i : n, ∑ ω : Fin (L + 1) → Γ, P ω * ‖F ω m i‖ ^ q :=
        Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun i _ ↦ hpt_jensen m hm i
    _ = ∑ ω : Fin (L + 1) → Γ, P ω * ∑ m ∈ Finset.Ico N (R + N + 1), ∑ i : n, ‖F ω m i‖ ^ q :=
        hswap
    _ ≤ ∑ ω : Fin (L + 1) → Γ, P ω *
          (((R + N + 1 : ℕ) : ℝ) * mellinTotalConvConst q u ^ q * ∑ i : n, ‖v i‖ ^ q) :=
        Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hsum_m_bound ω) (hP0 ω)
    _ = ((R + N + 1 : ℕ) : ℝ) * mellinTotalConvConst q u ^ q * ∑ i : n, ‖v i‖ ^ q := by
        rw [← Finset.sum_mul, hP1, one_mul]

/-- Unweighted finite Coifman–Weiss transference: for any complex doubly substochastic matrix
`M : Matrix n n ℂ`, exponent $1 < q \le 2$, $u \in \mathbb{R}$, $N \in \mathbb{N}$, and vector
$v : n \to \mathbb{C}$, the discrete Mellin polynomial $\sum_{k=0}^N a_{u,N}(k) M^k v$ satisfies
the uniform $\ell^q(n)$ bound with constant `mellinTotalConvConst q u`. -/
theorem norm_pow_mellinTotalConv_matrix_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (hrow : ∀ i, ∑ j : n, ‖M i j‖ ≤ 1)
    (hcol : ∀ j, ∑ i : n, ‖M i j‖ ≤ 1) {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2)
    (u : ℝ) (N : ℕ) (v : n → ℂ) :
    ∑ i : n, ‖(∑ k ∈ Finset.range (N + 1),
        mellinTotalKernel u N (k : ℤ) • ((M ^ k) *ᵥ v)) i‖ ^ q ≤
      mellinTotalConvConst q u ^ q * ∑ i : n, ‖v i‖ ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hc_pos : 0 < mellinTotalConvConst q u :=
    zero_lt_one.trans_le (one_le_mellinTotalConvConst q u)
  obtain ⟨Γ, _, ⟨s₀⟩, μ, π, θ, hμ0, hμ1, hθ, hM⟩ :=
    Matrix.exists_convex_phasedPerm_of_doublySubstochastic M hrow hcol
  let y₀ : n → ℂ :=
    ∑ k ∈ Finset.range (N + 1), mellinTotalKernel u N (k : ℤ) • ((M ^ k) *ᵥ v)
  let LHS : ℝ := ∑ i : n, ‖y₀ i‖ ^ q
  let RHS : ℝ := mellinTotalConvConst q u ^ q * ∑ i : n, ‖v i‖ ^ q
  have hRHS : 0 ≤ RHS :=
    mul_nonneg (Real.rpow_nonneg hc_pos.le q)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) q)
  by_contra hlt
  push Not at hlt
  set d : ℝ := LHS - RHS
  have hd : 0 < d := sub_pos.mpr hlt
  obtain ⟨R, hRgt⟩ := exists_nat_gt ((N : ℝ) * RHS / d)
  have hnr : (N : ℝ) * RHS < ((R + 1 : ℕ) : ℝ) * d := by
    have hlt' : (N : ℝ) * RHS / d < ((R + 1 : ℕ) : ℝ) := by
      refine hRgt.trans_le ?_
      push_cast; linarith
    exact (div_lt_iff₀ hd).mp hlt'
  have hS := finite_horizon_transference_bound s₀ M μ hμ0 hμ1 π θ hθ hM hq1 hq2 u N R v
  have hcast : ((R + N + 1 : ℕ) : ℝ) = ((R + 1 : ℕ) : ℝ) + (N : ℝ) := by push_cast; ring
  rw [hcast] at hS
  dsimp [LHS, RHS, d] at hS hnr
  nlinarith

end FiniteMatrixTransference

/-! ### 3. Weighted Finite-Matrix Transference -/

section WeightedMatrixTransference

/-- Weighted $\ell^q(n, w)$ polynomial bound for `mellinTotalKernel u N` applied to a matrix $B$
with $\sum_j |B_{ij}| \le 1$ and $\sum_i w_i |B_{ij}| \le w_j$ ($w_i > 0$, $1 < q \le 2$). -/
theorem norm_pow_mellinTotalConv_weightedMatrix_le {n : Type*} [Fintype n] [DecidableEq n]
    (w : n → ℝ) (hw : ∀ i, 0 < w i) (B : Matrix n n ℂ)
    (hrow : ∀ i, ∑ j : n, ‖B i j‖ ≤ 1) (hcol : ∀ j, ∑ i : n, w i * ‖B i j‖ ≤ w j)
    {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) (u : ℝ) (N : ℕ) (v : n → ℂ) :
    ∑ i : n, w i * ‖(∑ k ∈ Finset.range (N + 1),
        mellinTotalKernel u N (k : ℤ) • ((B ^ k) *ᵥ v)) i‖ ^ q ≤
      mellinTotalConvConst q u ^ q * ∑ i : n, w i * ‖v i‖ ^ q := by
  classical
  rcases isEmpty_or_nonempty n with hE | hNE
  · simp
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hc_pos : 0 < mellinTotalConvConst q u :=
    zero_lt_one.trans_le (one_le_mellinTotalConvConst q u)
  let wmin : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  have hwmin_pos : 0 < wmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hw i
  let poly : ℝ → n → ℂ := fun r ↦
    ∑ k ∈ Finset.range (N + 1), (mellinTotalKernel u N (k : ℤ) * ((r ^ k : ℝ) : ℂ)) • ((B ^ k) *ᵥ v)
  have hdelta : ∀ m : ℕ,
      let δ : ℝ := 1 / ((m : ℝ) + 1)
      let r : ℝ := 1 / (1 + δ)
      ∑ i : n, w i * ‖poly r i‖ ^ q ≤
        (1 + δ) * mellinTotalConvConst q u ^ q * ∑ i : n, w i * ‖v i‖ ^ q := fun m ↦ by
    let δ : ℝ := 1 / ((m : ℝ) + 1)
    let r : ℝ := 1 / (1 + δ)
    have hδ : 0 < δ := by positivity
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    obtain ⟨D, hD⟩ := exists_nat_gt (1 / (δ * wmin))
    let D₁ : ℕ := max D 1
    have hD1_pos : (0 : ℝ) < D₁ := Nat.cast_pos.mpr (le_max_right D 1)
    have hDgt : 1 / (δ * wmin) < (D₁ : ℝ) := hD.trans_le (by exact_mod_cast le_max_left D 1)
    let mult : n → ℕ := fun i ↦ Nat.ceil ((D₁ : ℝ) * w i)
    have hmult_ge : ∀ i : n, (D₁ : ℝ) * w i ≤ (mult i : ℝ) := fun i ↦ Nat.le_ceil _
    have hmult_lt : ∀ i : n, (mult i : ℝ) < (D₁ : ℝ) * w i + 1 := fun i ↦
      Nat.ceil_lt_add_one (mul_nonneg hD1_pos.le (hw i).le)
    have hmult_le : ∀ i : n, (mult i : ℝ) ≤ (1 + δ) * ((D₁ : ℝ) * w i) := fun i ↦ by
      have hwle : wmin ≤ w i := Finset.inf'_le w (Finset.mem_univ i)
      have h1 : 1 < δ * ((D₁ : ℝ) * wmin) := by
        have h0 := (div_lt_iff₀ (mul_pos hδ hwmin_pos)).mp hDgt
        linarith
      have h2 : 1 < δ * ((D₁ : ℝ) * w i) :=
        h1.trans_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwle hD1_pos.le) hδ.le)
      linarith [hmult_lt i]
    have hmult_pos : ∀ i : n, (0 : ℝ) < mult i := fun i ↦
      (mul_pos hD1_pos (hw i)).trans_le (hmult_ge i)
    let Idx : Type _ := (i : n) × Fin (mult i)
    let Btilde : Matrix Idx Idx ℂ := Matrix.of fun x y ↦
      ((r / (mult y.1 : ℝ) : ℝ) : ℂ) * B x.1 y.1
    have hrow_t : ∀ x : Idx, ∑ y : Idx, ‖Btilde x y‖ ≤ 1 := fun x ↦ by
      have hsig : ∑ y : Idx, ‖Btilde x y‖ =
          ∑ j : n, ∑ _b : Fin (mult j), (r / (mult j : ℝ)) * ‖B x.1 j‖ := by
        refine (Fintype.sum_sigma (fun y : Idx ↦ ‖Btilde x y‖)).trans ?_
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun _b _ ↦ ?_
        simp only [Btilde, Matrix.of_apply, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg hr0 (hmult_pos j).le)]
      calc ∑ y : Idx, ‖Btilde x y‖
          = ∑ j : n, ∑ _b : Fin (mult j), (r / (mult j : ℝ)) * ‖B x.1 j‖ := hsig
        _ = ∑ j : n, (mult j : ℝ) * ((r / (mult j : ℝ)) * ‖B x.1 j‖) := by
            refine Finset.sum_congr rfl fun j _ ↦ by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ = r * ∑ j : n, ‖B x.1 j‖ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by field_simp [(hmult_pos j).ne']
        _ ≤ 1 * 1 := mul_le_mul hr1 (hrow x.1)
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one
        _ = 1 := one_mul _
    have hcol_t : ∀ y : Idx, ∑ x : Idx, ‖Btilde x y‖ ≤ 1 := fun y ↦ by
      have hsig : ∑ x : Idx, ‖Btilde x y‖ =
          ∑ i : n, ∑ _a : Fin (mult i), (r / (mult y.1 : ℝ)) * ‖B i y.1‖ := by
        refine (Fintype.sum_sigma (fun x : Idx ↦ ‖Btilde x y‖)).trans ?_
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun _a _ ↦ ?_
        simp only [Btilde, Matrix.of_apply, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg hr0 (hmult_pos y.1).le)]
      calc ∑ x : Idx, ‖Btilde x y‖
          = ∑ i : n, ∑ _a : Fin (mult i), (r / (mult y.1 : ℝ)) * ‖B i y.1‖ := hsig
        _ = ∑ i : n, (mult i : ℝ) * (r / (mult y.1 : ℝ)) * ‖B i y.1‖ := by
            refine Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
        _ ≤ ∑ i : n, (((D₁ : ℝ) * w i) / ((D₁ : ℝ) * w y.1)) * ‖B i y.1‖ := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have hnum : (mult i : ℝ) * r ≤ (D₁ : ℝ) * w i := by
              have hm := hmult_le i
              have h1d : 0 < 1 + δ := by positivity
              calc (mult i : ℝ) * r = (mult i : ℝ) / (1 + δ) := by dsimp [r]; ring
                _ ≤ (D₁ : ℝ) * w i := (div_le_iff₀ h1d).mpr (by linarith)
            have hden : (D₁ : ℝ) * w y.1 ≤ (mult y.1 : ℝ) := hmult_ge y.1
            calc (mult i : ℝ) * (r / (mult y.1 : ℝ))
                = ((mult i : ℝ) * r) / (mult y.1 : ℝ) := by ring
              _ ≤ ((D₁ : ℝ) * w i) / (mult y.1 : ℝ) :=
                  div_le_div_of_nonneg_right hnum (hmult_pos y.1).le
              _ ≤ ((D₁ : ℝ) * w i) / ((D₁ : ℝ) * w y.1) :=
                  div_le_div_of_nonneg_left (mul_nonneg hD1_pos.le (hw i).le)
                    (mul_pos hD1_pos (hw y.1)) hden
        _ = (∑ i : n, w i * ‖B i y.1‖) / w y.1 := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            field_simp [hD1_pos.ne', (hw y.1).ne']
        _ ≤ w y.1 / w y.1 := div_le_div_of_nonneg_right (hcol y.1) (hw y.1).le
        _ = 1 := div_self (hw y.1).ne'
    let lift : (n → ℂ) → (Idx → ℂ) := fun z x ↦ z x.1
    have hpow_lift : ∀ k : ℕ, (Btilde ^ k) *ᵥ lift v = lift ((r ^ k : ℝ) • ((B ^ k) *ᵥ v)) := by
      intro k
      induction k with
      | zero => simp [lift]
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
        ext ⟨i, a⟩
        have hstep_rhs : lift ((r ^ (k + 1) : ℝ) • ((B ^ (k + 1)) *ᵥ v)) ⟨i, a⟩ =
            ((r ^ (k + 1) : ℝ) : ℂ) * (B *ᵥ ((B ^ k) *ᵥ v)) i := by
          rw [pow_succ' B k, Matrix.mulVec_mulVec]
          simp only [lift, Pi.smul_apply, Complex.real_smul]
        rw [hstep_rhs]
        have hsig_mv : (Btilde *ᵥ lift ((r ^ k : ℝ) • ((B ^ k) *ᵥ v))) ⟨i, a⟩ =
            ∑ j : n, ∑ _b : Fin (mult j), ((r / (mult j : ℝ) : ℝ) : ℂ) * B i j *
              ((r ^ k : ℝ) * ((B ^ k) *ᵥ v) j) := by
          change (∑ y : Idx, Btilde ⟨i, a⟩ y * lift ((r ^ k : ℝ) • ((B ^ k) *ᵥ v)) y) = _
          refine (Fintype.sum_sigma (fun y : Idx ↦
            Btilde ⟨i, a⟩ y * lift ((r ^ k : ℝ) • ((B ^ k) *ᵥ v)) y)).trans ?_
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun _b _ ↦ ?_
          simp only [Btilde, Matrix.of_apply, lift, Pi.smul_apply, Complex.real_smul]
        rw [hsig_mv]
        have hstep : ∀ j : n,
            ∑ _b : Fin (mult j), ((r / (mult j : ℝ) : ℝ) : ℂ) * B i j *
              ((r ^ k : ℝ) * ((B ^ k) *ᵥ v) j) =
            ((r ^ (k + 1) : ℝ) : ℂ) * (B i j * ((B ^ k) *ᵥ v) j) := fun j ↦ by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          have hmne : ((mult j : ℕ) : ℂ) ≠ 0 := by
            refine Nat.cast_ne_zero.mpr fun hz ↦ ?_
            have hp := hmult_pos j
            rw [hz, Nat.cast_zero] at hp
            exact lt_irrefl _ hp
          push_cast
          field_simp [hmne]
          rw [pow_succ']
          ring
        rw [Finset.sum_congr rfl fun j _ ↦ hstep j, ← Finset.mul_sum]
        rfl
    have htrans := norm_pow_mellinTotalConv_matrix_le Btilde hrow_t hcol_t hq1 hq2 u N (lift v)
    have hlhs_eq : ∑ x : Idx, ‖(∑ k ∈ Finset.range (N + 1),
        mellinTotalKernel u N (k : ℤ) • ((Btilde ^ k) *ᵥ lift v)) x‖ ^ q =
        ∑ i : n, (mult i : ℝ) * ‖poly r i‖ ^ q := by
      have hvec : (∑ k ∈ Finset.range (N + 1),
          mellinTotalKernel u N (k : ℤ) • ((Btilde ^ k) *ᵥ lift v)) = lift (poly r) := by
        ext ⟨i, a⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hpow_lift, lift, poly,
          Complex.real_smul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hvec]
      refine (Fintype.sum_sigma (fun x : Idx ↦ ‖lift (poly r) x‖ ^ q)).trans ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [lift, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hrhs_eq : ∑ x : Idx, ‖lift v x‖ ^ q = ∑ i : n, (mult i : ℝ) * ‖v i‖ ^ q := by
      refine (Fintype.sum_sigma (fun x : Idx ↦ ‖lift v x‖ ^ q)).trans ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [lift, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hlhs_eq, hrhs_eq] at htrans
    have hlhs_lb : (D₁ : ℝ) * ∑ i : n, w i * ‖poly r i‖ ^ q ≤
        ∑ i : n, (mult i : ℝ) * ‖poly r i‖ ^ q := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hmult_ge i) (Real.rpow_nonneg (norm_nonneg _) q)
    have hrhs_ub : ∑ i : n, (mult i : ℝ) * ‖v i‖ ^ q ≤
        (1 + δ) * (D₁ : ℝ) * ∑ i : n, w i * ‖v i‖ ^ q := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc (mult i : ℝ) * ‖v i‖ ^ q
          ≤ ((1 + δ) * ((D₁ : ℝ) * w i)) * ‖v i‖ ^ q :=
            mul_le_mul_of_nonneg_right (hmult_le i) (Real.rpow_nonneg (norm_nonneg _) q)
        _ = (1 + δ) * (D₁ : ℝ) * (w i * ‖v i‖ ^ q) := by ring
    have hcomb : (D₁ : ℝ) * ∑ i : n, w i * ‖poly r i‖ ^ q ≤
        (D₁ : ℝ) * ((1 + δ) * mellinTotalConvConst q u ^ q * ∑ i : n, w i * ‖v i‖ ^ q) := by
      calc (D₁ : ℝ) * ∑ i : n, w i * ‖poly r i‖ ^ q
          ≤ ∑ i : n, (mult i : ℝ) * ‖poly r i‖ ^ q := hlhs_lb
        _ ≤ mellinTotalConvConst q u ^ q * ∑ i : n, (mult i : ℝ) * ‖v i‖ ^ q := htrans
        _ ≤ mellinTotalConvConst q u ^ q * ((1 + δ) * (D₁ : ℝ) * ∑ i : n, w i * ‖v i‖ ^ q) :=
            mul_le_mul_of_nonneg_left hrhs_ub (Real.rpow_nonneg hc_pos.le q)
        _ = (D₁ : ℝ) * ((1 + δ) * mellinTotalConvConst q u ^ q * ∑ i : n, w i * ‖v i‖ ^ q) := by
            ring
    exact le_of_mul_le_mul_left hcomb hD1_pos
  let fL : ℝ → ℝ := fun r ↦ ∑ i : n, w i * ‖poly r i‖ ^ q
  let fR : ℝ → ℝ := fun δ ↦ (1 + δ) * mellinTotalConvConst q u ^ q * ∑ i : n, w i * ‖v i‖ ^ q
  have hcont_L : Continuous fL := by
    have hterm : ∀ i : n, Continuous fun r : ℝ ↦ w i * ‖poly r i‖ ^ q := fun i ↦ by
      refine continuous_const.mul ?_
      have hpoly_i : Continuous fun r : ℝ ↦ poly r i := by
        dsimp [poly]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        fun_prop
      exact Continuous.rpow_const hpoly_i.norm (fun _ ↦ Or.inr hq0.le)
    dsimp [fL]
    fun_prop
  have hten_δ : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hten_r : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (1 + 1 / ((m : ℝ) + 1))) atTop (𝓝 (1 : ℝ)) := by
    have h : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (1 + 1 / ((m : ℝ) + 1))) atTop (𝓝 (1 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add hten_δ) (by norm_num)
    simpa using h
  have hten_L : Tendsto (fun m : ℕ ↦ fL (1 / (1 + 1 / ((m : ℝ) + 1)))) atTop (𝓝 (fL 1)) :=
    (hcont_L.tendsto 1).comp hten_r
  have hten_R : Tendsto (fun m : ℕ ↦ fR (1 / ((m : ℝ) + 1))) atTop (𝓝 (fR 0)) := by
    have hcont_R : Continuous fR := by dsimp [fR]; fun_prop
    exact (hcont_R.tendsto 0).comp hten_δ
  have hlim := le_of_tendsto_of_tendsto' hten_L hten_R hdelta
  have hpoly1 : poly 1 = ∑ k ∈ Finset.range (N + 1),
      mellinTotalKernel u N (k : ℤ) • ((B ^ k) *ᵥ v) := by
    dsimp [poly]
    refine Finset.sum_congr rfl fun k _ ↦ by simp
  simpa [fL, fR, hpoly1] using hlim

end WeightedMatrixTransference

end MeasureTheory
