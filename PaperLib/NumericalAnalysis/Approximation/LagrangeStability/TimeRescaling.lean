/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.Approximation.Lagrange
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.NumericalAnalysis.Approximation.LagrangeStability.Uniform

/-!
# Affine Time-Rescaling Bridges and Stability Witnesses

Affine time-rescaling change-of-variables, coordinate-frame multilinear norm bounds, Faà di Bruno
derivative control for time-rescaled parameterized trajectories, integrated $L^2$ interpolation
and nodal domination theorems, and explicit equidistant Lebesgue constant, midpoint sharpness, and
node-degeneracy examples, all proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.Lagrange.intervalIntegral_comp_div_mul`: affine time-rescaling change of variables.
* `PaperLib.Lagrange.norm_continuousMultilinearMap_prod_le_sum`: coordinate-frame operator-norm
  bound for multilinear maps on `ℝ × ℝ`.
* `PaperLib.Lagrange.iteratedDerivWithin_prod_eq`: componentwise iterated derivative formula for
  a smooth pair.
* `PaperLib.Lagrange.contDiffOn_affineTimeRescale`: smoothness of an affine time-rescaled
  parameterized function.
* `PaperLib.Lagrange.norm_iteratedDerivWithin_affineTimeRescale_sq_le`: Faà di Bruno derivative
  bound for affine time-rescaled functions.
* `PaperLib.Lagrange.integral_norm_sub_nodalReconstruct_affineTimeRescale_sq_le`: integrated $L^2$
  affine time-rescaled Lagrange interpolation error bound.
* `PaperLib.Lagrange.integral_norm_affineTimeRescale_sq_le`: integrated $L^2$ affine time-rescaled
  nodal domination inequality.
* `PaperLib.Lagrange.lebesgueSum_equidistantUnitNodes_one`,
  `PaperLib.Lagrange.lebesgueConstant_equidistantUnitNodes_one`,
  `PaperLib.Lagrange.lebesgueSum_equidistantUnitNodes_two_quarter`,
  `PaperLib.Lagrange.one_lt_lebesgueConstant_equidistantUnitNodes_two`,
  `PaperLib.Lagrange.nodalReconstruct_sq_midpoint_sharpness`,
  `PaperLib.Lagrange.lebesgueSum_affine_zero_step_ne`,
  `PaperLib.Lagrange.nodalReconstruct_colliding_const_ne`: exact unit and super-unit Lebesgue
  constant evaluations, quadratic midpoint sharpness, and zero-step / colliding-node examples.

## References

* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II*, Springer Series in
  Computational Mathematics, Springer, Berlin, 1996, `doi:10.1007/978-3-642-05221-7`.
* R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations:
  Steady-State and Time-Dependent Problems*, SIAM, Philadelphia, PA, 2007,
  `doi:10.1137/1.9780898717839`, ISBN 978-0-89871-629-0.
* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, SIAM, 2002,
  `doi:10.1137/1.9780898718027`.
* B. A. Ibrahimoglu, *Lebesgue functions and Lebesgue constants in polynomial interpolation*,
  J. Inequal. Appl. (2016), `doi:10.1186/s13660-016-1030-3`.

## Tags

Lagrange interpolation, time rescaling, Faà di Bruno, Lebesgue constant, Sobolev error
-/

public section

open MeasureTheory

namespace PaperLib

section BasisHelpers

open scoped Polynomial

private lemma eval_basis_zero_one_zero (τ : ℝ) :
    (Lagrange.basis Finset.univ ![(0 : ℝ), 1] 0).eval τ = 1 - τ := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Lagrange.basis_pair_left (by decide : (0 : Fin 2) ≠ 1), Lagrange.basisDivisor]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  ring

private lemma eval_basis_zero_one_one (τ : ℝ) :
    (Lagrange.basis Finset.univ ![(0 : ℝ), 1] 1).eval τ = τ := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Lagrange.basis_pair_right (by decide : (0 : Fin 2) ≠ 1), Lagrange.basisDivisor]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  ring

private lemma lebesgueSum_zero_half_one_quarter :
    Lagrange.lebesgueSum ![(0 : ℝ), 1 / 2, 1] (1 / 4 : ℝ) = 5 / 4 := by
  rw [Lagrange.lebesgueSum_apply, Fin.sum_univ_three]
  simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have he1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have he2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  rw [he0, he1, he2, Finset.prod_pair (by decide), Finset.prod_pair (by decide),
    Finset.prod_pair (by decide)]
  norm_num

private lemma eval_basis_zero_h_one {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    (Lagrange.basis Finset.univ ![(0 : ℝ), h] 1).eval t = t / h := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Lagrange.basis_pair_right (by decide : (0 : Fin 2) ≠ 1), Lagrange.basisDivisor]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  field_simp [hh]; ring

private lemma basis_zero_zero (j : Fin 2) :
    Lagrange.basis Finset.univ ![(0 : ℝ), 0] j = 0 := by
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  fin_cases j <;> simp [Lagrange.basis, he0, he1, Lagrange.basisDivisor_self]

end BasisHelpers

open Lagrange

namespace Lagrange

/-! ### Affine time-rescaling change-of-variables and smooth derivative bridge -/

section TimeRescalingBridge

/-- **Affine time-rescaling change of variables**: for nonzero `Tμ, Tα : ℝ`,
`∫ s in (0 : ℝ)..Tα, g ((Tμ / Tα) * s) = (Tα / Tμ) • ∫ t in (0 : ℝ)..Tμ, g t`. -/
theorem intervalIntegral_comp_div_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Tμ Tα : ℝ} (hTμ : Tμ ≠ 0) (hTα : Tα ≠ 0) (g : ℝ → E) :
    ∫ s in (0 : ℝ)..Tα, g ((Tμ / Tα) * s) = (Tα / Tμ) • ∫ t in (0 : ℝ)..Tμ, g t := by
  have hc : Tμ / Tα ≠ 0 := div_ne_zero hTμ hTα
  rw [intervalIntegral.integral_comp_mul_left (f := g) hc, mul_zero,
    div_mul_cancel₀ _ hTα, inv_div]

/-- Coordinate-frame operator-norm bound for multilinear maps on `ℝ × ℝ`:
`‖A‖ ≤ ∑ ε : Fin k → Fin 2, ‖A (fun r ↦ if ε r = 0 then (1, 0) else (0, 1))‖`. -/
theorem norm_continuousMultilinearMap_prod_le_sum {k : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝ × ℝ) E) :
    ‖A‖ ≤ ∑ ε : Fin k → Fin 2, ‖A (fun r ↦ if ε r = 0 then (1, 0) else (0, 1))‖ := by
  let e : Fin 2 → ℝ × ℝ := fun b ↦ if b = 0 then (1, 0) else (0, 1)
  let c : (ℝ × ℝ) → Fin 2 → ℝ := fun w b ↦ if b = 0 then w.1 else w.2
  refine A.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun w ↦ ?_
  have hw : w = fun r ↦ ∑ b : Fin 2, c (w r) b • e b := funext fun r ↦ by
    rw [Fin.sum_univ_two]
    ext <;> simp [c, e]
  have hsum : A w = ∑ ε : Fin k → Fin 2, (∏ r, c (w r) (ε r)) • A (fun r ↦ e (ε r)) := by
    conv_lhs => rw [hw]
    change A.toMultilinearMap (fun r ↦ ∑ b : Fin 2, c (w r) b • e b) = _
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    exact A.map_smul_univ (fun r ↦ c (w r) (ε r)) (fun r ↦ e (ε r))
  have hprod_le : ∀ ε : Fin k → Fin 2, |∏ r, c (w r) (ε r)| ≤ ∏ r, ‖w r‖ := fun ε ↦ by
    rw [Finset.abs_prod]
    gcongr with r
    change |c (w r) (ε r)| ≤ max |(w r).1| |(w r).2|
    dsimp [c]
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  calc ‖A w‖
      = ‖∑ ε : Fin k → Fin 2, (∏ r, c (w r) (ε r)) • A (fun r ↦ e (ε r))‖ := by rw [hsum]
    _ ≤ ∑ ε : Fin k → Fin 2, ‖(∏ r, c (w r) (ε r)) • A (fun r ↦ e (ε r))‖ := norm_sum_le _ _
    _ = ∑ ε : Fin k → Fin 2, |∏ r, c (w r) (ε r)| * ‖A (fun r ↦ e (ε r))‖ := by
          simp_rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ ε : Fin k → Fin 2, (∏ r, ‖w r‖) * ‖A (fun r ↦ e (ε r))‖ := by
          gcongr with ε; exact hprod_le ε
    _ = (∑ ε : Fin k → Fin 2, ‖A (fun r ↦ e (ε r))‖) * ∏ r, ‖w r‖ := by
          rw [← Finset.mul_sum, mul_comm]

/-- Componentwise iterated derivative formula for a smooth pair `μ ↦ (f₁ μ, f₂ μ)` on a
`UniqueDiffOn` set `S`. -/
theorem iteratedDerivWithin_prod_eq {k : ℕ} {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiffOn ℝ k f₁ S) (hf₂ : ContDiffOn ℝ k f₂ S)
    {μ : ℝ} (hμ : μ ∈ S) :
    iteratedDerivWithin k (fun ν ↦ (f₁ ν, f₂ ν)) S μ =
      (iteratedDerivWithin k f₁ S μ, iteratedDerivWithin k f₂ S μ) := by
  have hprod : ContDiffWithinAt ℝ k (fun ν ↦ (f₁ ν, f₂ ν)) S μ := (hf₁.prodMk hf₂) μ hμ
  have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDerivWithin_comp_left hprod hS hμ le_rfl
  have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDerivWithin_comp_left hprod hS hμ le_rfl
  ext
  · exact (congrArg (fun m ↦ m (fun _ ↦ 1)) h1).symm
  · exact (congrArg (fun m ↦ m (fun _ ↦ 1)) h2).symm

/-- Smoothness of the affine time-rescaled function `μ ↦ v μ ((T μ / T α) * s)` on
`Set.Icc α₁ α₂`. -/
theorem contDiffOn_affineTimeRescale {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α₁ α₂ α s : ℝ} {T : ℝ → ℝ} {v : ℝ → ℝ → E} {U : Set (ℝ × ℝ)}
    (hT : ContDiffOn ℝ m T (Set.Icc α₁ α₂)) (hv : ContDiffOn ℝ m (Function.uncurry v) U)
    (hmaps : ∀ μ ∈ Set.Icc α₁ α₂, (μ, (T μ / T α) * s) ∈ U) :
    ContDiffOn ℝ m (fun μ ↦ v μ ((T μ / T α) * s)) (Set.Icc α₁ α₂) := by
  have hγ : ContDiffOn ℝ m (fun μ ↦ (μ, (T μ / T α) * s)) (Set.Icc α₁ α₂) :=
    contDiffOn_id.prodMk ((hT.div_const (T α)).mul contDiffOn_const)
  exact hv.comp hγ hmaps

private lemma mem_range_emb_iff_index_eq {n : ℕ} (a : OrderedFinpartition n)
    (i : Fin a.length) (j : Fin n) :
    j ∈ Set.range (a.emb i) ↔ a.index j = i := by
  constructor
  · rintro ⟨r, rfl⟩
    by_contra hne
    exact a.emb_ne_emb_of_ne hne (a.emb_invEmbedding _)
  · intro hij
    have hinv := a.emb_invEmbedding j
    subst hij
    exact ⟨_, hinv⟩

private lemma card_orderedFinpartition_le (n : ℕ) :
    Fintype.card (OrderedFinpartition n) ≤ n ^ n := by
  let partIdx : OrderedFinpartition n → (Fin n → Fin n) := fun c j ↦
    ⟨(c.index j).val, Nat.lt_of_lt_of_le (c.index j).isLt c.length_le⟩
  have hinj : Function.Injective partIdx := by
    intro c₁ c₂ heq
    have hidx : ∀ j : Fin n, (c₁.index j).val = (c₂.index j).val := fun j ↦
      congrArg Fin.val (congrFun heq j)
    have hlen_le : ∀ a b : OrderedFinpartition n,
        (∀ j : Fin n, (a.index j).val = (b.index j).val) → a.length ≤ b.length := fun a b hab ↦ by
      by_contra hnot
      have hlt : b.length < a.length := not_le.mp hnot
      let i₀ : Fin a.length := ⟨b.length, hlt⟩
      let j₀ : Fin n := a.emb i₀ ⟨0, a.partSize_pos i₀⟩
      have hi_eq : a.index j₀ = i₀ := (mem_range_emb_iff_index_eq a i₀ j₀).mp ⟨_, rfl⟩
      have hval := hab j₀
      rw [hi_eq] at hval
      exact absurd (hval ▸ (b.index j₀).isLt) (Nat.lt_irrefl _)
    have hlen : c₁.length = c₂.length := le_antisymm (hlen_le c₁ c₂ hidx)
      (hlen_le c₂ c₁ fun j ↦ (hidx j).symm)
    have hrange_eq : ∀ i : Fin c₁.length,
        Set.range (c₁.emb i) = Set.range (c₂.emb ⟨i.val, hlen ▸ i.isLt⟩) := fun i ↦ by
      ext j
      rw [mem_range_emb_iff_index_eq, mem_range_emb_iff_index_eq, Fin.ext_iff, Fin.ext_iff, hidx]
    have hps : ∀ i : Fin c₁.length, c₁.partSize i = c₂.partSize ⟨i.val, hlen ▸ i.isLt⟩ :=
      fun i ↦ by
      have h1 : Nat.card (Set.range (c₁.emb i)) = c₁.partSize i := by
        simpa using Nat.card_range_of_injective (c₁.emb_strictMono i).injective
      have h2 : Nat.card (Set.range (c₂.emb ⟨i.val, hlen ▸ i.isLt⟩)) =
          c₂.partSize ⟨i.val, hlen ▸ i.isLt⟩ := by
        simpa using Nat.card_range_of_injective
          (c₂.emb_strictMono ⟨i.val, hlen ▸ i.isLt⟩).injective
      rw [← h1, ← h2, hrange_eq i]
    rcases c₁ with ⟨l₁, p₁, hp₁, e₁, he₁, hparts₁, hdisj₁, hcov₁⟩
    rcases c₂ with ⟨l₂, p₂, hp₂, e₂, he₂, hparts₂, hdisj₂, hcov₂⟩
    dsimp only at hlen hps hrange_eq
    subst hlen
    have hp_eq : p₁ = p₂ := funext hps
    subst hp_eq
    have he_eq : e₁ = e₂ := funext fun i ↦
      ((he₁ i).range_inj_of_wellFoundedLT (he₂ i)).mp (hrange_eq i)
    subst he_eq
    rfl
  calc Fintype.card (OrderedFinpartition n)
      ≤ Fintype.card (Fin n → Fin n) := Fintype.card_le_of_injective partIdx hinj
    _ = n ^ n := by simp

/-- **Faà di Bruno derivative bound for affine time-rescaled functions**:
for `α₁ < α₂`, `m : ℕ`, `T ∈ C^m([α₁, α₂])` with `0 < T α` and `|T^{(p)}| ≤ BT` (`1 ≤ p ≤ m`),
`s ∈ [0, T α]`, and `v ∈ C^m(U; E)` on a `UniqueDiffOn` set `U` containing `(μ, (T μ / T α) * s)`,
`‖iteratedDerivWithin m (fun ν ↦ v ν ((T ν / T α) * s)) (Set.Icc α₁ α₂) μ‖ ^ 2 ≤
  (m : ℝ) ^ (2 * m) * (max 1 BT) ^ (2 * m) *
    ∑ k ∈ Finset.range (m + 1),
      ‖iteratedFDerivWithin ℝ k (Function.uncurry v) U (μ, (T μ / T α) * s)‖ ^ 2`. -/
theorem norm_iteratedDerivWithin_affineTimeRescale_sq_le {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {α₁ α₂ α s BT : ℝ} (hα : α₁ < α₂)
    {T : ℝ → ℝ} (hT : ContDiffOn ℝ m T (Set.Icc α₁ α₂)) (hTα : 0 < T α)
    (hs : s ∈ Set.Icc (0 : ℝ) (T α))
    (hT_deriv : ∀ p : ℕ, 1 ≤ p → p ≤ m → ∀ μ ∈ Set.Icc α₁ α₂,
      |iteratedDerivWithin p T (Set.Icc α₁ α₂) μ| ≤ BT)
    {v : ℝ → ℝ → E} {U : Set (ℝ × ℝ)} (hU : UniqueDiffOn ℝ U)
    (hv : ContDiffOn ℝ m (Function.uncurry v) U)
    (hmaps : ∀ μ ∈ Set.Icc α₁ α₂, (μ, (T μ / T α) * s) ∈ U)
    {μ : ℝ} (hμ : μ ∈ Set.Icc α₁ α₂) :
    ‖iteratedDerivWithin m (fun ν ↦ v ν ((T ν / T α) * s)) (Set.Icc α₁ α₂) μ‖ ^ 2 ≤
      ((m : ℝ) ^ (2 * m)) * (max 1 BT) ^ (2 * m) *
        ∑ k ∈ Finset.range (m + 1),
          ‖iteratedFDerivWithin ℝ k (Function.uncurry v) U (μ, (T μ / T α) * s)‖ ^ 2 := by
  let γ : ℝ → ℝ × ℝ := fun ν ↦ (ν, (T ν / T α) * s)
  have hγ_cd : ContDiffOn ℝ m γ (Set.Icc α₁ α₂) :=
    contDiffOn_id.prodMk ((hT.div_const (T α)).mul contDiffOn_const)
  have hS : UniqueDiffOn ℝ (Set.Icc α₁ α₂) := uniqueDiffOn_Icc hα
  have hcomp_eq : (fun ν ↦ v ν ((T ν / T α) * s)) = Function.uncurry v ∘ γ := rfl
  rw [hcomp_eq]
  cases m with
  | zero =>
    simp [iteratedDerivWithin_zero, γ]
  | succ m' =>
    set m := m' + 1
    -- Step 1: Bound the derivatives `‖γ^{(p)}(μ)‖` for `1 ≤ p ≤ m` by `max 1 BT`.
    have hD_le : ∀ p : ℕ, 1 ≤ p → p ≤ m →
        ‖iteratedDerivWithin p γ (Set.Icc α₁ α₂) μ‖ ≤ max 1 BT := fun p hp1 hpm ↦ by
      have hT_p : ContDiffOn ℝ p (fun ν ↦ (T ν / T α) * s) (Set.Icc α₁ α₂) :=
        ((hT.of_le (by exact_mod_cast hpm)).div_const (T α)).mul contDiffOn_const
      change ‖iteratedDerivWithin p (fun ν ↦ (id ν, (T ν / T α) * s)) (Set.Icc α₁ α₂) μ‖ ≤
        max 1 BT
      rw [iteratedDerivWithin_prod_eq hS (contDiffOn_id.of_le le_top) hT_p hμ, Prod.norm_def,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have hid : |iteratedDerivWithin p id (Set.Icc α₁ α₂) μ| ≤ 1 := by
        rw [iteratedDerivWithin_id hμ hS]
        split_ifs <;> first | omega | norm_num
      have hsc_rew : (fun ν ↦ (T ν / T α) * s) = fun ν ↦ (s / T α) * T ν := funext fun ν ↦ by
        ring
      have hsc_abs : |s / T α| ≤ 1 := by
        rw [abs_of_nonneg (div_nonneg hs.1 hTα.le), div_le_one hTα]
        exact hs.2
      have hT2 : |iteratedDerivWithin p (fun ν ↦ (T ν / T α) * s) (Set.Icc α₁ α₂) μ| ≤ BT := by
        rw [hsc_rew, iteratedDerivWithin_const_mul_field]
        calc |s / T α * iteratedDerivWithin p T (Set.Icc α₁ α₂) μ|
            = |s / T α| * |iteratedDerivWithin p T (Set.Icc α₁ α₂) μ| := abs_mul _ _
          _ ≤ 1 * BT := mul_le_mul hsc_abs (hT_deriv p hp1 hpm μ hμ) (abs_nonneg _) zero_le_one
          _ = BT := one_mul BT
      exact max_le (hid.trans (le_max_left _ _)) (hT2.trans (le_max_right _ _))
    -- Step 2: Apply Faà di Bruno over `OrderedFinpartition m` and bound each multilinear term.
    have hfaa := iteratedDerivWithin_vcomp_eq_sum_orderedFinpartition
      (hv (γ μ) (hmaps μ hμ)) (hγ_cd μ hμ) hU hS hμ hmaps le_rfl
    have hnorm_sum : ‖iteratedDerivWithin m (Function.uncurry v ∘ γ) (Set.Icc α₁ α₂) μ‖ ≤
        (max 1 BT) ^ m * ∑ c : OrderedFinpartition m,
          ‖iteratedFDerivWithin ℝ c.length (Function.uncurry v) U (γ μ)‖ := by
      rw [hfaa]
      calc ‖∑ c : OrderedFinpartition m, iteratedFDerivWithin ℝ c.length (Function.uncurry v) U
              (γ μ) fun j ↦ iteratedDerivWithin (c.partSize j) γ (Set.Icc α₁ α₂) μ‖
          ≤ ∑ c : OrderedFinpartition m, ‖iteratedFDerivWithin ℝ c.length (Function.uncurry v) U
              (γ μ) fun j ↦ iteratedDerivWithin (c.partSize j) γ (Set.Icc α₁ α₂) μ‖ :=
            norm_sum_le _ _
        _ ≤ ∑ c : OrderedFinpartition m, ‖iteratedFDerivWithin ℝ c.length (Function.uncurry v) U
              (γ μ)‖ * ∏ j : Fin c.length,
                ‖iteratedDerivWithin (c.partSize j) γ (Set.Icc α₁ α₂) μ‖ := by
            gcongr with c
            exact ContinuousMultilinearMap.le_opNorm _ _
        _ ≤ ∑ c : OrderedFinpartition m, ‖iteratedFDerivWithin ℝ c.length (Function.uncurry v) U
              (γ μ)‖ * (max 1 BT) ^ m := by
            gcongr with c
            calc ∏ j : Fin c.length, ‖iteratedDerivWithin (c.partSize j) γ (Set.Icc α₁ α₂) μ‖
                ≤ ∏ _j : Fin c.length, max 1 BT := by
                  gcongr with j
                  exact hD_le (c.partSize j) (c.partSize_pos j) (c.partSize_le j)
              _ = (max 1 BT) ^ c.length := by simp
              _ ≤ (max 1 BT) ^ m :=
                  pow_le_pow_right₀ (le_max_left 1 BT) c.length_le
        _ = (max 1 BT) ^ m * ∑ c : OrderedFinpartition m,
              ‖iteratedFDerivWithin ℝ c.length (Function.uncurry v) U (γ μ)‖ := by
            rw [← Finset.sum_mul, mul_comm]
    -- Step 3: Square via Cauchy–Schwarz and bound `#(OrderedFinpartition m) ≤ m ^ m`.
    have hcs : (∑ c : OrderedFinpartition m,
          ‖iteratedFDerivWithin ℝ c.length (Function.uncurry v) U (γ μ)‖) ^ 2 ≤
        (Fintype.card (OrderedFinpartition m) : ℝ) * ∑ c : OrderedFinpartition m,
          ‖iteratedFDerivWithin ℝ c.length (Function.uncurry v) U (γ μ)‖ ^ 2 := by
      simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun c : OrderedFinpartition m ↦
          ‖iteratedFDerivWithin ℝ c.length (Function.uncurry v) U (γ μ)‖))
    have hterm_le : ∀ c : OrderedFinpartition m,
        ‖iteratedFDerivWithin ℝ c.length (Function.uncurry v) U (γ μ)‖ ^ 2 ≤
          ∑ k ∈ Finset.range (m + 1),
            ‖iteratedFDerivWithin ℝ k (Function.uncurry v) U (γ μ)‖ ^ 2 := fun c ↦
      Finset.single_le_sum
        (f := fun k ↦ ‖iteratedFDerivWithin ℝ k (Function.uncurry v) U (γ μ)‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le c.length_le))
    have hcard_le : (Fintype.card (OrderedFinpartition m) : ℝ) ≤ (m : ℝ) ^ m := by
      exact_mod_cast card_orderedFinpartition_le m
    calc ‖iteratedDerivWithin m (Function.uncurry v ∘ γ) (Set.Icc α₁ α₂) μ‖ ^ 2
        ≤ ((max 1 BT) ^ m * ∑ c : OrderedFinpartition m,
            ‖iteratedFDerivWithin ℝ c.length (Function.uncurry v) U (γ μ)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_sum 2
      _ = (max 1 BT) ^ (2 * m) * (∑ c : OrderedFinpartition m,
            ‖iteratedFDerivWithin ℝ c.length (Function.uncurry v) U (γ μ)‖) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm m 2]
      _ ≤ (max 1 BT) ^ (2 * m) * ((Fintype.card (OrderedFinpartition m) : ℝ) *
            ∑ c : OrderedFinpartition m,
              ‖iteratedFDerivWithin ℝ c.length (Function.uncurry v) U (γ μ)‖ ^ 2) := by
          gcongr
      _ ≤ (max 1 BT) ^ (2 * m) * ((Fintype.card (OrderedFinpartition m) : ℝ) *
            ((Fintype.card (OrderedFinpartition m) : ℝ) * ∑ k ∈ Finset.range (m + 1),
              ‖iteratedFDerivWithin ℝ k (Function.uncurry v) U (γ μ)‖ ^ 2)) := by
          gcongr
          calc ∑ c : OrderedFinpartition m,
                ‖iteratedFDerivWithin ℝ c.length (Function.uncurry v) U (γ μ)‖ ^ 2
              ≤ ∑ _c : OrderedFinpartition m, ∑ k ∈ Finset.range (m + 1),
                  ‖iteratedFDerivWithin ℝ k (Function.uncurry v) U (γ μ)‖ ^ 2 :=
                Finset.sum_le_sum fun c _ ↦ hterm_le c
            _ = (Fintype.card (OrderedFinpartition m) : ℝ) * ∑ k ∈ Finset.range (m + 1),
                  ‖iteratedFDerivWithin ℝ k (Function.uncurry v) U (γ μ)‖ ^ 2 := by
                simp
      _ ≤ (max 1 BT) ^ (2 * m) * (((m : ℝ) ^ m) * (((m : ℝ) ^ m) *
            ∑ k ∈ Finset.range (m + 1),
              ‖iteratedFDerivWithin ℝ k (Function.uncurry v) U (γ μ)‖ ^ 2)) := by
          gcongr
      _ = ((m : ℝ) ^ (2 * m)) * (max 1 BT) ^ (2 * m) *
            ∑ k ∈ Finset.range (m + 1),
              ‖iteratedFDerivWithin ℝ k (Function.uncurry v) U (μ, (T μ / T α) * s)‖ ^ 2 := by
          rw [← mul_assoc ((m : ℝ) ^ m), ← pow_add, show m + m = 2 * m by ring]
          dsimp only [γ]
          ring

private lemma affineTimeRescale_mem_of_mem {α₁ α₂ α Tmin Tmax : ℝ}
    {T : ℝ → ℝ} (hT_min : 0 < Tmin) (hT_bounds : ∀ μ ∈ Set.Icc α₁ α₂, T μ ∈ Set.Icc Tmin Tmax)
    {U : Set (ℝ × ℝ)} (hU_mem : ∀ μ ∈ Set.Icc α₁ α₂, ∀ t ∈ Set.Icc (0 : ℝ) (T μ), (μ, t) ∈ U)
    (hα_mem : α ∈ Set.Icc α₁ α₂) {μ : ℝ} (hμ : μ ∈ Set.Icc α₁ α₂)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (T α)) :
    (μ, (T μ / T α) * s) ∈ U := by
  have hTα : 0 < T α := lt_of_lt_of_le hT_min (hT_bounds α hα_mem).1
  have hTμ : 0 < T μ := lt_of_lt_of_le hT_min (hT_bounds μ hμ).1
  refine hU_mem μ hμ _ ⟨mul_nonneg (div_nonneg hTμ.le hTα.le) hs.1, ?_⟩
  calc (T μ / T α) * s ≤ (T μ / T α) * T α :=
        mul_le_mul_of_nonneg_left hs.2 (div_nonneg hTμ.le hTα.le)
    _ = T μ := div_mul_cancel₀ _ hTα.ne'

private lemma continuousOn_nodalReconstruct_affineTimeRescale {M : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {α₁ α₂ α Tmin Tmax : ℝ}
    (hα_mem : α ∈ Set.Icc α₁ α₂) {ξ : Fin (M + 1) → ℝ} (hξ_mem : ∀ j, ξ j ∈ Set.Icc α₁ α₂)
    {T : ℝ → ℝ} (hT_min : 0 < Tmin) (hT_bounds : ∀ μ ∈ Set.Icc α₁ α₂, T μ ∈ Set.Icc Tmin Tmax)
    {v : ℝ → ℝ → E} {U : Set (ℝ × ℝ)} (hv_cont : ContinuousOn (Function.uncurry v) U)
    (hU_mem : ∀ μ ∈ Set.Icc α₁ α₂, ∀ t ∈ Set.Icc (0 : ℝ) (T μ), (μ, t) ∈ U) :
    ContinuousOn (fun s ↦ nodalReconstruct ξ (fun j ↦ v (ξ j) ((T (ξ j) / T α) * s)) α)
      (Set.Icc (0 : ℝ) (T α)) := by
  simp_rw [nodalReconstruct_apply]
  refine continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.smul ?_
  exact hv_cont.comp (continuousOn_const.prodMk (continuousOn_const.mul continuousOn_id))
    fun s hs ↦ affineTimeRescale_mem_of_mem hT_min hT_bounds hU_mem hα_mem (hξ_mem j) hs

/-- **Integrated $L^2$ affine time-rescaled Lagrange interpolation error bound**:
combines the Taylor integral-remainder bound, Faà di Bruno derivative control on the time-rescaled
parameter map `μ ↦ v μ ((T μ / T α) * s)`, Fubini's theorem, and the affine time change of
variables `t = (T μ / T α) * s`. -/
theorem integral_norm_sub_nodalReconstruct_affineTimeRescale_sq_le {M : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α₁ α₂ α Λ Tmin Tmax BT : ℝ} (hα : α₁ < α₂) (hα_mem : α ∈ Set.Icc α₁ α₂)
    {ξ : Fin (M + 1) → ℝ} (hξ : Function.Injective ξ) (hξ_mem : ∀ j, ξ j ∈ Set.Icc α₁ α₂)
    (hΛ : ∀ ν ∈ Set.Icc α₁ α₂, lebesgueSum ξ ν ≤ Λ)
    {T : ℝ → ℝ} (hT : ContDiffOn ℝ (M + 1) T (Set.Icc α₁ α₂))
    (hT_min : 0 < Tmin) (hT_bounds : ∀ μ ∈ Set.Icc α₁ α₂, T μ ∈ Set.Icc Tmin Tmax)
    (hT_deriv : ∀ p : ℕ, 1 ≤ p → p ≤ M + 1 → ∀ μ ∈ Set.Icc α₁ α₂,
      |iteratedDerivWithin p T (Set.Icc α₁ α₂) μ| ≤ BT)
    {v : ℝ → ℝ → E} {U : Set (ℝ × ℝ)} (hU : UniqueDiffOn ℝ U)
    (hv : ContDiffOn ℝ (M + 1) (Function.uncurry v) U)
    (hU_mem : ∀ μ ∈ Set.Icc α₁ α₂, ∀ t ∈ Set.Icc (0 : ℝ) (T μ), (μ, t) ∈ U) :
    ∫ s in (0 : ℝ)..(T α),
        ‖v α s - nodalReconstruct ξ (fun j ↦ v (ξ j) ((T (ξ j) / T α) * s)) α‖ ^ 2 ≤
      (1 + Λ) ^ 2 * (((M + 1 : ℝ) ^ (2 * (M + 1))) * (max 1 BT) ^ (2 * (M + 1))) *
        (Tmax / Tmin) * ((α₂ - α₁) ^ (2 * M + 1) / ((2 * M + 1 : ℝ) * (M.factorial : ℝ) ^ 2)) *
        ∫ μ in α₁..α₂, ∫ t in (0 : ℝ)..(T μ),
          ∑ k ∈ Finset.range (M + 2),
            ‖iteratedFDerivWithin ℝ k (Function.uncurry v) U (μ, t)‖ ^ 2 := by
  have hTα : 0 < T α := lt_of_lt_of_le hT_min (hT_bounds α hα_mem).1
  have hTα_max : T α ≤ Tmax := (hT_bounds α hα_mem).2
  let D : ℝ × ℝ → ℝ := fun p ↦
    ∑ k ∈ Finset.range (M + 2), ‖iteratedFDerivWithin ℝ k (Function.uncurry v) U p‖ ^ 2
  have hD_cont : ContinuousOn D U := continuousOn_finsetSum _ fun k hk ↦
    ((hv.continuousOn_iteratedFDerivWithin
      (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hU).norm.pow 2)
  have hmaps_all : ∀ μ ∈ Set.Icc α₁ α₂, ∀ s ∈ Set.Icc (0 : ℝ) (T α),
      (μ, (T μ / T α) * s) ∈ U := fun μ hμ s hs ↦
    affineTimeRescale_mem_of_mem hT_min hT_bounds hU_mem hα_mem hμ hs
  set C_f : ℝ := ((M + 1 : ℝ) ^ (2 * (M + 1))) * (max 1 BT) ^ (2 * (M + 1))
  set C_k : ℝ := (1 + Λ) ^ 2 *
    ((α₂ - α₁) ^ (2 * M + 1) / ((2 * M + 1 : ℝ) * (M.factorial : ℝ) ^ 2))
  have hT_cd : ContDiffOn ℝ (M + 1 : ℕ) T (Set.Icc α₁ α₂) := by exact_mod_cast hT
  have hv_cd : ContDiffOn ℝ (M + 1 : ℕ) (Function.uncurry v) U := by exact_mod_cast hv
  -- Step 1: Pointwise in `s ∈ [0, T α]`, apply the 1D interpolation error bound and Faà di Bruno.
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) (T α),
      ‖v α s - nodalReconstruct ξ (fun j ↦ v (ξ j) ((T (ξ j) / T α) * s)) α‖ ^ 2 ≤
        C_k * C_f * ∫ μ in α₁..α₂, D (μ, (T μ / T α) * s) := fun s hs ↦ by
    let w : ℝ → E := fun μ ↦ v μ ((T μ / T α) * s)
    have hw_cd : ContDiffOn ℝ (M + 1) w (Set.Icc α₁ α₂) :=
      contDiffOn_affineTimeRescale hT hv fun μ hμ ↦ hmaps_all μ hμ s hs
    have hw_α : w α = v α s := by simp [w, hTα.ne']
    have hbase := norm_sub_nodalReconstruct_sq_le_integral_deriv_sq hα hξ hξ_mem hw_cd hα_mem
    rw [hw_α] at hbase
    have hderiv_le : ∀ μ ∈ Set.Icc α₁ α₂,
        ‖iteratedDerivWithin (M + 1) w (Set.Icc α₁ α₂) μ‖ ^ 2 ≤
          C_f * D (μ, (T μ / T α) * s) := fun μ hμ ↦ by
      simpa [C_f, D] using norm_iteratedDerivWithin_affineTimeRescale_sq_le hα hT_cd hTα hs
        (fun p hp1 hpm μ hμ ↦ hT_deriv p hp1 hpm μ hμ) hU hv_cd
        (fun ν hν ↦ hmaps_all ν hν s hs) hμ
    have hD_s_cont : ContinuousOn (fun μ ↦ D (μ, (T μ / T α) * s)) (Set.Icc α₁ α₂) :=
      hD_cont.comp ((continuousOn_id.prodMk ((hT.continuousOn.div_const (T α)).mul
        continuousOn_const))) fun μ hμ ↦ hmaps_all μ hμ s hs
    have hint_D : IntervalIntegrable (fun μ ↦ C_f * D (μ, (T μ / T α) * s)) volume α₁ α₂ :=
      (continuousOn_const.mul hD_s_cont).intervalIntegrable_of_Icc hα.le
    have hint_w : IntervalIntegrable
        (fun μ ↦ ‖iteratedDerivWithin (M + 1) w (Set.Icc α₁ α₂) μ‖ ^ 2) volume α₁ α₂ :=
      ((hw_cd.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hα)).norm.pow 2
        ).intervalIntegrable_of_Icc hα.le
    have hint_mono := intervalIntegral.integral_mono_on hα.le hint_w hint_D fun μ hμ ↦
      hderiv_le μ hμ
    rw [intervalIntegral.integral_const_mul] at hint_mono
    have hCk_le : (1 + lebesgueSum ξ α) ^ 2 *
        ((α₂ - α₁) ^ (2 * M + 1) / ((2 * M + 1 : ℝ) * (M.factorial : ℝ) ^ 2)) ≤ C_k := by
      dsimp only [C_k]
      gcongr
      · linarith [lebesgueSum_nonneg ξ α]
      · exact hΛ α hα_mem
    calc ‖v α s - nodalReconstruct ξ (fun j ↦ v (ξ j) ((T (ξ j) / T α) * s)) α‖ ^ 2
        ≤ (1 + lebesgueSum ξ α) ^ 2 *
            ((α₂ - α₁) ^ (2 * M + 1) / ((2 * M + 1 : ℝ) * (M.factorial : ℝ) ^ 2)) *
            ∫ μ in α₁..α₂, ‖iteratedDerivWithin (M + 1) w (Set.Icc α₁ α₂) μ‖ ^ 2 := hbase
      _ ≤ C_k * (C_f * ∫ μ in α₁..α₂, D (μ, (T μ / T α) * s)) :=
          mul_le_mul hCk_le hint_mono
            (intervalIntegral.integral_nonneg hα.le fun _ _ ↦ sq_nonneg _)
            (by simp only [C_k]; positivity)
      _ = C_k * C_f * ∫ μ in α₁..α₂, D (μ, (T μ / T α) * s) := by ring
  -- Step 2: Integrate over `s ∈ [0, T α]` and apply Fubini's theorem on `[0, T α] × [α₁, α₂]`.
  let F : ℝ → ℝ → ℝ := fun s μ ↦ D (μ, (T μ / T α) * s)
  have hF_cont : ContinuousOn (Function.uncurry F) (Set.Icc (0 : ℝ) (T α) ×ˢ Set.Icc α₁ α₂) := by
    have hmap_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2, (T p.2 / T α) * p.1))
        (Set.Icc (0 : ℝ) (T α) ×ˢ Set.Icc α₁ α₂) :=
      continuousOn_snd.prodMk (((hT.continuousOn.comp continuousOn_snd
        (fun p (hp : p ∈ Set.Icc (0 : ℝ) (T α) ×ˢ Set.Icc α₁ α₂) ↦ hp.2)).div_const (T α)).mul
        continuousOn_fst)
    exact hD_cont.comp hmap_cont fun p hp ↦ hmaps_all p.2 hp.2 p.1 hp.1
  have hF_int_prod : IntegrableOn (Function.uncurry F)
      (Set.Ioc (0 : ℝ) (T α) ×ˢ Set.Ioc α₁ α₂) (volume.prod volume) :=
    (hF_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hF' : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioc 0 (T α))).prod (volume.restrict (Set.Ioc α₁ α₂))) := by
    rwa [Measure.prod_restrict]
  have hswap : ∫ s in (0 : ℝ)..(T α), ∫ μ in α₁..α₂, F s μ =
      ∫ μ in α₁..α₂, ∫ s in (0 : ℝ)..(T α), F s μ := by
    simp_rw [intervalIntegral.integral_of_le hTα.le, intervalIntegral.integral_of_le hα.le]
    exact integral_integral_swap hF'
  have hF_outer_int : IntervalIntegrable (fun s ↦ C_k * C_f * ∫ μ in α₁..α₂, F s μ)
      volume 0 (T α) := by
    have hleft : Integrable (fun s ↦ ∫ μ in α₁..α₂, F s μ) (volume.restrict (Set.Ioc 0 (T α))) := by
      simpa only [Function.uncurry, ← intervalIntegral.integral_of_le hα.le] using
        hF'.integral_prod_left
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hTα.le).mpr hleft).const_mul (C_k * C_f)
  have hint_lhs : IntervalIntegrable
      (fun s ↦ ‖v α s - nodalReconstruct ξ (fun j ↦ v (ξ j) ((T (ξ j) / T α) * s)) α‖ ^ 2)
      volume 0 (T α) := by
    have hv_s : ContinuousOn (fun s ↦ v α s) (Set.Icc (0 : ℝ) (T α)) :=
      hv.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs ↦ hU_mem α hα_mem s hs
    have hrec_s := continuousOn_nodalReconstruct_affineTimeRescale hα_mem hξ_mem hT_min hT_bounds
      hv.continuousOn hU_mem
    exact ((hv_s.sub hrec_s).norm.pow 2).intervalIntegrable_of_Icc hTα.le
  have houter_mono := intervalIntegral.integral_mono_on hTα.le hint_lhs hF_outer_int fun s hs ↦
    hpt s hs
  rw [intervalIntegral.integral_const_mul, hswap] at houter_mono
  -- Step 3: Change variables `t = (T μ / T α) * s` in the inner integral and bound `T α / T μ`.
  have hright_int : IntervalIntegrable (fun μ ↦ ∫ s in (0 : ℝ)..(T α), F s μ) volume α₁ α₂ := by
    have hr := hF'.integral_prod_right
    have hr' : Integrable (fun μ ↦ ∫ s in (0 : ℝ)..(T α), F s μ)
        (volume.restrict (Set.Ioc α₁ α₂)) := by
      simpa only [Function.uncurry, ← intervalIntegral.integral_of_le hTα.le] using hr
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hα.le).mpr hr'
  have hinner_cov : ∀ μ ∈ Set.Icc α₁ α₂,
      ∫ s in (0 : ℝ)..(T α), F s μ =
        (T α / T μ) * ∫ t in (0 : ℝ)..(T μ), D (μ, t) := fun μ hμ ↦ by
    have hTμ : 0 < T μ := lt_of_lt_of_le hT_min (hT_bounds μ hμ).1
    simpa [F, smul_eq_mul] using
      intervalIntegral_comp_div_mul hTμ.ne' hTα.ne' (fun t ↦ D (μ, t))
  have hD_int_μ : IntervalIntegrable (fun μ ↦ ∫ t in (0 : ℝ)..(T μ), D (μ, t)) volume α₁ α₂ := by
    have hT_cont_uIcc : ContinuousOn (fun μ ↦ T μ / T α) (Set.uIcc α₁ α₂) := by
      rw [Set.uIcc_of_le hα.le]
      exact hT.continuousOn.div_const (T α)
    have hmul := hright_int.continuousOn_mul hT_cont_uIcc
    refine hmul.congr fun μ hμ ↦ ?_
    rw [Set.uIoc_of_le hα.le] at hμ
    have hμ_Icc : μ ∈ Set.Icc α₁ α₂ := Set.Ioc_subset_Icc_self hμ
    have hTμ : 0 < T μ := lt_of_lt_of_le hT_min (hT_bounds μ hμ_Icc).1
    rw [hinner_cov μ hμ_Icc]
    field_simp [hTμ.ne', hTα.ne']
  have hinner_mono : ∫ μ in α₁..α₂, ∫ s in (0 : ℝ)..(T α), F s μ ≤
      (Tmax / Tmin) * ∫ μ in α₁..α₂, ∫ t in (0 : ℝ)..(T μ), D (μ, t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hα.le hright_int (hD_int_μ.const_mul (Tmax / Tmin))
      fun μ hμ ↦ ?_
    have hTμ : 0 < T μ := lt_of_lt_of_le hT_min (hT_bounds μ hμ).1
    rw [hinner_cov μ hμ]
    have hDt_nn : 0 ≤ ∫ t in (0 : ℝ)..(T μ), D (μ, t) :=
      intervalIntegral.integral_nonneg hTμ.le fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine mul_le_mul_of_nonneg_right ?_ hDt_nn
    exact div_le_div₀ (by linarith) hTα_max hT_min (hT_bounds μ hμ).1
  have hCkCf_nn : 0 ≤ C_k * C_f := by simp only [C_k, C_f]; positivity
  calc ∫ s in (0 : ℝ)..(T α),
        ‖v α s - nodalReconstruct ξ (fun j ↦ v (ξ j) ((T (ξ j) / T α) * s)) α‖ ^ 2
      ≤ C_k * C_f * ∫ μ in α₁..α₂, ∫ s in (0 : ℝ)..(T α), F s μ := houter_mono
    _ ≤ C_k * C_f * ((Tmax / Tmin) * ∫ μ in α₁..α₂, ∫ t in (0 : ℝ)..(T μ), D (μ, t)) :=
        mul_le_mul_of_nonneg_left hinner_mono hCkCf_nn
    _ = (1 + Λ) ^ 2 * (((M + 1 : ℝ) ^ (2 * (M + 1))) * (max 1 BT) ^ (2 * (M + 1))) *
          (Tmax / Tmin) * ((α₂ - α₁) ^ (2 * M + 1) / ((2 * M + 1 : ℝ) * (M.factorial : ℝ) ^ 2)) *
          ∫ μ in α₁..α₂, ∫ t in (0 : ℝ)..(T μ),
            ∑ k ∈ Finset.range (M + 2),
              ‖iteratedFDerivWithin ℝ k (Function.uncurry v) U (μ, t)‖ ^ 2 := by
        simp only [C_k, C_f, D]; ring

/-- **Integrated $L^2$ affine time-rescaled nodal domination inequality**: bounds
`∫ s in 0..T α, ‖v α s‖ ^ 2` by the nodal trajectory norms `∑ j, ∫ t in 0..T (ξ j), ‖v (ξ j) t‖ ^ 2`
plus the `(α₂ - α₁)^{2M+1}` Sobolev interpolation remainder. -/
theorem integral_norm_affineTimeRescale_sq_le {M : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α₁ α₂ α Λ Tmin Tmax BT : ℝ} (hα : α₁ < α₂) (hα_mem : α ∈ Set.Icc α₁ α₂)
    {ξ : Fin (M + 1) → ℝ} (hξ : Function.Injective ξ) (hξ_mem : ∀ j, ξ j ∈ Set.Icc α₁ α₂)
    (hΛ : ∀ ν ∈ Set.Icc α₁ α₂, lebesgueSum ξ ν ≤ Λ)
    {T : ℝ → ℝ} (hT : ContDiffOn ℝ (M + 1) T (Set.Icc α₁ α₂))
    (hT_min : 0 < Tmin) (hT_bounds : ∀ μ ∈ Set.Icc α₁ α₂, T μ ∈ Set.Icc Tmin Tmax)
    (hT_deriv : ∀ p : ℕ, 1 ≤ p → p ≤ M + 1 → ∀ μ ∈ Set.Icc α₁ α₂,
      |iteratedDerivWithin p T (Set.Icc α₁ α₂) μ| ≤ BT)
    {v : ℝ → ℝ → E} {U : Set (ℝ × ℝ)} (hU : UniqueDiffOn ℝ U)
    (hv : ContDiffOn ℝ (M + 1) (Function.uncurry v) U)
    (hU_mem : ∀ μ ∈ Set.Icc α₁ α₂, ∀ t ∈ Set.Icc (0 : ℝ) (T μ), (μ, t) ∈ U) :
    ∫ s in (0 : ℝ)..(T α), ‖v α s‖ ^ 2 ≤
      2 * Λ ^ 2 * (Tmax / Tmin) *
          (∑ j : Fin (M + 1), ∫ t in (0 : ℝ)..(T (ξ j)), ‖v (ξ j) t‖ ^ 2) +
        2 * (1 + Λ) ^ 2 * (((M + 1 : ℝ) ^ (2 * (M + 1))) * (max 1 BT) ^ (2 * (M + 1))) *
          (Tmax / Tmin) * ((α₂ - α₁) ^ (2 * M + 1) / ((2 * M + 1 : ℝ) * (M.factorial : ℝ) ^ 2)) *
          ∫ μ in α₁..α₂, ∫ t in (0 : ℝ)..(T μ),
            ∑ k ∈ Finset.range (M + 2),
              ‖iteratedFDerivWithin ℝ k (Function.uncurry v) U (μ, t)‖ ^ 2 := by
  have hTα : 0 < T α := lt_of_lt_of_le hT_min (hT_bounds α hα_mem).1
  have hTα_max : T α ≤ Tmax := (hT_bounds α hα_mem).2
  let I : ℝ → E := fun s ↦ nodalReconstruct ξ (fun j ↦ v (ξ j) ((T (ξ j) / T α) * s)) α
  -- Step 1: Split `‖v α s‖ ^ 2 ≤ 2 ‖I s‖ ^ 2 + 2 ‖v α s - I s‖ ^ 2` and integrate over `[0, T α]`.
  have hI_cont : ContinuousOn I (Set.Icc (0 : ℝ) (T α)) :=
    continuousOn_nodalReconstruct_affineTimeRescale hα_mem hξ_mem hT_min hT_bounds
      hv.continuousOn hU_mem
  have hv_cont : ContinuousOn (fun s ↦ v α s) (Set.Icc (0 : ℝ) (T α)) :=
    hv.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      fun s hs ↦ hU_mem α hα_mem s hs
  have hint_v : IntervalIntegrable (fun s ↦ ‖v α s‖ ^ 2) volume 0 (T α) :=
    (hv_cont.norm.pow 2).intervalIntegrable_of_Icc hTα.le
  have hint_I : IntervalIntegrable (fun s ↦ 2 * ‖I s‖ ^ 2) volume 0 (T α) :=
    ((continuousOn_const.mul (hI_cont.norm.pow 2))).intervalIntegrable_of_Icc hTα.le
  have hint_err : IntervalIntegrable (fun s ↦ 2 * ‖v α s - I s‖ ^ 2) volume 0 (T α) :=
    (continuousOn_const.mul ((hv_cont.sub hI_cont).norm.pow 2)).intervalIntegrable_of_Icc hTα.le
  have hpt : ∀ s : ℝ, ‖v α s‖ ^ 2 ≤ 2 * ‖I s‖ ^ 2 + 2 * ‖v α s - I s‖ ^ 2 := fun s ↦ by
    have htri : ‖v α s‖ ≤ ‖I s‖ + ‖v α s - I s‖ := by
      calc ‖v α s‖ = ‖I s + (v α s - I s)‖ := by rw [add_sub_cancel]
        _ ≤ ‖I s‖ + ‖v α s - I s‖ := norm_add_le _ _
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖I s‖ - ‖v α s - I s‖)]
  have hint_sum : ∫ s in (0 : ℝ)..(T α), ‖v α s‖ ^ 2 ≤
      2 * (∫ s in (0 : ℝ)..(T α), ‖I s‖ ^ 2) +
        2 * (∫ s in (0 : ℝ)..(T α), ‖v α s - I s‖ ^ 2) := by
    have hmono := intervalIntegral.integral_mono hTα.le hint_v (hint_I.add hint_err) hpt
    rw [intervalIntegral.integral_add hint_I hint_err, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hmono
    exact hmono
  -- Step 2: Bound the nodal reconstruction `L²` norm using `lebesgueSum` stability and rescaling.
  have hnodal_int : ∀ j : Fin (M + 1),
      IntervalIntegrable (fun s ↦ ‖v (ξ j) ((T (ξ j) / T α) * s)‖ ^ 2) volume 0 (T α) := fun j ↦ by
    have hcont : ContinuousOn (fun s ↦ v (ξ j) ((T (ξ j) / T α) * s)) (Set.Icc 0 (T α)) :=
      hv.continuousOn.comp (continuousOn_const.prodMk (continuousOn_const.mul continuousOn_id))
        fun s hs ↦ affineTimeRescale_mem_of_mem hT_min hT_bounds hU_mem hα_mem (hξ_mem j) hs
    exact (hcont.norm.pow 2).intervalIntegrable_of_Icc hTα.le
  have hI_bound : ∫ s in (0 : ℝ)..(T α), ‖I s‖ ^ 2 ≤
      Λ ^ 2 * (Tmax / Tmin) * ∑ j : Fin (M + 1), ∫ t in (0 : ℝ)..(T (ξ j)), ‖v (ξ j) t‖ ^ 2 := by
    have hpt_I : ∀ s : ℝ, ‖I s‖ ^ 2 ≤
        Λ ^ 2 * ∑ j : Fin (M + 1), ‖v (ξ j) ((T (ξ j) / T α) * s)‖ ^ 2 := fun s ↦ by
      have hsq := norm_nodalReconstruct_sq_le_lebesgueSum_sq_mul_sum ξ
        (fun j ↦ v (ξ j) ((T (ξ j) / T α) * s)) α
      refine hsq.trans ?_
      refine mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (lebesgueSum_nonneg ξ α) (hΛ α hα_mem) 2)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsum_int : IntervalIntegrable
        (fun s ↦ Λ ^ 2 * ∑ j : Fin (M + 1), ‖v (ξ j) ((T (ξ j) / T α) * s)‖ ^ 2) volume 0 (T α) :=
      ((IntervalIntegrable.sum Finset.univ fun j _ ↦ hnodal_int j).congr
        fun s _ ↦ Finset.sum_apply s Finset.univ _).const_mul (Λ ^ 2)
    have hmono := intervalIntegral.integral_mono hTα.le
      ((hI_cont.norm.pow 2).intervalIntegrable_of_Icc hTα.le) hsum_int hpt_I
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (s := Finset.univ) (fun j _ ↦ hnodal_int j)] at hmono
    refine hmono.trans ?_
    rw [mul_assoc (Λ ^ 2) (Tmax / Tmin)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg Λ)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hTj : 0 < T (ξ j) := lt_of_lt_of_le hT_min (hT_bounds (ξ j) (hξ_mem j)).1
    rw [intervalIntegral_comp_div_mul hTj.ne' hTα.ne' (fun t ↦ ‖v (ξ j) t‖ ^ 2), smul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_
      (intervalIntegral.integral_nonneg hTj.le fun _ _ ↦ sq_nonneg _)
    exact div_le_div₀ (by linarith) hTα_max hT_min (hT_bounds (ξ j) (hξ_mem j)).1
  -- Step 3: Combine with the interpolation remainder bound.
  have herr_bound := integral_norm_sub_nodalReconstruct_affineTimeRescale_sq_le hα hα_mem hξ hξ_mem
    hΛ hT hT_min hT_bounds hT_deriv hU hv hU_mem
  dsimp only [I] at hint_sum hI_bound
  refine (hint_sum.trans (add_le_add (mul_le_mul_of_nonneg_left hI_bound zero_le_two)
    (mul_le_mul_of_nonneg_left herr_bound zero_le_two))).trans_eq ?_
  simp only [mul_assoc]

end TimeRescalingBridge

/-! ### Non-vacuity, sharpness, and degeneracy witnesses -/

section Witnesses

/-- For degree `m = 1` on `[0, 1]`, the Lebesgue sum of `Quadrature.equidistantUnitNodes 1`
equals `1` identically on `[0, 1]`. -/
theorem lebesgueSum_equidistantUnitNodes_one {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    lebesgueSum (Quadrature.equidistantUnitNodes 1) τ = 1 := by
  have hnodes : Quadrature.equidistantUnitNodes 1 = ![(0 : ℝ), 1] := by
    ext j; fin_cases j <;> simp [Quadrature.equidistantUnitNodes_apply]
  rw [lebesgueSum_apply, hnodes, Fin.sum_univ_two, eval_basis_zero_one_zero,
    eval_basis_zero_one_one, abs_of_nonneg (sub_nonneg.mpr hτ.2), abs_of_nonneg hτ.1]
  ring

/-- The Lebesgue constant of `Quadrature.equidistantUnitNodes 1` on `[0, 1]` equals `1`. -/
theorem lebesgueConstant_equidistantUnitNodes_one :
    lebesgueConstant 0 1 (Quadrature.equidistantUnitNodes 1) = 1 := by
  refine le_antisymm ?_ (one_le_lebesgueConstant (Quadrature.equidistantUnitNodes_mem_Icc 1)
    (Quadrature.injective_equidistantUnitNodes 1))
  exact lebesgueConstant_le_of_lebesgueSum_le zero_le_one fun _ hτ ↦
    (lebesgueSum_equidistantUnitNodes_one hτ).le

/-- For `m = 2`, the Lebesgue sum of `Quadrature.equidistantUnitNodes 2` at `τ = 1 / 4` equals
`5 / 4 > 1`. -/
theorem lebesgueSum_equidistantUnitNodes_two_quarter :
    lebesgueSum (Quadrature.equidistantUnitNodes 2) (1 / 4 : ℝ) = 5 / 4 := by
  have hnodes : Quadrature.equidistantUnitNodes 2 = ![(0 : ℝ), 1 / 2, 1] := by
    ext j; fin_cases j <;> simp [Quadrature.equidistantUnitNodes_apply]
  rw [hnodes]
  exact lebesgueSum_zero_half_one_quarter

/-- For `m = 2`, the Lebesgue constant of `Quadrature.equidistantUnitNodes 2` on `[0, 1]` strictly
exceeds `1`. -/
theorem one_lt_lebesgueConstant_equidistantUnitNodes_two :
    1 < lebesgueConstant 0 1 (Quadrature.equidistantUnitNodes 2) := by
  have h1 := lebesgueSum_le_lebesgueConstant (a := 0) (b := 1)
    (Quadrature.equidistantUnitNodes 2) (t := 1 / 4) ⟨by norm_num, by norm_num⟩
  rw [lebesgueSum_equidistantUnitNodes_two_quarter] at h1
  linarith

/-- Sharpness of `Lagrange.norm_sub_nodalReconstruct_le`: linear interpolation of `t ↦ t ^ 2` at
`![0, h]` (`0 < h`) attains the exact Cauchy–Rolle midpoint bound `h ^ 2 / 4` and has exact
`L²([0, h])` error `h ^ 5 / 30`. -/
theorem nodalReconstruct_sq_midpoint_sharpness {h : ℝ} (hh : 0 < h) :
    |(h / 2) ^ 2 - nodalReconstruct ![(0 : ℝ), h] (fun j ↦ (![(0 : ℝ), h] j) ^ 2) (h / 2)| =
        h ^ 2 / 4 ∧
      ∫ t in (0 : ℝ)..h,
        (t ^ 2 - nodalReconstruct ![(0 : ℝ), h] (fun j ↦ (![(0 : ℝ), h] j) ^ 2) t) ^ 2 =
        h ^ 5 / 30 := by
  have hrecon : ∀ t : ℝ,
      nodalReconstruct ![(0 : ℝ), h] (fun j ↦ (![(0 : ℝ), h] j) ^ 2) t = h * t := fun t ↦ by
    rw [nodalReconstruct_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, smul_eq_mul, mul_zero, zero_add,
      eval_basis_zero_h_one hh.ne']
    field_simp [hh.ne']
  constructor
  · rw [hrecon (h / 2), show (h / 2) ^ 2 - h * (h / 2) = -(h ^ 2 / 4) by ring, abs_neg,
      abs_of_pos (by positivity)]
  · simp_rw [hrecon]
    have hint_id : ∀ t : ℝ, (t ^ 2 - h * t) ^ 2 = t ^ 4 - 2 * h * t ^ 3 + h ^ 2 * t ^ 2 :=
      fun t ↦ by ring
    simp_rw [hint_id]
    rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 4 - 2 * h * t ^ 3).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t : ℝ ↦ h ^ 2 * t ^ 2).intervalIntegrable _ _),
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 4).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun t : ℝ ↦ 2 * h * t ^ 3).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_pow, integral_pow]
    norm_num
    ring

/-- Zero-step degeneracy example: when `dt = 0`, `Lagrange.lebesgueSum_affine` fails because all
nodes collapse and `Lagrange.basisDivisor 0 0 = 0`. -/
theorem lebesgueSum_affine_zero_step_ne :
    lebesgueSum (fun k ↦ (0 : ℝ) + 0 * Quadrature.equidistantUnitNodes 1 k) 0 = 0 ∧
      lebesgueSum (Quadrature.equidistantUnitNodes 1) 0 = 1 := by
  refine ⟨?_, lebesgueSum_equidistantUnitNodes_one ⟨le_rfl, zero_le_one⟩⟩
  have hzero : (fun k : Fin 2 ↦ (0 : ℝ) + 0 * Quadrature.equidistantUnitNodes 1 k) =
      ![(0 : ℝ), 0] := by
    ext j; fin_cases j <;> simp
  rw [hzero, lebesgueSum_apply, Fin.sum_univ_two, basis_zero_zero 0, basis_zero_zero 1]
  simp

/-- Colliding-node degeneracy example: without `Function.Injective ξ`, `Lagrange.nodalReconstruct`
on `![0, 0]` vanishes identically, failing constant reproduction on `f ≡ 1`. -/
theorem nodalReconstruct_colliding_const_ne :
    nodalReconstruct ![(0 : ℝ), 0] (fun _ ↦ (1 : ℝ)) 0 = 0 ∧
      |(1 : ℝ) - nodalReconstruct ![(0 : ℝ), 0] (fun _ ↦ (1 : ℝ)) 0| = 1 := by
  have hzero : nodalReconstruct ![(0 : ℝ), 0] (fun _ ↦ (1 : ℝ)) 0 = 0 := by
    rw [nodalReconstruct_apply, Fin.sum_univ_two, basis_zero_zero 0, basis_zero_zero 1]
    simp
  exact ⟨hzero, by rw [hzero, sub_zero, abs_one]⟩

end Witnesses

end Lagrange

end PaperLib
