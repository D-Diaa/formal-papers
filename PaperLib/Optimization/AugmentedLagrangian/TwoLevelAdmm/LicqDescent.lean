/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.AugmentedLagrangian.TwoLevelAdmm.Basic
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower-Triangular LICQ, Subproblem Gradients, and KKT Quadratic Descent

Universe-polymorphic Hilbert-space foundations for constraint qualifications, partial gradients,
and smooth Karush–Kuhn–Tucker (KKT) quadratic sufficient descent in three-block Augmented
Lagrangian methods, verified under standard Lean axioms:

1. **Lower-triangular linear independence and LICQ**: algebraic criteria for linear independence
   of lower- and upper-triangular pairings on linear functionals and Hilbert-space vectors,
   together with sufficient criteria `AugmentedLagrangian.hasLICQ_of_lowerTriangular` and
   `AugmentedLagrangian.hasLICQ_twoSided_of_lowerTriangular` for
   `Optimization.NonlinearProgram.HasLICQ`.
2. **Partial gradients of `threeBlockAugLag`**: exact Fréchet/Riesz gradients
   `AugmentedLagrangian.hasGradientAt_threeBlockAugLag_x`,
   `AugmentedLagrangian.hasGradientAt_threeBlockAugLag_y`, and
   `AugmentedLagrangian.hasGradientAt_threeBlockAugLag_u` with respect to the three primal blocks.
3. **KKT quadratic sufficient descent and normal-cone inclusions**: exact quadratic expansion
   `AugmentedLagrangian.threeBlockAugLag_sub_eq_inner_add_norm_sq` in $y$, variational KKT and
   `Optimization.NonlinearProgram.IsKKTPoint` sufficient descent `(ρ / 4) * ‖B z - B y'‖ ^ 2`,
   unconditional inequality KKT inclusion in `VariationalAnalysis.innerLimitingNormalCone`, and
   both single-block (`WithLp 2 (Tmp × Rmp)`) and block-separable
   (`WithLp 2 ((PiLp 2 Tmp) × Rmp)`) product-domain quadratic descent and normal-cone theorems.

## Main declarations

- `AugmentedLagrangian.linearIndependent_of_lowerTriangular`,
  `AugmentedLagrangian.linearIndependent_of_upperTriangular`,
  `AugmentedLagrangian.linearIndependent_inner_of_lowerTriangular`.
- `AugmentedLagrangian.hasLICQ_of_lowerTriangular`,
  `AugmentedLagrangian.hasLICQ_twoSided_of_lowerTriangular`.
- `AugmentedLagrangian.hasGradientAt_threeBlockAugLag_x`,
  `AugmentedLagrangian.hasGradientAt_threeBlockAugLag_y`,
  `AugmentedLagrangian.hasGradientAt_threeBlockAugLag_u`.
- `AugmentedLagrangian.threeBlockAugLag_sub_eq_inner_add_norm_sq`,
  `AugmentedLagrangian.inner_ge_neg_mul_norm_sub_sq_of_variationalKKT`,
  `AugmentedLagrangian.threeBlockAugLag_y_descent_of_variationalKKT`,
  `AugmentedLagrangian.threeBlockAugLag_y_descent_of_isKKTPoint`,
  `AugmentedLagrangian.neg_mem_innerLimitingNormalCone_of_ineq_kkt`.
- `AugmentedLagrangian.threeBlockAugLag_y_descent_prodLp`,
  `AugmentedLagrangian.neg_mem_innerLimitingNormalCone_prodLp_kkt`.
- `AugmentedLagrangian.threeBlockAugLag_y_descent_blockProdLp`,
  `AugmentedLagrangian.neg_mem_innerLimitingNormalCone_blockProdLp_kkt`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace AugmentedLagrangian

/-! ### 1. Lower-Triangular Linear Independence and LICQ -/

section TriangularLICQ

/-- Linear independence from lower-triangular pairing: if `φ : κ → (E →ₗ[ℝ] ℝ)` and test
vectors `d : κ → E` over a linearly ordered index type satisfy `φ i (d j) = 0` for `i < j` and
`φ i (d i) ≠ 0`, then `φ` is linearly independent over `ℝ`. -/
theorem linearIndependent_of_lowerTriangular {κ E : Type*} [LinearOrder κ]
    [AddCommGroup E] [Module ℝ E]
    (φ : κ → E →ₗ[ℝ] ℝ) (d : κ → E)
    (hlow : ∀ i j : κ, i < j → φ i (d j) = 0)
    (hdiag : ∀ i : κ, φ i (d i) ≠ 0) :
    LinearIndependent ℝ φ := by
  rw [linearIndependent_iff]
  intro l hl
  by_contra hne
  have hsupp : l.support.Nonempty := Finsupp.support_nonempty_iff.2 hne
  let j : κ := l.support.max' hsupp
  have hj_mem : j ∈ l.support := Finset.max'_mem l.support hsupp
  have hsum : (Finsupp.linearCombination ℝ φ l) (d j) = 0 := by rw [hl]; simp
  rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.coe_sum, Finset.sum_apply] at hsum
  have hterm : ∑ i ∈ l.support, (l i • φ i) (d j) = l j * φ j (d j) := by
    refine Finset.sum_eq_single j (fun i hi hij ↦ ?_) (fun h ↦ (h hj_mem).elim)
    have hlt : i < j := lt_of_le_of_ne (Finset.le_max' l.support i hi) hij
    simp [hlow i j hlt]
  rw [hterm] at hsum
  rcases mul_eq_zero.1 hsum with hj0 | hd0
  · exact (Finsupp.mem_support_iff.1 hj_mem) hj0
  · exact hdiag j hd0

/-- Linear independence from upper-triangular pairing: if `φ : κ → (E →ₗ[ℝ] ℝ)` and test
vectors `d : κ → E` satisfy `φ i (d j) = 0` for `j < i` and `φ i (d i) ≠ 0`, then `φ` is linearly
independent over `ℝ`. -/
theorem linearIndependent_of_upperTriangular {κ E : Type*} [LinearOrder κ]
    [AddCommGroup E] [Module ℝ E]
    (φ : κ → E →ₗ[ℝ] ℝ) (d : κ → E)
    (hupp : ∀ i j : κ, j < i → φ i (d j) = 0)
    (hdiag : ∀ i : κ, φ i (d i) ≠ 0) :
    LinearIndependent ℝ φ := by
  rw [linearIndependent_iff]
  intro l hl
  by_contra hne
  have hsupp : l.support.Nonempty := Finsupp.support_nonempty_iff.2 hne
  let j : κ := l.support.min' hsupp
  have hj_mem : j ∈ l.support := Finset.min'_mem l.support hsupp
  have hsum : (Finsupp.linearCombination ℝ φ l) (d j) = 0 := by rw [hl]; simp
  rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.coe_sum, Finset.sum_apply] at hsum
  have hterm : ∑ i ∈ l.support, (l i • φ i) (d j) = l j * φ j (d j) := by
    refine Finset.sum_eq_single j (fun i hi hij ↦ ?_) (fun h ↦ (h hj_mem).elim)
    have hlt : j < i := lt_of_le_of_ne (Finset.min'_le l.support i hi) hij.symm
    simp [hupp i j hlt]
  rw [hterm] at hsum
  rcases mul_eq_zero.1 hsum with hj0 | hd0
  · exact (Finsupp.mem_support_iff.1 hj_mem) hj0
  · exact hdiag j hd0

/-- Inner-product space variant of `linearIndependent_of_lowerTriangular`: if `⟪v i, d j⟫ = 0`
for `i < j` and `⟪v i, d i⟫ ≠ 0`, then `v` is linearly independent over `ℝ`. -/
theorem linearIndependent_inner_of_lowerTriangular {κ E : Type*} [LinearOrder κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v d : κ → E)
    (hlow : ∀ i j : κ, i < j → ⟪v i, d j⟫ = 0)
    (hdiag : ∀ i : κ, ⟪v i, d i⟫ ≠ 0) :
    LinearIndependent ℝ v := by
  have hind : LinearIndependent ℝ (fun i ↦ (innerSL ℝ (v i) : E →ₗ[ℝ] ℝ)) :=
    linearIndependent_of_lowerTriangular (fun i ↦ (innerSL ℝ (v i) : E →ₗ[ℝ] ℝ)) d hlow hdiag
  let f : E →ₗ[ℝ] (E →ₗ[ℝ] ℝ) :=
    { toFun := fun u ↦ (innerSL ℝ u : E →ₗ[ℝ] ℝ)
      map_add' := fun u₁ u₂ ↦ by ext z; simp
      map_smul' := fun c u ↦ by ext z; simp }
  change LinearIndependent ℝ (f ∘ v) at hind
  exact hind.of_comp f

private lemma linearIndependent_strongDual_of_lowerTriangular {κ α E : Type*} [LinearOrder α]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : κ → StrongDual ℝ E) (rank : κ → α) (hrank : Function.Injective rank)
    (d : κ → E)
    (hlow : ∀ i j : κ, rank i < rank j → φ i (d j) = 0)
    (hdiag : ∀ i : κ, φ i (d i) ≠ 0) :
    LinearIndependent ℝ φ := by
  let instOrd : LinearOrder κ := LinearOrder.lift' rank hrank
  have hind : LinearIndependent ℝ (fun i : κ ↦ (φ i : E →ₗ[ℝ] ℝ)) :=
    @linearIndependent_of_lowerTriangular κ E instOrd _ _ (fun i ↦ (φ i : E →ₗ[ℝ] ℝ)) d
      (fun i j hij ↦ hlow i j hij) hdiag
  let toLin : StrongDual ℝ E →ₗ[ℝ] (E →ₗ[ℝ] ℝ) :=
    { toFun := fun L ↦ (L : E →ₗ[ℝ] ℝ)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact hind.of_comp toLin

/-- Sufficient criterion for `Optimization.NonlinearProgram.HasLICQ`: if the equality and
inequality constraints embed order-injectively into a linearly ordered type `α` and admit test
directions `d` whose Jacobian pairing `fderiv (con i) x (d j)` is lower-triangular with nonzero
diagonal, then `P.HasLICQ x` holds. -/
theorem hasLICQ_of_lowerTriangular {E ιEq ιIneq α : Type*} [LinearOrder α]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Optimization.NonlinearProgram E ιEq ιIneq) (x : E)
    (rank : ιEq ⊕ ιIneq → α) (hrank : Function.Injective rank)
    (d : ιEq ⊕ ιIneq → E)
    (hlow : ∀ p q : ιEq ⊕ ιIneq, rank p < rank q →
      Sum.elim (fun i ↦ fderiv ℝ (P.eqCon i) x)
        (fun j ↦ fderiv ℝ (P.ineqCon j) x) p (d q) = 0)
    (hdiag : ∀ p : ιEq ⊕ ιIneq,
      Sum.elim (fun i ↦ fderiv ℝ (P.eqCon i) x)
        (fun j ↦ fderiv ℝ (P.ineqCon j) x) p (d p) ≠ 0) :
    P.HasLICQ x := by
  rw [Optimization.NonlinearProgram.hasLICQ_iff]
  let inc : ιEq ⊕ {j : ιIneq // P.ineqCon j x = 0} → ιEq ⊕ ιIneq :=
    Sum.map id Subtype.val
  have hinc : Function.Injective inc :=
    Function.injective_id.sumMap Subtype.val_injective
  have hfull : LinearIndependent ℝ
      (Sum.elim (fun i ↦ fderiv ℝ (P.eqCon i) x) (fun j ↦ fderiv ℝ (P.ineqCon j) x)) :=
    linearIndependent_strongDual_of_lowerTriangular _ rank hrank d hlow hdiag
  have hcomp : Sum.elim (fun i ↦ fderiv ℝ (P.eqCon i) x)
      (fun j : {j : ιIneq // P.ineqCon j x = 0} ↦ fderiv ℝ (P.ineqCon j.1) x) =
      Sum.elim (fun i ↦ fderiv ℝ (P.eqCon i) x) (fun j ↦ fderiv ℝ (P.ineqCon j) x) ∘ inc := by
    funext k; cases k <;> rfl
  rw [hcomp]
  exact hfull.comp inc hinc

/-- Two-sided bound LICQ theorem: for a program whose inequality constraints encode strict
two-sided bounds `l j ≤ Φ j y ≤ u j` with `l j < u j`, if the combined equality and `Φ`-Jacobian
system `(eqCon, Φ)` admits lower-triangular test directions with nonzero diagonal, then
`P.HasLICQ x` holds at every feasible point `x`. -/
theorem hasLICQ_twoSided_of_lowerTriangular {E ιEq ιBnd α : Type*} [LinearOrder α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (obj : E → ℝ) (eqCon : ιEq → E → ℝ) (Φ : ιBnd → E → ℝ) (l u : ιBnd → ℝ)
    (hlu : ∀ j, l j < u j) {x : E}
    (hΦ_diff : ∀ j, DifferentiableAt ℝ (Φ j) x)
    (P : Optimization.NonlinearProgram E ιEq (ιBnd ⊕ ιBnd))
    (hP : P = ⟨obj, eqCon, Sum.elim (fun j y ↦ u j - Φ j y) (fun j y ↦ Φ j y - l j)⟩)
    (hx : P.IsFeasible x)
    (rank : ιEq ⊕ ιBnd → α) (hrank : Function.Injective rank)
    (d : ιEq ⊕ ιBnd → E)
    (hlow : ∀ p q : ιEq ⊕ ιBnd, rank p < rank q →
      Sum.elim (fun i ↦ fderiv ℝ (eqCon i) x) (fun j ↦ fderiv ℝ (Φ j) x) p (d q) = 0)
    (hdiag : ∀ p : ιEq ⊕ ιBnd,
      Sum.elim (fun i ↦ fderiv ℝ (eqCon i) x) (fun j ↦ fderiv ℝ (Φ j) x) p (d p) ≠ 0) :
    P.HasLICQ x := by
  subst hP
  rw [Optimization.NonlinearProgram.hasLICQ_iff]
  let A := {k : ιBnd ⊕ ιBnd //
    Sum.elim (fun j y ↦ u j - Φ j y) (fun j y ↦ Φ j y - l j) k x = 0}
  let sgn : ιEq ⊕ A → ℝ := Sum.elim (fun _ ↦ 1) fun k ↦
    match k.1 with
    | Sum.inl _ => -1
    | Sum.inr _ => 1
  let mapIdx : ιEq ⊕ A → ιEq ⊕ ιBnd := Sum.elim Sum.inl fun k ↦
    match k.1 with
    | Sum.inl j => Sum.inr j
    | Sum.inr j => Sum.inr j
  have hmap_inj : Function.Injective mapIdx := by
    rintro (i₁ | ⟨k₁, hk₁⟩) (i₂ | ⟨k₂, hk₂⟩) heq
    · congr 1; exact Sum.inl.inj heq
    · cases k₂ <;> simp [mapIdx] at heq
    · cases k₁ <;> simp [mapIdx] at heq
    · rcases k₁ with j₁ | j₁ <;> rcases k₂ with j₂ | j₂
      · simp only [mapIdx, Sum.elim_inr, Sum.inr.injEq] at heq; subst heq; rfl
      · simp only [mapIdx, Sum.elim_inr, Sum.inr.injEq] at heq; subst heq
        simp only [Sum.elim_inl, Sum.elim_inr] at hk₁ hk₂
        linarith [hlu j₁]
      · simp only [mapIdx, Sum.elim_inr, Sum.inr.injEq] at heq; subst heq
        simp only [Sum.elim_inl, Sum.elim_inr] at hk₁ hk₂
        linarith [hlu j₁]
      · simp only [mapIdx, Sum.elim_inr, Sum.inr.injEq] at heq; subst heq; rfl
  have hfull : LinearIndependent ℝ
      (Sum.elim (fun i ↦ fderiv ℝ (eqCon i) x) (fun j ↦ fderiv ℝ (Φ j) x)) :=
    linearIndependent_strongDual_of_lowerTriangular _ rank hrank d hlow hdiag
  have hsub : LinearIndependent ℝ
      (Sum.elim (fun i ↦ fderiv ℝ (eqCon i) x) (fun j ↦ fderiv ℝ (Φ j) x) ∘ mapIdx) :=
    hfull.comp mapIdx hmap_inj
  have hsgn_ne : ∀ p : ιEq ⊕ A, sgn p ≠ 0 := by
    rintro (i | ⟨j | j, _⟩) <;> norm_num [sgn]
  have hscaled : LinearIndependent ℝ
      (fun p : ιEq ⊕ A ↦ sgn p •
        (Sum.elim (fun i ↦ fderiv ℝ (eqCon i) x) (fun j ↦ fderiv ℝ (Φ j) x) (mapIdx p))) :=
    hsub.units_smul (fun p ↦ Units.mk0 (sgn p) (hsgn_ne p))
  have hcongr :
      (fun p : ιEq ⊕ A ↦ sgn p •
        (Sum.elim (fun i ↦ fderiv ℝ (eqCon i) x) (fun j ↦ fderiv ℝ (Φ j) x) (mapIdx p))) =
      Sum.elim (fun i ↦ fderiv ℝ (eqCon i) x)
        (fun k : A ↦ fderiv ℝ
          (Sum.elim (fun j y ↦ u j - Φ j y) (fun j y ↦ Φ j y - l j) k.1) x) := by
    funext p
    rcases p with i | ⟨j | j, _⟩
    · simp [sgn, mapIdx]
    · simp only [sgn, mapIdx, Sum.elim_inr, Sum.elim_inl, neg_one_smul]
      exact ((hΦ_diff j).hasFDerivAt.const_sub (u j)).fderiv.symm
    · simp only [sgn, mapIdx, Sum.elim_inr, one_smul]
      exact ((hΦ_diff j).hasFDerivAt.sub_const (l j)).fderiv.symm
  rwa [hcongr] at hscaled

end TriangularLICQ

/-! ### 2. Gradients and Quadratic Sufficient Descent in the $y$-Subproblem -/

section SubproblemGradientsAndDescent

section Gradients

variable {Ex Ey H : Type*}
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma hasGradientAt_inner_comp_clm {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] H) (v c : H) (z : E) :
    HasGradientAt (fun q : E ↦ ⟪v, T q + c⟫) (ContinuousLinearMap.adjoint T v) z := by
  have heq : (fun q : E ↦ ⟪v, T q + c⟫) =
      fun q : E ↦ ⟪ContinuousLinearMap.adjoint T v, q⟫ + ⟪v, c⟫ := by
    funext q
    rw [inner_add_right, ContinuousLinearMap.adjoint_inner_left]
  rw [heq]
  exact ((innerSL ℝ (ContinuousLinearMap.adjoint T v)).hasFDerivAt).add_const (⟪v, c⟫)

private lemma hasGradientAt_half_mul_norm_sq_comp_clm {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (T : E →L[ℝ] H) (c : H) (ρ : ℝ) (z : E) :
    HasGradientAt (fun q : E ↦ (ρ / 2) * ‖T q + c‖ ^ 2)
      (ρ • ContinuousLinearMap.adjoint T (T z + c)) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have haff : HasFDerivAt (fun q : E ↦ T q + c) T z := T.hasFDerivAt.add_const c
  have hsq : HasFDerivAt (fun r : H ↦ ‖r‖ ^ 2) (2 • innerSL ℝ (T z + c)) (T z + c) :=
    (hasStrictFDerivAt_norm_sq (T z + c)).hasFDerivAt
  have hcomp : HasFDerivAt (fun q : E ↦ (ρ / 2) * ‖T q + c‖ ^ 2)
      ((ρ / 2) • ((2 • innerSL ℝ (T z + c)).comp T)) z :=
    (hsq.comp z haff).const_smul (ρ / 2)
  refine hcomp.congr_fderiv ?_
  ext d
  change ((ρ / 2) • ((2 • innerSL ℝ (T z + c)).comp T)) d =
    ⟪ρ • ContinuousLinearMap.adjoint T (T z + c), d⟫
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
  ring

/-- Exact $x$-gradient of `threeBlockAugLag`. -/
theorem hasGradientAt_threeBlockAugLag_x [CompleteSpace Ex]
    {C : Ex → ℝ} {gC : Ex} {x : Ex}
    (hC : HasGradientAt C gC x) (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    (w : H) (θ ρ : ℝ) (y : Ey) (u v : H) :
    HasGradientAt (fun z ↦ threeBlockAugLag C A B w θ ρ z y u v)
      (gC + ContinuousLinearMap.adjoint A (v + ρ • (A x + B y + u))) x := by
  have heq : (fun z ↦ threeBlockAugLag C A B w θ ρ z y u v) =
      fun z ↦ (C z + (⟪w, u⟫ + (θ / 2) * ‖u‖ ^ 2)) +
        (⟪v, A z + (B y + u)⟫ + (ρ / 2) * ‖A z + (B y + u)‖ ^ 2) := by
    funext z
    simp only [threeBlockAugLag_apply]
    have hvec : A z + B y + u = A z + (B y + u) := by abel
    rw [hvec]; ring
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun z ↦ C z + (⟪w, u⟫ + (θ / 2) * ‖u‖ ^ 2)) (innerSL ℝ gC) x :=
    (hasGradientAt_iff_hasFDerivAt.1 hC).add_const _
  have h2 := hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_inner_comp_clm A v (B y + u) x)
  have h3 := hasGradientAt_iff_hasFDerivAt.1
    (hasGradientAt_half_mul_norm_sq_comp_clm A (B y + u) ρ x)
  refine (h1.add (h2.add h3)).congr_fderiv ?_
  ext d
  change ⟪gC, d⟫ + (⟪ContinuousLinearMap.adjoint A v, d⟫ +
      ⟪ρ • ContinuousLinearMap.adjoint A (A x + (B y + u)), d⟫) =
    ⟪gC + ContinuousLinearMap.adjoint A (v + ρ • (A x + B y + u)), d⟫
  have hvec : A x + (B y + u) = A x + B y + u := by abel
  rw [hvec]
  simp only [map_add, map_smul, inner_add_left]

/-- Exact $y$-gradient of `threeBlockAugLag`. -/
theorem hasGradientAt_threeBlockAugLag_y [CompleteSpace Ey]
    (C : Ex → ℝ) (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    (w : H) (θ ρ : ℝ) (x : Ex) (y : Ey) (u v : H) :
    HasGradientAt (fun z ↦ threeBlockAugLag C A B w θ ρ x z u v)
      (ContinuousLinearMap.adjoint B (v + ρ • (A x + B y + u))) y := by
  have heq : (fun z ↦ threeBlockAugLag C A B w θ ρ x z u v) =
      fun z ↦ (C x + ⟪w, u⟫ + (θ / 2) * ‖u‖ ^ 2) +
        (⟪v, B z + (A x + u)⟫ + (ρ / 2) * ‖B z + (A x + u)‖ ^ 2) := by
    funext z
    simp only [threeBlockAugLag_apply]
    have hvec : A x + B z + u = B z + (A x + u) := by abel
    rw [hvec]; ring
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  have h2 := hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_inner_comp_clm B v (A x + u) y)
  have h3 := hasGradientAt_iff_hasFDerivAt.1
    (hasGradientAt_half_mul_norm_sq_comp_clm B (A x + u) ρ y)
  refine ((h2.add h3).const_add (C x + ⟪w, u⟫ + (θ / 2) * ‖u‖ ^ 2)).congr_fderiv ?_
  ext d
  change ⟪ContinuousLinearMap.adjoint B v, d⟫ +
      ⟪ρ • ContinuousLinearMap.adjoint B (B y + (A x + u)), d⟫ =
    ⟪ContinuousLinearMap.adjoint B (v + ρ • (A x + B y + u)), d⟫
  have hvec : B y + (A x + u) = A x + B y + u := by abel
  rw [hvec]
  simp only [map_add, map_smul, inner_add_left]

/-- Exact $u$-gradient of `threeBlockAugLag`. -/
theorem hasGradientAt_threeBlockAugLag_u (C : Ex → ℝ) (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    (w : H) (θ ρ : ℝ) (x : Ex) (y : Ey) (u v : H) :
    HasGradientAt (fun q ↦ threeBlockAugLag C A B w θ ρ x y q v)
      (w + θ • u + v + ρ • (A x + B y + u)) u := by
  have heq : (fun q ↦ threeBlockAugLag C A B w θ ρ x y q v) =
      fun q ↦ ((C x + ⟪w, q⟫) + (θ / 2) * ‖(ContinuousLinearMap.id ℝ H) q + 0‖ ^ 2) +
        (⟪v, (ContinuousLinearMap.id ℝ H) q + (A x + B y)⟫ +
          (ρ / 2) * ‖(ContinuousLinearMap.id ℝ H) q + (A x + B y)‖ ^ 2) := by
    funext q
    simp only [threeBlockAugLag_apply, ContinuousLinearMap.id_apply, add_zero]
    have hvec : A x + B y + q = q + (A x + B y) := by abel
    rw [hvec]; ring
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  have hw : HasFDerivAt (fun q : H ↦ C x + ⟪w, q⟫) (innerSL ℝ w) u :=
    ((innerSL ℝ w).hasFDerivAt).const_add (C x)
  have hθ := hasGradientAt_iff_hasFDerivAt.1
    (hasGradientAt_half_mul_norm_sq_comp_clm (ContinuousLinearMap.id ℝ H) 0 θ u)
  have hv := hasGradientAt_iff_hasFDerivAt.1
    (hasGradientAt_inner_comp_clm (ContinuousLinearMap.id ℝ H) v (A x + B y) u)
  have hρ := hasGradientAt_iff_hasFDerivAt.1
    (hasGradientAt_half_mul_norm_sq_comp_clm (ContinuousLinearMap.id ℝ H) (A x + B y) ρ u)
  refine ((hw.add hθ).add (hv.add hρ)).congr_fderiv ?_
  ext d
  change ⟪w, d⟫ +
      ⟪θ • ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ H) (u + 0), d⟫ +
      (⟪ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ H) v, d⟫ +
        ⟪ρ • ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ H)
          (u + (A x + B y)), d⟫) =
    ⟪w + θ • u + v + ρ • (A x + B y + u), d⟫
  have hid : ∀ z : H,
      ContinuousLinearMap.adjoint (ContinuousLinearMap.id ℝ H) z = z := fun z ↦ by
    apply (innerSL_inj (𝕜 := ℝ)).1
    ext q
    exact ContinuousLinearMap.adjoint_inner_left (ContinuousLinearMap.id ℝ H) q z
  have hvec : u + (A x + B y) = A x + B y + u := by abel
  rw [hid, hid, hid, add_zero, hvec]
  simp only [inner_add_left]
  ring

end Gradients

section QuadraticDescent

variable {Ex Ey H : Type*}
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact quadratic expansion of `threeBlockAugLag` in the `y`-variable when `Ey` and `H` are
complete Hilbert spaces (needed for `ContinuousLinearMap.adjoint`). -/
theorem threeBlockAugLag_sub_eq_inner_add_norm_sq
    [CompleteSpace Ey] [CompleteSpace H]
    (C : Ex → ℝ) (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    (w : H) (θ ρ : ℝ) (x : Ex) (y' z : Ey) (u v : H) :
    threeBlockAugLag C A B w θ ρ x z u v - threeBlockAugLag C A B w θ ρ x y' u v =
      ⟪ContinuousLinearMap.adjoint B (v + ρ • (A x + B y' + u)), z - y'⟫ +
        (ρ / 2) * ‖B z - B y'‖ ^ 2 := by
  let qy := A x + B y' + u
  let qz := A x + B z + u
  have hdiff : qz - qy = B (z - y') := by
    simp only [qz, qy, map_sub]; abel
  have hqz : qz = qy + B (z - y') := by rw [← hdiff]; abel
  have hnorm : ‖qz‖ ^ 2 - ‖qy‖ ^ 2 =
      2 * ⟪qy, B (z - y')⟫ + ‖B z - B y'‖ ^ 2 := by
    rw [hqz, norm_add_sq_real qy (B (z - y')), map_sub]
    ring
  have hadj : ⟪ContinuousLinearMap.adjoint B (v + ρ • qy), z - y'⟫ =
      ⟪v, B (z - y')⟫ + ρ * ⟪qy, B (z - y')⟫ := by
    rw [ContinuousLinearMap.adjoint_inner_left, inner_add_left, real_inner_smul_left]
  simp only [threeBlockAugLag_apply]
  have hv_diff : ⟪v, qz⟫ - ⟪v, qy⟫ = ⟪v, B (z - y')⟫ := by
    rw [← inner_sub_right, hdiff]
  calc
    (C x + ⟪w, u⟫ + θ / 2 * ‖u‖ ^ 2 + ⟪v, qz⟫ + ρ / 2 * ‖qz‖ ^ 2) -
      (C x + ⟪w, u⟫ + θ / 2 * ‖u‖ ^ 2 + ⟪v, qy⟫ + ρ / 2 * ‖qy‖ ^ 2)
      = (⟪v, qz⟫ - ⟪v, qy⟫) + (ρ / 2) * (‖qz‖ ^ 2 - ‖qy‖ ^ 2) := by ring
    _ = ⟪v, B (z - y')⟫ + (ρ / 2) * (2 * ⟪qy, B (z - y')⟫ + ‖B z - B y'‖ ^ 2) := by
        rw [hv_diff, hnorm]
    _ = (⟪v, B (z - y')⟫ + ρ * ⟪qy, B (z - y')⟫) + (ρ / 2) * ‖B z - B y'‖ ^ 2 := by ring
    _ = ⟪ContinuousLinearMap.adjoint B (v + ρ • qy), z - y'⟫ +
        (ρ / 2) * ‖B z - B y'‖ ^ 2 := by rw [hadj]

/-- General variational KKT tangent bound: under smooth $B$-dominated inequality constraints
`Φ i z ≤ Tmax i` (`i : ι`) with `C_Δ ≥ 0`, complementary-slack KKT multipliers `lam i ≥ 0`
summing to `∑ i, lam i ≤ Λ`, and a variational KKT inequality on `R`, any feasible `z ∈ R`
satisfies `⟪g_obj, z - y'⟫ ≥ -(Λ * C_Δ / 2) * ‖B z - B y'‖ ^ 2`. -/
theorem inner_ge_neg_mul_norm_sub_sq_of_variationalKKT {ι : Type*} [Fintype ι]
    (B : Ey →L[ℝ] H) (R : Set Ey)
    (Φ : ι → Ey → ℝ) (Tmax : ι → ℝ) (gΦ : ι → Ey) (lam : ι → ℝ)
    (C_Δ Λ : ℝ) (hCΔ : 0 ≤ C_Δ) (g_obj y' : Ey)
    (hlam_nonneg : ∀ i, 0 ≤ lam i)
    (hlam_compl : ∀ i, lam i * (Tmax i - Φ i y') = 0)
    (hlam_sum : ∑ i, lam i ≤ Λ)
    (hsmooth : ∀ i, ∀ z ∈ R,
      Φ i z - Φ i y' ≥ ⟪gΦ i, z - y'⟫ - (C_Δ / 2) * ‖B z - B y'‖ ^ 2)
    (hkkt : ∀ z ∈ R, 0 ≤ ⟪g_obj + ∑ i, lam i • gΦ i, z - y'⟫)
    {z : Ey} (hzR : z ∈ R) (hz_feas : ∀ i, Φ i z ≤ Tmax i) :
    ⟪g_obj, z - y'⟫ ≥ -(Λ * C_Δ / 2) * ‖B z - B y'‖ ^ 2 := by
  have hvi := hkkt z hzR
  rw [inner_add_left, sum_inner] at hvi
  simp only [real_inner_smul_left] at hvi
  have hsum_le : ∑ i, lam i * ⟪gΦ i, z - y'⟫ ≤
      ∑ i, lam i * (C_Δ / 2 * ‖B z - B y'‖ ^ 2) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsm := hsmooth i z hzR
    have hgap : Φ i y' - Φ i z ≤ (C_Δ / 2) * ‖B z - B y'‖ ^ 2 - ⟪gΦ i, z - y'⟫ := by linarith
    have hcompl : lam i * (Φ i y' - Φ i z) = lam i * (Tmax i - Φ i z) := by
      have hc := hlam_compl i
      linarith
    have hnonneg : 0 ≤ lam i * (Φ i y' - Φ i z) := by
      rw [hcompl]
      exact mul_nonneg (hlam_nonneg i) (sub_nonneg.2 (hz_feas i))
    have hmul := mul_le_mul_of_nonneg_left hgap (hlam_nonneg i)
    linarith
  have hfac : ∑ i, lam i * (C_Δ / 2 * ‖B z - B y'‖ ^ 2) =
      (∑ i, lam i) * (C_Δ / 2 * ‖B z - B y'‖ ^ 2) := by
    rw [Finset.sum_mul]
  have hbound : (∑ i, lam i) * (C_Δ / 2 * ‖B z - B y'‖ ^ 2) ≤
      Λ * (C_Δ / 2 * ‖B z - B y'‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hlam_sum (by positivity)
  linarith

/-- Quadratic sufficient descent in the `y`-subproblem from a variational KKT condition and
`2 * C_Δ * Λ ≤ ρ`. -/
theorem threeBlockAugLag_y_descent_of_variationalKKT {ι : Type*} [Fintype ι]
    [CompleteSpace Ey] [CompleteSpace H]
    (C : Ex → ℝ) (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    (w : H) (θ ρ : ℝ) (x : Ex) (u v : H) (R : Set Ey)
    (Φ : ι → Ey → ℝ) (Tmax : ι → ℝ) (gΦ : ι → Ey) (lam : ι → ℝ)
    (C_Δ Λ : ℝ) (hCΔ : 0 ≤ C_Δ) (hρ : 2 * C_Δ * Λ ≤ ρ) (y' : Ey)
    (hlam_nonneg : ∀ i, 0 ≤ lam i)
    (hlam_compl : ∀ i, lam i * (Tmax i - Φ i y') = 0)
    (hlam_sum : ∑ i, lam i ≤ Λ)
    (hsmooth : ∀ i, ∀ z ∈ R,
      Φ i z - Φ i y' ≥ ⟪gΦ i, z - y'⟫ - (C_Δ / 2) * ‖B z - B y'‖ ^ 2)
    (hkkt : ∀ z ∈ R,
      0 ≤ ⟪ContinuousLinearMap.adjoint B (v + ρ • (A x + B y' + u)) +
        ∑ i, lam i • gΦ i, z - y'⟫)
    {z : Ey} (hzR : z ∈ R) (hz_feas : ∀ i, Φ i z ≤ Tmax i) :
    threeBlockAugLag C A B w θ ρ x z u v - threeBlockAugLag C A B w θ ρ x y' u v ≥
      (ρ / 4) * ‖B z - B y'‖ ^ 2 := by
  rw [threeBlockAugLag_sub_eq_inner_add_norm_sq]
  have htan := inner_ge_neg_mul_norm_sub_sq_of_variationalKKT B R Φ Tmax gΦ lam C_Δ Λ hCΔ
    (ContinuousLinearMap.adjoint B (v + ρ • (A x + B y' + u))) y'
    hlam_nonneg hlam_compl hlam_sum hsmooth hkkt hzR hz_feas
  have hnorm_sq : 0 ≤ ‖B z - B y'‖ ^ 2 := sq_nonneg _
  nlinarith

/-- Specialization of quadratic sufficient descent directly to
`Optimization.NonlinearProgram.IsKKTPoint` when the constraints `Tmax i - Φ i z ≥ 0` have
$C_\Delta$-smooth gradients wrt the $B$-seminorm. -/
theorem threeBlockAugLag_y_descent_of_isKKTPoint {ι : Type*} [Fintype ι]
    [CompleteSpace Ey] [CompleteSpace H]
    (C : Ex → ℝ) (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    (w : H) (θ ρ : ℝ) (x : Ex) (u v : H)
    (Φ : ι → Ey → ℝ) (Tmax : ι → ℝ) (gΦ : ι → Ey) (lam : ι → ℝ)
    (C_Δ Λ : ℝ) (hCΔ : 0 ≤ C_Δ) (hρ : 2 * C_Δ * Λ ≤ ρ) (y' : Ey)
    (P : Optimization.NonlinearProgram Ey Empty ι)
    (hP : P = ⟨fun z ↦ threeBlockAugLag C A B w θ ρ x z u v, isEmptyElim,
      fun i z ↦ Tmax i - Φ i z⟩)
    (hkkt : P.IsKKTPoint y' isEmptyElim lam)
    (hgΦ : ∀ i, HasGradientAt (Φ i) (gΦ i) y')
    (hsmooth : ∀ i z, Φ i z - Φ i y' ≥ ⟪gΦ i, z - y'⟫ - (C_Δ / 2) * ‖B z - B y'‖ ^ 2)
    (hlam_sum : ∑ i, lam i ≤ Λ)
    {z : Ey} (hz : P.IsFeasible z) :
    threeBlockAugLag C A B w θ ρ x z u v - threeBlockAugLag C A B w θ ρ x y' u v ≥
      (ρ / 4) * ‖B z - B y'‖ ^ 2 := by
  subst hP
  have hgrad_obj := hasGradientAt_threeBlockAugLag_y C A B w θ ρ x y' u v
  have hstat : ContinuousLinearMap.adjoint B (v + ρ • (A x + B y' + u)) +
      ∑ i, lam i • gΦ i = 0 := by
    have hs := hkkt.stationarity
    have heq : fderiv ℝ (fun z ↦ threeBlockAugLag C A B w θ ρ x z u v) y' -
        ∑ i, lam i • fderiv ℝ (fun z ↦ Tmax i - Φ i z) y' =
        innerSL ℝ (ContinuousLinearMap.adjoint B (v + ρ • (A x + B y' + u)) +
          ∑ i, lam i • gΦ i) := by
      rw [hgrad_obj.hasFDerivAt.fderiv]
      have hfd : ∀ i, fderiv ℝ (fun z ↦ Tmax i - Φ i z) y' = -innerSL ℝ (gΦ i) := fun i ↦ by
        rw [((hgΦ i).hasFDerivAt.const_sub (Tmax i)).fderiv]
        rfl
      simp_rw [hfd, smul_neg, Finset.sum_neg_distrib, sub_neg_eq_add, map_add, map_sum, map_smul]
      rfl
    have hs' : fderiv ℝ (fun z ↦ threeBlockAugLag C A B w θ ρ x z u v) y' -
        ∑ i, lam i • fderiv ℝ (fun z ↦ Tmax i - Φ i z) y' = 0 := by
      simpa using hs
    rw [heq] at hs'
    exact (innerSL_inj (𝕜 := ℝ)).1 (by simpa using hs')
  refine threeBlockAugLag_y_descent_of_variationalKKT C A B w θ ρ x u v Set.univ
    Φ Tmax gΦ lam C_Δ Λ hCΔ hρ y'
    hkkt.2.1 hkkt.compl_slackness hlam_sum
    (fun i z _ ↦ hsmooth i z)
    (fun z _ ↦ by rw [hstat, inner_zero_left])
    (Set.mem_univ z) (fun i ↦ sub_nonneg.1 (hz.2 i))

/-- Unconditional KKT normal-cone inclusion for smooth inequality constraints: if `y'` satisfies
`Φ i y' ≤ Tmax i`, `lam i ≥ 0`, `lam i * (Tmax i - Φ i y') = 0`, and
`HasGradientAt (Φ i) (gΦ i) y'`, then `∑ i, lam i • gΦ i` belongs to
`VariationalAnalysis.innerLimitingNormalCone {z | ∀ i, Φ i z ≤ Tmax i} y'`. -/
theorem neg_mem_innerLimitingNormalCone_of_ineq_kkt {ι : Type*} [Fintype ι]
    [CompleteSpace Ey]
    (Φ : ι → Ey → ℝ) (Tmax : ι → ℝ) (gΦ : ι → Ey) (lam : ι → ℝ) (y' : Ey)
    (hy' : ∀ i, Φ i y' ≤ Tmax i) (hlam_nonneg : ∀ i, 0 ≤ lam i)
    (hlam_compl : ∀ i, lam i * (Tmax i - Φ i y') = 0)
    (hgΦ : ∀ i, HasGradientAt (Φ i) (gΦ i) y') :
    ∑ i, lam i • gΦ i ∈
      VariationalAnalysis.innerLimitingNormalCone {z | ∀ i, Φ i z ≤ Tmax i} y' := by
  let Y : Set Ey := {z | ∀ i, Φ i z ≤ Tmax i}
  refine VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone Y y' ?_
  have hsingle : ∀ i : ι, lam i • gΦ i ∈ VariationalAnalysis.innerFrechetNormalCone Y y' := by
    intro i
    by_cases hli : lam i = 0
    · rw [hli, zero_smul, VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff]
      exact hy'
    · have hact : Φ i y' = Tmax i := by
        have hm := mul_eq_zero.1 (hlam_compl i) |>.resolve_left hli
        linarith
      refine VariationalAnalysis.smul_mem_innerFrechetNormalCone (hlam_nonneg i) ?_
      rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos]
      refine ⟨hy', fun ε hε ↦ ?_⟩
      obtain ⟨δ, hδ, hball⟩ :=
        Metric.eventually_nhds_iff.1 ((hgΦ i).hasFDerivAt.isLittleO.bound hε)
      refine ⟨δ, hδ, fun z hz hnorm ↦ ?_⟩
      have hbd := hball (by simpa [dist_eq_norm] using hnorm)
      change ‖Φ i z - Φ i y' - ⟪gΦ i, z - y'⟫‖ ≤ ε * ‖z - y'‖ at hbd
      simp only [Real.norm_eq_abs, abs_le] at hbd
      have hle : Φ i z - Φ i y' ≤ 0 := by linarith [hz i, hact]
      linarith
  have hsum : ∀ s : Finset ι, ∑ i ∈ s, lam i • gΦ i ∈
      VariationalAnalysis.innerFrechetNormalCone Y y' := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff]
      exact hy'
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact VariationalAnalysis.add_mem_innerFrechetNormalCone (hsingle a) ih
  exact hsum Finset.univ

end QuadraticDescent

section ProdLpDescent

private lemma norm_fst_sub_le_of_dom {Tmp Rmp H : Type*}
    [NormedAddCommGroup Tmp] [InnerProductSpace ℝ Tmp]
    [NormedAddCommGroup Rmp] [InnerProductSpace ℝ Rmp]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {B : WithLp 2 (Tmp × Rmp) →L[ℝ] H}
    (hB : ∀ d : WithLp 2 (Tmp × Rmp), ‖d.fst‖ ≤ ‖B d‖) (z y' : WithLp 2 (Tmp × Rmp)) :
    ‖z.fst - y'.fst‖ ≤ ‖B z - B y'‖ := by
  have hsub : (z - y').fst = z.fst - y'.fst := rfl
  rw [← hsub, ← map_sub]
  exact hB (z - y')

section SingleProdLp

variable {Ex Tmp Rmp H : Type*}
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
  [NormedAddCommGroup Tmp] [InnerProductSpace ℝ Tmp]
  [NormedAddCommGroup Rmp] [InnerProductSpace ℝ Rmp]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Product-domain `WithLp 2 (Tmp × Rmp)` quadratic sufficient descent in the `y`-subproblem:
when `Y = WithLp.ofLp ⁻¹' ({p | ∀ i, Φ i p ≤ Tmax i} ×ˢ RSet)` with `Φ i` having
`C_Δ`-Lipschitz gradient (`TauCeti.HasLipschitzGrad`), `‖d.fst‖ ≤ ‖B d‖` for all `d`,
stationarity holds on `Tmp` with multipliers `∑ i, lam i ≤ Λ`, the convex/variational block
`RSet` satisfies `0 ≤ ⟪g_y.snd, r - y'.snd⟫` for all `r ∈ RSet`, and `2 * C_Δ * Λ ≤ ρ`, every
feasible `z ∈ Y` satisfies `L(..., z, ...) - L(..., y', ...) ≥ (ρ / 4) * ‖B z - B y'‖ ^ 2`. -/
theorem threeBlockAugLag_y_descent_prodLp {ι : Type*} [Fintype ι]
    [CompleteSpace Tmp] [CompleteSpace Rmp] [CompleteSpace H]
    (C : Ex → ℝ) (A : Ex →L[ℝ] H) (B : WithLp 2 (Tmp × Rmp) →L[ℝ] H)
    (w : H) (θ ρ : ℝ) (x : Ex) (u v : H)
    (Φ : ι → Tmp → ℝ) (gΦ : ι → Tmp → Tmp) (Tmax : ι → ℝ) (RSet : Set Rmp)
    (lam : ι → ℝ) (C_Δ Λ : ℝ) (hCΔ : 0 ≤ C_Δ) (hρ : 2 * C_Δ * Λ ≤ ρ)
    (hLip : ∀ i, TauCeti.HasLipschitzGrad C_Δ (Φ i) (gΦ i))
    (hB : ∀ d : WithLp 2 (Tmp × Rmp), ‖d.fst‖ ≤ ‖B d‖)
    (y' : WithLp 2 (Tmp × Rmp))
    (hlam_nonneg : ∀ i, 0 ≤ lam i)
    (hlam_compl : ∀ i, lam i * (Tmax i - Φ i y'.fst) = 0)
    (hlam_sum : ∑ i, lam i ≤ Λ)
    (hstat_fst :
      (ContinuousLinearMap.adjoint B (v + ρ • (A x + B y' + u))).fst +
        ∑ i, lam i • gΦ i y'.fst = 0)
    (hvar_snd : ∀ r ∈ RSet,
      0 ≤ ⟪(ContinuousLinearMap.adjoint B (v + ρ • (A x + B y' + u))).snd, r - y'.snd⟫)
    {z : WithLp 2 (Tmp × Rmp)} (hz_ineq : ∀ i, Φ i z.fst ≤ Tmax i) (hz_R : z.snd ∈ RSet) :
    threeBlockAugLag C A B w θ ρ x z u v - threeBlockAugLag C A B w θ ρ x y' u v ≥
      (ρ / 4) * ‖B z - B y'‖ ^ 2 := by
  classical
  let ΦLift : ι → WithLp 2 (Tmp × Rmp) → ℝ := fun i q ↦ Φ i q.fst
  let gΦLift : ι → WithLp 2 (Tmp × Rmp) := fun i ↦ WithLp.toLp 2 (gΦ i y'.fst, (0 : Rmp))
  let RLift : Set (WithLp 2 (Tmp × Rmp)) := WithLp.ofLp ⁻¹' (Set.univ ×ˢ RSet)
  refine threeBlockAugLag_y_descent_of_variationalKKT C A B w θ ρ x u v RLift
    ΦLift Tmax gΦLift lam C_Δ Λ hCΔ hρ y' hlam_nonneg hlam_compl hlam_sum
    (fun i q _ ↦ ?_) (fun q hq ↦ ?_) ⟨Set.mem_univ _, hz_R⟩ hz_ineq
  · have habs := (hLip i).abs_sub_sub_inner_le y'.fst q.fst
    have hlow := (abs_le.1 habs).1
    have hdom := norm_fst_sub_le_of_dom hB q y'
    have hsq : ‖q.fst - y'.fst‖ ^ 2 ≤ ‖B q - B y'‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (q.fst - y'.fst), norm_nonneg (B q - B y')]) hdom
    have hinner : ⟪gΦLift i, q - y'⟫ = ⟪gΦ i y'.fst, q.fst - y'.fst⟫ := by
      rw [WithLp.prod_inner_apply]
      simp [gΦLift]
    rw [hinner]
    have hc : (C_Δ / 2) * ‖q.fst - y'.fst‖ ^ 2 ≤ (C_Δ / 2) * ‖B q - B y'‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    change Φ i q.fst - Φ i y'.fst ≥ _
    linarith
  · rw [WithLp.prod_inner_apply]
    have hfst_sum : (∑ i, lam i • gΦLift i).fst = ∑ i, lam i • gΦ i y'.fst := by
      clear hq; induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (lam a • gΦLift a).fst + (∑ i ∈ s, lam i • gΦLift i).fst = _
        rw [ih]; rfl
    have hsnd_sum : (∑ i, lam i • gΦLift i).snd = 0 := by
      clear hq; induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        change (lam a • gΦLift a).snd + (∑ i ∈ s, lam i • gΦLift i).snd = 0
        rw [ih]; simp [gΦLift]
    have hfst0 : (ContinuousLinearMap.adjoint B (v + ρ • (A x + B y' + u)) +
        ∑ i, lam i • gΦLift i).fst = 0 := by
      change (ContinuousLinearMap.adjoint B (v + ρ • (A x + B y' + u))).fst +
          (∑ i, lam i • gΦLift i).fst = 0
      rw [hfst_sum, hstat_fst]
    have hsnd0 : (ContinuousLinearMap.adjoint B (v + ρ • (A x + B y' + u)) +
        ∑ i, lam i • gΦLift i).snd =
        (ContinuousLinearMap.adjoint B (v + ρ • (A x + B y' + u))).snd := by
      change (ContinuousLinearMap.adjoint B (v + ρ • (A x + B y' + u))).snd +
          (∑ i, lam i • gΦLift i).snd = _
      rw [hsnd_sum, add_zero]
    change 0 ≤
      ⟪(ContinuousLinearMap.adjoint B (v + ρ • (A x + B y' + u)) +
          ∑ i, lam i • gΦLift i).fst, (q - y').fst⟫ +
      ⟪(ContinuousLinearMap.adjoint B (v + ρ • (A x + B y' + u)) +
          ∑ i, lam i • gΦLift i).snd, (q - y').snd⟫
    rw [hfst0, hsnd0, inner_zero_left, zero_add]
    exact hvar_snd q.snd hq.2

/-- Product-domain `WithLp 2 (Tmp × Rmp)` normal-cone inclusion for KKT stationary points on
`Y = WithLp.ofLp ⁻¹' ({p | ∀ i, Φ i p ≤ Tmax i} ×ˢ RSet)` with convex `RSet`. -/
theorem neg_mem_innerLimitingNormalCone_prodLp_kkt {ι : Type*} [Fintype ι]
    [CompleteSpace Tmp]
    (Φ : ι → Tmp → ℝ) (gΦ : ι → Tmp → Tmp) (Tmax : ι → ℝ) (RSet : Set Rmp)
    (hR : Convex ℝ RSet) (lam : ι → ℝ)
    (hgΦ : ∀ i, ∀ p, HasGradientAt (Φ i) (gΦ i p) p)
    (y' : WithLp 2 (Tmp × Rmp)) (g_y : WithLp 2 (Tmp × Rmp))
    (hy'_ineq : ∀ i, Φ i y'.fst ≤ Tmax i) (hy'_R : y'.snd ∈ RSet)
    (hlam_nonneg : ∀ i, 0 ≤ lam i)
    (hlam_compl : ∀ i, lam i * (Tmax i - Φ i y'.fst) = 0)
    (hstat_fst : g_y.fst + ∑ i, lam i • gΦ i y'.fst = 0)
    (hvar_snd : ∀ r ∈ RSet, 0 ≤ ⟪g_y.snd, r - y'.snd⟫) :
    -g_y ∈ VariationalAnalysis.innerLimitingNormalCone
      (WithLp.ofLp ⁻¹' ({p : Tmp | ∀ i, Φ i p ≤ Tmax i} ×ˢ RSet)) y' := by
  rw [VariationalAnalysis.mem_innerLimitingNormalCone_prodLp_iff]
  refine ⟨?_, ?_⟩
  · have hneg : (-g_y).fst = ∑ i, lam i • gΦ i y'.fst := by
      have : g_y.fst = -(∑ i, lam i • gΦ i y'.fst) := eq_neg_of_add_eq_zero_left hstat_fst
      change -(g_y.fst) = _
      rw [this, neg_neg]
    rw [hneg]
    exact neg_mem_innerLimitingNormalCone_of_ineq_kkt Φ Tmax (fun i ↦ gΦ i y'.fst) lam y'.fst
      hy'_ineq hlam_nonneg hlam_compl (fun i ↦ hgΦ i y'.fst)
  · refine VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone
      RSet y'.snd ?_
    rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff,
      VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hR hy'_R]
    intro r hr
    change ⟪(-g_y).snd, r - y'.snd⟫ ≤ 0
    have hsnd : (-g_y).snd = -(g_y.snd) := rfl
    rw [hsnd, inner_neg_left]
    linarith [hvar_snd r hr]

end SingleProdLp

section BlockProdLp

variable {Ex Rmp H ιL : Type*} [Fintype ιL]
  {Tmp : ιL → Type*} [∀ e, NormedAddCommGroup (Tmp e)]
  [∀ e, InnerProductSpace ℝ (Tmp e)] [∀ e, CompleteSpace (Tmp e)]
  {ιT : ιL → Type*} [∀ e, Fintype (ιT e)]
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
  [NormedAddCommGroup Rmp] [InnerProductSpace ℝ Rmp]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Multi-block product-domain `WithLp 2 ((PiLp 2 Tmp) × Rmp)` quadratic sufficient descent in
the `y`-subproblem for block-separable inequality families `Φ e t (z.fst e) ≤ Tmax e t` with
per-block KKT multiplier bound `∑ t, lam e t ≤ Λ`, `0 ≤ Λ`, `0 ≤ C_Δ`, and `2 * C_Δ * Λ ≤ ρ`. -/
theorem threeBlockAugLag_y_descent_blockProdLp
    [CompleteSpace Rmp] [CompleteSpace H]
    (C : Ex → ℝ) (A : Ex →L[ℝ] H)
    (B : WithLp 2 ((PiLp 2 Tmp) × Rmp) →L[ℝ] H)
    (w : H) (θ ρ : ℝ) (x : Ex) (u v : H)
    (Φ : ∀ e, ιT e → Tmp e → ℝ) (gΦ : ∀ e, ιT e → Tmp e → Tmp e)
    (Tmax : ∀ e, ιT e → ℝ) (RSet : Set Rmp)
    (lam : ∀ e, ιT e → ℝ) (C_Δ Λ : ℝ)
    (hCΔ : 0 ≤ C_Δ) (hΛ : 0 ≤ Λ) (hρ : 2 * C_Δ * Λ ≤ ρ)
    (hLip : ∀ e t, TauCeti.HasLipschitzGrad C_Δ (Φ e t) (gΦ e t))
    (hB : ∀ d : WithLp 2 ((PiLp 2 Tmp) × Rmp), ‖d.fst‖ ≤ ‖B d‖)
    (y' : WithLp 2 ((PiLp 2 Tmp) × Rmp))
    (hlam_nonneg : ∀ e t, 0 ≤ lam e t)
    (hlam_compl : ∀ e t, lam e t * (Tmax e t - Φ e t (y'.fst e)) = 0)
    (hlam_sum : ∀ e, ∑ t : ιT e, lam e t ≤ Λ)
    (hstat_fst : ∀ e,
      (ContinuousLinearMap.adjoint B (v + ρ • (A x + B y' + u))).fst e +
        ∑ t : ιT e, lam e t • gΦ e t (y'.fst e) = 0)
    (hvar_snd : ∀ r ∈ RSet,
      0 ≤ ⟪(ContinuousLinearMap.adjoint B (v + ρ • (A x + B y' + u))).snd,
        r - y'.snd⟫)
    {z : WithLp 2 ((PiLp 2 Tmp) × Rmp)}
    (hz_ineq : ∀ e t, Φ e t (z.fst e) ≤ Tmax e t) (hz_R : z.snd ∈ RSet) :
    threeBlockAugLag C A B w θ ρ x z u v -
        threeBlockAugLag C A B w θ ρ x y' u v ≥
      (ρ / 4) * ‖B z - B y'‖ ^ 2 := by
  rw [threeBlockAugLag_sub_eq_inner_add_norm_sq, WithLp.prod_inner_apply]
  let g_y : WithLp 2 ((PiLp 2 Tmp) × Rmp) :=
    ContinuousLinearMap.adjoint B (v + ρ • (A x + B y' + u))
  have hsnd_ge : 0 ≤ ⟪g_y.snd, (z - y').snd⟫ := hvar_snd z.snd hz_R
  have hblock : ∀ e : ιL,
      ⟪g_y.fst e, z.fst e - y'.fst e⟫ ≥ -(Λ * C_Δ / 2) * ‖z.fst e - y'.fst e‖ ^ 2 := by
    intro e
    have hbound := inner_ge_neg_mul_norm_sub_sq_of_variationalKKT
      (ContinuousLinearMap.id ℝ (Tmp e)) Set.univ
      (Φ e) (Tmax e) (fun t ↦ gΦ e t (y'.fst e)) (lam e)
      C_Δ Λ hCΔ (g_y.fst e) (y'.fst e)
      (hlam_nonneg e) (hlam_compl e) (hlam_sum e)
      (fun t q _ ↦ by
        have habs := (hLip e t).abs_sub_sub_inner_le (y'.fst e) q
        have hlow := (abs_le.1 habs).1
        simp only [ContinuousLinearMap.id_apply]
        linarith)
      (fun q _ ↦ by rw [hstat_fst e, inner_zero_left])
      (Set.mem_univ (z.fst e)) (hz_ineq e)
    simpa only [ContinuousLinearMap.id_apply] using hbound
  have hpi : ⟪g_y.fst, (z - y').fst⟫ = ∑ e : ιL, ⟪g_y.fst e, z.fst e - y'.fst e⟫ := by
    rw [PiLp.inner_apply]; rfl
  have hsum_eq : ∑ e : ιL, -(Λ * C_Δ / 2) * ‖z.fst e - y'.fst e‖ ^ 2 =
      -(Λ * C_Δ / 2) * ‖z.fst - y'.fst‖ ^ 2 := by
    rw [← Finset.mul_sum, PiLp.norm_sq_eq_of_L2]
    rfl
  have hfst_ge : -(Λ * C_Δ / 2) * ‖z.fst - y'.fst‖ ^ 2 ≤ ⟪g_y.fst, (z - y').fst⟫ := by
    rw [← hsum_eq, hpi]
    exact Finset.sum_le_sum fun e _ ↦ hblock e
  have hdom : ‖z.fst - y'.fst‖ ≤ ‖B z - B y'‖ := norm_fst_sub_le_of_dom hB z y'
  have hsq : ‖z.fst - y'.fst‖ ^ 2 ≤ ‖B z - B y'‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (z.fst - y'.fst), norm_nonneg (B z - B y')]) hdom
  have hfst_B : -(Λ * C_Δ / 2) * ‖B z - B y'‖ ^ 2 ≤ ⟪g_y.fst, (z - y').fst⟫ := by
    have hc : 0 ≤ Λ * C_Δ / 2 := by positivity
    nlinarith
  have hnorm_sq : 0 ≤ ‖B z - B y'‖ ^ 2 := sq_nonneg _
  change (ρ / 4) * ‖B z - B y'‖ ^ 2 ≤
    ⟪g_y.fst, (z - y').fst⟫ + ⟪g_y.snd, (z - y').snd⟫ + (ρ / 2) * ‖B z - B y'‖ ^ 2
  nlinarith

/-- Multi-block product-domain `WithLp 2 ((PiLp 2 Tmp) × Rmp)` normal-cone inclusion for KKT
stationary points on block-separable inequality families paired with a convex block `RSet`. -/
theorem neg_mem_innerLimitingNormalCone_blockProdLp_kkt
    (Φ : ∀ e, ιT e → Tmp e → ℝ) (gΦ : ∀ e, ιT e → Tmp e → Tmp e)
    (Tmax : ∀ e, ιT e → ℝ) (RSet : Set Rmp)
    (hR : Convex ℝ RSet) (lam : ∀ e, ιT e → ℝ)
    (hgΦ : ∀ e t p, HasGradientAt (Φ e t) (gΦ e t p) p)
    (y' : WithLp 2 ((PiLp 2 Tmp) × Rmp))
    (g_y : WithLp 2 ((PiLp 2 Tmp) × Rmp))
    (hy'_ineq : ∀ e t, Φ e t (y'.fst e) ≤ Tmax e t) (hy'_R : y'.snd ∈ RSet)
    (hlam_nonneg : ∀ e t, 0 ≤ lam e t)
    (hlam_compl : ∀ e t, lam e t * (Tmax e t - Φ e t (y'.fst e)) = 0)
    (hstat_fst : ∀ e, g_y.fst e + ∑ t : ιT e, lam e t • gΦ e t (y'.fst e) = 0)
    (hvar_snd : ∀ r ∈ RSet, 0 ≤ ⟪g_y.snd, r - y'.snd⟫) :
    -g_y ∈ VariationalAnalysis.innerLimitingNormalCone
      (WithLp.ofLp ⁻¹'
        ((WithLp.ofLp ⁻¹' Set.univ.pi fun e ↦ {p | ∀ t, Φ e t p ≤ Tmax e t}) ×ˢ RSet))
      y' := by
  rw [VariationalAnalysis.mem_innerLimitingNormalCone_prodLp_iff]
  refine ⟨?_, ?_⟩
  · rw [VariationalAnalysis.mem_innerLimitingNormalCone_piLp_iff]
    intro e
    have hneg : (-g_y).fst e = ∑ t : ιT e, lam e t • gΦ e t (y'.fst e) := by
      have heq : g_y.fst e = -(∑ t : ιT e, lam e t • gΦ e t (y'.fst e)) :=
        eq_neg_of_add_eq_zero_left (hstat_fst e)
      change -(g_y.fst e) = _
      rw [heq, neg_neg]
    rw [hneg]
    exact neg_mem_innerLimitingNormalCone_of_ineq_kkt (Φ e) (Tmax e)
      (fun t ↦ gΦ e t (y'.fst e)) (lam e) (y'.fst e)
      (hy'_ineq e) (hlam_nonneg e) (hlam_compl e) (fun t ↦ hgΦ e t (y'.fst e))
  · refine VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone
      RSet y'.snd ?_
    rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff,
      VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hR hy'_R]
    intro r hr
    change ⟪(-g_y).snd, r - y'.snd⟫ ≤ 0
    have hsnd : (-g_y).snd = -(g_y.snd) := rfl
    rw [hsnd, inner_neg_left]
    linarith [hvar_snd r hr]

end BlockProdLp

end ProdLpDescent

end SubproblemGradientsAndDescent

end AugmentedLagrangian

end
