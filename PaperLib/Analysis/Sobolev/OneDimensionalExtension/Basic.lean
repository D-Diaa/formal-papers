/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Higher-Order One-Dimensional Sobolev Derivatives, Sum Norms, and Representatives

This module develops arbitrary-order one-dimensional Sobolev calculus on arbitrary open subsets
`Ω : Opens ℝ`, `k : ℕ`, and `1 ≤ p ≤ ∞` over `TauCeti.Wkp`:

1. **Iterated scalar weak derivatives and sum norms**: contracting the innermost slot of
   `TauCeti.IteratedGradient ℝ (j + 1)` along `1 : ℝ` (`OneDimensionalSobolev.contractOneL`)
   yields bounded linear differentiation operators `OneDimensionalSobolev.derivWkpL`
   (`W^{k+1,p}(Ω) →L[ℝ] W^{k,p}(Ω)`), iterated scalar weak derivatives
   `OneDimensionalSobolev.partialIterL` (`W^{k,p}(Ω) →L[ℝ] L^p(Ω)`), and the explicit sum norm
   `OneDimensionalSobolev.sumNorm`.
2. **Calculus, norm equivalence, assembly, and affine scaling**:
   * Two-sided norm equivalence `‖u‖ ≤ sumNorm k u ≤ (k + 1) * ‖u‖` for every open `Ω ⊂ ℝ`
     and `1 ≤ p ≤ ∞` (`OneDimensionalSobolev.norm_le_sumNorm`,
     `OneDimensionalSobolev.exists_sumNorm_le_mul_norm`).
   * Finite-tuple weak-derivative assembly
     (`OneDimensionalSobolev.exists_wkp_of_hasWeakLineDerivOn_fin`): `f : Fin (k + 1) → ℝ → ℝ`
     in `L^p(Ω)` with successive weak derivatives along `1` uniquely determine `u ∈ W^{k,p}(Ω)`
     with `partialIter k j _ u =ᵐ f j`.
   * Affine change of variables (`OneDimensionalSobolev.exists_comp_affine_of_wkp`): for `s ≠ 0`
     and `x ↦ s * x + c` mapping `Ω'` into `Ω`, `u (s * · + c) ∈ W^{k,p}(Ω')` with
     `∂^j (u (s * · + c)) = s^j (∂^j u)(s * · + c)`.
3. **Canonical `C^{k-1}` representative on a bounded interval**: for `a < b` and `1 ≤ k`, every
   `u ∈ W^{k,p}(a, b)` admits a globally `C^{k-1}` representative `g : ℝ → ℝ`
   (`OneDimensionalSobolev.contDiffRepresentative`,
   `OneDimensionalSobolev.exists_contDiff_representative_of_wkp_interval`) whose classical
   derivatives `iteratedDeriv j g` (`0 ≤ j < k`) match `partialIter k j _ u` almost everywhere
   on `(a, b)`, and whose top classical derivative `iteratedDeriv (k - 1) g` has weak derivative
   `partialIter k k le_rfl u`.
4. **Active witnesses**: the quadratic `x ↦ x ^ 2` on `(0, 1)` in `W^{2,2}` (with exact
   `sumNorm` and affine scaling), and the Heaviside step jump failing `W^{1,1}` assembly without
   weak differentiability.

## Main declarations

* `OneDimensionalSobolev.contractOneL`, `OneDimensionalSobolev.contractOneL_zero`,
  `OneDimensionalSobolev.contractOneL_succ`, `OneDimensionalSobolev.norm_contractOneL_apply`,
  `OneDimensionalSobolev.norm_contractOneL`
* `OneDimensionalSobolev.derivWkpL`, `OneDimensionalSobolev.derivWkp`,
  `OneDimensionalSobolev.hasWeakLineDerivOn_derivWkpL`,
  `OneDimensionalSobolev.lowerOrder_derivWkp`,
  `OneDimensionalSobolev.iteratedGradient_derivWkp`, `OneDimensionalSobolev.norm_derivWkpL_le`
* `OneDimensionalSobolev.partialIterL`, `OneDimensionalSobolev.partialIter`,
  `OneDimensionalSobolev.partialIter_zero`, `OneDimensionalSobolev.partialIter_succ`,
  `OneDimensionalSobolev.partialIter_lowerOrder`,
  `OneDimensionalSobolev.hasWeakLineDerivOn_partialIter`,
  `OneDimensionalSobolev.norm_partialIter_top`, `OneDimensionalSobolev.norm_partialIter_le`,
  `OneDimensionalSobolev.norm_partialIterL_le`
* `OneDimensionalSobolev.sumNorm`, `OneDimensionalSobolev.sumNorm_def`,
  `OneDimensionalSobolev.sumNorm_nonneg`, `OneDimensionalSobolev.sumNorm_zero`,
  `OneDimensionalSobolev.sumNorm_eq_zero_iff`, `OneDimensionalSobolev.sumNorm_neg`,
  `OneDimensionalSobolev.sumNorm_add_le`, `OneDimensionalSobolev.sumNorm_smul`,
  `OneDimensionalSobolev.sumNorm_succ`
* `OneDimensionalSobolev.norm_le_sumNorm`, `OneDimensionalSobolev.sumNorm_le_mul_norm`,
  `OneDimensionalSobolev.exists_sumNorm_le_mul_norm`
* `OneDimensionalSobolev.exists_wkp_of_hasWeakLineDerivOn_fin`
* `OneDimensionalSobolev.eLpNorm_comp_affine_le`, `OneDimensionalSobolev.memLp_comp_affine`,
  `OneDimensionalSobolev.hasWeakLineDerivOn_comp_affine`,
  `OneDimensionalSobolev.exists_comp_affine_of_wkp`,
  `OneDimensionalSobolev.sumNorm_le_of_comp_affine`
* `OneDimensionalSobolev.partialIterW1p`, `OneDimensionalSobolev.contDiffRepresentative`,
  `OneDimensionalSobolev.contDiff_contDiffRepresentative`,
  `OneDimensionalSobolev.iteratedDeriv_contDiffRepresentative_ae`,
  `OneDimensionalSobolev.exists_contDiff_representative_of_wkp_interval`
* `OneDimensionalSobolev.exists_wkp_sq_Ioo_two`,
  `OneDimensionalSobolev.exists_comp_affine_sq_Ioo`,
  `OneDimensionalSobolev.not_hasWeakLineDerivOn_stepJump_Ioo`,
  `OneDimensionalSobolev.not_exists_wkp_stepJump_Ioo`
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace OneDimensionalSobolev

/-! ### Section 1: Contraction along `1` on iterated gradients -/

section ContractOne

private theorem norm_apply_one_eq_of_real {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℝ →L[ℝ] F) : ‖L 1‖ = ‖L‖ := by
  refine le_antisymm (by simpa only [norm_one, mul_one] using L.le_opNorm (1 : ℝ))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
  have hx : L x = x • L 1 := by simpa only [smul_eq_mul, mul_one] using L.map_smul x (1 : ℝ)
  rw [hx, norm_smul, Real.norm_eq_abs, mul_comm]

/-- Contract the innermost derivative slot of a one-dimensional iterated gradient at `1 : ℝ`.
At order `0`, this evaluates `A : ℝ →L[ℝ] ℝ` at `1`; at order `j + 1`, it postcomposes by
`contractOneL j`. -/
def contractOneL : (j : ℕ) → IteratedGradient ℝ (j + 1) →L[ℝ] IteratedGradient ℝ j
  | 0 => ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  | j + 1 => ContinuousLinearMap.compL ℝ ℝ (IteratedGradient ℝ (j + 1))
      (IteratedGradient ℝ j) (contractOneL j)

theorem contractOneL_zero (A : IteratedGradient ℝ 1) : contractOneL 0 A = A 1 := (rfl)

theorem contractOneL_succ (j : ℕ) (A : IteratedGradient ℝ (j + 2)) :
    contractOneL (j + 1) A = (contractOneL j).comp A := (rfl)

/-- Evaluating `contractOneL j` is an isometry on `IteratedGradient ℝ (j + 1)`. -/
theorem norm_contractOneL_apply :
    ∀ (j : ℕ) (A : IteratedGradient ℝ (j + 1)), ‖contractOneL j A‖ = ‖A‖
  | 0, A => by
      rw [contractOneL_zero]
      exact norm_apply_one_eq_of_real A
  | j + 1, A => by
      rw [contractOneL_succ, ← norm_apply_one_eq_of_real ((contractOneL j).comp A),
        ContinuousLinearMap.comp_apply, norm_contractOneL_apply j (A 1),
        norm_apply_one_eq_of_real A]

private def unitIteratedGradient : (j : ℕ) → IteratedGradient ℝ j
  | 0 => (1 : ℝ)
  | j + 1 => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (unitIteratedGradient j)

private theorem norm_unitIteratedGradient : ∀ j : ℕ, ‖unitIteratedGradient j‖ = 1
  | 0 => by simp [unitIteratedGradient]
  | j + 1 => by
      rw [unitIteratedGradient, ContinuousLinearMap.norm_smulRight_apply]
      have h1 : ‖(1 : ℝ →L[ℝ] ℝ)‖ = 1 := by
        simp
      rw [h1, norm_unitIteratedGradient j, one_mul]

/-- The operator norm of `contractOneL j` equals `1`. -/
theorem norm_contractOneL (j : ℕ) : ‖contractOneL j‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ ?_
    rw [one_mul, norm_contractOneL_apply]
  · have h := (contractOneL j).le_opNorm (unitIteratedGradient (j + 1))
    rw [norm_contractOneL_apply, norm_unitIteratedGradient (j + 1), mul_one] at h
    exact h

end ContractOne

/-! ### Section 2: Scalar weak derivative operator `derivWkpL`, `partialIterL`, and `sumNorm` -/


section DerivAndPartialIter

variable {mu : Measure ℝ} [mu.IsAddHaarMeasure] {Omega : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [mu.IsAddHaarMeasure] in
private theorem norm_compLpL_contractOneL (j : ℕ)
    (F : Lp (IteratedGradient ℝ (j + 1)) p (mu.restrict Omega)) :
    ‖(contractOneL j).compLpL p (mu.restrict Omega) F‖ = ‖F‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [(contractOneL j).coeFn_compLpL F] with x hx
  rw [hx, norm_contractOneL_apply]

omit [mu.IsAddHaarMeasure] in
private theorem innerSL_compLpL_contractOneL_zero_ae
    (H : Lp (IteratedGradient ℝ 1) p (mu.restrict Omega)) :
    (fun x ↦ innerSL ℝ (((contractOneL 0).compLpL p (mu.restrict Omega) H) x))
      =ᵐ[mu.restrict Omega] H := by
  filter_upwards [(contractOneL 0).coeFn_compLpL H] with x hx
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [hx, contractOneL_zero, innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
  have hv : H x v = v * H x 1 := by
    simpa only [smul_eq_mul, mul_one] using map_smul (H x) v (1 : ℝ)
  rw [hv, mul_comm]

omit [mu.IsAddHaarMeasure] in
private theorem hasWeakLineDerivOn_of_hasWeakFDerivOn_innerSL
    {g h : ℝ → ℝ} (hg : HasWeakFDerivOn mu Omega g (fun x ↦ innerSL ℝ (h x))) :
    HasWeakLineDerivOn mu Omega g h 1 := by
  refine (hg.hasWeakLineDerivOn (1 : ℝ)).congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
  simp [innerSL_apply_apply]

private def derivWkpSuccAux :
    (k : ℕ) → (u : Wkp mu Omega p (k + 2)) →
      { d : Wkp mu Omega p (k + 1) //
        HasWeakLineDerivOn mu Omega (Wkp.value (k + 2) u) (Wkp.value (k + 1) d) 1 ∧
        Wkp.iteratedGradient k d =
          (contractOneL k).compLpL p (mu.restrict Omega) (Wkp.iteratedGradient (k + 1) u) }
  | 0, u => by
      set g : Lp ℝ p (mu.restrict Omega) := Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)
      set D : Lp ℝ p (mu.restrict Omega) :=
        (contractOneL 0).compLpL p (mu.restrict Omega) (Wkp.iteratedGradient 1 u)
      have hweak : HasWeakFDerivOn mu Omega g (fun x ↦ innerSL ℝ (D x)) :=
        (Wkp.hasWeakFDerivOn_iteratedGradient 0 u).congr_ae_deriv
          (innerSL_compLpL_contractOneL_zero_ae (Wkp.iteratedGradient 1 u)).symm
      let d : Wkp mu Omega p 1 := W1p.mk g D hweak
      refine ⟨d, ?_, (Wkp.iteratedGradient_zero d).trans (W1p.gradient_mk g D hweak)⟩
      have hval : Wkp.value 1 d = g := (Wkp.value_one d).trans (W1p.value_mk g D hweak)
      rw [hval, Wkp.value_succ 1 u]
      exact hasWeakLineDerivOn_of_hasWeakFDerivOn_innerSL
        (Wkp.hasWeakFDerivOn_value (Wkp.lowerOrder 1 u))
  | k + 1, u => by
      obtain ⟨dPrev, hdPrevWeak, hdPrevGrad⟩ := derivWkpSuccAux k (Wkp.lowerOrder (k + 2) u)
      set D : Lp (IteratedGradient ℝ (k + 1)) p (mu.restrict Omega) :=
        (contractOneL (k + 1)).compLpL p (mu.restrict Omega) (Wkp.iteratedGradient (k + 2) u)
      have hD : HasWeakFDerivOn mu Omega (Wkp.iteratedGradient k dPrev) D := by
        rw [hdPrevGrad]
        refine (((Wkp.hasWeakFDerivOn_iteratedGradient (k + 1) u).clm_comp
          (contractOneL k)).congr_ae ?_).congr_ae_deriv ?_
        · exact ((contractOneL k).coeFn_compLpL _).symm
        · filter_upwards [(contractOneL (k + 1)).coeFn_compLpL (Wkp.iteratedGradient (k + 2) u)]
            with x hx
          rw [hx, contractOneL_succ]
      let d : Wkp mu Omega p (k + 2) := Wkp.mk k dPrev D hD
      refine ⟨d, ?_, Wkp.iteratedGradient_mk k dPrev D hD⟩
      have hval : Wkp.value (k + 2) d = Wkp.value (k + 1) dPrev := Wkp.value_mk k dPrev D hD
      rw [Wkp.value_succ (k + 2) u, hval]
      exact hdPrevWeak

private def derivWkpAux : (k : ℕ) → Wkp mu Omega p (k + 1) → Wkp mu Omega p k
  | 0, u => Wkp.iteratedGradient 0 u
  | k + 1, u => (derivWkpSuccAux k u).1

private theorem hasWeakLineDerivOn_derivWkpAux (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    HasWeakLineDerivOn mu Omega (Wkp.value (k + 1) u) (Wkp.value k (derivWkpAux k u)) 1 := by
  cases k with
  | zero =>
      rw [derivWkpAux, Wkp.value_zero]
      exact hasWeakLineDerivOn_of_hasWeakFDerivOn_innerSL (Wkp.hasWeakFDerivOn_value u)
  | succ k =>
      exact (derivWkpSuccAux k u).2.1

private theorem value_derivWkpAux_succ (k : ℕ) (u : Wkp mu Omega p (k + 2)) :
    Wkp.value (k + 1) (derivWkpAux (k + 1) u) =
      Wkp.value k (derivWkpAux k (Wkp.lowerOrder (k + 1) u)) := by
  cases k with
  | zero =>
      exact (Wkp.value_one (derivWkpAux 1 u)).trans
        ((W1p.value_mk _ _ _).trans (Wkp.value_zero _).symm)
  | succ k =>
      exact Wkp.value_mk k (derivWkpSuccAux k (Wkp.lowerOrder (k + 2) u)).1 _ _

private theorem lowerOrder_derivWkpAux (k : ℕ) (u : Wkp mu Omega p (k + 2)) :
    Wkp.lowerOrder k (derivWkpAux (k + 1) u) = derivWkpAux k (Wkp.lowerOrder (k + 1) u) :=
  Wkp.ext k ((Wkp.value_succ k (derivWkpAux (k + 1) u)).symm.trans (value_derivWkpAux_succ k u))

private theorem iteratedGradient_derivWkpAux (k : ℕ) (u : Wkp mu Omega p (k + 2)) :
    Wkp.iteratedGradient k (derivWkpAux (k + 1) u) =
      (contractOneL k).compLpL p (mu.restrict Omega) (Wkp.iteratedGradient (k + 1) u) :=
  (derivWkpSuccAux k u).2.2

private theorem norm_derivWkpAux_le :
    ∀ (k : ℕ) (u : Wkp mu Omega p (k + 1)), ‖derivWkpAux k u‖ ≤ (k + 1 : ℝ) * ‖u‖
  | 0, u => by
      change ‖Wkp.iteratedGradient 0 u‖ ≤ ((0 : ℕ) + 1 : ℝ) * ‖u‖
      rw [Nat.cast_zero, zero_add, one_mul]
      exact Wkp.norm_iteratedGradient_le 0 u
  | 1, u => by
      have h1 : ‖W1p.value (derivWkpAux 1 u)‖ ≤ ‖u‖ := by
        rw [← Wkp.value_one (derivWkpAux 1 u), value_derivWkpAux_succ 0 u, Wkp.value_zero]
        exact (Wkp.norm_iteratedGradient_le 0 (Wkp.lowerOrder 1 u)).trans
          (Wkp.norm_lowerOrder_le 1 u)
      have h2 : ‖W1p.gradient (derivWkpAux 1 u)‖ ≤ ‖u‖ := by
        rw [← Wkp.iteratedGradient_zero (derivWkpAux 1 u), iteratedGradient_derivWkpAux 0 u,
          norm_compLpL_contractOneL 0]
        exact Wkp.norm_iteratedGradient_le 1 u
      have hle : ‖derivWkpAux 1 u‖ ≤
          ‖W1p.value (derivWkpAux 1 u)‖ + ‖W1p.gradient (derivWkpAux 1 u)‖ :=
        W1p.norm_le_norm_value_add_norm_gradient (derivWkpAux 1 u)
      norm_num
      linarith
  | k + 2, u => by
      have hlo : ‖Wkp.lowerOrder (k + 1) (derivWkpAux (k + 2) u)‖ ≤
          ((k + 1 : ℕ) + 1 : ℝ) * ‖u‖ := by
        rw [lowerOrder_derivWkpAux (k + 1) u]
        exact (norm_derivWkpAux_le (k + 1) (Wkp.lowerOrder (k + 2) u)).trans
          (mul_le_mul_of_nonneg_left (Wkp.norm_lowerOrder_le (k + 2) u) (by positivity))
      have hig : ‖Wkp.iteratedGradient (k + 1) (derivWkpAux (k + 2) u)‖ ≤ ‖u‖ := by
        rw [iteratedGradient_derivWkpAux (k + 1) u, norm_compLpL_contractOneL (k + 1)]
        exact Wkp.norm_iteratedGradient_le (k + 2) u
      have hle := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient (k + 1)
        (derivWkpAux (k + 2) u)
      push_cast at hlo ⊢
      linarith

private theorem derivWkpAux_add :
    ∀ (k : ℕ) (u v : Wkp mu Omega p (k + 1)),
      derivWkpAux k (u + v) = derivWkpAux k u + derivWkpAux k v
  | 0, u, v => by
      simp only [derivWkpAux, ← Wkp.iteratedGradientL_apply, map_add]
  | k + 1, u, v => by
      apply Wkp.ext (k + 1)
      rw [value_derivWkpAux_succ k (u + v), Wkp.value_add,
        value_derivWkpAux_succ k u, value_derivWkpAux_succ k v,
        ← Wkp.lowerOrderL_apply, map_add, Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply,
        derivWkpAux_add k (Wkp.lowerOrder (k + 1) u) (Wkp.lowerOrder (k + 1) v), Wkp.value_add]

private theorem derivWkpAux_smul :
    ∀ (k : ℕ) (c : ℝ) (u : Wkp mu Omega p (k + 1)),
      derivWkpAux k (c • u) = c • derivWkpAux k u
  | 0, c, u => by
      simp only [derivWkpAux, ← Wkp.iteratedGradientL_apply, map_smul]
  | k + 1, c, u => by
      apply Wkp.ext (k + 1)
      rw [value_derivWkpAux_succ k (c • u), Wkp.value_smul,
        value_derivWkpAux_succ k u, ← Wkp.lowerOrderL_apply, map_smul, Wkp.lowerOrderL_apply,
        derivWkpAux_smul k c (Wkp.lowerOrder (k + 1) u), Wkp.value_smul]

/-- The bounded linear weak-derivative operator `W^{k+1,p}(Ω) →L[ℝ] W^{k,p}(Ω)` on an open
subset `Ω ⊆ ℝ`, obtained by contracting the innermost derivative slot along `1 : ℝ`. -/
def derivWkpL (k : ℕ) : Wkp mu Omega p (k + 1) →L[ℝ] Wkp mu Omega p k :=
  LinearMap.mkContinuous
    { toFun := derivWkpAux k
      map_add' := derivWkpAux_add k
      map_smul' := derivWkpAux_smul k }
    (k + 1 : ℝ) (norm_derivWkpAux_le k)

/-- The scalar weak derivative of `u ∈ W^{k+1,p}(Ω)` in `W^{k,p}(Ω)`. -/
def derivWkp (k : ℕ) (u : Wkp mu Omega p (k + 1)) : Wkp mu Omega p k :=
  derivWkpL k u

theorem derivWkpL_apply (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    derivWkpL k u = derivWkp k u := (rfl)

@[simp]
theorem derivWkp_zero (u : Wkp mu Omega p 1) :
    derivWkp 0 u = Wkp.iteratedGradient 0 u := (rfl)

theorem derivWkp_add (k : ℕ) (u v : Wkp mu Omega p (k + 1)) :
    derivWkp k (u + v) = derivWkp k u + derivWkp k v :=
  map_add (derivWkpL k) u v

theorem derivWkp_smul (k : ℕ) (c : ℝ) (u : Wkp mu Omega p (k + 1)) :
    derivWkp k (c • u) = c • derivWkp k u :=
  map_smul (derivWkpL k) c u

theorem derivWkp_neg (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    derivWkp k (-u) = -derivWkp k u :=
  map_neg (derivWkpL k) u

theorem derivWkp_sub (k : ℕ) (u v : Wkp mu Omega p (k + 1)) :
    derivWkp k (u - v) = derivWkp k u - derivWkp k v :=
  map_sub (derivWkpL k) u v

/-- Forgetting the highest derivative commutes with `derivWkp`. -/
theorem lowerOrder_derivWkp (k : ℕ) (u : Wkp mu Omega p (k + 2)) :
    Wkp.lowerOrder k (derivWkp (k + 1) u) = derivWkp k (Wkp.lowerOrder (k + 1) u) :=
  lowerOrder_derivWkpAux k u

/-- The highest weak derivative of `derivWkp (k + 1) u` is `contractOneL k` applied to the
highest weak derivative of `u`. -/
theorem iteratedGradient_derivWkp (k : ℕ) (u : Wkp mu Omega p (k + 2)) :
    Wkp.iteratedGradient k (derivWkp (k + 1) u) =
      (contractOneL k).compLpL p (mu.restrict Omega) (Wkp.iteratedGradient (k + 1) u) :=
  iteratedGradient_derivWkpAux k u

/-- The `L^p` value of `derivWkpL k u` is the weak directional derivative of `value (k + 1) u`
along `1 : ℝ` on `Ω`. -/
theorem hasWeakLineDerivOn_derivWkpL (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    HasWeakLineDerivOn mu Omega (Wkp.value (k + 1) u) (Wkp.value k (derivWkpL k u)) 1 :=
  hasWeakLineDerivOn_derivWkpAux k u

/-- The `L^p` value of `derivWkp k u` is the weak directional derivative of `value (k + 1) u`
along `1 : ℝ` on `Ω`. -/
theorem hasWeakLineDerivOn_derivWkp (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    HasWeakLineDerivOn mu Omega (Wkp.value (k + 1) u) (Wkp.value k (derivWkp k u)) 1 :=
  hasWeakLineDerivOn_derivWkpL k u

/-- Operator-norm bound `‖derivWkpL k‖ ≤ k + 1`. -/
theorem norm_derivWkpL_le (k : ℕ) :
    ‖derivWkpL (mu := mu) (Omega := Omega) (p := p) k‖ ≤ (k + 1 : ℝ) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Iterated `j`-th scalar weak derivative operator `W^{k,p}(Ω) →L[ℝ] L^p(Ω)` for `j ≤ k`. -/
def partialIterL : (k j : ℕ) → j ≤ k → Wkp mu Omega p k →L[ℝ] Lp ℝ p (mu.restrict Omega)
  | k, 0, _ => Wkp.valueL k
  | 0, j + 1, hj => absurd hj (Nat.not_succ_le_zero j)
  | k + 1, j + 1, hj => (partialIterL k j (Nat.succ_le_succ_iff.mp hj)).comp (derivWkpL k)

/-- Iterated `j`-th scalar weak derivative of `u ∈ W^{k,p}(Ω)` in `L^p(Ω)` for `j ≤ k`. -/
def partialIter (k j : ℕ) (hj : j ≤ k) (u : Wkp mu Omega p k) : Lp ℝ p (mu.restrict Omega) :=
  partialIterL k j hj u

@[simp, grind =]
theorem partialIterL_apply (k j : ℕ) (hj : j ≤ k) (u : Wkp mu Omega p k) :
    partialIterL k j hj u = partialIter k j hj u := (rfl)

@[simp, grind =]
theorem partialIter_zero (k : ℕ) (hj : 0 ≤ k) (u : Wkp mu Omega p k) :
    partialIter k 0 hj u = Wkp.value k u := by
  cases k <;> exact Wkp.valueL_apply _ u

/-- Changing the differentiation index along an equality does not change `partialIter`. -/
theorem partialIter_congr {k j₁ j₂ : ℕ} (hj : j₁ = j₂) (h₁ : j₁ ≤ k) (h₂ : j₂ ≤ k)
    (u : Wkp mu Omega p k) :
    partialIter k j₁ h₁ u = partialIter k j₂ h₂ u := by
  subst hj
  rfl

@[simp, grind =]
theorem partialIter_succ (k j : ℕ) (hj : j + 1 ≤ k + 1) (u : Wkp mu Omega p (k + 1)) :
    partialIter (k + 1) (j + 1) hj u =
      partialIter k j (Nat.succ_le_succ_iff.mp hj) (derivWkp k u) := (rfl)

@[simp]
theorem partialIter_add (k j : ℕ) (hj : j ≤ k) (u v : Wkp mu Omega p k) :
    partialIter k j hj (u + v) = partialIter k j hj u + partialIter k j hj v :=
  map_add (partialIterL k j hj) u v

@[simp]
theorem partialIter_smul (k j : ℕ) (hj : j ≤ k) (c : ℝ) (u : Wkp mu Omega p k) :
    partialIter k j hj (c • u) = c • partialIter k j hj u :=
  map_smul (partialIterL k j hj) c u

@[simp]
theorem partialIter_neg (k j : ℕ) (hj : j ≤ k) (u : Wkp mu Omega p k) :
    partialIter k j hj (-u) = -partialIter k j hj u :=
  map_neg (partialIterL k j hj) u

/-- For `j ≤ k`, forgetting the top derivative commutes with `partialIter`. -/
theorem partialIter_lowerOrder :
    ∀ (k j : ℕ) (hj : j ≤ k) (u : Wkp mu Omega p (k + 1)),
      partialIter (k + 1) j (Nat.le_succ_of_le hj) u = partialIter k j hj (Wkp.lowerOrder k u)
  | _, 0, _, u => by
      rw [partialIter_zero, partialIter_zero, Wkp.value_succ]
  | 0, j + 1, hj, _ => absurd hj (Nat.not_succ_le_zero j)
  | k + 1, j + 1, hj, u => by
      rw [partialIter_succ, partialIter_succ,
        partialIter_lowerOrder k j (Nat.succ_le_succ_iff.mp hj) (derivWkp (k + 1) u),
        lowerOrder_derivWkp]

/-- Successive iterated scalar derivatives satisfy the weak directional derivative identity along
`1 : ℝ` on `Ω`. -/
theorem hasWeakLineDerivOn_partialIter :
    ∀ (k j : ℕ) (hj : j < k) (u : Wkp mu Omega p k),
      HasWeakLineDerivOn mu Omega
        (partialIter k j (Nat.le_of_lt hj) u) (partialIter k (j + 1) hj u) 1
  | 0, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, 0, _, u => by
      simpa only [partialIter_zero, partialIter_succ] using hasWeakLineDerivOn_derivWkp k u
  | k + 1, j + 1, hj, u => by
      rw [partialIter_succ, partialIter_succ]
      exact hasWeakLineDerivOn_partialIter k j (Nat.succ_lt_succ_iff.mp hj) (derivWkp k u)

/-- For every positive order `k + 1`, the top iterated scalar derivative
`partialIter (k + 1) (k + 1) le_rfl u` has the exact same `L^p` norm as
`iteratedGradient k u`. -/
theorem norm_partialIter_top :
    ∀ (k : ℕ) (u : Wkp mu Omega p (k + 1)),
      ‖partialIter (k + 1) (k + 1) le_rfl u‖ = ‖Wkp.iteratedGradient k u‖
  | 0, u => by
      rw [partialIter_succ, partialIter_zero, derivWkp_zero, Wkp.value_zero]
  | k + 1, u => by
      rw [partialIter_succ, norm_partialIter_top k (derivWkp (k + 1) u),
        iteratedGradient_derivWkp, norm_compLpL_contractOneL]

/-- Every iterated scalar derivative `partialIter k j hj u` has `L^p` norm at most `‖u‖`. -/
theorem norm_partialIter_le :
    ∀ (k j : ℕ) (hj : j ≤ k) (u : Wkp mu Omega p k), ‖partialIter k j hj u‖ ≤ ‖u‖
  | 0, 0, _, u => by
      rw [partialIter_zero, Wkp.value_zero]
  | 0, j + 1, hj, _ => absurd hj (Nat.not_succ_le_zero j)
  | k + 1, j, hj, u => by
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · have hj' : j ≤ k := Nat.lt_succ_iff.mp hlt
        rw [partialIter_lowerOrder k j hj' u]
        exact (norm_partialIter_le k j hj' (Wkp.lowerOrder k u)).trans (Wkp.norm_lowerOrder_le k u)
      · rw [norm_partialIter_top k u]
        exact Wkp.norm_iteratedGradient_le k u

/-- Operator-norm bound `‖partialIterL k j hj‖ ≤ 1`. -/
theorem norm_partialIterL_le (k j : ℕ) (hj : j ≤ k) :
    ‖partialIterL (mu := mu) (Omega := Omega) (p := p) k j hj‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    simpa only [one_mul, partialIterL_apply] using norm_partialIter_le k j hj u

/-- Explicit one-dimensional sum norm `∑_{j=0}^k ‖∂^j u‖_{L^p(Ω)}` on `W^{k,p}(Ω)`. -/
def sumNorm (k : ℕ) (u : Wkp mu Omega p k) : ℝ :=
  ∑ j : Fin (k + 1), ‖partialIter k j.1 (Nat.lt_succ_iff.mp j.2) u‖

/-- Definitional formula for `OneDimensionalSobolev.sumNorm`. -/
theorem sumNorm_def (k : ℕ) (u : Wkp mu Omega p k) :
    sumNorm k u = ∑ j : Fin (k + 1), ‖partialIter k j.1 (Nat.lt_succ_iff.mp j.2) u‖ := (rfl)

/-- `OneDimensionalSobolev.sumNorm` is nonnegative. -/
theorem sumNorm_nonneg (k : ℕ) (u : Wkp mu Omega p k) : 0 ≤ sumNorm k u :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

@[simp, grind =]
theorem sumNorm_zero (k : ℕ) : sumNorm k (0 : Wkp mu Omega p k) = 0 := by
  simp only [sumNorm_def, ← partialIterL_apply, map_zero, norm_zero, Finset.sum_const_zero]

@[simp, grind =]
theorem sumNorm_neg (k : ℕ) (u : Wkp mu Omega p k) : sumNorm k (-u) = sumNorm k u := by
  simp only [sumNorm_def, partialIter_neg, norm_neg]

/-- Subadditivity of `OneDimensionalSobolev.sumNorm`. -/
theorem sumNorm_add_le (k : ℕ) (u v : Wkp mu Omega p k) :
    sumNorm k (u + v) ≤ sumNorm k u + sumNorm k v := by
  simp only [sumNorm_def, partialIter_add, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ norm_add_le _ _

@[simp, grind =]
theorem sumNorm_smul (k : ℕ) (c : ℝ) (u : Wkp mu Omega p k) :
    sumNorm k (c • u) = |c| * sumNorm k u := by
  simp only [sumNorm_def, partialIter_smul, norm_smul, Real.norm_eq_abs, Finset.mul_sum]

@[simp]
theorem sumNorm_zero_order (u : Wkp mu Omega p 0) : sumNorm 0 u = ‖u‖ := by
  rw [sumNorm_def, Fin.sum_univ_one]
  simp

/-- Inductive splitting of `sumNorm (k + 1) u` into `sumNorm k (lowerOrder k u)` and
`‖iteratedGradient k u‖`. -/
theorem sumNorm_succ (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    sumNorm (k + 1) u = sumNorm k (Wkp.lowerOrder k u) + ‖Wkp.iteratedGradient k u‖ := by
  rw [sumNorm_def, Fin.sum_univ_castSucc, sumNorm_def]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.val_castSucc, partialIter_lowerOrder k j.1 (Nat.lt_succ_iff.mp j.2) u]
  · simp only [Fin.val_last]
    exact norm_partialIter_top k u

/-- Splitting `sumNorm (k + 1) u` into the `L^p` norm of the value and the sum norm of
`derivWkp`. -/
theorem sumNorm_eq_norm_value_add_sumNorm_derivWkp (k : ℕ) (u : Wkp mu Omega p (k + 1)) :
    sumNorm (k + 1) u = ‖Wkp.value (k + 1) u‖ + sumNorm k (derivWkp k u) := by
  rw [sumNorm_def, Fin.sum_univ_succ, sumNorm_def]
  simp only [Fin.val_zero, partialIter_zero, Fin.val_succ, partialIter_succ]

end DerivAndPartialIter

/-! ### Section 3: Sum-norm equivalence, assembly, and affine scaling -/

section SumNormEquivalenceAndAssembly

variable {mu : Measure ℝ} [mu.IsAddHaarMeasure] {Omega : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The canonical `W^{k,p}` graph norm is bounded above by the one-dimensional sum norm. -/
theorem norm_le_sumNorm : ∀ (k : ℕ) (u : Wkp mu Omega p k), ‖u‖ ≤ sumNorm k u
  | 0, u => by
      rw [sumNorm_zero_order]
  | k + 1, u => by
      rw [sumNorm_succ]
      have h1 := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient k u
      have h2 := norm_le_sumNorm k (Wkp.lowerOrder k u)
      linarith

/-- `OneDimensionalSobolev.sumNorm k u` vanishes if and only if `u = 0`. -/
@[simp]
theorem sumNorm_eq_zero_iff (k : ℕ) (u : Wkp mu Omega p k) : sumNorm k u = 0 ↔ u = 0 :=
  ⟨fun h ↦ norm_eq_zero.mp (le_antisymm ((norm_le_sumNorm k u).trans_eq h) (norm_nonneg _)),
    fun h ↦ h ▸ sumNorm_zero k⟩

/-- The one-dimensional sum norm on `W^{k,p}(Ω)` is at most `(k + 1) * ‖u‖`, uniformly in
the Haar measure `mu`, the open set `Ω ⊆ ℝ`, and the exponent `1 ≤ p ≤ ∞`. -/
theorem sumNorm_le_mul_norm :
    ∀ (k : ℕ) (u : Wkp mu Omega p k), sumNorm k u ≤ (k + 1 : ℝ) * ‖u‖
  | 0, u => by
      rw [sumNorm_zero_order, Nat.cast_zero, zero_add, one_mul]
  | k + 1, u => by
      rw [sumNorm_succ]
      have h1 : sumNorm k (Wkp.lowerOrder k u) ≤ (k + 1 : ℝ) * ‖Wkp.lowerOrder k u‖ :=
        sumNorm_le_mul_norm k (Wkp.lowerOrder k u)
      have h2 : ‖Wkp.lowerOrder k u‖ ≤ ‖u‖ := Wkp.norm_lowerOrder_le k u
      have h3 : ‖Wkp.iteratedGradient k u‖ ≤ ‖u‖ := Wkp.norm_iteratedGradient_le k u
      have hmul : (k + 1 : ℝ) * ‖Wkp.lowerOrder k u‖ ≤ (k + 1 : ℝ) * ‖u‖ :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      push_cast
      linarith

/-- Uniform equivalence constant `C > 0` depending only on `k` such that
`sumNorm k u ≤ C * ‖u‖` for every open `Ω ⊆ ℝ`, Haar measure `mu`, and `1 ≤ p ≤ ∞`. -/
theorem exists_sumNorm_le_mul_norm (k : ℕ) :
    ∃ C > 0, ∀ {mu : Measure ℝ} [mu.IsAddHaarMeasure] {Omega : Opens ℝ}
      {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : Wkp mu Omega p k), sumNorm k u ≤ C * ‖u‖ :=
  ⟨(k + 1 : ℝ), by positivity, fun u ↦ sumNorm_le_mul_norm k u⟩

private theorem exists_wkp_of_hasWeakLineDerivOn_fin_aux :
    ∀ (k : ℕ) (f : Fin (k + 1) → ℝ → ℝ),
      (∀ j : Fin (k + 1), MemLp (f j) p (mu.restrict Omega)) →
      (∀ j : Fin k, HasWeakLineDerivOn mu Omega (f j.castSucc) (f j.succ) 1) →
      ∃ u : Wkp mu Omega p k,
        ∀ j : Fin (k + 1),
          partialIter k j.1 (Nat.lt_succ_iff.mp j.2) u =ᵐ[mu.restrict Omega] f j
  | 0, f, hf, _ => by
      refine ⟨(hf 0).toLp (f 0), fun j ↦ ?_⟩
      obtain rfl : j = 0 := Fin.eq_zero j
      simpa only [Fin.val_zero, partialIter_zero, Wkp.value_zero] using (hf 0).coeFn_toLp
  | k + 1, f, hf, hd => by
      obtain ⟨d₁, hd₁⟩ := exists_wkp_of_hasWeakLineDerivOn_fin_aux k (fun j ↦ f j.succ)
        (fun j ↦ hf j.succ) (fun j ↦ hd j.succ)
      have hd₁0 : (Wkp.value k d₁ : ℝ → ℝ) =ᵐ[mu.restrict Omega] f (0 : Fin (k + 1)).succ := by
        simpa only [Fin.val_zero, partialIter_zero] using hd₁ 0
      have hd0 : HasWeakLineDerivOn mu Omega (f 0) (f (0 : Fin (k + 1)).succ) 1 := by
        simpa only [Fin.castSucc_zero] using hd 0
      obtain ⟨u, hu⟩ := Wkp.exists_value_ae_eq_of_forall_hasWeakLineDerivOn (mu := mu)
        (Omega := Omega) (p := p) k (hf 0) (fun v ↦ v • d₁) fun v ↦ by
          have hs := hd0.smul_direction v
          simp only [smul_eq_mul, mul_one] at hs
          refine hs.congr_ae_deriv ?_
          filter_upwards [hd₁0, Lp.coeFn_smul v (Wkp.value k d₁)] with x hx1 hx2
          rw [Wkp.value_smul]
          simpa only [Pi.smul_apply, smul_eq_mul, hx1] using hx2.symm
      have hderiv : derivWkp k u = d₁ := by
        apply Wkp.ext k
        apply Lp.ext
        have h1 := (hasWeakLineDerivOn_derivWkp k u).congr_ae hu
        have h2 := hd0.congr_ae_deriv hd₁0.symm
        exact h1.ae_eq h2
      refine ⟨u, Fin.cases ?_ ?_⟩
      · simpa only [Fin.val_zero, partialIter_zero] using hu
      · intro j
        simpa only [Fin.val_succ, partialIter_succ, hderiv] using hd₁ j

/-- **One-dimensional higher-order Sobolev assembly.** Given `f : Fin (k + 1) → ℝ → ℝ` with
every `f j ∈ L^p(Ω)` and `f (j + 1)` a weak derivative of `f j` along `1 : ℝ` on `Ω` for
`0 ≤ j < k`, there exists a unique `u ∈ W^{k,p}(Ω)` such that `partialIter k j _ u =ᵐ f j` for
all `0 ≤ j ≤ k`. -/
theorem exists_wkp_of_hasWeakLineDerivOn_fin (k : ℕ) (f : Fin (k + 1) → ℝ → ℝ)
    (hf : ∀ j : Fin (k + 1), MemLp (f j) p (mu.restrict Omega))
    (hd : ∀ j : Fin k, HasWeakLineDerivOn mu Omega (f j.castSucc) (f j.succ) 1) :
    ∃! u : Wkp mu Omega p k,
      ∀ j : Fin (k + 1),
        partialIter k j.1 (Nat.lt_succ_iff.mp j.2) u =ᵐ[mu.restrict Omega] f j := by
  obtain ⟨u, hu⟩ := exists_wkp_of_hasWeakLineDerivOn_fin_aux k f hf hd
  refine ⟨u, hu, fun v hv ↦ ?_⟩
  apply Wkp.ext k
  apply Lp.ext
  have hu0 : (Wkp.value k u : ℝ → ℝ) =ᵐ[mu.restrict Omega] f 0 := by
    simpa only [Fin.val_zero, partialIter_zero] using hu 0
  have hv0 : (Wkp.value k v : ℝ → ℝ) =ᵐ[mu.restrict Omega] f 0 := by
    simpa only [Fin.val_zero, partialIter_zero] using hv 0
  exact hv0.trans hu0.symm

end SumNormEquivalenceAndAssembly


section AffineScaling

private theorem map_affine_addHaar (mu : Measure ℝ) [mu.IsAddHaarMeasure]
    {s : ℝ} (hs : s ≠ 0) (c : ℝ) :
    Measure.map (fun x : ℝ ↦ s * x + c) mu = ENNReal.ofReal |s⁻¹| • mu := by
  have hfun : (fun x : ℝ ↦ s * x + c) = (· + c) ∘ (s • ·) := by
    ext x
    simp [smul_eq_mul]
  rw [hfun, ← Measure.map_map (measurable_add_const c) (measurable_const_smul s),
    Measure.map_addHaar_smul mu hs, Measure.map_smul _ (measurable_add_const c).aemeasurable,
    map_add_right_eq_self]
  simp

private theorem map_restrict_affine_le {mu : Measure ℝ} [mu.IsAddHaarMeasure]
    {Omega Omega' : Opens ℝ} {s : ℝ} (hs : s ≠ 0) (c : ℝ)
    (hmaps : MapsTo (fun x : ℝ ↦ s * x + c) Omega' Omega) :
    (mu.restrict Omega').map (fun x : ℝ ↦ s * x + c) ≤
      ENNReal.ofReal |s⁻¹| • mu.restrict Omega := by
  have hm : Measurable (fun x : ℝ ↦ s * x + c) :=
    (measurable_const_mul s).add_const c
  refine Measure.le_iff.2 fun A hA ↦ ?_
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA),
    smul_apply, Measure.restrict_apply hA]
  have hsub : (fun x : ℝ ↦ s * x + c) ⁻¹' A ∩ (Omega' : Set ℝ) ⊆
      (fun x : ℝ ↦ s * x + c) ⁻¹' (A ∩ Omega) := by
    rintro x ⟨hxA, hxO⟩
    exact ⟨hxA, hmaps hxO⟩
  calc
    mu ((fun x : ℝ ↦ s * x + c) ⁻¹' A ∩ (Omega' : Set ℝ))
        ≤ mu ((fun x : ℝ ↦ s * x + c) ⁻¹' (A ∩ Omega)) := measure_mono hsub
    _ = Measure.map (fun x : ℝ ↦ s * x + c) mu (A ∩ Omega) :=
        (Measure.map_apply hm (hA.inter Omega.isOpen.measurableSet)).symm
    _ = ENNReal.ofReal |s⁻¹| * mu (A ∩ Omega) := by
        rw [map_affine_addHaar mu hs c, smul_apply, smul_eq_mul]

/-- `L^p` seminorm bound under an invertible affine change of variables `x ↦ s * x + c` mapping
an open set `Ω' ⊆ ℝ` into `Ω ⊆ ℝ`. -/
theorem eLpNorm_comp_affine_le {mu : Measure ℝ} [mu.IsAddHaarMeasure]
    {Omega Omega' : Opens ℝ} {s : ℝ} (hs : s ≠ 0) (c : ℝ)
    (hmaps : MapsTo (fun x : ℝ ↦ s * x + c) Omega' Omega) (g : ℝ → ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ g (s * x + c)) p (mu.restrict Omega') ≤
      ENNReal.ofReal |s⁻¹| ^ (1 / p).toReal * eLpNorm g p (mu.restrict Omega) :=
  eLpNorm_comp_le_of_map_le_smul ((measurable_const_mul s).add_const c).aemeasurable
    (map_restrict_affine_le hs c hmaps) p

/-- An invertible affine change of variables `x ↦ s * x + c` mapping `Ω'` into `Ω` preserves
`MemLp` on `Ω` to `Ω'`. -/
theorem memLp_comp_affine {mu : Measure ℝ} [mu.IsAddHaarMeasure]
    {Omega Omega' : Opens ℝ} {s : ℝ} (hs : s ≠ 0) (c : ℝ)
    (hmaps : MapsTo (fun x : ℝ ↦ s * x + c) Omega' Omega) {g : ℝ → ℝ} {p : ℝ≥0∞}
    (hg : MemLp g p (mu.restrict Omega)) :
    MemLp (fun x ↦ g (s * x + c)) p (mu.restrict Omega') :=
  (eLpNorm_comp_affine_le hs c hmaps g p).trans_lt <|
    ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
      hg.eLpNorm_lt_top

/-- **Affine change of variables for scalar weak derivatives.** For `s ≠ 0` and `x ↦ s * x + c`
mapping `Ω'` into `Ω`, a weak derivative `g'` of `g` along `1` on `Ω` pulls back to the weak
derivative `x ↦ s * g' (s * x + c)` of `x ↦ g (s * x + c)` on `Ω'`. -/
theorem hasWeakLineDerivOn_comp_affine {mu : Measure ℝ} [mu.IsAddHaarMeasure]
    {Omega Omega' : Opens ℝ} {s : ℝ} (hs : s ≠ 0) (c : ℝ)
    (hmaps : MapsTo (fun x : ℝ ↦ s * x + c) Omega' Omega) {g g' : ℝ → ℝ}
    (hg : HasWeakLineDerivOn mu Omega g g' 1) :
    HasWeakLineDerivOn mu Omega' (fun x ↦ g (s * x + c)) (fun x ↦ s * g' (s * x + c)) 1 := by
  let A : ℝ ≃L[ℝ] ℝ := (LinearEquiv.smulOfNeZero ℝ ℝ s hs).toContinuousLinearEquiv
  have hA : ∀ x : ℝ, A x = s * x := fun x ↦ smul_eq_mul s x
  have hF : HasWeakFDerivOn mu Omega g
      (fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g' x)) := by
    refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hsv := hg.smul_direction v
    simp only [smul_eq_mul, mul_one] at hsv
    refine hsv.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
    simp [Pi.smul_apply, smul_eq_mul]
  have hmaps' : MapsTo (fun x ↦ A x + c) Omega' Omega := by
    intro x hx
    simpa only [hA] using hmaps hx
  have hcomp := (hF.comp_continuousLinearEquiv_add A c hmaps').hasWeakLineDerivOn (1 : ℝ)
  refine (hcomp.congr_ae (Eventually.of_forall fun x ↦ ?_)).congr_ae_deriv
    (Eventually.of_forall fun x ↦ ?_)
  · simp [hA]
  · simp [hA]

variable {mu : Measure ℝ} [mu.IsAddHaarMeasure] {Omega : Opens ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Affine scaling in `W^{k,p}`.** Let `s, c : ℝ` with `s ≠ 0` and let `x ↦ s * x + c` map an
open set `Ω' ⊆ ℝ` into `Ω ⊆ ℝ`. For every `u ∈ W^{k,p}(Ω)`, there exists `v ∈ W^{k,p}(Ω')` such
that `partialIter k j _ v =ᵐ s ^ j * partialIter k j _ u (s * · + c)` on `Ω'` for all `j ≤ k`. -/
theorem exists_comp_affine_of_wkp (k : ℕ) {Omega' : Opens ℝ} {s : ℝ} (hs : s ≠ 0) (c : ℝ)
    (hmaps : MapsTo (fun x : ℝ ↦ s * x + c) Omega' Omega) (u : Wkp mu Omega p k) :
    ∃ v : Wkp mu Omega' p k,
      ∀ (j : ℕ) (hj : j ≤ k),
        partialIter k j hj v =ᵐ[mu.restrict Omega']
          fun x ↦ s ^ j * partialIter k j hj u (s * x + c) := by
  let f : Fin (k + 1) → ℝ → ℝ :=
    fun j x ↦ s ^ j.1 * partialIter k j.1 (Nat.lt_succ_iff.mp j.2) u (s * x + c)
  have hf : ∀ j : Fin (k + 1), MemLp (f j) p (mu.restrict Omega') := fun j ↦
    (memLp_comp_affine hs c hmaps (Lp.memLp (partialIter k j.1 _ u))).const_mul (s ^ j.1)
  have hd : ∀ j : Fin k, HasWeakLineDerivOn mu Omega' (f j.castSucc) (f j.succ) 1 := by
    intro j
    have hw := hasWeakLineDerivOn_comp_affine hs c hmaps
      (hasWeakLineDerivOn_partialIter k j.1 j.2 u)
    have hsm := hw.const_smul (s ^ j.1)
    refine hsm.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
    simp only [f, Fin.val_succ, Pi.smul_apply, smul_eq_mul, pow_succ']
    ring
  obtain ⟨v, hv, -⟩ := exists_wkp_of_hasWeakLineDerivOn_fin k f hf hd
  refine ⟨v, fun j hj ↦ ?_⟩
  exact hv ⟨j, Nat.lt_succ_of_le hj⟩

/-- Quantitative sum-norm bound for an affine pullback `v` of `u` along `x ↦ s * x + c`. -/
theorem sumNorm_le_of_comp_affine {k : ℕ} {Omega' : Opens ℝ} {s : ℝ} (hs : s ≠ 0) (c : ℝ)
    (hmaps : MapsTo (fun x : ℝ ↦ s * x + c) Omega' Omega)
    {u : Wkp mu Omega p k} {v : Wkp mu Omega' p k}
    (hv : ∀ (j : ℕ) (hj : j ≤ k),
      partialIter k j hj v =ᵐ[mu.restrict Omega']
        fun x ↦ s ^ j * partialIter k j hj u (s * x + c)) :
    sumNorm k v ≤
      |s⁻¹| ^ (1 / p).toReal * (max 1 |s|) ^ k * sumNorm k u := by
  have hterm : ∀ j : Fin (k + 1),
      ‖partialIter k j.1 (Nat.lt_succ_iff.mp j.2) v‖ ≤
        |s⁻¹| ^ (1 / p).toReal * (max 1 |s|) ^ k *
          ‖partialIter k j.1 (Nat.lt_succ_iff.mp j.2) u‖ := by
    intro j
    have hj : j.1 ≤ k := Nat.lt_succ_iff.mp j.2
    have he := eLpNorm_comp_affine_le (mu := mu) hs c hmaps (partialIter k j.1 hj u) p
    have he1 : eLpNorm (partialIter k j.1 hj v) p (mu.restrict Omega') ≤
        ENNReal.ofReal (|s| ^ j.1) *
          (ENNReal.ofReal |s⁻¹| ^ (1 / p).toReal *
            eLpNorm (partialIter k j.1 hj u) p (mu.restrict Omega)) := by
      rw [eLpNorm_congr_ae (hv j.1 hj)]
      calc
        eLpNorm (fun x ↦ s ^ j.1 * partialIter k j.1 hj u (s * x + c)) p
            (mu.restrict Omega')
            = ‖s ^ j.1‖ₑ *
                eLpNorm (fun x ↦ partialIter k j.1 hj u (s * x + c)) p
                  (mu.restrict Omega') := by
              simpa only [Pi.smul_def, smul_eq_mul] using eLpNorm_const_smul (s ^ j.1)
                (fun x ↦ partialIter k j.1 hj u (s * x + c)) p (mu.restrict Omega')
        _ ≤ ENNReal.ofReal (|s| ^ j.1) *
              (ENNReal.ofReal |s⁻¹| ^ (1 / p).toReal *
                eLpNorm (partialIter k j.1 hj u) p (mu.restrict Omega)) := by
              rw [Real.eNorm_eq_ofReal_abs, abs_pow]
              gcongr
    have hnorm : ‖partialIter k j.1 hj v‖ ≤
        |s| ^ j.1 * (|s⁻¹| ^ (1 / p).toReal * ‖partialIter k j.1 hj u‖) := by
      rw [Lp.norm_def, Lp.norm_def]
      have hne : (ENNReal.ofReal (|s| ^ j.1) *
          (ENNReal.ofReal |s⁻¹| ^ (1 / p).toReal *
            eLpNorm (partialIter k j.1 hj u) p (mu.restrict Omega))) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
            ENNReal.ofReal_ne_top) (Lp.eLpNorm_ne_top _))
      have hto := ENNReal.toReal_mono hne he1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (abs_nonneg _)] at hto
    have hpow : |s| ^ j.1 ≤ (max 1 |s|) ^ k :=
      (pow_le_pow_left₀ (abs_nonneg s) (le_max_right 1 |s|) j.1).trans
        (pow_le_pow_right₀ (le_max_left 1 |s|) hj)
    calc
      ‖partialIter k j.1 hj v‖
          ≤ |s| ^ j.1 * (|s⁻¹| ^ (1 / p).toReal * ‖partialIter k j.1 hj u‖) := hnorm
      _ = |s⁻¹| ^ (1 / p).toReal * |s| ^ j.1 * ‖partialIter k j.1 hj u‖ := by ring
      _ ≤ |s⁻¹| ^ (1 / p).toReal * (max 1 |s|) ^ k * ‖partialIter k j.1 hj u‖ := by gcongr
  calc
    sumNorm k v
        ≤ ∑ j : Fin (k + 1),
            |s⁻¹| ^ (1 / p).toReal * (max 1 |s|) ^ k *
              ‖partialIter k j.1 (Nat.lt_succ_iff.mp j.2) u‖ :=
          Finset.sum_le_sum fun j _ ↦ hterm j
    _ = |s⁻¹| ^ (1 / p).toReal * (max 1 |s|) ^ k * sumNorm k u := by
          rw [← Finset.mul_sum, sumNorm_def]

end AffineScaling

/-! ### Section 4: Canonical `C^{k-1}` representative on a bounded interval -/


section IntervalRepresentative

variable {a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Package the `j`-th and `(j + 1)`-st scalar weak derivatives of `u ∈ W^{k,p}(Ω)` into an
element of `W^{1,p}(Ω)` for `j < k`. -/
def partialIterW1p {mu : Measure ℝ} [mu.IsAddHaarMeasure] {Omega : Opens ℝ}
    (k j : ℕ) (hj : j < k) (u : Wkp mu Omega p k) : W1p mu Omega p :=
  W1p.mk (partialIter k j (Nat.le_of_lt hj) u) (partialIter k (j + 1) hj u) <| by
    refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hs := (hasWeakLineDerivOn_partialIter k j hj u).smul_direction v
    simp only [smul_eq_mul, mul_one] at hs
    refine hs.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
    simp [Pi.smul_apply, smul_eq_mul]

@[simp, grind =]
theorem value_partialIterW1p {mu : Measure ℝ} [mu.IsAddHaarMeasure] {Omega : Opens ℝ}
    (k j : ℕ) (hj : j < k) (u : Wkp mu Omega p k) :
    W1p.value (partialIterW1p k j hj u) = partialIter k j (Nat.le_of_lt hj) u :=
  W1p.value_mk _ _ _

@[simp, grind =]
theorem gradient_partialIterW1p {mu : Measure ℝ} [mu.IsAddHaarMeasure] {Omega : Opens ℝ}
    (k j : ℕ) (hj : j < k) (u : Wkp mu Omega p k) :
    W1p.gradient (partialIterW1p k j hj u) = partialIter k (j + 1) hj u :=
  W1p.gradient_mk _ _ _

private def contDiffRepAux (hab : a < b) (k : ℕ)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k) :
    (n j : ℕ) → j + n < k → ℝ → ℝ
  | 0, j, hj => fun t ↦
      W1p.intervalRepresentativeL hab (partialIterW1p k j hj u) (projIcc a b hab.le t)
  | n + 1, j, hj => fun t ↦
      W1p.intervalRepresentativeL hab (partialIterW1p k j (by omega) u)
        ⟨a, left_mem_Icc.2 hab.le⟩ +
        ∫ s in a..t, contDiffRepAux hab k u n (j + 1) (by omega) s

private theorem contDiffRepAux_spec (hab : a < b) (k : ℕ)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k) :
    ∀ (n j : ℕ) (hjn : j + n < k),
      ContDiff ℝ n (contDiffRepAux hab k u n j hjn) ∧
      (∀ (i : ℕ) (hi : i ≤ n),
        iteratedDeriv i (contDiffRepAux hab k u n j hjn) =ᵐ[volume.restrict (Ioo a b)]
          partialIter k (j + i) (by omega) u) ∧
      (∀ (t : ℝ) (ht : t ∈ Icc a b),
        contDiffRepAux hab k u n j hjn t =
          W1p.intervalRepresentativeL hab (partialIterW1p k j (by omega) u) ⟨t, ht⟩)
  | 0, j, hjn => by
      let w := partialIterW1p k j hjn u
      refine ⟨?_, fun i hi ↦ ?_, fun t ht ↦ ?_⟩
      · rw [Nat.cast_zero, contDiff_zero]
        exact (W1p.intervalRepresentativeL hab w).continuous.comp continuous_projIcc
      · obtain rfl : i = 0 := Nat.le_zero.mp hi
        have hval := (W1p.value_ae_eq_intervalRepresentativeL hab w).symm
        rw [value_partialIterW1p] at hval
        simpa only [contDiffRepAux, Nat.add_zero, iteratedDeriv_zero] using hval
      · simp only [contDiffRepAux, projIcc_of_mem hab.le ht]
  | n + 1, j, hjn => by
      obtain ⟨ihCD, ihAE, _⟩ := contDiffRepAux_spec hab k u n (j + 1) (by omega)
      set g' : ℝ → ℝ := contDiffRepAux hab k u n (j + 1) (by omega)
      set w := partialIterW1p k j (by omega) u
      have hg'cont : Continuous g' := ihCD.continuous
      have hderiv : ∀ t : ℝ, HasDerivAt (contDiffRepAux hab k u (n + 1) j hjn) (g' t) t := by
        intro t
        have hi := intervalIntegral.integral_hasDerivAt_right
          (hg'cont.intervalIntegrable a t)
          (hg'cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg'cont.continuousAt
        simpa only [contDiffRepAux] using hi.const_add _
      have hderivEq : deriv (contDiffRepAux hab k u (n + 1) j hjn) = g' :=
        funext fun t ↦ (hderiv t).deriv
      have hCD : ContDiff ℝ ((n + 1 : ℕ) : ℕ∞ω) (contDiffRepAux hab k u (n + 1) j hjn) := by
        rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 from by push_cast; rfl,
          contDiff_succ_iff_deriv]
        refine ⟨fun t ↦ (hderiv t).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
        rw [hderivEq]
        exact ihCD
      have hIcc : ∀ (t : ℝ) (ht : t ∈ Icc a b),
          contDiffRepAux hab k u (n + 1) j hjn t =
            W1p.intervalRepresentativeL hab w ⟨t, ht⟩ := by
        intro t ht
        have hftc := W1p.integral_gradient_eq_intervalRepresentativeL_sub hab w
          ⟨a, left_mem_Icc.2 hab.le⟩ ⟨t, ht⟩
        have hgae : (W1p.gradient w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g' := by
          have ih0 := ihAE 0 (Nat.zero_le n)
          simp only [Nat.add_zero, iteratedDeriv_zero] at ih0
          simpa only [w, gradient_partialIterW1p] using ih0.symm
        have hint : ∫ s in a..t, (W1p.gradient w : ℝ → ℝ) s = ∫ s in a..t, g' s := by
          refine intervalIntegral.integral_congr_ae ?_
          have hsub : Ι a t ⊆ Ioc a b := by
            rw [uIoc_of_le ht.1]
            exact Ioc_subset_Ioc_right ht.2
          have hIoc : (W1p.gradient w : ℝ → ℝ) =ᵐ[volume.restrict (Ioc a b)] g' := by
            rwa [← restrict_Ioo_eq_restrict_Ioc]
          filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hIoc] with s hs hsI
          exact hs (hsub hsI)
        simp only [contDiffRepAux]
        linarith [hftc, hint]
      refine ⟨hCD, fun i hi ↦ ?_, hIcc⟩
      cases i with
      | zero =>
          have hae := W1p.value_ae_eq_intervalRepresentativeL hab w
          rw [value_partialIterW1p] at hae
          filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht htI
          have h0 := hIcc t (Ioo_subset_Icc_self htI)
          simp only [Nat.add_zero, iteratedDeriv_zero]
          rw [h0, ht, projIcc_of_mem hab.le (Ioo_subset_Icc_self htI)]
      | succ i =>
          have hsucc : iteratedDeriv (i + 1) (contDiffRepAux hab k u (n + 1) j hjn) =
              iteratedDeriv i g' := by
            rw [iteratedDeriv_succ', hderivEq]
          rw [hsucc]
          refine (ihAE i (Nat.succ_le_succ_iff.mp hi)).trans (EventuallyEq.of_eq ?_)
          exact congrArg (fun f : Lp ℝ p (volume.restrict (Ioo a b)) ↦ (f : ℝ → ℝ))
            (partialIter_congr (by omega) _ _ u)

/-- Canonical globally `C^{k-1}` representative `g : ℝ → ℝ` of `u ∈ W^{k,p}(a, b)` for `a < b`
and `1 ≤ k`, agreeing with `partialIter k j _ u` via `iteratedDeriv j g` almost everywhere on
`(a, b)` for `0 ≤ j < k`. -/
def contDiffRepresentative (hab : a < b) {k : ℕ} (hk : 1 ≤ k)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k) : ℝ → ℝ :=
  contDiffRepAux hab k u (k - 1) 0 (by omega)

/-- The canonical representative `contDiffRepresentative hab hk u` is globally `C^{k-1}` on `ℝ`. -/
theorem contDiff_contDiffRepresentative (hab : a < b) {k : ℕ} (hk : 1 ≤ k)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k) :
    ContDiff ℝ (k - 1 : ℕ) (contDiffRepresentative hab hk u) :=
  (contDiffRepAux_spec hab k u (k - 1) 0 (by omega)).1

/-- For every `0 ≤ j < k`, `iteratedDeriv j (contDiffRepresentative hab hk u)` agrees almost
everywhere on `(a, b)` with `partialIter k j _ u`. -/
theorem iteratedDeriv_contDiffRepresentative_ae (hab : a < b) {k : ℕ} (hk : 1 ≤ k)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k) (j : ℕ) (hj : j < k) :
    iteratedDeriv j (contDiffRepresentative hab hk u) =ᵐ[volume.restrict (Ioo a b)]
      partialIter k j (Nat.le_of_lt hj) u := by
  have h := (contDiffRepAux_spec hab k u (k - 1) 0 (by omega)).2.1 j (by omega)
  rw [contDiffRepresentative]
  refine h.trans (EventuallyEq.of_eq ?_)
  exact congrArg (fun f : Lp ℝ p (volume.restrict (Ioo a b)) ↦ (f : ℝ → ℝ))
    (partialIter_congr (Nat.zero_add j) _ _ u)

/-- For every `0 ≤ j < k`, `iteratedDeriv j (contDiffRepresentative hab hk u)` is continuous on
all of `ℝ` (hence continuous on `[a, b]`). -/
theorem continuous_iteratedDeriv_contDiffRepresentative (hab : a < b) {k : ℕ} (hk : 1 ≤ k)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k) (j : ℕ) (hj : j < k) :
    Continuous (iteratedDeriv j (contDiffRepresentative hab hk u)) :=
  (contDiff_contDiffRepresentative hab hk u).continuous_iteratedDeriv j
    (by exact_mod_cast (by omega : j ≤ k - 1))

/-- The top classical derivative `iteratedDeriv (k - 1) (contDiffRepresentative hab hk u)` has weak
derivative `partialIter k k le_rfl u` on `(a, b)`. -/
theorem hasWeakLineDerivOn_iteratedDeriv_contDiffRepresentative (hab : a < b) {k : ℕ}
    (hk : 1 ≤ k) (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (iteratedDeriv (k - 1) (contDiffRepresentative hab hk u))
      (partialIter k k le_rfl u) 1 := by
  have hae := iteratedDeriv_contDiffRepresentative_ae hab hk u (k - 1) (by omega)
  have hw := hasWeakLineDerivOn_partialIter k (k - 1) (by omega) u
  rw [partialIter_congr (Nat.sub_add_cancel hk) (by omega) le_rfl u] at hw
  exact hw.congr_ae hae.symm

/-- **Canonical `C^{k-1}` representative on a bounded interval.** For `a < b`, `1 ≤ k`, and
`u ∈ W^{k,p}(a, b)`, there exists `g : ℝ → ℝ` with `ContDiff ℝ (k - 1) g` such that for all
`0 ≤ j < k`, `iteratedDeriv j g =ᵐ partialIter k j _ u` on `(a, b)`, `iteratedDeriv (k - 1) g`
is `ContinuousOn` `[a, b]`, and `iteratedDeriv (k - 1) g` has weak derivative
`partialIter k k le_rfl u` along `1` on `(a, b)`. -/
theorem exists_contDiff_representative_of_wkp_interval (hab : a < b) {k : ℕ} (hk : 1 ≤ k)
    (u : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ p k) :
    ∃ g : ℝ → ℝ, ContDiff ℝ (k - 1 : ℕ) g ∧
      (∀ (j : ℕ) (hj : j < k),
        iteratedDeriv j g =ᵐ[volume.restrict (Ioo a b)] partialIter k j (Nat.le_of_lt hj) u) ∧
      ContinuousOn (iteratedDeriv (k - 1) g) (Icc a b) ∧
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (iteratedDeriv (k - 1) g) (partialIter k k le_rfl u) 1 :=
  ⟨contDiffRepresentative hab hk u,
    contDiff_contDiffRepresentative hab hk u,
    iteratedDeriv_contDiffRepresentative_ae hab hk u,
    (continuous_iteratedDeriv_contDiffRepresentative hab hk u (k - 1) (by omega)).continuousOn,
    hasWeakLineDerivOn_iteratedDeriv_contDiffRepresentative hab hk u⟩

end IntervalRepresentative

/-! ### Section 5: Active positive and negative witnesses -/

section Witnesses

private theorem hasWeakLineDerivOn_of_contDiff_Ioo {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f (deriv f) 1 := by
  refine hasWeakLineDerivOn_of_hasLineDerivAt
    (hf.continuous.continuousOn.locallyIntegrableOn measurableSet_Ioo)
    ((hf.continuous_deriv le_rfl).continuousOn.locallyIntegrableOn measurableSet_Ioo)
    fun x _ ↦ ?_
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    (hf.differentiable one_ne_zero x).hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)

private theorem memLp_continuous_Ioo {a b : ℝ} {p : ℝ≥0∞} {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f p (volume.restrict (Ioo a b)) :=
  (hf.continuousOn : ContinuousOn f (Icc a b)).memLp_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self p

private theorem norm_Lp_two_Ioo_eq_sqrt {a b : ℝ} (hab : a ≤ b)
    (F : Lp ℝ 2 (volume.restrict (Ioo a b))) {g : ℝ → ℝ}
    (hF : (F : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] g) :
    ‖F‖ = Real.sqrt (∫ x in a..b, g x ^ 2) := by
  have hsq : ‖F‖ ^ 2 = ∫ x in a..b, g x ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq F, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hF] with x hx
    simp [hx, Real.norm_eq_abs]
  rw [← hsq, Real.sqrt_sq (norm_nonneg F)]

/-- **Positive `W^{2,2}(0, 1)` witness:** `x ↦ x ^ 2` defines a nontrivial element of
`W^{2,2}(0, 1)` with iterated derivatives `x ^ 2`, `2 * x`, and `2`, and explicit sum norm
`√(1 / 5) + √(4 / 3) + 2`. -/
theorem exists_wkp_sq_Ioo_two :
    ∃ u : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 2,
      u ≠ 0 ∧
      partialIter 2 0 (by omega) u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun x ↦ x ^ 2) ∧
      partialIter 2 1 (by omega) u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun x ↦ 2 * x) ∧
      partialIter 2 2 le_rfl u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun _ ↦ 2) ∧
      sumNorm 2 u = Real.sqrt (1 / 5) + Real.sqrt (4 / 3) + 2 := by
  let f : Fin 3 → ℝ → ℝ := ![fun x ↦ x ^ 2, fun x ↦ 2 * x, fun _ ↦ 2]
  have hf : ∀ j : Fin 3, MemLp (f j) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    intro j
    fin_cases j
    · exact memLp_continuous_Ioo (continuous_id.pow 2)
    · exact memLp_continuous_Ioo (continuous_const.mul continuous_id)
    · exact memLp_continuous_Ioo continuous_const
  have hd : ∀ j : Fin 2,
      HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ (f j.castSucc) (f j.succ) 1 := by
    intro j
    fin_cases j
    · have hw := hasWeakLineDerivOn_of_contDiff_Ioo (a := (0 : ℝ)) (b := 1) (contDiff_id.pow 2)
      refine hw.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
      simp [f]
    · have hw := hasWeakLineDerivOn_of_contDiff_Ioo (a := (0 : ℝ)) (b := 1)
        ((contDiff_const (c := (2 : ℝ))).mul contDiff_id)
      refine hw.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
      simp [f]
  obtain ⟨u, hu, -⟩ := exists_wkp_of_hasWeakLineDerivOn_fin 2 f hf hd
  have hu0 : partialIter 2 0 (by omega) u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun x ↦ x ^ 2) :=
    hu 0
  have hu1 : partialIter 2 1 (by omega) u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun x ↦ 2 * x) :=
    hu 1
  have hu2 : partialIter 2 2 le_rfl u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun _ ↦ 2) := hu 2
  have hn0 : ‖partialIter 2 0 (by omega) u‖ = Real.sqrt (1 / 5) := by
    rw [norm_Lp_two_Ioo_eq_sqrt (by norm_num) _ hu0]
    have heq : (fun x : ℝ ↦ (x ^ 2) ^ 2) = fun x : ℝ ↦ x ^ 4 := by ext x; ring
    rw [heq, integral_pow]
    norm_num
  have hn1 : ‖partialIter 2 1 (by omega) u‖ = Real.sqrt (4 / 3) := by
    rw [norm_Lp_two_Ioo_eq_sqrt (by norm_num) _ hu1]
    have heq : (fun x : ℝ ↦ (2 * x) ^ 2) = fun x : ℝ ↦ 4 * x ^ 2 := by ext x; ring
    rw [heq, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have hn2 : ‖partialIter 2 2 le_rfl u‖ = 2 := by
    rw [norm_Lp_two_Ioo_eq_sqrt (by norm_num) _ hu2, intervalIntegral.integral_const]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsum : sumNorm 2 u = Real.sqrt (1 / 5) + Real.sqrt (4 / 3) + 2 := by
    rw [sumNorm_def, Fin.sum_univ_three]
    change ‖partialIter 2 0 (by omega) u‖ + ‖partialIter 2 1 (by omega) u‖ +
      ‖partialIter 2 2 le_rfl u‖ = _
    rw [hn0, hn1, hn2]
  refine ⟨u, ?_, hu0, hu1, hu2, hsum⟩
  intro hzero
  rw [hzero, sumNorm_zero] at hsum
  have hpos : 0 < Real.sqrt (1 / 5) + Real.sqrt (4 / 3) + 2 := by positivity
  linarith

/-- **Affine scaling witness:** rescaling `x ↦ x ^ 2` from `(0, 1)` to `(0, 1 / 2)` along
`x ↦ 2 * x` yields a nontrivial `v ∈ W^{2,2}(0, 1 / 2)` with derivatives `4 * x ^ 2`, `8 * x`,
and `8`. -/
theorem exists_comp_affine_sq_Ioo :
    ∃ v : Wkp volume ⟨Ioo (0 : ℝ) (1 / 2), isOpen_Ioo⟩ 2 2,
      v ≠ 0 ∧
      partialIter 2 0 (by omega) v =ᵐ[volume.restrict (Ioo (0 : ℝ) (1 / 2))]
        (fun x ↦ 4 * x ^ 2) ∧
      partialIter 2 1 (by omega) v =ᵐ[volume.restrict (Ioo (0 : ℝ) (1 / 2))]
        (fun x ↦ 8 * x) ∧
      partialIter 2 2 le_rfl v =ᵐ[volume.restrict (Ioo (0 : ℝ) (1 / 2))] (fun _ ↦ 8) := by
  obtain ⟨u, -, hu0, hu1, hu2, -⟩ := exists_wkp_sq_Ioo_two
  have hmaps : MapsTo (fun x : ℝ ↦ 2 * x + 0)
      (⟨Ioo (0 : ℝ) (1 / 2), isOpen_Ioo⟩ : Opens ℝ)
      (⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) := fun x hx ↦ by
    simp only [Opens.coe_mk, mem_Ioo] at hx ⊢
    constructor <;> linarith
  obtain ⟨v, hv⟩ := exists_comp_affine_of_wkp (p := 2) 2 (by norm_num : (2 : ℝ) ≠ 0) 0 hmaps u
  have hmap := map_restrict_affine_le (mu := volume) (Omega := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
    (Omega' := ⟨Ioo (0 : ℝ) (1 / 2), isOpen_Ioo⟩) (by norm_num : (2 : ℝ) ≠ 0) 0 hmaps
  have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ 2 * x + 0)
      (volume.restrict (Ioo (0 : ℝ) (1 / 2))) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    QuasiMeasurePreserving.of_map_le_smul
      ((measurable_const_mul 2).add_const 0) hmap
  have hv0 : partialIter 2 0 (by omega) v =ᵐ[volume.restrict (Ioo (0 : ℝ) (1 / 2))]
      (fun x ↦ 4 * x ^ 2) := by
    filter_upwards [hv 0 (by omega), hqmp.ae hu0] with x h1 h2
    rw [h1, pow_zero, one_mul, h2]
    ring
  have hv1 : partialIter 2 1 (by omega) v =ᵐ[volume.restrict (Ioo (0 : ℝ) (1 / 2))]
      (fun x ↦ 8 * x) := by
    filter_upwards [hv 1 (by omega), hqmp.ae hu1] with x h1 h2
    rw [h1, pow_one, h2]
    ring
  have hv2 : partialIter 2 2 le_rfl v =ᵐ[volume.restrict (Ioo (0 : ℝ) (1 / 2))]
      (fun _ ↦ 8) := by
    filter_upwards [hv 2 le_rfl, hqmp.ae hu2] with x h1 h2
    rw [h1, h2]
    norm_num
  refine ⟨v, ?_, hv0, hv1, hv2⟩
  intro hzero
  have h0 : partialIter 2 2 le_rfl v =ᵐ[volume.restrict (Ioo (0 : ℝ) (1 / 2))] (0 : ℝ → ℝ) := by
    rw [hzero, ← partialIterL_apply, map_zero]
    exact Lp.coeFn_zero ℝ 2 _
  have h8 : (fun _ : ℝ ↦ (8 : ℝ)) =ᵐ[volume.restrict (Ioo (0 : ℝ) (1 / 2))] (0 : ℝ → ℝ) :=
    hv2.symm.trans h0
  have hne : (ae (volume.restrict (Ioo (0 : ℝ) (1 / 2)))).NeBot :=
    ae_restrict_neBot.2 ((isOpen_Ioo : IsOpen (Ioo (0 : ℝ) (1 / 2))).measure_ne_zero volume
      ⟨1 / 4, by norm_num, by norm_num⟩)
  obtain ⟨x, hx⟩ := h8.exists
  norm_num at hx

/-- **Negative weak-derivative witness:** the Heaviside step jump `x ↦ if x < 1 / 2 then 0 else 1`
on `(0, 1)` admits no weak derivative `g : ℝ → ℝ` along `1 : ℝ` on `(0, 1)`. -/
theorem not_hasWeakLineDerivOn_stepJump_Ioo (g : ℝ → ℝ) :
    ¬ HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (fun x : ℝ ↦ if x < 1 / 2 then (0 : ℝ) else 1) g 1 := by
  intro hg
  have hint : IntegrableOn g (Ioo (1 / 4 : ℝ) (3 / 4)) := by
    have hsub : Icc (1 / 4 : ℝ) (3 / 4) ⊆ Ioo (0 : ℝ) 1 :=
      Icc_subset_Ioo (by norm_num) (by norm_num)
    exact (hg.locallyIntegrableOn_deriv.integrableOn_compact_subset hsub isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hgSub : HasWeakLineDerivOn volume ⟨Ioo (1 / 4 : ℝ) (3 / 4), isOpen_Ioo⟩
      (fun x : ℝ ↦ if x < 1 / 2 then (0 : ℝ) else 1) g 1 :=
    hg.mono (Ioo_subset_Ioo (by norm_num) (by norm_num))
  obtain ⟨F, hFcont, hFae⟩ := hgSub.exists_continuousOn_ae_eq hint
  have hEqL : EqOn F (fun _ ↦ (0 : ℝ)) (Ioo (1 / 4 : ℝ) (1 / 2)) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo
      (hFcont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num))))
      continuousOn_const
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_right (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)) hFae,
      ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [← hx, ite_eq_left_iff.mpr fun h ↦ absurd hxI.2 h]
  have hEqR : EqOn F (fun _ ↦ (1 : ℝ)) (Ioo (1 / 2 : ℝ) (3 / 4)) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo
      (hFcont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num))))
      continuousOn_const
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo_left (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)) hFae,
      ae_restrict_mem measurableSet_Ioo] with x hx hxI
    rw [← hx, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hxI.1.le)]
  have hFc : ContinuousAt F (1 / 2) :=
    hFcont.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  have hL : Tendsto F (𝓝[<] (1 / 2 : ℝ)) (𝓝 (0 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 4 : ℝ) < 1 / 2)] with x hx
    exact (hEqL hx).symm
  have hR : Tendsto F (𝓝[>] (1 / 2 : ℝ)) (𝓝 (1 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 3 / 4)] with x hx
    exact (hEqR hx).symm
  have h0 := tendsto_nhds_unique (hFc.tendsto.mono_left nhdsWithin_le_nhds) hL
  have h1 := tendsto_nhds_unique (hFc.tendsto.mono_left nhdsWithin_le_nhds) hR
  linarith

/-- **Negative `W^{1,1}` assembly witness:** the step jump `x ↦ if x < 1 / 2 then 0 else 1` lies
in `L^1(0, 1)` yet fails to belong to `W^{1,1}(0, 1)` because it lacks a weak derivative. -/
theorem not_exists_wkp_stepJump_Ioo :
    MemLp (fun x : ℝ ↦ if x < 1 / 2 then (0 : ℝ) else 1) 1 (volume.restrict (Ioo (0 : ℝ) 1)) ∧
    ¬ ∃ u : Wkp volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 1 1,
      partialIter 1 0 (Nat.zero_le 1) u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x : ℝ ↦ if x < 1 / 2 then (0 : ℝ) else 1 := by
  refine ⟨?_, ?_⟩
  · have hmeas : Measurable (fun x : ℝ ↦ if x < 1 / 2 then (0 : ℝ) else 1) :=
      Measurable.ite measurableSet_Iio measurable_const measurable_const
    refine memLp_one_iff_integrable.mpr <| Integrable.mono'
      (integrableOn_const (C := (1 : ℝ)) (by simp : volume (Ioo (0 : ℝ) 1) ≠ ⊤))
      hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    split_ifs <;> norm_num
  · rintro ⟨u, hu⟩
    have hw := (hasWeakLineDerivOn_partialIter 1 0 (by omega) u).congr_ae hu
    exact not_hasWeakLineDerivOn_stepJump_Ioo _ hw

end Witnesses


end OneDimensionalSobolev

end
