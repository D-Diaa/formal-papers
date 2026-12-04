/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.List.TFAE

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Monoid

/-!
# Simplex Mixture Log-Likelihood, First-Order KKT Optimality, and Uniqueness

Foundational theory for maximizing weighted mixture log-likelihoods
`L(p) = ∑ i, w i * log (∑ j, p j * K i j)` over `{p : ι → ℝ | IsProbDist p}`:

1. **Simplex geometry**: convexity, compactness, and closedness of `{p : ι → ℝ | IsProbDist p}`
   bridged from `TauCeti`'s `Convexity.StdSimplex`.
2. **Mixture functionals and derivatives**: `linearResponse`, `mixtureLogLik`, `psiCoord`,
   `mixtureHessian`, Euler homogeneity `∑ j, p j * psiCoord K w p j = 1`, directional first and
   second derivatives (`HasDerivAt`), and global concavity (`ConcaveOn`).
3. **KKT equivalence, level-set compactness, and uniqueness**: 4-way `List.TFAE` between
   maximality, variational inequality, `IsMixtureKKT`, and `∀ j, psiCoord K w p j ≤ 1`;
   compactness of `ascentLevelSet`; existence; and uniqueness under weighted injectivity or strict
   negative definiteness of `mixtureHessian` on `{u | ∑ j, u j = 0}`.
4. **Nontrivial binary witnesses**: positive and negative KKT witnesses on `Fin 2` via
   `diagMixKernel` and `ProbabilityTheory.binaryPrior`.

## Main definitions

- `PaperLib.Optimization.SimplexMixture.linearResponse`,
  `PaperLib.Optimization.SimplexMixture.mixtureLogLik`,
  `PaperLib.Optimization.SimplexMixture.psiCoord`,
  `PaperLib.Optimization.SimplexMixture.mixtureHessian`,
  `PaperLib.Optimization.SimplexMixture.IsMixtureKKT`,
  `PaperLib.Optimization.SimplexMixture.ascentLevelSet`.
- `PaperLib.Optimization.SimplexMixture.diagMixKernel`.

## Main results

- `PaperLib.Optimization.SimplexMixture.convex_isProbDist`,
  `PaperLib.Optimization.SimplexMixture.isCompact_isProbDist`,
  `PaperLib.Optimization.SimplexMixture.isClosed_isProbDist`.
- `PaperLib.Optimization.SimplexMixture.sum_mul_psiCoord_eq_one`,
  `PaperLib.Optimization.SimplexMixture.hasDerivAt_mixtureLogLik_line`,
  `PaperLib.Optimization.SimplexMixture.hasDerivAt_weighted_sum_psiCoord_line`,
  `PaperLib.Optimization.SimplexMixture.concaveOn_mixtureLogLik`,
  `PaperLib.Optimization.SimplexMixture.mixtureLogLik_sub_le_weighted_sum`.
- `PaperLib.Optimization.SimplexMixture.isMixtureKKT_tfae`,
  `PaperLib.Optimization.SimplexMixture.isCompact_ascentLevelSet`,
  `PaperLib.Optimization.SimplexMixture.exists_isMixtureKKT_and_isMaxOn`,
  `PaperLib.Optimization.SimplexMixture.eq_of_isMixtureKKT_of_injective`,
  `PaperLib.Optimization.SimplexMixture.existsUnique_isMixtureKKT_of_injective`.
- `PaperLib.Optimization.SimplexMixture.isMixtureKKT_diagMixKernel_half`,
  `PaperLib.Optimization.SimplexMixture.not_isMixtureKKT_diagMixKernel_third`,
  `PaperLib.Optimization.SimplexMixture.exists_nontrivial_isMixtureKKT`,
  `PaperLib.Optimization.SimplexMixture.exists_nontrivial_not_isMixtureKKT`.

## References

- G. McLachlan and D. Peel, *Finite Mixture Models*, John Wiley & Sons (2000),
  DOI: 10.1002/0471721182.
- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press (2004),
  DOI: 10.1017/cbo9780511804441.
- B. G. Lindsay, *The Geometry of Mixture Likelihoods: A General Theory*, The Annals of
  Statistics (1983), DOI: 10.1214/aos/1176346059.
- C. F. J. Wu, *On the Convergence Properties of the EM Algorithm*, The Annals of
  Statistics (1983), DOI: 10.1214/aos/1176346060.
-/

public section

open Filter Finset ProbabilityTheory
open scoped Topology

namespace PaperLib.Optimization.SimplexMixture

/-! ### Simplex geometry from `ProbabilityTheory.IsProbDist` and `Convexity.StdSimplex` -/

section SimplexGeometry

variable {ι : Type*}

private lemma setOf_isProbDist_eq_range_weights [Fintype ι] :
    {p : ι → ℝ | IsProbDist p} = Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ ⇑t.weights) := by
  ext p; exact isProbDist_iff_mem_stdSimplex

/-- The simplex `{p : ι → ℝ | IsProbDist p}` on a finite type `ι` is convex over `ℝ`. -/
theorem convex_isProbDist [Fintype ι] : Convex ℝ {p : ι → ℝ | IsProbDist p} := by
  rw [setOf_isProbDist_eq_range_weights]
  exact Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ ι

/-- The simplex `{p : ι → ℝ | IsProbDist p}` on a finite type `ι` is compact. -/
theorem isCompact_isProbDist [Fintype ι] : IsCompact {p : ι → ℝ | IsProbDist p} := by
  rw [setOf_isProbDist_eq_range_weights]
  exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous

/-- The simplex `{p : ι → ℝ | IsProbDist p}` on a finite type `ι` is closed. -/
theorem isClosed_isProbDist [Fintype ι] : IsClosed {p : ι → ℝ | IsProbDist p} :=
  isCompact_isProbDist.isClosed

end SimplexGeometry

/-! ### Core mixture functionals, gradient multipliers, and Hessians -/

section Definitions

variable {ι κ : Type*}

/-- Linear mixture response `(K *ᵥ p) i = ∑ j, p j * K i j` at `p : ι → ℝ`. -/
@[expose] def linearResponse [Fintype ι] (K : κ → ι → ℝ) (p : ι → ℝ) (i : κ) : ℝ :=
  ∑ j, p j * K i j

/-- Definitional unfolding of `linearResponse`. -/
theorem linearResponse_def [Fintype ι] (K : κ → ι → ℝ) (p : ι → ℝ) :
    linearResponse K p = fun i ↦ ∑ j, p j * K i j := rfl

/-- Coordinatewise evaluation of `linearResponse`. -/
@[grind =]
lemma linearResponse_apply [Fintype ι] (K : κ → ι → ℝ) (p : ι → ℝ) (i : κ) :
    linearResponse K p i = ∑ j, p j * K i j := rfl

/-- Weighted mixture log-likelihood `∑ i, w i * Real.log (linearResponse K p i)`. -/
noncomputable def mixtureLogLik [Fintype ι] [Fintype κ] (K : κ → ι → ℝ) (w : κ → ℝ)
    (p : ι → ℝ) : ℝ :=
  ∑ i, w i * Real.log (linearResponse K p i)

/-- Definitional unfolding of `mixtureLogLik`. -/
theorem mixtureLogLik_def [Fintype ι] [Fintype κ] (K : κ → ι → ℝ) (w : κ → ℝ) (p : ι → ℝ) :
    mixtureLogLik K w p = ∑ i, w i * Real.log (linearResponse K p i) := by rfl

/-- Normalized multiplicative KKT coordinate multiplier
`(∑ i, w i)⁻¹ * ∑ i, w i * (K i j / linearResponse K p i)`. -/
noncomputable def psiCoord [Fintype ι] [Fintype κ] (K : κ → ι → ℝ) (w : κ → ℝ) (p : ι → ℝ)
    (j : ι) : ℝ :=
  (∑ i, w i)⁻¹ * ∑ i, w i * (K i j / linearResponse K p i)

/-- Definitional unfolding of `psiCoord`. -/
theorem psiCoord_def [Fintype ι] [Fintype κ] (K : κ → ι → ℝ) (w : κ → ℝ) (p : ι → ℝ) :
    psiCoord K w p = fun j ↦ (∑ i, w i)⁻¹ * ∑ i, w i * (K i j / linearResponse K p i) := by rfl

/-- Coordinatewise evaluation of `psiCoord`. -/
@[grind =]
lemma psiCoord_apply [Fintype ι] [Fintype κ] (K : κ → ι → ℝ) (w : κ → ℝ) (p : ι → ℝ)
    (j : ι) :
    psiCoord K w p j = (∑ i, w i)⁻¹ * ∑ i, w i * (K i j / linearResponse K p i) := by rfl

/-- Normalized mixture log-likelihood Hessian entry
`-(∑ i, w i)⁻¹ * ∑ i, w i * (K i j * K i k / linearResponse K p i ^ 2)`. -/
noncomputable def mixtureHessian [Fintype ι] [Fintype κ] (K : κ → ι → ℝ) (w : κ → ℝ)
    (p : ι → ℝ) (j k : ι) : ℝ :=
  -(∑ i, w i)⁻¹ * ∑ i, w i * (K i j * K i k / linearResponse K p i ^ 2)

/-- Definitional unfolding of `mixtureHessian`. -/
theorem mixtureHessian_def [Fintype ι] [Fintype κ] (K : κ → ι → ℝ) (w : κ → ℝ) (p : ι → ℝ) :
    mixtureHessian K w p =
      fun j k ↦ -(∑ i, w i)⁻¹ * ∑ i, w i * (K i j * K i k / linearResponse K p i ^ 2) := by rfl

/-- Entrywise evaluation of `mixtureHessian`. -/
@[grind =]
lemma mixtureHessian_apply [Fintype ι] [Fintype κ] (K : κ → ι → ℝ) (w : κ → ℝ) (p : ι → ℝ)
    (j k : ι) :
    mixtureHessian K w p j k =
      -(∑ i, w i)⁻¹ * ∑ i, w i * (K i j * K i k / linearResponse K p i ^ 2) := by rfl

/-- First-order simplex KKT optimality predicate: `p` is a probability distribution with
`∀ j, psiCoord K w p j ≤ 1` and complementary slackness `0 < p j → psiCoord K w p j = 1`. -/
@[expose] def IsMixtureKKT [Fintype ι] [Fintype κ] (K : κ → ι → ℝ) (w : κ → ℝ)
    (p : ι → ℝ) : Prop :=
  IsProbDist p ∧ (∀ j, psiCoord K w p j ≤ 1) ∧ (∀ j, 0 < p j → psiCoord K w p j = 1)

/-- Definitional unfolding of `IsMixtureKKT`. -/
theorem isMixtureKKT_def [Fintype ι] [Fintype κ] (K : κ → ι → ℝ) (w : κ → ℝ) (p : ι → ℝ) :
    IsMixtureKKT K w p =
      (IsProbDist p ∧ (∀ j, psiCoord K w p j ≤ 1) ∧ (∀ j, 0 < p j → psiCoord K w p j = 1)) := rfl

/-- Characterization of `IsMixtureKKT`. -/
@[grind =]
lemma isMixtureKKT_iff [Fintype ι] [Fintype κ] {K : κ → ι → ℝ} {w : κ → ℝ} {p : ι → ℝ} :
    IsMixtureKKT K w p ↔
      IsProbDist p ∧ (∀ j, psiCoord K w p j ≤ 1) ∧ (∀ j, 0 < p j → psiCoord K w p j = 1) :=
  Iff.rfl

/-- Upper-level set of active-positive probability distributions improving `mixtureLogLik K w`
relative to `p₀`. -/
@[expose] def ascentLevelSet [Fintype ι] [Fintype κ] (K : κ → ι → ℝ) (w : κ → ℝ) (p₀ : ι → ℝ) :
    Set (ι → ℝ) :=
  {p : ι → ℝ | IsProbDist p ∧ (∀ i, w i ≠ 0 → 0 < linearResponse K p i) ∧
    mixtureLogLik K w p₀ ≤ mixtureLogLik K w p}

/-- Definitional unfolding of `ascentLevelSet`. -/
theorem ascentLevelSet_def [Fintype ι] [Fintype κ] (K : κ → ι → ℝ) (w : κ → ℝ) (p₀ : ι → ℝ) :
    ascentLevelSet K w p₀ = {p : ι → ℝ | IsProbDist p ∧
      (∀ i, w i ≠ 0 → 0 < linearResponse K p i) ∧ mixtureLogLik K w p₀ ≤ mixtureLogLik K w p} :=
  rfl

/-- Membership characterization for `ascentLevelSet`. -/
@[grind =]
lemma mem_ascentLevelSet_iff [Fintype ι] [Fintype κ] {K : κ → ι → ℝ} {w : κ → ℝ}
    {p₀ p : ι → ℝ} :
    p ∈ ascentLevelSet K w p₀ ↔ IsProbDist p ∧ (∀ i, w i ≠ 0 → 0 < linearResponse K p i) ∧
      mixtureLogLik K w p₀ ≤ mixtureLogLik K w p := Iff.rfl

end Definitions

/-! ### Linear response algebra, continuity, and Hessian quadratic forms -/

section LinearResponseProps

variable {ι κ : Type*} [Fintype ι]

lemma linearResponse_add (K : κ → ι → ℝ) (u v : ι → ℝ) (i : κ) :
    linearResponse K (u + v) i = linearResponse K u i + linearResponse K v i := by
  simp [linearResponse_apply, add_mul, Finset.sum_add_distrib]

lemma linearResponse_sub (K : κ → ι → ℝ) (u v : ι → ℝ) (i : κ) :
    linearResponse K (u - v) i = linearResponse K u i - linearResponse K v i := by
  simp [linearResponse_apply, sub_mul, Finset.sum_sub_distrib]

lemma linearResponse_smul (K : κ → ι → ℝ) (c : ℝ) (u : ι → ℝ) (i : κ) :
    linearResponse K (c • u) i = c * linearResponse K u i := by
  simp [linearResponse_apply, mul_assoc, Finset.mul_sum]

lemma linearResponse_zero (K : κ → ι → ℝ) (i : κ) : linearResponse K 0 i = 0 := by
  simp [linearResponse_apply]

/-- Continuity of `p ↦ linearResponse K p i` for each observation index `i`. -/
theorem continuous_linearResponse (K : κ → ι → ℝ) (i : κ) :
    Continuous (fun p : ι → ℝ ↦ linearResponse K p i) := by
  simp only [linearResponse_def]
  exact continuous_finsetSum Finset.univ fun j _ ↦ (continuous_apply j).mul continuous_const

lemma linearResponse_nonneg {K : κ → ι → ℝ} {p : ι → ℝ} {i : κ} (hp : ∀ j, 0 ≤ p j)
    (hK : ∀ j, 0 ≤ K i j) : 0 ≤ linearResponse K p i :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp j) (hK j)

lemma linearResponse_le_sum {K : κ → ι → ℝ} {p : ι → ℝ} {i : κ} (hp : IsProbDist p)
    (hK : ∀ j, 0 ≤ K i j) : linearResponse K p i ≤ ∑ j, K i j := by
  rw [linearResponse_apply]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc
    p j * K i j ≤ 1 * K i j := mul_le_mul_of_nonneg_right (hp.le_one j) (hK j)
    _ = K i j := one_mul _

/-- First derivative of `t ↦ linearResponse K (p + t • u) i` at `t₀ : ℝ`. -/
theorem hasDerivAt_linearResponse_line (K : κ → ι → ℝ) (p u : ι → ℝ) (i : κ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ linearResponse K (p + t • u) i) (linearResponse K u i) t₀ := by
  have hfun : (fun t : ℝ ↦ linearResponse K (p + t • u) i) =
      fun t : ℝ ↦ ∑ j, (p j + t * u j) * K i j := by
    ext t; simp [linearResponse_apply]
  rw [hfun, linearResponse_apply]
  simpa using HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    (((hasDerivAt_id' t₀).mul_const (u j)).const_add (p j)).mul_const (K i j)

/-- Convexity of `{p : ι → ℝ | ∀ i, w i ≠ 0 → 0 < linearResponse K p i}`. -/
theorem convex_activePosResponse (K : κ → ι → ℝ) (w : κ → ℝ) :
    Convex ℝ {p : ι → ℝ | ∀ i, w i ≠ 0 → 0 < linearResponse K p i} := by
  intro p hp q hq a b ha hb _ i hwi
  rw [linearResponse_add, linearResponse_smul, linearResponse_smul]
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hq i hwi
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hp i hwi)) (mul_nonneg hb (hq i hwi).le)

end LinearResponseProps

section MixtureProperties

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Continuity of `mixtureLogLik K w` where all nonzero-weight responses do not vanish. -/
theorem continuousOn_mixtureLogLik (K : κ → ι → ℝ) (w : κ → ℝ) :
    ContinuousOn (mixtureLogLik K w) {p : ι → ℝ | ∀ i, w i ≠ 0 → linearResponse K p i ≠ 0} := by
  have hterm : ∀ i ∈ (Finset.univ : Finset κ), ContinuousOn
      (fun p : ι → ℝ ↦ w i * Real.log (linearResponse K p i))
      {p : ι → ℝ | ∀ i, w i ≠ 0 → linearResponse K p i ≠ 0} := fun i _ ↦ by
    by_cases hwi : w i = 0
    · simpa [hwi] using continuousOn_const
    · exact continuousOn_const.mul
        ((continuous_linearResponse K i).continuousOn.log fun p hp ↦ hp i hwi)
  exact (continuousOn_finsetSum Finset.univ hterm).congr fun _ _ ↦ rfl

lemma psiCoord_nonneg {K : κ → ι → ℝ} {w : κ → ℝ} {p : ι → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : 0 ≤ ∑ i, w i) (hK_nn : ∀ i j, 0 ≤ K i j)
    (hp_pos : ∀ i, w i ≠ 0 → 0 ≤ linearResponse K p i) (j : ι) : 0 ≤ psiCoord K w p j := by
  rw [psiCoord_apply]
  refine mul_nonneg (inv_nonneg.mpr hw_sum) (Finset.sum_nonneg fun i _ ↦ ?_)
  by_cases hwi : w i = 0
  · simp [hwi]
  · exact mul_nonneg (hw_nn i) (div_nonneg (hK_nn i j) (hp_pos i hwi))

/-- Continuity of `p ↦ psiCoord K w p j` where all nonzero-weight responses do not vanish. -/
theorem continuousOn_psiCoord (K : κ → ι → ℝ) (w : κ → ℝ) (j : ι) :
    ContinuousOn (fun p : ι → ℝ ↦ psiCoord K w p j)
      {p : ι → ℝ | ∀ i, w i ≠ 0 → linearResponse K p i ≠ 0} := by
  have hterm : ∀ i ∈ (Finset.univ : Finset κ), ContinuousOn
      (fun p : ι → ℝ ↦ w i * (K i j / linearResponse K p i))
      {p : ι → ℝ | ∀ i, w i ≠ 0 → linearResponse K p i ≠ 0} := fun i _ ↦ by
    by_cases hwi : w i = 0
    · simpa [hwi] using continuousOn_const
    · exact continuousOn_const.mul
        (continuousOn_const.div (continuous_linearResponse K i).continuousOn fun p hp ↦ hp i hwi)
  exact (continuousOn_const.mul (continuousOn_finsetSum Finset.univ hterm)).congr fun _ _ ↦ rfl

lemma mixtureHessian_comm (K : κ → ι → ℝ) (w : κ → ℝ) (p : ι → ℝ) (j k : ι) :
    mixtureHessian K w p j k = mixtureHessian K w p k j := by
  simp only [mixtureHessian_apply, mul_comm (K _ j) (K _ k)]

/-- Exact quadratic-form representation of `mixtureHessian K w p`. -/
theorem sum_mul_mixtureHessian (K : κ → ι → ℝ) (w : κ → ℝ) (p u : ι → ℝ) :
    (∑ j, ∑ k, u j * u k * mixtureHessian K w p j k) =
      -(∑ i, w i)⁻¹ * ∑ i, w i * (linearResponse K u i / linearResponse K p i) ^ 2 := by
  simp only [mixtureHessian_apply]
  have hterm : ∀ i : κ,
      (∑ j, ∑ k, u j * u k * (w i * (K i j * K i k / linearResponse K p i ^ 2))) =
        w i * (linearResponse K u i / linearResponse K p i) ^ 2 := fun i ↦ by
    have hfact :
        (∑ j, ∑ k, u j * u k * (w i * (K i j * K i k / linearResponse K p i ^ 2))) =
          w i / linearResponse K p i ^ 2 * ((∑ j, u j * K i j) * ∑ k, u k * K i k) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hfact, ← linearResponse_apply K u i, ← sq (linearResponse K u i)]
    ring
  have hswap1 : (∑ j, ∑ k, ∑ i, u j * u k * (w i * (K i j * K i k / linearResponse K p i ^ 2))) =
      ∑ i, ∑ j, ∑ k, u j * u k * (w i * (K i j * K i k / linearResponse K p i ^ 2)) := by
    calc
      (∑ j, ∑ k, ∑ i, u j * u k * (w i * (K i j * K i k / linearResponse K p i ^ 2)))
          = ∑ j, ∑ i, ∑ k, u j * u k * (w i * (K i j * K i k / linearResponse K p i ^ 2)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ k, u j * u k * (w i * (K i j * K i k / linearResponse K p i ^ 2)) :=
          Finset.sum_comm
  calc
    (∑ j, ∑ k, u j * u k *
        (-(∑ i, w i)⁻¹ * ∑ i, w i * (K i j * K i k / linearResponse K p i ^ 2)))
        = -(∑ i, w i)⁻¹ *
            ∑ j, ∑ k, ∑ i, u j * u k * (w i * (K i j * K i k / linearResponse K p i ^ 2)) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
            Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = -(∑ i, w i)⁻¹ * ∑ i, w i * (linearResponse K u i / linearResponse K p i) ^ 2 := by
          rw [hswap1]; simp only [hterm]

/-- Negative semidefiniteness of `mixtureHessian K w p` for nonnegative weights `w`. -/
theorem sum_mul_mixtureHessian_nonpos (K : κ → ι → ℝ) {w : κ → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : 0 ≤ ∑ i, w i) (p u : ι → ℝ) :
    ∑ j, ∑ k, u j * u k * mixtureHessian K w p j k ≤ 0 := by
  rw [sum_mul_mixtureHessian]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr hw_sum))
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nn i) (sq_nonneg _))

/-- Equivalence between strict negative definiteness of `mixtureHessian K w p` on
`{u | ∑ j, u j = 0}` and weighted injectivity of `linearResponse K` on `{u | ∑ j, u j = 0}`. -/
theorem sum_mul_mixtureHessian_lt_zero_iff (K : κ → ι → ℝ) {w : κ → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) {p : ι → ℝ}
    (hp : ∀ i, w i ≠ 0 → linearResponse K p i ≠ 0) :
    (∀ u : ι → ℝ, ∑ j, u j = 0 → u ≠ 0 →
        ∑ j, ∑ k, u j * u k * mixtureHessian K w p j k < 0) ↔
      (∀ u : ι → ℝ, ∑ j, u j = 0 → (∀ i, w i ≠ 0 → linearResponse K u i = 0) → u = 0) := by
  have heq : ∀ u : ι → ℝ,
      (∑ j, ∑ k, u j * u k * mixtureHessian K w p j k = 0) ↔
        (∀ i, w i ≠ 0 → linearResponse K u i = 0) := fun u ↦ by
    rw [sum_mul_mixtureHessian, neg_mul, neg_eq_zero, mul_eq_zero, inv_eq_zero,
      or_iff_right hw_sum.ne',
      Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hw_nn i) (sq_nonneg _)]
    refine ⟨fun h i hi ↦ ?_, fun h i _ ↦ ?_⟩
    · rcases mul_eq_zero.mp (h i (Finset.mem_univ i)) with hwi | hsq
      · exact False.elim (hi hwi)
      · exact (div_eq_zero_iff.mp (sq_eq_zero_iff.mp hsq)).resolve_right (hp i hi)
    · by_cases hi : w i = 0
      · simp [hi]
      · rw [h i hi, zero_div, sq, zero_mul, mul_zero]
  refine ⟨fun h u hu0 hlin ↦ by_contra fun hne ↦ (h u hu0 hne).ne ((heq u).mpr hlin),
    fun hinj u hu0 hne ↦ lt_of_le_of_ne (sum_mul_mixtureHessian_nonpos K hw_nn hw_sum.le p u) ?_⟩
  intro hzero; exact hne (hinj u hu0 ((heq u).mp hzero))

end MixtureProperties

/-! ### Euler identity, directional derivatives, concavity, and tangent inequality -/

section CalculusAndConcavity

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Euler homogeneity identity**: whenever `∑ i, w i ≠ 0` and active linear responses are
nonzero, `∑ j, p j * psiCoord K w p j = 1`. -/
theorem sum_mul_psiCoord_eq_one (K : κ → ι → ℝ) {w : κ → ℝ} (hw_sum : ∑ i, w i ≠ 0)
    {p : ι → ℝ} (hp : ∀ i, w i ≠ 0 → linearResponse K p i ≠ 0) :
    ∑ j, p j * psiCoord K w p j = 1 := by
  have hswap : (∑ j, p j * ∑ i, w i * (K i j / linearResponse K p i)) =
      ∑ i, w i * (linearResponse K p i / linearResponse K p i) := by
    calc
      (∑ j, p j * ∑ i, w i * (K i j / linearResponse K p i))
          = ∑ i, ∑ j, w i * ((p j * K i j) / linearResponse K p i) := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            ring
      _ = ∑ i, w i * (linearResponse K p i / linearResponse K p i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.mul_sum, ← Finset.sum_div, ← linearResponse_apply]
  calc
    (∑ j, p j * psiCoord K w p j)
        = (∑ i, w i)⁻¹ * ∑ j, p j * ∑ i, w i * (K i j / linearResponse K p i) := by
          simp only [psiCoord_apply]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    _ = (∑ i, w i)⁻¹ * ∑ i, w i * (linearResponse K p i / linearResponse K p i) := by rw [hswap]
    _ = (∑ i, w i)⁻¹ * ∑ i, w i := by
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hwi : w i = 0
          · simp [hwi]
          · rw [div_self (hp i hwi), mul_one]
    _ = 1 := inv_mul_cancel₀ hw_sum

/-- First directional derivative of `mixtureLogLik K w` along `p + t • u` at `t = 0`. -/
theorem hasDerivAt_mixtureLogLik_line (K : κ → ι → ℝ) (w : κ → ℝ) (p u : ι → ℝ)
    (hp : ∀ i, w i ≠ 0 → linearResponse K p i ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ mixtureLogLik K w (p + t • u))
      (∑ i, w i * (linearResponse K u i / linearResponse K p i)) 0 := by
  have hterm : ∀ i ∈ (Finset.univ : Finset κ),
      HasDerivAt (fun t : ℝ ↦ w i * Real.log (linearResponse K (p + t • u) i))
        (w i * (linearResponse K u i / linearResponse K p i)) 0 := fun i _ ↦ by
    by_cases hwi : w i = 0
    · simpa [hwi] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · have hlog := (hasDerivAt_linearResponse_line K p u i 0).log (by simpa using hp i hwi)
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hlog.const_mul (w i)
  simpa [mixtureLogLik_def] using HasDerivAt.fun_sum (u := Finset.univ) hterm

/-- Directional derivative identity relating `hasDerivAt_mixtureLogLik_line` to `psiCoord`. -/
theorem sum_mul_psiCoord_eq_dirDeriv (K : κ → ι → ℝ) (w : κ → ℝ) (p u : ι → ℝ)
    (hw_sum : ∑ i, w i ≠ 0) :
    (∑ i, w i) * ∑ j, u j * psiCoord K w p j =
      ∑ i, w i * (linearResponse K u i / linearResponse K p i) := by
  have hswap : (∑ j, u j * ∑ i, w i * (K i j / linearResponse K p i)) =
      ∑ i, w i * ((∑ j, u j * K i j) / linearResponse K p i) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  calc
    (∑ i, w i) * ∑ j, u j * psiCoord K w p j
        = (∑ i, w i) * ((∑ i, w i)⁻¹ *
            ∑ j, u j * ∑ i, w i * (K i j / linearResponse K p i)) := by
          simp only [psiCoord_apply]
          congr 1; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    _ = (∑ i, w i) * ((∑ i, w i)⁻¹ *
            ∑ i, w i * ((∑ j, u j * K i j) / linearResponse K p i)) := by rw [hswap]
    _ = ∑ i, w i * (linearResponse K u i / linearResponse K p i) := by
          rw [← mul_assoc, mul_inv_cancel₀ hw_sum, one_mul]; rfl

/-- Second directional derivative of `mixtureLogLik K w` along `p + t • u` at `t = 0`. -/
theorem hasDerivAt_weighted_sum_psiCoord_line (K : κ → ι → ℝ) (w : κ → ℝ) (p u : ι → ℝ)
    (hw_sum : ∑ i, w i ≠ 0) (hp : ∀ i, w i ≠ 0 → linearResponse K p i ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (∑ i, w i) * ∑ j, u j * psiCoord K w (p + t • u) j)
      ((∑ i, w i) * ∑ j, ∑ k, u j * u k * mixtureHessian K w p j k) 0 := by
  have hfun : (fun t : ℝ ↦ (∑ i, w i) * ∑ j, u j * psiCoord K w (p + t • u) j) =
      fun t : ℝ ↦ ∑ i, w i * (linearResponse K u i / linearResponse K (p + t • u) i) := by
    ext t; exact sum_mul_psiCoord_eq_dirDeriv K w (p + t • u) u hw_sum
  have hrhs : (∑ i, w i) * ∑ j, ∑ k, u j * u k * mixtureHessian K w p j k =
      ∑ i, -(w i * (linearResponse K u i / linearResponse K p i) ^ 2) := by
    rw [sum_mul_mixtureHessian, neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ hw_sum,
      one_mul, Finset.sum_neg_distrib]
  rw [hfun, hrhs]
  refine HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ ?_
  by_cases hwi : w i = 0
  · simpa [hwi] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · have hinv := (hasDerivAt_linearResponse_line K p u i 0).inv (by simpa using hp i hwi)
    refine ((hinv.const_mul (linearResponse K u i)).const_mul (w i)).congr_deriv ?_
    simp only [zero_smul, add_zero]; ring

/-- **Global concavity** of `mixtureLogLik K w` on the convex active positive-response domain. -/
theorem concaveOn_mixtureLogLik (K : κ → ι → ℝ) {w : κ → ℝ} (hw_nn : ∀ i, 0 ≤ w i) :
    ConcaveOn ℝ {p : ι → ℝ | ∀ i, w i ≠ 0 → 0 < linearResponse K p i} (mixtureLogLik K w) := by
  refine ⟨convex_activePosResponse K w, fun p hp q hq a b ha hb hab ↦ ?_⟩
  simp only [mixtureLogLik_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hwi : w i = 0
  · simp [hwi]
  · have hlog := (StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi).2
      (hp i hwi) (hq i hwi) ha hb hab
    rw [linearResponse_add, linearResponse_smul, linearResponse_smul]
    simp only [smul_eq_mul] at hlog ⊢
    nlinarith [hw_nn i]

/-- **Gradient tangent upper bound** for `mixtureLogLik K w`. -/
theorem mixtureLogLik_sub_le_weighted_sum (K : κ → ι → ℝ) {w : κ → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i ≠ 0) {p q : ι → ℝ} (hp : ∀ i, w i ≠ 0 → 0 < linearResponse K p i)
    (hq : ∀ i, w i ≠ 0 → 0 < linearResponse K q i) :
    mixtureLogLik K w q - mixtureLogLik K w p ≤
      (∑ i, w i) * ∑ j, (q j - p j) * psiCoord K w p j := by
  rw [show (∑ j, (q j - p j) * psiCoord K w p j) = ∑ j, (q - p) j * psiCoord K w p j from rfl,
    sum_mul_psiCoord_eq_dirDeriv K w p (q - p) hw_sum,
    mixtureLogLik_def, mixtureLogLik_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hwi : w i = 0
  · simp [hwi]
  · have hpi := hp i hwi; have hqi := hq i hwi
    have hlog := Real.log_le_sub_one_of_pos (div_pos hqi hpi)
    rw [Real.log_div hqi.ne' hpi.ne'] at hlog
    rw [← mul_sub, linearResponse_sub]
    refine mul_le_mul_of_nonneg_left (hlog.trans_eq ?_) (hw_nn i)
    field_simp [hpi.ne']

/-- **Equality in the gradient tangent inequality** iff `linearResponse K q i =
linearResponse K p i` for every observation `i` with `w i ≠ 0`. -/
theorem mixtureLogLik_sub_eq_weighted_sum_iff (K : κ → ι → ℝ) {w : κ → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i ≠ 0) {p q : ι → ℝ}
    (hp : ∀ i, w i ≠ 0 → 0 < linearResponse K p i)
    (hq : ∀ i, w i ≠ 0 → 0 < linearResponse K q i) :
    (mixtureLogLik K w q - mixtureLogLik K w p =
        (∑ i, w i) * ∑ j, (q j - p j) * psiCoord K w p j) ↔
      (∀ i, w i ≠ 0 → linearResponse K q i = linearResponse K p i) := by
  rw [show (∑ j, (q j - p j) * psiCoord K w p j) = ∑ j, (q - p) j * psiCoord K w p j from rfl,
    sum_mul_psiCoord_eq_dirDeriv K w p (q - p) hw_sum,
    mixtureLogLik_def, mixtureLogLik_def, ← Finset.sum_sub_distrib]
  have hle : ∀ i ∈ (Finset.univ : Finset κ),
      0 ≤ w i * (linearResponse K (q - p) i / linearResponse K p i) -
        (w i * Real.log (linearResponse K q i) - w i * Real.log (linearResponse K p i)) :=
      fun i _ ↦ by
    by_cases hwi : w i = 0
    · simp [hwi]
    · have hpi := hp i hwi; have hqi := hq i hwi
      have hlog := Real.log_le_sub_one_of_pos (div_pos hqi hpi)
      have hsub : w i * (linearResponse K (q - p) i / linearResponse K p i) -
          (w i * Real.log (linearResponse K q i) - w i * Real.log (linearResponse K p i)) =
          w i * ((linearResponse K q i / linearResponse K p i - 1) -
            Real.log (linearResponse K q i / linearResponse K p i)) := by
        rw [linearResponse_sub, Real.log_div hqi.ne' hpi.ne']; field_simp [hpi.ne']
      rw [hsub]; exact mul_nonneg (hw_nn i) (sub_nonneg.mpr hlog)
  calc
    (∑ i, (w i * Real.log (linearResponse K q i) - w i * Real.log (linearResponse K p i)) =
        ∑ i, w i * (linearResponse K (q - p) i / linearResponse K p i))
        ↔ ∑ i, (w i * (linearResponse K (q - p) i / linearResponse K p i) -
            (w i * Real.log (linearResponse K q i) - w i * Real.log (linearResponse K p i))) =
            0 := by rw [eq_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    _ ↔ ∀ i ∈ (Finset.univ : Finset κ),
          w i * (linearResponse K (q - p) i / linearResponse K p i) -
            (w i * Real.log (linearResponse K q i) - w i * Real.log (linearResponse K p i)) =
            0 := Finset.sum_eq_zero_iff_of_nonneg hle
    _ ↔ ∀ i, w i ≠ 0 → linearResponse K q i = linearResponse K p i := by
          refine ⟨fun h i hwi ↦ ?_, fun h i _ ↦ ?_⟩
          · have hpi := hp i hwi; have hqi := hq i hwi
            have hsub : w i * ((linearResponse K q i / linearResponse K p i - 1) -
                Real.log (linearResponse K q i / linearResponse K p i)) = 0 := by
              rw [← h i (Finset.mem_univ i), linearResponse_sub, Real.log_div hqi.ne' hpi.ne']
              field_simp [hpi.ne']
            rcases mul_eq_zero.mp hsub with hzero | hlog_eq
            · exact False.elim (hwi hzero)
            · by_contra hne
              have hrne : linearResponse K q i / linearResponse K p i ≠ 1 := fun h1 ↦
                hne ((div_eq_one_iff_eq hpi.ne').mp h1)
              have hlogne : Real.log (linearResponse K q i / linearResponse K p i) ≠ 0 := by
                intro h0
                rcases Real.log_eq_zero.mp h0 with h | h | h
                · exact (div_pos hqi hpi).ne' h
                · exact hrne h
                · linarith [div_pos hqi hpi]
              have hexp := Real.add_one_lt_exp hlogne
              rw [Real.exp_log (div_pos hqi hpi)] at hexp
              linarith [sub_eq_zero.mp hlog_eq]
          · by_cases hwi : w i = 0
            · simp [hwi]
            · rw [linearResponse_sub, h i hwi, sub_self, zero_div, mul_zero, sub_self, sub_zero]

/-- **Strict concavity** of `mixtureLogLik K w` on active-positive probability distributions
under weighted injectivity of `linearResponse K` on `{u | ∑ j, u j = 0}`. -/
theorem strictConcaveOn_mixtureLogLik_of_injective (K : κ → ι → ℝ) {w : κ → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i)
    (hinj : ∀ u : ι → ℝ, ∑ j, u j = 0 → (∀ i, w i ≠ 0 → linearResponse K u i = 0) → u = 0) :
    StrictConcaveOn ℝ
      {p : ι → ℝ | IsProbDist p ∧ ∀ i, w i ≠ 0 → 0 < linearResponse K p i}
      (mixtureLogLik K w) := by
  refine ⟨convex_isProbDist.inter (convex_activePosResponse K w),
    fun p hp q hq hpq a b ha hb hab ↦ ?_⟩
  refine lt_of_le_of_ne ((concaveOn_mixtureLogLik K hw_nn).2 hp.2 hq.2 ha.le hb.le hab)
    fun heq ↦ hpq ?_
  let r : ι → ℝ := a • p + b • q
  have hsum_r : ∑ i, w i * (Real.log (linearResponse K r i) -
      (a * Real.log (linearResponse K p i) + b * Real.log (linearResponse K q i))) = 0 := by
    have hdiff : ∑ i, (w i * Real.log (linearResponse K r i) -
        (a * (w i * Real.log (linearResponse K p i)) +
          b * (w i * Real.log (linearResponse K q i)))) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact sub_eq_zero.mpr heq.symm
    rw [← hdiff]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hr_eq : ∀ i, linearResponse K r i = a * linearResponse K p i + b * linearResponse K q i :=
    fun i ↦ by simp only [r, linearResponse_add, linearResponse_smul]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset κ), 0 ≤ w i * (Real.log (linearResponse K r i) -
      (a * Real.log (linearResponse K p i) + b * Real.log (linearResponse K q i))) :=
      fun i _ ↦ by
    by_cases hwi : w i = 0
    · simp [hwi]
    · have hlog := (StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi).2
        (hp.2 i hwi) (hq.2 i hwi) ha.le hb.le hab
      simp only [smul_eq_mul] at hlog
      rw [hr_eq i]
      exact mul_nonneg (hw_nn i) (sub_nonneg.mpr hlog)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_r
  have hlin : ∀ i, w i ≠ 0 → linearResponse K (p - q) i = 0 := fun i hwi ↦ by
    rcases mul_eq_zero.mp (hzero i (Finset.mem_univ i)) with hwi0 | _
    · exact False.elim (hwi hwi0)
    · have hstrict : linearResponse K p i = linearResponse K q i := by
        by_contra hne
        have hlt := strictConcaveOn_log_Ioi.2 (hp.2 i hwi) (hq.2 i hwi) hne ha hb hab
        simp only [smul_eq_mul] at hlt
        rw [← hr_eq i] at hlt
        linarith
      rw [linearResponse_sub, sub_eq_zero]; exact hstrict
  have hu0 : ∑ j, (p - q) j = 0 := by
    simp [Finset.sum_sub_distrib, hp.1.sum_eq_one, hq.1.sum_eq_one]
  exact sub_eq_zero.mp (hinj (p - q) hu0 hlin)

end CalculusAndConcavity

/-! ### Full KKT characterization, level-set compactness, existence, and uniqueness -/

section KKTAndUniqueness

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Full KKT characterization theorem (`List.TFAE`)** between active-positive maximality,
simplex variational inequality, `IsMixtureKKT K w p`, and dual bound `∀ j, psiCoord K w p j ≤ 1`. -/
theorem isMixtureKKT_tfae (K : κ → ι → ℝ) {w : κ → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : 0 < ∑ i, w i) {p : ι → ℝ} (hp : IsProbDist p)
    (hpos : ∀ i, w i ≠ 0 → 0 < linearResponse K p i) :
    List.TFAE
      [ ∀ q : ι → ℝ, IsProbDist q → (∀ i, w i ≠ 0 → 0 < linearResponse K q i) →
          mixtureLogLik K w q ≤ mixtureLogLik K w p
      , ∀ q : ι → ℝ, IsProbDist q → ∑ j, (q j - p j) * psiCoord K w p j ≤ 0
      , IsMixtureKKT K w p
      , ∀ j : ι, psiCoord K w p j ≤ 1 ] := by
  classical
  have hpos_ne : ∀ i, w i ≠ 0 → linearResponse K p i ≠ 0 := fun i hi ↦ (hpos i hi).ne'
  have heuler : ∑ j, p j * psiCoord K w p j = 1 :=
    sum_mul_psiCoord_eq_one K hw_sum.ne' hpos_ne
  tfae_have 1 → 4 := fun hmax j₀ ↦ by
    let q : ι → ℝ := Pi.single j₀ 1
    have hq : IsProbDist q := isProbDist_pi_single j₀
    have htend := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp
      (hasDerivAt_mixtureLogLik_line K w p (q - p) hpos_ne).hasDerivWithinAt
    have hcont : ∀ i, Continuous (fun t : ℝ ↦ linearResponse K (p + t • (q - p)) i) := fun i ↦
      (continuous_linearResponse K i).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have hpos_all : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ∀ i, w i ≠ 0 → 0 < linearResponse K (p + t • (q - p)) i := by
      rw [eventually_all]
      intro i
      by_cases hwi : w i = 0
      · exact Eventually.of_forall fun _ h ↦ False.elim (h hwi)
      · have hlt := ((hcont i).continuousAt.tendsto.mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually
          (Ioi_mem_nhds (by rw [zero_smul, add_zero]; exact hpos i hwi))
        filter_upwards [hlt] with t ht _; exact ht
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        slope (fun s ↦ mixtureLogLik K w (p + s • (q - p))) 0 t ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hpos_all] with t ht ht_pos
      have hmem : IsProbDist (p + t • (q - p)) := by
        have hconv_eq : p + t • (q - p) = (1 - t) • p + t • q := by
          ext j; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
        rw [hconv_eq]
        exact convex_isProbDist hp hq (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      rw [slope_def_field, zero_smul, add_zero, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax _ hmem ht_pos)) ht.1.le
    have hslope_le : ∑ i, w i * (linearResponse K (q - p) i / linearResponse K p i) ≤ 0 :=
      le_of_tendsto htend hev
    rw [← sum_mul_psiCoord_eq_dirDeriv K w p (q - p) hw_sum.ne'] at hslope_le
    have hpsi_le : ∑ j, (q j - p j) * psiCoord K w p j ≤ 0 := by
      by_contra! hpos_psi
      have hpos_psi' : 0 < ∑ j, (q - p) j * psiCoord K w p j := hpos_psi
      linarith [mul_pos hw_sum hpos_psi']
    have hcalc : (∑ j, (q j - p j) * psiCoord K w p j) = psiCoord K w p j₀ - 1 := by
      simp only [sub_mul, Finset.sum_sub_distrib, q, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, heuler]
    linarith
  tfae_have 4 → 3 := fun hbound ↦ by
    refine ⟨hp, hbound, fun j₀ hj₀ ↦ ?_⟩
    by_contra hne
    have hpos_sum : 0 < ∑ j, p j * (1 - psiCoord K w p j) :=
      Finset.sum_pos' (fun j _ ↦ mul_nonneg (hp.nonneg j) (sub_nonneg.mpr (hbound j)))
        ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (sub_pos.mpr (lt_of_le_of_ne (hbound j₀) hne))⟩
    have hzero : (∑ j, p j * (1 - psiCoord K w p j)) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hp.sum_eq_one, heuler, sub_self]
    linarith
  tfae_have 3 → 2 := fun hkkt q hq ↦ by
    calc
      (∑ j, (q j - p j) * psiCoord K w p j)
          = (∑ j, q j * psiCoord K w p j) - ∑ j, p j * psiCoord K w p j := by
            simp only [sub_mul, Finset.sum_sub_distrib]
      _ ≤ (∑ j, q j * 1) - 1 := by
            gcongr with j
            · exact hq.nonneg j
            · exact hkkt.2.1 j
            · exact heuler.ge
      _ = 0 := by simp [hq.sum_eq_one]
  tfae_have 2 → 1 := fun hvi q hq hq_pos ↦ by
    have htan := mixtureLogLik_sub_le_weighted_sum K hw_nn hw_sum.ne' hpos hq_pos
    have hnonpos : (∑ i, w i) * ∑ j, (q j - p j) * psiCoord K w p j ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hw_sum.le (hvi q hq)
    linarith
  tfae_finish

/-- Whole-simplex KKT characterization when every probability distribution induces strictly positive
linear responses on all nonzero-weight observations. -/
theorem isMaxOn_simplex_iff_isMixtureKKT (K : κ → ι → ℝ) {w : κ → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : 0 < ∑ i, w i)
    (hall_pos : ∀ q : ι → ℝ, IsProbDist q → ∀ i, w i ≠ 0 → 0 < linearResponse K q i)
    {p : ι → ℝ} (hp : IsProbDist p) :
    IsMaxOn (mixtureLogLik K w) {q : ι → ℝ | IsProbDist q} p ↔ IsMixtureKKT K w p := by
  have h13 := (isMixtureKKT_tfae K hw_nn hw_sum hp (hall_pos p hp)).out 1 3
  refine ⟨fun hmax ↦ h13.mp fun q hq _ ↦ hmax hq, fun hkkt q hq ↦ ?_⟩
  exact h13.mpr hkkt q hq (hall_pos q hq)

private lemma linearResponse_pos_of_ascentLevelSet (K : κ → ι → ℝ) {w : κ → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hK_nn : ∀ i j, 0 ≤ K i j) (p₀ : ι → ℝ) :
    ∃ ε : κ → ℝ, (∀ i, 0 < ε i) ∧
      ∀ p ∈ ascentLevelSet K w p₀, ∀ i, w i ≠ 0 → ε i ≤ linearResponse K p i := by
  classical
  let B : ℝ := 1 + ∑ i : κ, ∑ j : ι, K i j
  have hbound : ∀ p : ι → ℝ, IsProbDist p → ∀ i : κ, linearResponse K p i ≤ B := fun p hp i ↦ by
    have h1 := linearResponse_le_sum hp (hK_nn i)
    have h2 : ∑ j, K i j ≤ ∑ i', ∑ j, K i' j :=
      Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ hK_nn i' j) (Finset.mem_univ i)
    linarith
  let M : κ → ℝ := fun i₀ ↦
    (mixtureLogLik K w p₀ - ∑ i ∈ Finset.univ.erase i₀, w i * Real.log B) / w i₀
  refine ⟨fun i ↦ Real.exp (M i), fun i ↦ Real.exp_pos (M i), fun p hp i₀ hi₀ ↦ ?_⟩
  have hwi₀ : 0 < w i₀ := lt_of_le_of_ne (hw_nn i₀) (Ne.symm hi₀)
  have hp_mem := mem_ascentLevelSet_iff.mp hp
  have hsplit : mixtureLogLik K w p = w i₀ * Real.log (linearResponse K p i₀) +
      ∑ i ∈ Finset.univ.erase i₀, w i * Real.log (linearResponse K p i) := by
    rw [mixtureLogLik_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  have htail : (∑ i ∈ Finset.univ.erase i₀, w i * Real.log (linearResponse K p i)) ≤
      ∑ i ∈ Finset.univ.erase i₀, w i * Real.log B := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hwi : w i = 0
    · simp [hwi]
    · exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (hp_mem.2.1 i hwi) (hbound p hp_mem.1 i)) (hw_nn i)
  have hlog_ge : M i₀ ≤ Real.log (linearResponse K p i₀) := by
    rw [div_le_iff₀ hwi₀]; linarith [hp_mem.2.2]
  exact (Real.exp_le_exp.mpr hlog_ge).trans_eq (Real.exp_log (hp_mem.2.1 i₀ hi₀))

/-- **Compactness of likelihood upper-level sets** `ascentLevelSet K w p₀`. -/
theorem isCompact_ascentLevelSet (K : κ → ι → ℝ) {w : κ → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hK_nn : ∀ i j, 0 ≤ K i j) (p₀ : ι → ℝ) : IsCompact (ascentLevelSet K w p₀) := by
  obtain ⟨ε, hε_pos, hε_le⟩ := linearResponse_pos_of_ascentLevelSet K hw_nn hK_nn p₀
  let Bnd : Set (ι → ℝ) := {p : ι → ℝ | ∀ i, w i ≠ 0 → ε i ≤ linearResponse K p i}
  have hBnd_closed : IsClosed Bnd := by
    have heq : Bnd = ⋂ i : κ, {p : ι → ℝ | w i ≠ 0 → ε i ≤ linearResponse K p i} := by
      ext p; simp [Bnd]
    rw [heq]
    refine isClosed_iInter fun i ↦ ?_
    by_cases hwi : w i = 0
    · simp [hwi]
    · simpa [hwi] using isClosed_le continuous_const (continuous_linearResponse K i)
  let S₁ : Set (ι → ℝ) := {p : ι → ℝ | IsProbDist p ∧ p ∈ Bnd}
  have hS₁_closed : IsClosed S₁ := isClosed_isProbDist.inter hBnd_closed
  have hS₁_compact : IsCompact S₁ :=
    isCompact_isProbDist.of_isClosed_subset hS₁_closed fun _ hp ↦ hp.1
  have hL_cont : ContinuousOn (mixtureLogLik K w) S₁ :=
    (continuousOn_mixtureLogLik K w).mono fun p hp i hi ↦
      (lt_of_lt_of_le (hε_pos i) (hp.2 i hi)).ne'
  have hsub_closed : IsClosed {p : ι → ℝ | p ∈ S₁ ∧ mixtureLogLik K w p₀ ≤ mixtureLogLik K w p} :=
    hL_cont.preimage_isClosed_of_isClosed hS₁_compact.isClosed isClosed_Ici
  have heq_set : ascentLevelSet K w p₀ =
      {p : ι → ℝ | p ∈ S₁ ∧ mixtureLogLik K w p₀ ≤ mixtureLogLik K w p} := by
    ext p
    simp only [mem_ascentLevelSet_iff, Set.mem_ofPred_eq, S₁, Bnd]
    refine ⟨fun ⟨hp, hpos, hle⟩ ↦ ⟨⟨hp, hε_le p ⟨hp, hpos, hle⟩⟩, hle⟩,
      fun ⟨⟨hp, hle_eps⟩, hle⟩ ↦ ⟨hp, fun i hi ↦ lt_of_lt_of_le (hε_pos i) (hle_eps i hi), hle⟩⟩
  rw [heq_set]
  exact hS₁_compact.of_isClosed_subset hsub_closed fun _ hp ↦ hp.1

/-- **Existence of KKT global maximizer** in `ascentLevelSet K w p₀`. -/
theorem exists_isMixtureKKT_and_isMaxOn (K : κ → ι → ℝ) {w : κ → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : 0 < ∑ i, w i) (hK_nn : ∀ i j, 0 ≤ K i j) {p₀ : ι → ℝ} (hp₀ : IsProbDist p₀)
    (hp₀_pos : ∀ i, w i ≠ 0 → 0 < linearResponse K p₀ i) :
    ∃ p : ι → ℝ, IsMixtureKKT K w p ∧ (∀ i, w i ≠ 0 → 0 < linearResponse K p i) ∧
      mixtureLogLik K w p₀ ≤ mixtureLogLik K w p ∧
      ∀ q : ι → ℝ, IsProbDist q → (∀ i, w i ≠ 0 → 0 < linearResponse K q i) →
        mixtureLogLik K w q ≤ mixtureLogLik K w p := by
  have hcomp := isCompact_ascentLevelSet K hw_nn hK_nn p₀
  have hcont : ContinuousOn (mixtureLogLik K w) (ascentLevelSet K w p₀) :=
    (continuousOn_mixtureLogLik K w).mono fun p hp i hi ↦ (hp.2.1 i hi).ne'
  obtain ⟨p, hp_mem, hp_max⟩ := hcomp.exists_isMaxOn ⟨p₀, hp₀, hp₀_pos, le_rfl⟩ hcont
  have hp_max_all : ∀ q : ι → ℝ, IsProbDist q → (∀ i, w i ≠ 0 → 0 < linearResponse K q i) →
      mixtureLogLik K w q ≤ mixtureLogLik K w p := fun q hq hq_pos ↦ by
    by_cases hle : mixtureLogLik K w p₀ ≤ mixtureLogLik K w q
    · exact hp_max ⟨hq, hq_pos, hle⟩
    · exact (not_le.mp hle).le.trans hp_mem.2.2
  have h13 := (isMixtureKKT_tfae K hw_nn hw_sum hp_mem.1 hp_mem.2.1).out 1 3
  exact ⟨p, h13.mp hp_max_all, hp_mem.2.1, hp_mem.2.2, hp_max_all⟩

/-- **Uniqueness of KKT point under weighted injectivity** of `linearResponse K` on
`{u | ∑ j, u j = 0}`. -/
theorem eq_of_isMixtureKKT_of_injective (K : κ → ι → ℝ) {w : κ → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : 0 < ∑ i, w i)
    (hinj : ∀ u : ι → ℝ, ∑ j, u j = 0 → (∀ i, w i ≠ 0 → linearResponse K u i = 0) → u = 0)
    {p₁ p₂ : ι → ℝ} (hkkt₁ : IsMixtureKKT K w p₁) (hkkt₂ : IsMixtureKKT K w p₂)
    (hpos₁ : ∀ i, w i ≠ 0 → 0 < linearResponse K p₁ i)
    (hpos₂ : ∀ i, w i ≠ 0 → 0 < linearResponse K p₂ i) : p₁ = p₂ := by
  have ht₁ := isMixtureKKT_tfae K hw_nn hw_sum hkkt₁.1 hpos₁
  have ht₂ := isMixtureKKT_tfae K hw_nn hw_sum hkkt₂.1 hpos₂
  have h32 : IsMixtureKKT K w p₁ ↔ ∀ q : ι → ℝ, IsProbDist q →
      ∑ j, (q j - p₁ j) * psiCoord K w p₁ j ≤ 0 := ht₁.out 3 2
  have h31₂ : IsMixtureKKT K w p₂ ↔ ∀ q : ι → ℝ, IsProbDist q →
      (∀ i, w i ≠ 0 → 0 < linearResponse K q i) →
      mixtureLogLik K w q ≤ mixtureLogLik K w p₂ := ht₂.out 3 1
  have hvi₁ := h32.mp hkkt₁ p₂ hkkt₂.1
  have hmax₂ := h31₂.mp hkkt₂ p₁ hkkt₁.1 hpos₁
  have htan := mixtureLogLik_sub_le_weighted_sum K hw_nn hw_sum.ne' hpos₁ hpos₂
  have hnonpos : (∑ i, w i) * ∑ j, (p₂ j - p₁ j) * psiCoord K w p₁ j ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hw_sum.le hvi₁
  have hdiff_nn : 0 ≤ mixtureLogLik K w p₂ - mixtureLogLik K w p₁ := sub_nonneg.mpr hmax₂
  have hlin_eq := (mixtureLogLik_sub_eq_weighted_sum_iff K hw_nn hw_sum.ne' hpos₁ hpos₂).mp
    (le_antisymm htan (hnonpos.trans hdiff_nn))
  have hlin : ∀ i, w i ≠ 0 → linearResponse K (p₂ - p₁) i = 0 := fun i hi ↦ by
    rw [linearResponse_sub, sub_eq_zero]; exact hlin_eq i hi
  have hu0 : ∑ j, (p₂ - p₁) j = 0 := by
    simp [Finset.sum_sub_distrib, hkkt₂.1.sum_eq_one, hkkt₁.1.sum_eq_one]
  exact (sub_eq_zero.mp (hinj (p₂ - p₁) hu0 hlin)).symm

/-- **Uniqueness of KKT point under negative definiteness of `mixtureHessian K w p₁`** on
`{u | ∑ j, u j = 0}`. -/
theorem eq_of_isMixtureKKT_of_hessian_negDef (K : κ → ι → ℝ) {w : κ → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : 0 < ∑ i, w i) {p₁ p₂ : ι → ℝ} (hkkt₁ : IsMixtureKKT K w p₁)
    (hkkt₂ : IsMixtureKKT K w p₂) (hpos₁ : ∀ i, w i ≠ 0 → 0 < linearResponse K p₁ i)
    (hpos₂ : ∀ i, w i ≠ 0 → 0 < linearResponse K p₂ i)
    (hneg : ∀ u : ι → ℝ, ∑ j, u j = 0 → u ≠ 0 →
      ∑ j, ∑ k, u j * u k * mixtureHessian K w p₁ j k < 0) : p₁ = p₂ :=
  eq_of_isMixtureKKT_of_injective K hw_nn hw_sum
    ((sum_mul_mixtureHessian_lt_zero_iff K hw_nn hw_sum fun i hi ↦ (hpos₁ i hi).ne').mp hneg)
    hkkt₁ hkkt₂ hpos₁ hpos₂

/-- **Existence and uniqueness of the active-positive KKT maximizer**. -/
theorem existsUnique_isMixtureKKT_of_injective (K : κ → ι → ℝ) {w : κ → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : 0 < ∑ i, w i) (hK_nn : ∀ i j, 0 ≤ K i j)
    (hinj : ∀ u : ι → ℝ, ∑ j, u j = 0 → (∀ i, w i ≠ 0 → linearResponse K u i = 0) → u = 0)
    {p₀ : ι → ℝ} (hp₀ : IsProbDist p₀) (hp₀_pos : ∀ i, w i ≠ 0 → 0 < linearResponse K p₀ i) :
    ∃! p : ι → ℝ, IsMixtureKKT K w p ∧ (∀ i, w i ≠ 0 → 0 < linearResponse K p i) := by
  obtain ⟨p, hkkt, hpos, _, _⟩ := exists_isMixtureKKT_and_isMaxOn K hw_nn hw_sum hK_nn hp₀ hp₀_pos
  exact ⟨p, ⟨hkkt, hpos⟩, fun q ⟨hkkt_q, hpos_q⟩ ↦
    (eq_of_isMixtureKKT_of_injective K hw_nn hw_sum hinj hkkt hkkt_q hpos hpos_q).symm⟩

end KKTAndUniqueness

/-! ### Nontrivial binary mixture KKT witnesses on `Fin 2` -/

section Witnesses

/-- Symmetric diagonally dominant $2 \times 2$ mixture kernel $K(i, j) = 2$ if $i = j$ else $1$. -/
def diagMixKernel (i j : Fin 2) : ℝ := if i = j then 2 else 1

/-- Definitional unfolding of `diagMixKernel`. -/
theorem diagMixKernel_def (i j : Fin 2) :
    diagMixKernel i j = if i = j then 2 else 1 := by rfl

/-- Pointwise evaluation of `diagMixKernel`. -/
@[grind =]
lemma diagMixKernel_apply (i j : Fin 2) :
    diagMixKernel i j = if i = j then 2 else 1 := by rfl

/-- Positive KKT witness on `Fin 2`: `binaryPrior (1 / 2)` satisfies `IsMixtureKKT` for
`diagMixKernel` with unit weights `1`. -/
theorem isMixtureKKT_diagMixKernel_half :
    IsMixtureKKT diagMixKernel (1 : Fin 2 → ℝ) (binaryPrior (1 / 2)) := by
  rw [isMixtureKKT_iff]
  refine ⟨isProbDist_binaryPrior (by norm_num) (by norm_num), fun j ↦ ?_, fun j _ ↦ ?_⟩ <;>
  · fin_cases j <;>
    · simp only [psiCoord_apply, linearResponse_apply, Fin.sum_univ_two, Pi.one_apply,
        diagMixKernel_apply, binaryPrior_zero, binaryPrior_one]
      norm_num

/-- Negative KKT witness on `Fin 2`: `binaryPrior (1 / 3)` is a probability distribution on
`Fin 2` that fails `IsMixtureKKT diagMixKernel 1`. -/
theorem not_isMixtureKKT_diagMixKernel_third :
    ¬ IsMixtureKKT diagMixKernel (1 : Fin 2 → ℝ) (binaryPrior (1 / 3)) := by
  intro hkkt
  have h0 := hkkt.2.2 0 (by simp [binaryPrior_zero])
  simp only [psiCoord_apply, linearResponse_apply, Fin.sum_univ_two, Pi.one_apply,
    diagMixKernel_apply, binaryPrior_zero, binaryPrior_one] at h0
  norm_num at h0

/-- Nontrivial positive KKT witness on finite nontrivial types. -/
theorem exists_nontrivial_isMixtureKKT :
    ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (_ : Nontrivial ι)
      (K : κ → ι → ℝ) (w : κ → ℝ) (p : ι → ℝ),
      (∀ i, 0 ≤ w i) ∧ (0 < ∑ i, w i) ∧ (∀ i j, 0 ≤ K i j) ∧ IsMixtureKKT K w p := by
  refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance,
    diagMixKernel, 1, binaryPrior (1 / 2), fun _ ↦ zero_le_one, by simp, fun i j ↦ ?_,
    isMixtureKKT_diagMixKernel_half⟩
  by_cases hij : i = j <;> simp [diagMixKernel_apply, hij]

/-- Nontrivial negative KKT witness on finite nontrivial types. -/
theorem exists_nontrivial_not_isMixtureKKT :
    ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (_ : Nontrivial ι)
      (K : κ → ι → ℝ) (w : κ → ℝ) (p : ι → ℝ),
      (∀ i, 0 ≤ w i) ∧ (0 < ∑ i, w i) ∧ (∀ i j, 0 ≤ K i j) ∧ IsProbDist p ∧
        ¬ IsMixtureKKT K w p := by
  refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance,
    diagMixKernel, 1, binaryPrior (1 / 3), fun _ ↦ zero_le_one, by simp, fun i j ↦ ?_,
    isProbDist_binaryPrior (by norm_num) (by norm_num), not_isMixtureKKT_diagMixKernel_third⟩
  by_cases hij : i = j <;> simp [diagMixKernel_apply, hij]

end Witnesses

end PaperLib.Optimization.SimplexMixture
