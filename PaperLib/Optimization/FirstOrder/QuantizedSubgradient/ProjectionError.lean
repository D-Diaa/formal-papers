module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import PaperLib.Optimization.FirstOrder.StrongSmooth

/-!
# Metric Projection Residuals, Quantized Consensus Steps, and Perturbed Contractions

Projection-error calculus for error-compensated quantized projected consensus-subgradient methods
over doubly stochastic networks, Doan–Maguluri–Romberg projection-residual bounds, Nesterov
co-coercive stationary gradient contraction, and affine geometric recursions, proved under
standard Lean axioms:

1. **Metric projection residual** (`PaperLib.Optimization.projResidual`): additive splitting
   `metricProj Ω h + projResidual Ω h = h`, fixed-point characterization on `Ω`, Pythagorean
   distance minimality `‖projResidual Ω h‖ ≤ ‖h - y‖` for `y ∈ Ω`, and non-expansive perturbation
   stability `‖projResidual Ω (h + e)‖ ≤ ‖projResidual Ω h‖ + ‖e‖`.
2. **Network mean and quantized consensus-subgradient steps**
   (`PaperLib.Optimization.networkMean`, `PaperLib.Optimization.quantizedConsensusPreStep`,
   `PaperLib.Optimization.quantizedProjSubgradStep`): equivalence between error-compensated
   consensus and direct neighbor-quantized updates, `PiLp 2` Kronecker representation via
   `Matrix.kronIdMap`, and exact cancellation of quantization errors in the doubly stochastic
   network mean.
3. **Doan–Maguluri–Romberg projection-residual bounds**: convex-hull invariance under row/doubly
   stochastic mixing, pointwise residual bound, squared network residual bound with constants `8`
   and `2`, and sharp (`2`, `1`) as well as relaxed (`√8`, `√2` and squared `8`, `2`) bounds on
   the mean projection residual.
4. **Perturbed gradient contractions and affine geometric recursions**: three-term squared norm
   inequalities, stationary Nesterov co-coercive gradient-step contraction on arbitrary real inner
   product spaces, finite-horizon and infinite-horizon `C / (1 - ρ)` affine geometric recursions,
   sub-additive square-root envelope bounds, and linear divergence at the boundary rate `ρ = 1`.

## Main definitions

* `PaperLib.Optimization.projResidual`: metric projection residual `h - metricProj Ω h`.
* `PaperLib.Optimization.networkMean`: uniform network mean `(Fintype.card ι : ℝ)⁻¹ • ∑ i, x i`.
* `PaperLib.Optimization.quantizedConsensusPreStep`: error-compensated quantized
  consensus-subgradient pre-projection update at each agent.
* `PaperLib.Optimization.quantizedProjSubgradStep`: metric projection of the pre-step onto `Ω`.

## Main results

* `PaperLib.Optimization.metricProj_add_projResidual`,
  `PaperLib.Optimization.sub_projResidual_eq_metricProj`,
  `PaperLib.Optimization.projResidual_eq_zero_of_mem`,
  `PaperLib.Optimization.norm_projResidual_le_norm_sub`,
  `PaperLib.Optimization.norm_projResidual_add_le`: projection residual identities and bounds.
* `PaperLib.Optimization.norm_networkMean_le`,
  `PaperLib.Optimization.quantizedConsensusPreStep_eq_direct`,
  `PaperLib.Optimization.toLp_quantizedConsensusPreStep_eq_kronIdMap`,
  `PaperLib.Optimization.sum_quantizedConsensusPreStep_eq`,
  `PaperLib.Optimization.networkMean_quantizedConsensusPreStep`,
  `PaperLib.Optimization.networkMean_quantizedProjSubgradStep`: quantized consensus-step
  identities and doubly stochastic network-mean cancellation.
* `PaperLib.Optimization.sum_smul_mem_of_mem_doublyStochastic`,
  `PaperLib.Optimization.norm_projResidual_quantizedConsensusPreStep_le`,
  `PaperLib.Optimization.sum_norm_projResidual_quantizedConsensusPreStep_sq_le`,
  `PaperLib.Optimization.norm_networkMean_projResidual_le`,
  `PaperLib.Optimization.norm_networkMean_projResidual_le_sqrt`,
  `PaperLib.Optimization.norm_networkMean_projResidual_sq_le`: Doan–Maguluri–Romberg
  pointwise, aggregate, and network-mean projection-residual bounds.
* `PaperLib.Optimization.norm_add_sub_sq_le_three`,
  `PaperLib.Optimization.norm_sub_sub_sq_le_three`,
  `PaperLib.Optimization.norm_sub_smul_grad_sq_le_nesterov`,
  `PaperLib.Optimization.norm_sub_smul_grad_sq_le_of_le_two_div`,
  `PaperLib.Optimization.affine_contraction_iter_le_sum`,
  `PaperLib.Optimization.affine_contraction_iter_le_div`,
  `PaperLib.Optimization.affine_contraction_sqrt_iter_le`,
  `PaperLib.Optimization.affine_contraction_unbounded_at_one`: perturbed gradient contraction,
  affine geometric recursions, and boundary divergence at `ρ = 1`.

## References

* Y. Nesterov, *Introductory Lectures on Convex Optimization*, Applied Optimization **87**,
  Springer, 2004, doi:10.1007/978-1-4419-8853-9.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, CMS Books in Mathematics, Springer, 2017, doi:10.1007/978-3-319-48311-5.
* A. Nedić, A. Olshevsky, A. Ozdaglar, and J. N. Tsitsiklis, *Distributed subgradient methods and
  quantization effects*, Proceedings of the 47th IEEE Conference on Decision and Control (CDC),
  2008, doi:10.1109/cdc.2008.4738860.
* S. M. Dibaji, H. Ishii, and R. Tempo, *Resilient randomized quantized consensus*, 2016 American
  Control Conference (ACC), 2016, doi:10.1109/acc.2016.7526165.

## Tags

projection residual, quantized consensus, subgradient method, doubly stochastic matrix,
Nesterov co-coercivity, affine recursion
-/

public section

open Optimization
open scoped InnerProductSpace Matrix

namespace PaperLib.Optimization

/-! ### 1. Metric projection residual calculus -/

section ProjResidual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Metric projection residual `h - metricProj Ω h` of a pre-projected vector `h : E` with respect
to a constraint set `Ω : Set E` in a complete real inner product space. -/
noncomputable def projResidual (Ω : Set E) (h : E) : E :=
  h - metricProj Ω h

/-- Definitional unfolding of `PaperLib.Optimization.projResidual`. -/
theorem projResidual_def (Ω : Set E) (h : E) :
    projResidual Ω h = h - metricProj Ω h := by rfl

/-- Additive decomposition `metricProj Ω h + projResidual Ω h = h`. -/
@[simp, grind =]
theorem metricProj_add_projResidual (Ω : Set E) (h : E) :
    metricProj Ω h + projResidual Ω h = h := by
  rw [projResidual_def]
  abel

/-- Subtracting `projResidual Ω h` from `h` recovers `metricProj Ω h`. -/
@[simp, grind =]
theorem sub_projResidual_eq_metricProj (Ω : Set E) (h : E) :
    h - projResidual Ω h = metricProj Ω h := by
  rw [projResidual_def]
  abel

/-- Points in `Ω` have zero metric projection residual, unconditionally. -/
@[simp]
theorem projResidual_eq_zero_of_mem {Ω : Set E} {x : E} (hx : x ∈ Ω) :
    projResidual Ω x = 0 := by
  rw [projResidual_def, metricProj_eq_self hx, sub_self]

/-- The projection residual at an already projected point `metricProj Ω h` vanishes. -/
@[simp, grind =]
theorem projResidual_metricProj (Ω : Set E) (h : E) :
    projResidual Ω (metricProj Ω h) = 0 := by
  rw [projResidual_def, metricProj_idem, sub_self]

/-- On a nonempty closed convex set `Ω`, `projResidual Ω x = 0` holds if and only if `x ∈ Ω`. -/
theorem projResidual_eq_zero_iff {Ω : Set E} (hne : Ω.Nonempty) (hcl : IsClosed Ω)
    (hconv : Convex ℝ Ω) {x : E} :
    projResidual Ω x = 0 ↔ x ∈ Ω := by
  rw [projResidual_def, sub_eq_zero, eq_comm, metricProj_eq_self_iff hne hcl hconv]

/-- Firm Pythagorean inequality for `projResidual`: for nonempty closed convex `Ω` and `y ∈ Ω`,
`‖projResidual Ω h‖ ^ 2 + ‖metricProj Ω h - y‖ ^ 2 ≤ ‖h - y‖ ^ 2`. -/
theorem norm_projResidual_sq_add_norm_metricProj_sub_sq_le {Ω : Set E} (hne : Ω.Nonempty)
    (hcl : IsClosed Ω) (hconv : Convex ℝ Ω) (h : E) {y : E} (hy : y ∈ Ω) :
    ‖projResidual Ω h‖ ^ 2 + ‖metricProj Ω h - y‖ ^ 2 ≤ ‖h - y‖ ^ 2 := by
  have hvi := inner_sub_metricProj_le_zero hne hcl hconv h hy
  have hsplit : h - y = projResidual Ω h + (metricProj Ω h - y) := by
    rw [projResidual_def]
    abel
  have hin : 0 ≤ ⟪projResidual Ω h, metricProj Ω h - y⟫_ℝ := by
    rw [projResidual_def, show metricProj Ω h - y = -(y - metricProj Ω h) by abel,
      inner_neg_right]
    linarith
  rw [hsplit, norm_add_sq_real]
  linarith

/-- Distance minimality of `projResidual`: for nonempty closed convex `Ω` and any feasible point
`y ∈ Ω`, `‖projResidual Ω h‖ ≤ ‖h - y‖`. -/
theorem norm_projResidual_le_norm_sub {Ω : Set E} (hne : Ω.Nonempty) (hcl : IsClosed Ω)
    (hconv : Convex ℝ Ω) (h : E) {y : E} (hy : y ∈ Ω) :
    ‖projResidual Ω h‖ ≤ ‖h - y‖ := by
  have hsq : ‖projResidual Ω h‖ ^ 2 ≤ ‖h - y‖ ^ 2 := by
    linarith [norm_projResidual_sq_add_norm_metricProj_sub_sq_le hne hcl hconv h hy,
      sq_nonneg ‖metricProj Ω h - y‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Perturbation stability of `projResidual`: on a nonempty closed convex set `Ω`,
`‖projResidual Ω (h + e)‖ ≤ ‖projResidual Ω h‖ + ‖e‖` for all `h, e : E`. -/
theorem norm_projResidual_add_le {Ω : Set E} (hne : Ω.Nonempty) (hcl : IsClosed Ω)
    (hconv : Convex ℝ Ω) (h e : E) :
    ‖projResidual Ω (h + e)‖ ≤ ‖projResidual Ω h‖ + ‖e‖ :=
  calc ‖projResidual Ω (h + e)‖
      ≤ ‖(h + e) - metricProj Ω h‖ :=
        norm_projResidual_le_norm_sub hne hcl hconv (h + e) (metricProj_mem hne hcl hconv h)
    _ = ‖projResidual Ω h + e‖ := by
        rw [projResidual_def]
        congr 1
        abel
    _ ≤ ‖projResidual Ω h‖ + ‖e‖ := norm_add_le _ _

/-- Subtractive perturbation bound `‖projResidual Ω (h - e)‖ ≤ ‖projResidual Ω h‖ + ‖e‖` on a
nonempty closed convex set `Ω`. -/
theorem norm_projResidual_sub_le {Ω : Set E} (hne : Ω.Nonempty) (hcl : IsClosed Ω)
    (hconv : Convex ℝ Ω) (h e : E) :
    ‖projResidual Ω (h - e)‖ ≤ ‖projResidual Ω h‖ + ‖e‖ := by
  simpa only [sub_eq_add_neg, norm_neg] using norm_projResidual_add_le hne hcl hconv h (-e)

/-- Perturbing a feasible point `x ∈ Ω` by `e : E` produces projection residual of norm at most
`‖e‖`. -/
theorem norm_projResidual_le_of_mem {Ω : Set E} (hne : Ω.Nonempty) (hcl : IsClosed Ω)
    (hconv : Convex ℝ Ω) {x : E} (hx : x ∈ Ω) (e : E) :
    ‖projResidual Ω (x + e)‖ ≤ ‖e‖ := by
  simpa only [projResidual_eq_zero_of_mem hx, norm_zero, zero_add] using
    norm_projResidual_add_le hne hcl hconv x e

end ProjResidual

/-! ### 2. Network mean and error-compensated quantized consensus-subgradient steps -/

section NetworkMeanModule

variable {ι : Type*} [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Uniform network mean `(Fintype.card ι : ℝ)⁻¹ • ∑ i, x i` of an `ι`-indexed family `x : ι → V`
in a real module `V` (defaulting to `0` when `ι` is empty). -/
noncomputable def networkMean (x : ι → V) : V :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i, x i

/-- Definitional unfolding of `PaperLib.Optimization.networkMean`. -/
theorem networkMean_def (x : ι → V) :
    networkMean x = (Fintype.card ι : ℝ)⁻¹ • ∑ i, x i := by rfl

/-- The network mean of the zero family is `0`. -/
@[simp, grind =]
theorem networkMean_zero : networkMean (0 : ι → V) = 0 := by
  simp [networkMean_def]

/-- Additivity of `PaperLib.Optimization.networkMean`. -/
theorem networkMean_add (x y : ι → V) :
    networkMean (x + y) = networkMean x + networkMean y := by
  simp [networkMean_def, Finset.sum_add_distrib, smul_add]

/-- Subtractivity of `PaperLib.Optimization.networkMean`. -/
theorem networkMean_sub (x y : ι → V) :
    networkMean (x - y) = networkMean x - networkMean y := by
  simp [networkMean_def, Finset.sum_sub_distrib, smul_sub]

/-- Negation invariance of `PaperLib.Optimization.networkMean`. -/
@[simp]
theorem networkMean_neg (x : ι → V) :
    networkMean (-x) = -networkMean x := by
  simp [networkMean_def, Finset.sum_neg_distrib]

/-- Real scalar homogeneity of `PaperLib.Optimization.networkMean`. -/
theorem networkMean_smul (c : ℝ) (x : ι → V) :
    networkMean (c • x) = c • networkMean x := by
  rw [networkMean_def, networkMean_def, Pi.smul_def, ← Finset.smul_sum,
    smul_comm (Fintype.card ι : ℝ)⁻¹ c]

/-- On a nonempty finite index type `ι`, the network mean of a constant family equals that
constant. -/
@[simp]
theorem networkMean_const [Nonempty ι] (v : V) :
    networkMean (fun _ : ι ↦ v) = v := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [networkMean_def, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hne, one_smul]

end NetworkMeanModule

section NetworkMeanNorm

variable {ι : Type*} [Fintype ι] {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Triangle-inequality bound `‖networkMean x‖ ≤ (card ι)⁻¹ * ∑ i, ‖x i‖` in any real seminormed
space. -/
theorem norm_networkMean_le (x : ι → V) :
    ‖networkMean x‖ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖x i‖ := by
  have hinv : 0 ≤ (Fintype.card ι : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  rw [networkMean_def, norm_smul, Real.norm_of_nonneg hinv]
  exact mul_le_mul_of_nonneg_left (norm_sum_le Finset.univ x) hinv

/-- Cauchy–Schwarz / Jensen bound `‖networkMean x‖ ^ 2 ≤ (card ι)⁻¹ * ∑ i, ‖x i‖ ^ 2` on a
nonempty finite network. -/
theorem norm_networkMean_sq_le [Nonempty ι] (x : ι → V) :
    ‖networkMean x‖ ^ 2 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖x i‖ ^ 2 := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have htri : ‖networkMean x‖ ^ 2 ≤ ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖x i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_networkMean_le x) 2
  have hcs : (∑ i : ι, ‖x i‖) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, ‖x i‖ ^ 2 := by
    simpa only [one_mul, one_pow, mul_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖x i‖)
  calc ‖networkMean x‖ ^ 2
      ≤ (Fintype.card ι : ℝ)⁻¹ ^ 2 * (∑ i, ‖x i‖) ^ 2 := by
        simpa only [mul_pow] using htri
    _ ≤ (Fintype.card ι : ℝ)⁻¹ ^ 2 * ((Fintype.card ι : ℝ) * ∑ i, ‖x i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖x i‖ ^ 2 := by
        field_simp [hpos.ne']

end NetworkMeanNorm

section QuantizedPreStepAlgebra

variable {ι : Type*} [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Error-compensated quantized consensus-subgradient pre-projection update at agent `i`:
`(∑ j, W i j • x j) + (x i - q i) + (∑ j, W i j • (q j - x j)) - α • g i`. -/
noncomputable def quantizedConsensusPreStep (W : Matrix ι ι ℝ) (x q g : ι → V) (α : ℝ)
    (i : ι) : V :=
  (∑ j, W i j • x j) + (x i - q i) + (∑ j, W i j • (q j - x j)) - α • g i

/-- Definitional unfolding of `PaperLib.Optimization.quantizedConsensusPreStep`. -/
theorem quantizedConsensusPreStep_def (W : Matrix ι ι ℝ) (x q g : ι → V) (α : ℝ) (i : ι) :
    quantizedConsensusPreStep W x q g α i =
      (∑ j, W i j • x j) + (x i - q i) + (∑ j, W i j • (q j - x j)) - α • g i := by rfl

/-- Direct neighbor-quantized representation: `quantizedConsensusPreStep W x q g α i` equals
`x i - q i + (∑ j, W i j • q j) - α • g i` unconditionally (requiring only neighbor broadcasts
`q j`). -/
theorem quantizedConsensusPreStep_eq_direct (W : Matrix ι ι ℝ) (x q g : ι → V) (α : ℝ) (i : ι) :
    quantizedConsensusPreStep W x q g α i =
      x i - q i + (∑ j, W i j • q j) - α • g i := by
  have hsum : (∑ j, W i j • x j) + (∑ j, W i j • (q j - x j)) = ∑ j, W i j • q j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_sub, add_sub_cancel]
  calc quantizedConsensusPreStep W x q g α i
      = (x i - q i) + ((∑ j, W i j • x j) + (∑ j, W i j • (q j - x j))) - α • g i := by
        rw [quantizedConsensusPreStep_def]
        abel
    _ = x i - q i + (∑ j, W i j • q j) - α • g i := by rw [hsum]

/-- When `W` is doubly stochastic, summing `quantizedConsensusPreStep W x q g α` across the
network cancels all quantization terms `q` identically, leaving `(∑ i, x i) - α • ∑ i, g i`. -/
theorem sum_quantizedConsensusPreStep_eq [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (x q g : ι → V) (α : ℝ) :
    ∑ i, quantizedConsensusPreStep W x q g α i = (∑ i, x i) - α • ∑ i, g i := by
  have hcol : ∑ i, ∑ j, W i j • q j = ∑ j, q j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.sum_smul, sum_col_of_mem_doublyStochastic hW j, one_smul]
  simp_rw [quantizedConsensusPreStep_eq_direct]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, hcol,
    ← Finset.smul_sum]
  abel

/-- Doubly stochastic network-mean conservation for `quantizedConsensusPreStep`: all quantization
errors cancel in the mean, giving `networkMean x - α • networkMean g`. -/
theorem networkMean_quantizedConsensusPreStep [DecidableEq ι] {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (x q g : ι → V) (α : ℝ) :
    networkMean (quantizedConsensusPreStep W x q g α) =
      networkMean x - α • networkMean g := by
  rw [networkMean_def, sum_quantizedConsensusPreStep_eq hW, smul_sub, smul_comm,
    ← networkMean_def, ← networkMean_def]

end QuantizedPreStepAlgebra

section QuantizedPreStepKron

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Stacked `PiLp 2` Kronecker representation of `quantizedConsensusPreStep`:
`H = (W ⊗ I) X + ((1 - W) ⊗ I) (X - Q) - α G`. -/
theorem toLp_quantizedConsensusPreStep_eq_kronIdMap (W : Matrix ι ι ℝ) (x q g : ι → E) (α : ℝ) :
    WithLp.toLp 2 (quantizedConsensusPreStep W x q g α) =
      Matrix.kronIdMap W (WithLp.toLp 2 x) +
        Matrix.kronIdMap (1 - W) (WithLp.toLp 2 x - WithLp.toLp 2 q) -
        α • WithLp.toLp 2 g := by
  rw [Matrix.kronIdMap_sub, Matrix.kronIdMap_id, LinearMap.sub_apply, LinearMap.id_apply]
  ext i
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, Matrix.kronIdMap_apply,
    quantizedConsensusPreStep_def]
  have hneg : -∑ j, W i j • (x j - q j) = ∑ j, W i j • (q j - x j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← smul_neg, neg_sub]
  calc (∑ j, W i j • x j) + (x i - q i) + (∑ j, W i j • (q j - x j)) - α • g i
      = (∑ j, W i j • x j) + ((x i - q i) + -∑ j, W i j • (x j - q j)) - α • g i := by
        rw [hneg]
        abel
    _ = (∑ j, W i j • x j) + ((x i - q i) - ∑ j, W i j • (x j - q j)) - α • g i := by abel

end QuantizedPreStepKron

section QuantizedProjStep

variable {ι : Type*} [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Projected quantized consensus-subgradient step at agent `i`: metric projection of
`quantizedConsensusPreStep W x q g α i` onto `Ω`. -/
noncomputable def quantizedProjSubgradStep (Ω : Set E) (W : Matrix ι ι ℝ) (x q g : ι → E)
    (α : ℝ) (i : ι) : E :=
  metricProj Ω (quantizedConsensusPreStep W x q g α i)

/-- Definitional unfolding of `PaperLib.Optimization.quantizedProjSubgradStep`. -/
theorem quantizedProjSubgradStep_def (Ω : Set E) (W : Matrix ι ι ℝ) (x q g : ι → E) (α : ℝ)
    (i : ι) :
    quantizedProjSubgradStep Ω W x q g α i =
      metricProj Ω (quantizedConsensusPreStep W x q g α i) := by rfl

/-- On a nonempty closed convex set `Ω`, every agent's projected iterate lies in `Ω`. -/
theorem quantizedProjSubgradStep_mem {Ω : Set E} (hne : Ω.Nonempty) (hcl : IsClosed Ω)
    (hconv : Convex ℝ Ω) (W : Matrix ι ι ℝ) (x q g : ι → E) (α : ℝ) (i : ι) :
    quantizedProjSubgradStep Ω W x q g α i ∈ Ω := by
  rw [quantizedProjSubgradStep_def]
  exact metricProj_mem hne hcl hconv _

/-- Residual decomposition of `quantizedProjSubgradStep` as pre-step minus `projResidual`. -/
theorem quantizedProjSubgradStep_eq_sub_projResidual (Ω : Set E) (W : Matrix ι ι ℝ)
    (x q g : ι → E) (α : ℝ) (i : ι) :
    quantizedProjSubgradStep Ω W x q g α i =
      quantizedConsensusPreStep W x q g α i -
        projResidual Ω (quantizedConsensusPreStep W x q g α i) := by
  rw [quantizedProjSubgradStep_def, sub_projResidual_eq_metricProj]

/-- Exact evolution of the network mean of `quantizedProjSubgradStep` over a doubly stochastic
matrix `W`: quantization errors cancel linearly, leaving only the mean subgradient step and the
mean projection residual. -/
theorem networkMean_quantizedProjSubgradStep [DecidableEq ι] (Ω : Set E) {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) (x q g : ι → E) (α : ℝ) :
    networkMean (quantizedProjSubgradStep Ω W x q g α) =
      networkMean x - α • networkMean g -
        networkMean (fun i ↦ projResidual Ω (quantizedConsensusPreStep W x q g α i)) := by
  have hfun : quantizedProjSubgradStep Ω W x q g α =
      quantizedConsensusPreStep W x q g α -
        fun i ↦ projResidual Ω (quantizedConsensusPreStep W x q g α i) :=
    funext fun i ↦ quantizedProjSubgradStep_eq_sub_projResidual Ω W x q g α i
  rw [hfun, networkMean_sub, networkMean_quantizedConsensusPreStep hW]

end QuantizedProjStep

/-! ### 3. Doan–Maguluri–Romberg projection-residual bounds -/

section ConvexCombination

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Any row of a row-stochastic matrix `W` forms a convex combination preserving a convex set `Ω`
when all `x j ∈ Ω`. -/
theorem sum_smul_mem_of_mem_rowStochastic {Ω : Set V} (hconv : Convex ℝ Ω) {W : Matrix ι ι ℝ}
    (hW : W ∈ Matrix.rowStochastic ℝ ι) {x : ι → V} (hx : ∀ j, x j ∈ Ω) (i : ι) :
    ∑ j, W i j • x j ∈ Ω :=
  hconv.sum_mem (fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hW)
    (Matrix.sum_row_of_mem_rowStochastic hW i) (fun j _ ↦ hx j)

/-- Any row of a doubly stochastic matrix `W` forms a convex combination preserving a convex set
`Ω` when all `x j ∈ Ω`. -/
theorem sum_smul_mem_of_mem_doublyStochastic {Ω : Set V} (hconv : Convex ℝ Ω) {W : Matrix ι ι ℝ}
    (hW : W ∈ doublyStochastic ℝ ι) {x : ι → V} (hx : ∀ j, x j ∈ Ω) (i : ι) :
    ∑ j, W i j • x j ∈ Ω :=
  hconv.sum_mem (fun _ _ ↦ nonneg_of_mem_doublyStochastic hW)
    (sum_row_of_mem_doublyStochastic hW i) (fun j _ ↦ hx j)

end ConvexCombination

section DoanMaguluriRomberg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Pointwise projection-residual bound for `quantizedConsensusPreStep`: when `Ω` is nonempty,
closed, and convex, `W` is doubly stochastic, and all local iterates `x j ∈ Ω`,
`‖projResidual Ω (quantizedConsensusPreStep W x q g α i)‖ ≤
  ‖x i - q i‖ + (∑ j, W i j * ‖x j - q j‖) + |α| * ‖g i‖`. -/
theorem norm_projResidual_quantizedConsensusPreStep_le {Ω : Set E} (hne : Ω.Nonempty)
    (hcl : IsClosed Ω) (hconv : Convex ℝ Ω) {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {x : ι → E} (hx : ∀ j, x j ∈ Ω) (q g : ι → E) (α : ℝ) (i : ι) :
    ‖projResidual Ω (quantizedConsensusPreStep W x q g α i)‖ ≤
      ‖x i - q i‖ + (∑ j, W i j * ‖x j - q j‖) + |α| * ‖g i‖ := by
  have hy : ∑ j, W i j • x j ∈ Ω := sum_smul_mem_of_mem_doublyStochastic hconv hW hx i
  have hsplit : quantizedConsensusPreStep W x q g α i =
      (∑ j, W i j • x j) + ((x i - q i) + (∑ j, W i j • (q j - x j)) - α • g i) := by
    rw [quantizedConsensusPreStep_def]
    abel
  have hsum_le : ‖∑ j, W i j • (q j - x j)‖ ≤ ∑ j, W i j * ‖x j - q j‖ := by
    refine (norm_sum_le Finset.univ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
    rw [norm_smul, Real.norm_of_nonneg (nonneg_of_mem_doublyStochastic hW), norm_sub_rev]
  calc ‖projResidual Ω (quantizedConsensusPreStep W x q g α i)‖
      ≤ ‖(x i - q i) + (∑ j, W i j • (q j - x j)) - α • g i‖ := by
        rw [hsplit]
        exact norm_projResidual_le_of_mem hne hcl hconv hy _
    _ ≤ ‖(x i - q i) + (∑ j, W i j • (q j - x j))‖ + ‖α • g i‖ := norm_sub_le _ _
    _ ≤ ‖x i - q i‖ + ‖∑ j, W i j • (q j - x j)‖ + ‖α • g i‖ :=
        add_le_add_left (norm_add_le _ _) _
    _ ≤ ‖x i - q i‖ + (∑ j, W i j * ‖x j - q j‖) + |α| * ‖g i‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        linarith

private lemma weighted_sum_sq_le_sum_mul_sq {α_idx : Type*} [Fintype α_idx]
    {w a : α_idx → ℝ} (hw_nn : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1) :
    (∑ j, w j * a j) ^ 2 ≤ ∑ j, w j * a j ^ 2 := by
  set μ := ∑ j, w j * a j
  have hvar : 0 ≤ ∑ j, w j * (a j - μ) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw_nn j) (sq_nonneg _)
  have hexp : ∑ j, w j * (a j - μ) ^ 2 = (∑ j, w j * a j ^ 2) - μ ^ 2 := by
    have hcongr : ∑ j, w j * (a j - μ) ^ 2 =
        ∑ j, (w j * a j ^ 2 - 2 * μ * (w j * a j) + μ ^ 2 * w j) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hw_sum]
    change (∑ j, w j * a j ^ 2) - 2 * μ * μ + μ ^ 2 * 1 = (∑ j, w j * a j ^ 2) - μ ^ 2
    ring
  linarith

/-- **Doan–Maguluri–Romberg squared projection-residual sum bound**: for nonempty closed convex
`Ω`, doubly stochastic `W`, and feasible iterates `∀ j, x j ∈ Ω`,
`∑ i, ‖projResidual Ω (quantizedConsensusPreStep W x q g α i)‖ ^ 2 ≤
  8 * (∑ i, ‖x i - q i‖ ^ 2) + 2 * α ^ 2 * (∑ i, ‖g i‖ ^ 2)`. -/
theorem sum_norm_projResidual_quantizedConsensusPreStep_sq_le {Ω : Set E} (hne : Ω.Nonempty)
    (hcl : IsClosed Ω) (hconv : Convex ℝ Ω) {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {x : ι → E} (hx : ∀ j, x j ∈ Ω) (q g : ι → E) (α : ℝ) :
    ∑ i, ‖projResidual Ω (quantizedConsensusPreStep W x q g α i)‖ ^ 2 ≤
      8 * (∑ i, ‖x i - q i‖ ^ 2) + 2 * α ^ 2 * (∑ i, ‖g i‖ ^ 2) := by
  let a : ι → ℝ := fun j ↦ ‖x j - q j‖
  let b : ι → ℝ := fun i ↦ ∑ j, W i j * a j
  have hpt_sq : ∀ i : ι,
      ‖projResidual Ω (quantizedConsensusPreStep W x q g α i)‖ ^ 2 ≤
        4 * a i ^ 2 + 4 * b i ^ 2 + 2 * α ^ 2 * ‖g i‖ ^ 2 := fun i ↦ by
    have hpt := norm_projResidual_quantizedConsensusPreStep_le hne hcl hconv hW hx q g α i
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hpt 2
    have h1 : ((a i + b i) + |α| * ‖g i‖) ^ 2 ≤
        2 * (a i + b i) ^ 2 + 2 * (|α| * ‖g i‖) ^ 2 := by
      nlinarith [sq_nonneg ((a i + b i) - |α| * ‖g i‖)]
    have h2 : (a i + b i) ^ 2 ≤ 2 * a i ^ 2 + 2 * b i ^ 2 := by
      nlinarith [sq_nonneg (a i - b i)]
    have habs : (|α| * ‖g i‖) ^ 2 = α ^ 2 * ‖g i‖ ^ 2 := by rw [mul_pow, sq_abs]
    linarith
  have hb_sum : ∑ i, b i ^ 2 ≤ ∑ i, a i ^ 2 := by
    calc ∑ i, b i ^ 2
        ≤ ∑ i, ∑ j, W i j * a j ^ 2 := Finset.sum_le_sum fun i _ ↦
          weighted_sum_sq_le_sum_mul_sq (fun _ ↦ nonneg_of_mem_doublyStochastic hW)
            (sum_row_of_mem_doublyStochastic hW i)
      _ = ∑ j, (∑ i, W i j) * a j ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ j, a j ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [sum_col_of_mem_doublyStochastic hW j, one_mul]
  calc ∑ i, ‖projResidual Ω (quantizedConsensusPreStep W x q g α i)‖ ^ 2
      ≤ ∑ i, (4 * a i ^ 2 + 4 * b i ^ 2 + 2 * α ^ 2 * ‖g i‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hpt_sq i
    _ = 4 * (∑ i, a i ^ 2) + 4 * (∑ i, b i ^ 2) + 2 * α ^ 2 * (∑ i, ‖g i‖ ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum]
    _ ≤ 8 * (∑ i, a i ^ 2) + 2 * α ^ 2 * (∑ i, ‖g i‖ ^ 2) := by linarith

/-- **Sharp linear network-mean projection-residual bound**: on a nonempty finite network with
doubly stochastic `W`, feasible iterates `∀ j, x j ∈ Ω`, and `0 ≤ α`,
`‖networkMean (fun i ↦ projResidual Ω (quantizedConsensusPreStep W x q g α i))‖ ≤
  2 * ((card ι)⁻¹ * ∑ i, ‖x i - q i‖) + α * ((card ι)⁻¹ * ∑ i, ‖g i‖)`. -/
theorem norm_networkMean_projResidual_le [Nonempty ι] {Ω : Set E} (hne : Ω.Nonempty)
    (hcl : IsClosed Ω) (hconv : Convex ℝ Ω) {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {x : ι → E} (hx : ∀ j, x j ∈ Ω) (q g : ι → E) {α : ℝ} (hα : 0 ≤ α) :
    ‖networkMean (fun i ↦ projResidual Ω (quantizedConsensusPreStep W x q g α i))‖ ≤
      2 * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖x i - q i‖) +
        α * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖g i‖) := by
  have hN : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcol : ∑ i, ∑ j, W i j * ‖x j - q j‖ = ∑ j, ‖x j - q j‖ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hW j, one_mul]
  have hsum : ∑ i, ‖projResidual Ω (quantizedConsensusPreStep W x q g α i)‖ ≤
      2 * (∑ i, ‖x i - q i‖) + α * (∑ i, ‖g i‖) := by
    calc ∑ i, ‖projResidual Ω (quantizedConsensusPreStep W x q g α i)‖
        ≤ ∑ i, (‖x i - q i‖ + (∑ j, W i j * ‖x j - q j‖) + |α| * ‖g i‖) :=
          Finset.sum_le_sum fun i _ ↦
            norm_projResidual_quantizedConsensusPreStep_le hne hcl hconv hW hx q g α i
      _ = (∑ i, ‖x i - q i‖) + (∑ i, ∑ j, W i j * ‖x j - q j‖) + |α| * (∑ i, ‖g i‖) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 2 * (∑ i, ‖x i - q i‖) + α * (∑ i, ‖g i‖) := by
          rw [hcol, abs_of_nonneg hα]
          ring
  calc ‖networkMean (fun i ↦ projResidual Ω (quantizedConsensusPreStep W x q g α i))‖
      ≤ (Fintype.card ι : ℝ)⁻¹ *
          ∑ i, ‖projResidual Ω (quantizedConsensusPreStep W x q g α i)‖ := norm_networkMean_le _
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * (2 * (∑ i, ‖x i - q i‖) + α * (∑ i, ‖g i‖)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN.le)
    _ = 2 * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖x i - q i‖) +
          α * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖g i‖) := by ring

/-- **Relaxed `√8, √2` network-mean projection-residual bound**: on a nonempty finite network with
doubly stochastic `W`, feasible iterates `∀ j, x j ∈ Ω`, and `0 ≤ α`,
`‖networkMean (fun i ↦ projResidual Ω (quantizedConsensusPreStep W x q g α i))‖ ≤
  √8 * ((card ι)⁻¹ * ∑ i, ‖x i - q i‖) + √2 * (α * ((card ι)⁻¹ * ∑ i, ‖g i‖))`. -/
theorem norm_networkMean_projResidual_le_sqrt [Nonempty ι] {Ω : Set E} (hne : Ω.Nonempty)
    (hcl : IsClosed Ω) (hconv : Convex ℝ Ω) {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {x : ι → E} (hx : ∀ j, x j ∈ Ω) (q g : ι → E) {α : ℝ} (hα : 0 ≤ α) :
    ‖networkMean (fun i ↦ projResidual Ω (quantizedConsensusPreStep W x q g α i))‖ ≤
      Real.sqrt 8 * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖x i - q i‖) +
        Real.sqrt 2 * (α * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖g i‖)) := by
  have hsharp := norm_networkMean_projResidual_le hne hcl hconv hW hx q g hα
  have hΔ : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖x i - q i‖ :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hG : 0 ≤ α * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖g i‖) :=
    mul_nonneg hα (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  have h28 : (2 : ℝ) ≤ Real.sqrt 8 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have h12 : (1 : ℝ) ≤ Real.sqrt 2 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  nlinarith

/-- **Squared network-mean projection-residual bound**: on a nonempty finite network with doubly
stochastic `W`, feasible iterates `∀ j, x j ∈ Ω`, and `0 ≤ α`,
`‖networkMean (fun i ↦ projResidual Ω (quantizedConsensusPreStep W x q g α i))‖ ^ 2 ≤
  8 * ((card ι)⁻¹ * ∑ i, ‖x i - q i‖) ^ 2 + 2 * α ^ 2 * ((card ι)⁻¹ * ∑ i, ‖g i‖) ^ 2`. -/
theorem norm_networkMean_projResidual_sq_le [Nonempty ι] {Ω : Set E} (hne : Ω.Nonempty)
    (hcl : IsClosed Ω) (hconv : Convex ℝ Ω) {W : Matrix ι ι ℝ} (hW : W ∈ doublyStochastic ℝ ι)
    {x : ι → E} (hx : ∀ j, x j ∈ Ω) (q g : ι → E) {α : ℝ} (hα : 0 ≤ α) :
    ‖networkMean (fun i ↦ projResidual Ω (quantizedConsensusPreStep W x q g α i))‖ ^ 2 ≤
      8 * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖x i - q i‖) ^ 2 +
        2 * α ^ 2 * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖g i‖) ^ 2 := by
  have hsharp := norm_networkMean_projResidual_le hne hcl hconv hW hx q g hα
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hsharp 2
  set d := (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖x i - q i‖
  set m := (Fintype.card ι : ℝ)⁻¹ * ∑ i, ‖g i‖
  nlinarith [sq_nonneg (2 * d - α * m)]

end DoanMaguluriRomberg

/-! ### 4. Three-term perturbed gradient contraction and affine geometric recursion -/

section ThreeTermNorm

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Three-term squared norm bound `‖a + b - c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2` in
any seminormed additive commutative group. -/
theorem norm_add_sub_sq_le_three (a b c : E) :
    ‖a + b - c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have htri : ‖a + b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_sub_le (a + b) c).trans (add_le_add_left (norm_add_le a b) ‖c‖)
  have hsq : ‖a + b - c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

/-- Three-term squared norm bound `‖a - b - c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2` in
any seminormed additive commutative group. -/
theorem norm_sub_sub_sq_le_three (a b c : E) :
    ‖a - b - c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  simpa only [sub_eq_add_neg, norm_neg] using norm_add_sub_sq_le_three a (-b) c

/-- Three-term squared norm bound `‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2` in
any seminormed additive commutative group. -/
theorem norm_add_add_sq_le_three (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  simpa only [sub_neg_eq_add, norm_neg] using norm_add_sub_sq_le_three a b (-c)

/-- Tightness of the factor `3` in `norm_add_sub_sq_le_three`: at `(a, a, -a)` in any real
seminormed space, `‖a + a - (-a)‖ ^ 2 = 3 * ‖a‖ ^ 2 + 3 * ‖a‖ ^ 2 + 3 * ‖-a‖ ^ 2`. -/
theorem norm_add_sub_sq_eq_three_self [NormedSpace ℝ E] (a : E) :
    ‖a + a - (-a)‖ ^ 2 = 3 * ‖a‖ ^ 2 + 3 * ‖a‖ ^ 2 + 3 * ‖-a‖ ^ 2 := by
  have h3 : a + a - (-a) = (3 : ℝ) • a := by
    rw [sub_neg_eq_add, show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
  rw [h3, norm_smul, norm_neg]
  norm_num
  ring

end ThreeTermNorm

section NesterovStationary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Nesterov co-coercive stationary gradient contraction**: for `0 < μ`, `0 < L`, an
`μ`-strongly convex function `f : H → ℝ` on `Set.univ` with `L`-Lipschitz gradient `g`, a
stationary point `g xStar = 0`, and step size `0 ≤ α`,
`‖(x - xStar) - α • g x‖ ^ 2 ≤
  (1 - α * (2 * μ * L / (μ + L))) * ‖x - xStar‖ ^ 2 + α * (α - 2 / (μ + L)) * ‖g x‖ ^ 2`. -/
theorem norm_sub_smul_grad_sq_le_nesterov {μ L α : ℝ} {f : H → ℝ} {g : H → H} {xStar : H}
    (hμ : 0 < μ) (hL : 0 < L) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hxStar : g xStar = 0) (hα : 0 ≤ α) (x : H) :
    ‖(x - xStar) - α • g x‖ ^ 2 ≤
      (1 - α * (2 * μ * L / (μ + L))) * ‖x - xStar‖ ^ 2 +
        α * (α - 2 / (μ + L)) * ‖g x‖ ^ 2 := by
  have hnest :=
    TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad hμ hL hf hsmooth x xStar
  rw [hxStar, sub_zero] at hnest
  have hexp : ‖(x - xStar) - α • g x‖ ^ 2 =
      ‖x - xStar‖ ^ 2 - 2 * α * ⟪g x, x - xStar⟫_ℝ + α ^ 2 * ‖g x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x - xStar) (g x), norm_smul,
      Real.norm_of_nonneg hα, mul_pow]
    ring
  have hmul : 2 * α * (μ * L / (μ + L) * ‖x - xStar‖ ^ 2 + 1 / (μ + L) * ‖g x‖ ^ 2) ≤
      2 * α * ⟪g x, x - xStar⟫_ℝ :=
    mul_le_mul_of_nonneg_left hnest (by positivity)
  have halg : ‖x - xStar‖ ^ 2 -
        2 * α * (μ * L / (μ + L) * ‖x - xStar‖ ^ 2 + 1 / (μ + L) * ‖g x‖ ^ 2) +
        α ^ 2 * ‖g x‖ ^ 2 =
      (1 - α * (2 * μ * L / (μ + L))) * ‖x - xStar‖ ^ 2 +
        α * (α - 2 / (μ + L)) * ‖g x‖ ^ 2 := by
    rw [show 2 * μ * L / (μ + L) = 2 * (μ * L / (μ + L)) by ring,
      show 2 / (μ + L) = 2 * (1 / (μ + L)) by ring]
    ring
  linarith

/-- When `0 ≤ α ≤ 2 / (μ + L)`, the gradient-norm quadratic term in
`norm_sub_smul_grad_sq_le_nesterov` is nonpositive, yielding the one-step squared contraction
`‖(x - xStar) - α • g x‖ ^ 2 ≤ (1 - α * (2 * μ * L / (μ + L))) * ‖x - xStar‖ ^ 2`. -/
theorem norm_sub_smul_grad_sq_le_of_le_two_div {μ L α : ℝ} {f : H → ℝ} {g : H → H} {xStar : H}
    (hμ : 0 < μ) (hL : 0 < L) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hxStar : g xStar = 0) (hα : 0 ≤ α)
    (hα_le : α ≤ 2 / (μ + L)) (x : H) :
    ‖(x - xStar) - α • g x‖ ^ 2 ≤
      (1 - α * (2 * μ * L / (μ + L))) * ‖x - xStar‖ ^ 2 := by
  have hnest := norm_sub_smul_grad_sq_le_nesterov hμ hL hf hsmooth hxStar hα x
  have hgrad_nonpos : α * (α - 2 / (μ + L)) * ‖g x‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hα (sub_nonpos.mpr hα_le)) (sq_nonneg _)
  linarith

end NesterovStationary

section AffineRecursion

/-- Finite-horizon unrolling of an affine contraction inequality `V (k + 1) ≤ ρ * V k + C` for
`0 ≤ ρ`: `V k ≤ ρ ^ k * V 0 + (∑ t ∈ Finset.range k, ρ ^ t) * C`. -/
theorem affine_contraction_iter_le_sum {V : ℕ → ℝ} {ρ C : ℝ} (hρ : 0 ≤ ρ)
    (hstep : ∀ k, V (k + 1) ≤ ρ * V k + C) (k : ℕ) :
    V k ≤ ρ ^ k * V 0 + (∑ t ∈ Finset.range k, ρ ^ t) * C := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : ρ * V k ≤ ρ * (ρ ^ k * V 0 + (∑ t ∈ Finset.range k, ρ ^ t) * C) :=
      mul_le_mul_of_nonneg_left ih hρ
    have hgeom : ρ * (∑ t ∈ Finset.range k, ρ ^ t) + 1 = ∑ t ∈ Finset.range (k + 1), ρ ^ t := by
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero]
      exact congrArg (· + 1) (Finset.sum_congr rfl fun t _ ↦ (pow_succ' ρ t).symm)
    calc V (k + 1)
        ≤ ρ * V k + C := hstep k
      _ ≤ ρ * (ρ ^ k * V 0 + (∑ t ∈ Finset.range k, ρ ^ t) * C) + C := by linarith
      _ = ρ ^ (k + 1) * V 0 + (ρ * (∑ t ∈ Finset.range k, ρ ^ t) + 1) * C := by
          rw [pow_succ']
          ring
      _ = ρ ^ (k + 1) * V 0 + (∑ t ∈ Finset.range (k + 1), ρ ^ t) * C := by rw [hgeom]

private lemma sum_range_pow_mul_one_sub (ρ : ℝ) (k : ℕ) :
    (∑ t ∈ Finset.range k, ρ ^ t) * (1 - ρ) = 1 - ρ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

/-- Infinite-horizon geometric neighborhood bound for an affine contraction
`V (k + 1) ≤ ρ * V k + C` with `0 ≤ ρ < 1` and `0 ≤ C`:
`V k ≤ ρ ^ k * V 0 + C / (1 - ρ)` for all `k : ℕ`. -/
theorem affine_contraction_iter_le_div {V : ℕ → ℝ} {ρ C : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hC : 0 ≤ C) (hstep : ∀ k, V (k + 1) ≤ ρ * V k + C) (k : ℕ) :
    V k ≤ ρ ^ k * V 0 + C / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hsum_le : ∑ t ∈ Finset.range k, ρ ^ t ≤ 1 / (1 - ρ) := by
    rw [le_div_iff₀ h1ρ, sum_range_pow_mul_one_sub]
    linarith [pow_nonneg hρ0 k]
  calc V k
      ≤ ρ ^ k * V 0 + (∑ t ∈ Finset.range k, ρ ^ t) * C :=
        affine_contraction_iter_le_sum hρ0 hstep k
    _ ≤ ρ ^ k * V 0 + (1 / (1 - ρ)) * C :=
        add_le_add_right (mul_le_mul_of_nonneg_right hsum_le hC) _
    _ = ρ ^ k * V 0 + C / (1 - ρ) := by ring

/-- Square-root envelope bound for a nonnegative sequence `d : ℕ → ℝ` satisfying a squared affine
contraction `(d (k + 1)) ^ 2 ≤ ρ * (d k) ^ 2 + C` with `0 ≤ ρ < 1` and `0 ≤ C`:
`d k ≤ √ρ ^ k * d 0 + √C / √(1 - ρ)` for all `k : ℕ`. -/
theorem affine_contraction_sqrt_iter_le {d : ℕ → ℝ} {ρ C : ℝ} (hd : ∀ k, 0 ≤ d k)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hstep : ∀ k, (d (k + 1)) ^ 2 ≤ ρ * (d k) ^ 2 + C) (k : ℕ) :
    d k ≤ Real.sqrt ρ ^ k * d 0 + Real.sqrt C / Real.sqrt (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hsq_iter :=
    affine_contraction_iter_le_div (V := fun n ↦ (d n) ^ 2) hρ0 hρ1 hC hstep k
  set A := Real.sqrt ρ ^ k * d 0
  set B := Real.sqrt C / Real.sqrt (1 - ρ)
  have hA : 0 ≤ A := mul_nonneg (pow_nonneg (Real.sqrt_nonneg ρ) k) (hd 0)
  have hB : 0 ≤ B := div_nonneg (Real.sqrt_nonneg C) (Real.sqrt_nonneg (1 - ρ))
  have hA_sq : A ^ 2 = ρ ^ k * (d 0) ^ 2 := by
    dsimp only [A]
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt hρ0]
  have hB_sq : B ^ 2 = C / (1 - ρ) := by
    dsimp only [B]
    rw [div_pow, Real.sq_sqrt hC, Real.sq_sqrt h1ρ.le]
  have hsq : (d k) ^ 2 ≤ (A + B) ^ 2 := by
    calc (d k) ^ 2
        ≤ ρ ^ k * (d 0) ^ 2 + C / (1 - ρ) := hsq_iter
      _ = A ^ 2 + B ^ 2 := by rw [hA_sq, hB_sq]
      _ ≤ (A + B) ^ 2 := by nlinarith [mul_nonneg hA hB]
  exact le_of_sq_le_sq hsq (add_nonneg hA hB)

end AffineRecursion

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `Fin 2` witness on `Ω = Set.Icc (0 : ℝ) 1` over the uniform doubly stochastic matrix
`W i j = 1 / 2`: both iterates `x = (0, 1 / 2)` and quantized values `q = (1 / 2, 0)` lie in `Ω`
and have zero network-mean quantization error `networkMean (fun i ↦ x i - q i) = 0`, yet the
network-mean projection residual equals `-1 / 8 ≠ 0`. -/
private theorem networkMean_projResidual_fin_two_ne_zero_witness :
    let Ω : Set ℝ := Set.Icc 0 1
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1 / 2
    let q : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 0
    W ∈ doublyStochastic ℝ (Fin 2) ∧
      (∀ i, x i ∈ Ω) ∧
      (∀ i, q i ∈ Ω) ∧
      networkMean (fun i ↦ x i - q i) = 0 ∧
      networkMean (fun i ↦ projResidual Ω (quantizedConsensusPreStep W x q 0 0 i)) = -1 / 8 ∧
      networkMean (fun i ↦ projResidual Ω (quantizedConsensusPreStep W x q 0 0 i)) ≠ 0 := by
  intro Ω W x q
  have hW : W ∈ doublyStochastic ℝ (Fin 2) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun _ _ ↦ by norm_num [W], fun i ↦ ?_, fun j ↦ ?_⟩ <;> simp [W]
  have hx : ∀ i : Fin 2, x i ∈ Ω := by
    intro i
    fin_cases i <;> norm_num [Ω, x]
  have hq : ∀ i : Fin 2, q i ∈ Ω := by
    intro i
    fin_cases i <;> norm_num [Ω, q]
  have hmean_err : networkMean (fun i ↦ x i - q i) = 0 := by
    simp [networkMean_def, x, q]
  have h0_pre : quantizedConsensusPreStep W x q 0 0 0 = -1 / 4 := by
    rw [quantizedConsensusPreStep_eq_direct]
    simp [W, x, q]
    norm_num
  have h1_pre : quantizedConsensusPreStep W x q 0 0 1 = 3 / 4 := by
    rw [quantizedConsensusPreStep_eq_direct]
    simp [W, x, q]
    norm_num
  have hproj0 : metricProj Ω (-1 / 4 : ℝ) = 0 := by
    symm
    rw [eq_metricProj_iff ⟨0, hx 0⟩ isClosed_Icc (convex_Icc 0 1)]
    refine ⟨by simp [Ω], fun y hy ↦ ?_⟩
    simp only [sub_zero, RCLike.inner_apply, conj_trivial]
    nlinarith [hy.1]
  have hres0 : projResidual Ω (quantizedConsensusPreStep W x q 0 0 0) = -1 / 4 := by
    rw [h0_pre, projResidual_def, hproj0, sub_zero]
  have hres1 : projResidual Ω (quantizedConsensusPreStep W x q 0 0 1) = 0 := by
    rw [h1_pre]
    exact projResidual_eq_zero_of_mem (by simp [Ω]; norm_num)
  have hmean_res :
      networkMean (fun i ↦ projResidual Ω (quantizedConsensusPreStep W x q 0 0 i)) = -1 / 8 := by
    rw [networkMean_def, Fin.sum_univ_two, hres0, hres1]
    simp
    norm_num
  exact ⟨hW, hx, hq, hmean_err, hmean_res, by rw [hmean_res]; norm_num⟩

/-- Sharpness witness for `ρ < 1` in `affine_contraction_iter_le_div`: at the boundary rate
`ρ = 1` with positive additive forcing `C = 1`, the sequence `V k = V₀ + k` satisfies
`V (k + 1) ≤ 1 * V k + 1` for every `k : ℕ` yet diverges linearly (`∀ B : ℝ, ∃ k, B < V k`),
refuting uniform boundedness when `ρ < 1` is relaxed to `ρ ≤ 1`. -/
theorem affine_contraction_unbounded_at_one (V₀ : ℝ) :
    let V : ℕ → ℝ := fun k ↦ V₀ + (k : ℝ)
    (∀ k, V (k + 1) = 1 * V k + 1) ∧
      (∀ k, V (k + 1) ≤ 1 * V k + 1) ∧
      ∀ B : ℝ, ∃ k : ℕ, B < V k := by
  intro V
  have heq : ∀ k : ℕ, V (k + 1) = 1 * V k + 1 := fun k ↦ by
    dsimp only [V]
    push_cast
    ring
  refine ⟨heq, fun k ↦ (heq k).le, fun B ↦ ?_⟩
  refine ⟨Nat.floor (max 0 (B - V₀)) + 1, ?_⟩
  have hlt : B - V₀ < ((Nat.floor (max 0 (B - V₀)) + 1 : ℕ) : ℝ) := by
    calc B - V₀
        ≤ max 0 (B - V₀) := le_max_right 0 (B - V₀)
      _ < (Nat.floor (max 0 (B - V₀)) : ℝ) + 1 := Nat.lt_floor_add_one _
      _ = ((Nat.floor (max 0 (B - V₀)) + 1 : ℕ) : ℝ) := by push_cast; rfl
  dsimp only [V]
  linarith

end Witnesses

end PaperLib.Optimization
