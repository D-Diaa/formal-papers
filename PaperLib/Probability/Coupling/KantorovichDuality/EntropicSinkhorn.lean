/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Data.Matrix.EntropicTransport
public import TauCeti.Data.Matrix.Sinkhorn.Log

import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Finite Entropic Optimal Transport, Schrödinger Duality, and Sinkhorn–Birkhoff Contraction

This module develops discrete entropic optimal transport on finite product spaces `ι × κ` on top
of `TauCeti.Data.Matrix.EntropicTransport`, `TauCeti.Data.Matrix.Sinkhorn.Basic`, and
`TauCeti.Data.Matrix.Sinkhorn.Log`, with all results proved unconditionally under standard Lean
axioms:

1. **Gibbs kernels and projective-diameter bounds**: the bare Gibbs kernel
   `K_{ij} = exp(-C_{ij} / ε)` (`PaperLib.ProbabilityTheory.KantorovichDuality.gibbsKernel`) and
   reference-tilted Gibbs kernel `(K_ref)_{ij} = p_i exp(-C_{ij} / ε) q_j`
   (`PaperLib.ProbabilityTheory.KantorovichDuality.refGibbsKernel`), together with the projective
   diameter bound `Δ(K) ≤ 2 * (cmax - cmin) / ε`.
2. **Unregularized and entropic transport setup**: the linear transport cost
   `PaperLib.ProbabilityTheory.KantorovichDuality.discreteTransportCost`, unregularized optimal
   transport cost `PaperLib.ProbabilityTheory.KantorovichDuality.unregularizedOTCost` with
   compactness attainment on `Matrix.transportPolytope`, and KL-projection reformulations of
   `Matrix.entropicTransportObjective`.
3. **Strict convexity and unique Gibbs KL-projection minimizer**: strict convexity of
   `C.entropicTransportObjective ε p q` on `Matrix.transportPolytope p q` for `0 < ε` and the
   unique strictly positive diagonal-scaling minimizer with exact Pythagorean decomposition.
4. **Smooth entropic dual and Schrödinger equations**: the unconstrained dual objective
   `PaperLib.ProbabilityTheory.KantorovichDuality.entropicDualObjective`, weak duality against
   `C.entropicTransportValue ε p q`, and strong duality with soft-min Schrödinger equations.
5. **Regularization sandwich and zero-temperature limit**: the relative-entropy bound
   `D_KL(P || p ⊗ q) ≤ min(H(p), H(q))`, the quantitative sandwich
   `0 ≤ OT_ε(p, q) - OT_0(p, q) ≤ ε * log(|ι| * |κ|)`, and convergence as `ε → 0⁺`.
6. **Birkhoff Hilbert-projective-metric contraction and log-domain Sinkhorn**: geometric contraction
   rates `tanh(M / (2ε))` (nonnegative costs) and `tanh(M / ε)` (signed costs), plan convergence
   to the entropic minimizer, and exact correspondence with log-domain Sinkhorn plans.

## Main definitions

* `PaperLib.ProbabilityTheory.KantorovichDuality.gibbsKernel`: bare Gibbs kernel
  `K_{ij} = exp(-C_{ij} / ε)`.
* `PaperLib.ProbabilityTheory.KantorovichDuality.refGibbsKernel`: reference-tilted Gibbs kernel
  `(K_ref)_{ij} = p_i exp(-C_{ij} / ε) q_j`.
* `PaperLib.ProbabilityTheory.KantorovichDuality.discreteTransportCost`: linear discrete transport
  cost `∑ i, ∑ j, C i j * P i j`.
* `PaperLib.ProbabilityTheory.KantorovichDuality.unregularizedOTCost`: unregularized discrete
  optimal transport cost `sInf (discreteTransportCost C '' Matrix.transportPolytope p q)`.
* `PaperLib.ProbabilityTheory.KantorovichDuality.entropicDualObjective`: smooth unconstrained
  entropic dual objective at potentials `f : ι → ℝ` and `g : κ → ℝ`.

## Main results

* `PaperLib.ProbabilityTheory.KantorovichDuality.projectiveDiameter_gibbsKernel_le`: projective
  diameter bound `Δ(K) ≤ 2 * (cmax - cmin) / ε`.
* `PaperLib.ProbabilityTheory.KantorovichDuality.strictConvexOn_entropicTransportObjective`,
  `PaperLib.ProbabilityTheory.KantorovichDuality.entropicOT_eq_gibbs_klProjection`: strict
  convexity, unique Gibbs scaling minimizer, and exact KL-projection Pythagorean identity.
* `PaperLib.ProbabilityTheory.KantorovichDuality.entropicDualObjective_le_entropicTransportValue`,
  `PaperLib.ProbabilityTheory.KantorovichDuality.exists_schrodingerPotentials_strongDuality`: weak
  duality, strong duality, and Schrödinger fixed-point equations.
* `PaperLib.ProbabilityTheory.KantorovichDuality.relEntropy_vecMulVec_le_min_entropy`,
  `PaperLib.ProbabilityTheory.KantorovichDuality.entropicOT_sub_unregularized_le_min_entropy`,
  `PaperLib.ProbabilityTheory.KantorovichDuality.entropicOT_sub_unregularized_sandwich`,
  `PaperLib.ProbabilityTheory.KantorovichDuality.tendsto_entropicTransportValue_nhdsGT_zero`:
  Shannon-entropy and `ε * log(|ι| * |κ|)` regularization sandwich and zero-temperature limit.
* `PaperLib.ProbabilityTheory.KantorovichDuality.sinkhorn_birkhoff_hilbert_contraction`,
  `PaperLib.ProbabilityTheory.KantorovichDuality.sinkhorn_birkhoff_hilbert_contraction_signed`,
  `PaperLib.ProbabilityTheory.KantorovichDuality.tendsto_sinkhornPlan_gibbsKernel`,
  `PaperLib.ProbabilityTheory.KantorovichDuality.exp_logSinkhornPlan_gibbsKernel`,
  `PaperLib.ProbabilityTheory.KantorovichDuality.exp_logSinkhornPlan_iterate_gibbsKernel`:
  Birkhoff contraction rates, plan convergence, and log-domain Sinkhorn correspondence.

## References

* [M. Cuturi, *Sinkhorn Distances: Lightspeed Computation of Optimal Transport*][cuturi_2013]
  (2013), Adv. Neural Inf. Process. Syst. 26, 2292–2300.
* [J. Franklin and J. Lorenz, *On the scaling of multidimensional matrices*][franklin_lorenz_1989]
  (1989), Linear Algebra Appl. 114/115, 717–735.
* [I. Csiszár, *I-divergence geometry of probability distributions and minimization
  problems*][csiszar_1975] (1975), Ann. Probab. 3, 146–158.
* [G. Peyré and M. Cuturi, *Computational Optimal Transport*][peyre_cuturi_2019] (2019), Found.
  Trends Mach. Learn. 11, 355–607, Chapter 4.
* [C. Léonard, *A survey of the Schrödinger problem and some of its connections with optimal
  transport*][leonard_2014] (2014), Discrete Contin. Dyn. Syst. 34, 1533–1574.

## Tags

optimal transport, entropic regularization, Sinkhorn algorithm, Birkhoff contraction,
Schrödinger potentials, Kullback-Leibler divergence
-/

public section

noncomputable section

open Filter Matrix Real Set Topology
open scoped Topology

namespace PaperLib.ProbabilityTheory.KantorovichDuality

universe u v

/-! ### 1. Gibbs Kernels and Projective Diameter Bounds -/

section GibbsKernels

variable {ι : Type u} {κ : Type v}

/-- The Gibbs transport kernel `K_{ij} = exp(-C_{ij} / ε)`. -/
def gibbsKernel (C : Matrix ι κ ℝ) (ε : ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ Real.exp (-C i j / ε)

/-- Pointwise entry formula for `gibbsKernel`. -/
@[grind =]
theorem gibbsKernel_apply (C : Matrix ι κ ℝ) (ε : ℝ) (i : ι) (j : κ) :
    gibbsKernel C ε i j = Real.exp (-C i j / ε) :=
  (rfl)

/-- Every entry of `gibbsKernel C ε` is strictly positive. -/
theorem gibbsKernel_pos (C : Matrix ι κ ℝ) (ε : ℝ) (i : ι) (j : κ) :
    0 < gibbsKernel C ε i j :=
  Real.exp_pos _

/-- Transposing a Gibbs kernel transposes the underlying cost matrix. -/
@[simp]
theorem gibbsKernel_transpose (C : Matrix ι κ ℝ) (ε : ℝ) :
    (gibbsKernel C ε)ᵀ = gibbsKernel Cᵀ ε := by
  ext j i
  simp [gibbsKernel_apply]

/-- Expressing `gibbsKernel C ε` as entrywise `Real.exp` of `-C / ε`. -/
theorem gibbsKernel_eq_map_exp (C : Matrix ι κ ℝ) (ε : ℝ) :
    gibbsKernel C ε = (Matrix.of fun i j ↦ -C i j / ε).map Real.exp := by
  ext i j
  simp [gibbsKernel_apply]

/-- The reference-tilted Gibbs kernel `(K_ref)_{ij} = p_i exp(-C_{ij} / ε) q_j`. -/
def refGibbsKernel (C : Matrix ι κ ℝ) (ε : ℝ) (p : ι → ℝ) (q : κ → ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ p i * Real.exp (-C i j / ε) * q j

/-- Pointwise entry formula for `refGibbsKernel`. -/
@[grind =]
theorem refGibbsKernel_apply (C : Matrix ι κ ℝ) (ε : ℝ) (p : ι → ℝ) (q : κ → ℝ)
    (i : ι) (j : κ) :
    refGibbsKernel C ε p q i j = p i * Real.exp (-C i j / ε) * q j :=
  (rfl)

/-- Every entry of `refGibbsKernel C ε p q` is strictly positive for strictly positive `p` and
`q`. -/
theorem refGibbsKernel_pos (C : Matrix ι κ ℝ) (ε : ℝ) {p : ι → ℝ} {q : κ → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (i : ι) (j : κ) :
    0 < refGibbsKernel C ε p q i j :=
  mul_pos (mul_pos (hp i) (Real.exp_pos _)) (hq j)

/-- The reference-tilted Gibbs kernel is the diagonal scaling of `gibbsKernel C ε` by `p` and
`q`. -/
theorem isDiagonalScaling_refGibbsKernel (C : Matrix ι κ ℝ) (ε : ℝ) (p : ι → ℝ) (q : κ → ℝ) :
    Matrix.IsDiagonalScaling (refGibbsKernel C ε p q) (gibbsKernel C ε) p q :=
  (Matrix.isDiagonalScaling_def _ _ _ _).2 fun _ _ ↦ rfl

private lemma isDiagonalScaling_refGibbsKernel_of_gibbsKernel (C : Matrix ι κ ℝ) (ε : ℝ)
    {p : ι → ℝ} {q : κ → ℝ} (hp : ∀ i, p i ≠ 0) (hq : ∀ j, q j ≠ 0)
    {P : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (hPdiag : Matrix.IsDiagonalScaling P (gibbsKernel C ε) u v) :
    Matrix.IsDiagonalScaling P (refGibbsKernel C ε p q)
      (fun i ↦ u i / p i) (fun j ↦ v j / q j) := by
  rw [Matrix.isDiagonalScaling_def]
  intro i j
  rw [(Matrix.isDiagonalScaling_def P (gibbsKernel C ε) u v).1 hPdiag i j,
    refGibbsKernel_apply, gibbsKernel_apply]
  have hpi := hp i
  have hqj := hq j
  field_simp [hpi, hqj]

/-- Projective-diameter bound for the Gibbs kernel `K_{ij} = exp(-C_{ij} / ε)` of a cost
bounded in `[cmin, cmax]`: `Δ(K) ≤ 2 * (cmax - cmin) / ε`. -/
theorem projectiveDiameter_gibbsKernel_le (C : Matrix ι κ ℝ) {ε cmin cmax : ℝ} (hε : 0 < ε)
    (hmin : ∀ i j, cmin ≤ C i j) (hmax : ∀ i j, C i j ≤ cmax) (hle : cmin ≤ cmax) :
    (gibbsKernel C ε).projectiveDiameter ≤ 2 * (cmax - cmin) / ε := by
  refine Matrix.projectiveDiameter_le (fun i i' j j' ↦ ?_) (by positivity)
  have hratio :
      gibbsKernel C ε i j * gibbsKernel C ε i' j' /
        (gibbsKernel C ε i j' * gibbsKernel C ε i' j) =
      Real.exp ((-C i j - C i' j' + C i j' + C i' j) / ε) := by
    simp only [gibbsKernel_apply, ← Real.exp_add, ← Real.exp_sub]
    congr 1
    ring
  rw [hratio, Real.log_exp]
  refine div_le_div_of_nonneg_right ?_ hε.le
  linarith [hmin i j, hmin i' j', hmax i j', hmax i' j]

end GibbsKernels

/-! ### 2. Discrete Transport Setup and KL-Projection Identities -/

section DiscreteSetup

variable {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]

private lemma transportPolytope_eq (p : ι → ℝ) (q : κ → ℝ) :
    Matrix.transportPolytope p q =
      {P : Matrix ι κ ℝ | (∀ i j, 0 ≤ P i j) ∧ Matrix.HasMarginals P p q} :=
  Set.ext fun _ ↦ Matrix.mem_transportPolytope

private lemma isCompact_transportPolytope (p : ι → ℝ) (q : κ → ℝ) :
    IsCompact (Matrix.transportPolytope p q) :=
  transportPolytope_eq p q ▸ Matrix.isCompact_setOf_nonneg_hasMarginals p q

private lemma convex_transportPolytope (p : ι → ℝ) (q : κ → ℝ) :
    Convex ℝ (Matrix.transportPolytope p q) :=
  transportPolytope_eq p q ▸ Matrix.convex_setOf_nonneg_hasMarginals p q

/-- The independent product coupling `p ⊗ q` lies in `Matrix.transportPolytope p q` whenever
`p` and `q` are nonnegative vectors summing to `1`. -/
theorem vecMulVec_mem_transportPolytope {p : ι → ℝ} {q : κ → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1) :
    Matrix.vecMulVec p q ∈ Matrix.transportPolytope p q := by
  refine Matrix.mem_transportPolytope.2 ⟨fun i j ↦ mul_nonneg (hp i) (hq j), ?_⟩
  rw [Matrix.hasMarginals_def]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [Matrix.vecMulVec_apply, ← Finset.mul_sum, hq1, mul_one]
  · simp only [Matrix.vecMulVec_apply, ← Finset.sum_mul, hp1, one_mul]

/-- The linear discrete transport cost `⟨C, P⟩ = ∑ i, ∑ j, C i j * P i j`. -/
def discreteTransportCost (C P : Matrix ι κ ℝ) : ℝ :=
  ∑ i, ∑ j, C i j * P i j

/-- Explicit sum formula for `discreteTransportCost`. -/
theorem discreteTransportCost_def (C P : Matrix ι κ ℝ) :
    discreteTransportCost C P = ∑ i, ∑ j, C i j * P i j :=
  (rfl)

/-- Continuity of `discreteTransportCost C`. -/
@[fun_prop]
theorem continuous_discreteTransportCost (C : Matrix ι κ ℝ) :
    Continuous (discreteTransportCost C) := by
  simp only [funext (discreteTransportCost_def C)]
  fun_prop

/-- Nonnegativity of `discreteTransportCost C P` for entrywise nonnegative `C` and `P`. -/
theorem discreteTransportCost_nonneg {C P : Matrix ι κ ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (hP : ∀ i j, 0 ≤ P i j) :
    0 ≤ discreteTransportCost C P :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hC i j) (hP i j)

/-- Additivity of `discreteTransportCost C` in the coupling matrix. -/
theorem discreteTransportCost_add_right (C P Q : Matrix ι κ ℝ) :
    discreteTransportCost C (P + Q) =
      discreteTransportCost C P + discreteTransportCost C Q := by
  simp only [discreteTransportCost_def, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `discreteTransportCost C` in the coupling matrix. -/
theorem discreteTransportCost_smul_right (C P : Matrix ι κ ℝ) (a : ℝ) :
    discreteTransportCost C (a • P) = a * discreteTransportCost C P := by
  simp only [discreteTransportCost_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The unregularized discrete optimal transport cost
`OT_0(p, q) = inf_{P ∈ Π(p, q)} ⟨C, P⟩`. -/
def unregularizedOTCost (C : Matrix ι κ ℝ) (p : ι → ℝ) (q : κ → ℝ) : ℝ :=
  sInf (discreteTransportCost C '' Matrix.transportPolytope p q)

/-- Explicit infimum formula for `unregularizedOTCost`. -/
theorem unregularizedOTCost_def (C : Matrix ι κ ℝ) (p : ι → ℝ) (q : κ → ℝ) :
    unregularizedOTCost C p q = sInf (discreteTransportCost C '' Matrix.transportPolytope p q) :=
  (rfl)

/-- Compactness attainment of the unregularized discrete optimal transport cost on any nonempty
transport polytope. -/
theorem exists_unregularizedOTCost_attained (C : Matrix ι κ ℝ) {p : ι → ℝ} {q : κ → ℝ}
    (h : (Matrix.transportPolytope p q).Nonempty) :
    ∃ P₀ ∈ Matrix.transportPolytope p q,
      discreteTransportCost C P₀ = unregularizedOTCost C p q ∧
      ∀ Q ∈ Matrix.transportPolytope p q,
        discreteTransportCost C P₀ ≤ discreteTransportCost C Q := by
  obtain ⟨P₀, hP₀, hmin⟩ := (isCompact_transportPolytope p q).exists_isMinOn h
    (continuous_discreteTransportCost C).continuousOn
  have heq : discreteTransportCost C P₀ = unregularizedOTCost C p q := by
    have hleast : IsLeast (discreteTransportCost C '' Matrix.transportPolytope p q)
        (discreteTransportCost C P₀) := by
      refine ⟨⟨P₀, hP₀, rfl⟩, ?_⟩
      rintro _ ⟨Q, hQ, rfl⟩
      exact hmin hQ
    rw [unregularizedOTCost_def, hleast.csInf_eq]
  exact ⟨P₀, hP₀, heq, fun Q hQ ↦ hmin hQ⟩

/-- `unregularizedOTCost C p q` bounds `discreteTransportCost C P` below for every feasible
coupling `P ∈ Matrix.transportPolytope p q`. -/
theorem unregularizedOTCost_le (C : Matrix ι κ ℝ) {p : ι → ℝ} {q : κ → ℝ}
    {P : Matrix ι κ ℝ} (hP : P ∈ Matrix.transportPolytope p q) :
    unregularizedOTCost C p q ≤ discreteTransportCost C P := by
  obtain ⟨P₀, _, hP₀eq, hmin⟩ := exists_unregularizedOTCost_attained C ⟨P, hP⟩
  rw [← hP₀eq]
  exact hmin P hP

/-- Lower bound criterion for `unregularizedOTCost` on a nonempty transport polytope. -/
theorem le_unregularizedOTCost (C : Matrix ι κ ℝ) {p : ι → ℝ} {q : κ → ℝ}
    (h : (Matrix.transportPolytope p q).Nonempty) {b : ℝ}
    (hb : ∀ P ∈ Matrix.transportPolytope p q, b ≤ discreteTransportCost C P) :
    b ≤ unregularizedOTCost C p q :=
  le_csInf (h.image _) (by rintro _ ⟨P, hP, rfl⟩; exact hb P hP)

/-- Continuity of `C.entropicTransportObjective ε p q`. -/
@[scoped fun_prop]
theorem continuous_entropicTransportObjective (C : Matrix ι κ ℝ) (ε : ℝ)
    (p : ι → ℝ) (q : κ → ℝ) :
    Continuous (C.entropicTransportObjective ε p q) := by
  simp only [funext (Matrix.entropicTransportObjective_def C ε p q)]
  exact (continuous_discreteTransportCost C).add
    (continuous_const.mul (Matrix.continuous_relEntropy _))

/-- Exact KL-projection reformulation of `C.entropicTransportObjective ε p q` against the
reference-tilted Gibbs kernel `refGibbsKernel C ε p q`. -/
theorem entropicTransportObjective_eq_mul_relEntropy_refGibbs (C : Matrix ι κ ℝ) {ε : ℝ}
    (hε : ε ≠ 0) {p : ι → ℝ} {q : κ → ℝ} (hp : ∀ i, p i ≠ 0) (hq : ∀ j, q j ≠ 0)
    (P : Matrix ι κ ℝ) :
    C.entropicTransportObjective ε p q P =
      ε * Matrix.relEntropy P (refGibbsKernel C ε p q) := by
  rw [Matrix.entropicTransportObjective_eq_mul_relEntropy C hε hp hq P]
  have hK : (Matrix.of fun i j ↦ p i * q j * Real.exp (-C i j / ε)) =
      refGibbsKernel C ε p q := by
    ext i j
    simp only [Matrix.of_apply, refGibbsKernel_apply]
    ring
  rw [hK]

private lemma sum_sum_mul_log_vecMulVec {p : ι → ℝ} {q : κ → ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ Matrix.transportPolytope p q) :
    ∑ i, ∑ j, P i j * Real.log (Matrix.vecMulVec p q i j) =
      ∑ i, p i * Real.log (p i) + ∑ j, q j * Real.log (q j) := by
  obtain ⟨hP0, hPm⟩ := Matrix.mem_transportPolytope.1 hP
  have hcell (i : ι) (j : κ) :
      P i j * Real.log (Matrix.vecMulVec p q i j) =
        P i j * (Real.log (p i) + Real.log (q j)) := by
    rcases (hP0 i j).eq_or_lt with h0 | hpos
    · simp [← h0]
    have hpi : 0 < p i := hpos.trans_le (hPm.apply_le hP0 i j).1
    have hqj : 0 < q j := hpos.trans_le (hPm.apply_le hP0 i j).2
    rw [Matrix.vecMulVec_apply, Real.log_mul hpi.ne' hqj.ne']
  simp_rw [hcell]
  exact hPm.sum_sum_mul_add (fun i ↦ Real.log (p i)) (fun j ↦ Real.log (q j))

/-- Constant-offset identity relating `C.entropicTransportObjective ε p q P` on
`Matrix.transportPolytope p q` to `Matrix.relEntropy P (gibbsKernel C ε)` against the bare Gibbs
kernel. -/
theorem entropicTransportObjective_eq_mul_relEntropy_gibbs_sub (C : Matrix ι κ ℝ) {ε : ℝ}
    (hε : ε ≠ 0) {p : ι → ℝ} {q : κ → ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ Matrix.transportPolytope p q) :
    C.entropicTransportObjective ε p q P =
      ε * Matrix.relEntropy P (gibbsKernel C ε) -
        ε * (∑ i, p i * Real.log (p i) + ∑ j, q j * Real.log (q j)) := by
  have hmarg := sum_sum_mul_log_vecMulVec hP
  have hgibbs : ∑ i, ∑ j, P i j * Real.log (gibbsKernel C ε i j) =
      -(∑ i, ∑ j, C i j * P i j) / ε := by
    calc ∑ i, ∑ j, P i j * Real.log (gibbsKernel C ε i j)
        = ∑ i, ∑ j, -(C i j * P i j) / ε :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [gibbsKernel_apply, Real.log_exp]
            ring
      _ = -(∑ i, ∑ j, C i j * P i j) / ε := by
          simp only [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
  rw [Matrix.entropicTransportObjective_def, Matrix.relEntropy_def, Matrix.relEntropy_def]
  simp only [Finset.sum_sub_distrib, hmarg, hgibbs]
  field_simp [hε]
  ring

end DiscreteSetup

/-! ### 3. Strict Convexity and Unique Gibbs KL-Projection Minimizer -/

section StrictConvexityAndProjection

variable {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]

/-- **Strict convexity of the discrete entropic OT objective on `Π(p, q)`.**
For `ε > 0`, the functional `P ↦ ⟨C, P⟩ + ε * D_KL(P || p ⊗ q)` is strictly convex on
`Matrix.transportPolytope p q`. -/
theorem strictConvexOn_entropicTransportObjective (C : Matrix ι κ ℝ) {ε : ℝ} (hε : 0 < ε)
    (p : ι → ℝ) (q : κ → ℝ) :
    StrictConvexOn ℝ (Matrix.transportPolytope p q) (C.entropicTransportObjective ε p q) := by
  refine ⟨convex_transportPolytope p q, fun P hP Q hQ hPQ a b ha hb hab ↦ ?_⟩
  obtain ⟨hP0, _⟩ := Matrix.mem_transportPolytope.1 hP
  obtain ⟨hQ0, _⟩ := Matrix.mem_transportPolytope.1 hQ
  have hne : ∃ i j, P i j ≠ Q i j := by
    by_contra hall
    push Not at hall
    exact hPQ (Matrix.ext hall)
  obtain ⟨i₀, j₀, hij₀⟩ := hne
  have hcell_le : ∀ i j,
      ((a • P + b • Q) i j) * Real.log ((a • P + b • Q) i j) ≤
        a * (P i j * Real.log (P i j)) + b * (Q i j * Real.log (Q i j)) := fun i j ↦ by
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
      Real.strictConvexOn_mul_log.convexOn.2 (hP0 i j) (hQ0 i j) ha.le hb.le hab
  have hcell_lt :
      ((a • P + b • Q) i₀ j₀) * Real.log ((a • P + b • Q) i₀ j₀) <
        a * (P i₀ j₀ * Real.log (P i₀ j₀)) + b * (Q i₀ j₀ * Real.log (Q i₀ j₀)) := by
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
      Real.strictConvexOn_mul_log.2 (hP0 i₀ j₀) (hQ0 i₀ j₀) hij₀ ha hb hab
  have hsum_lt :
      ∑ i, ∑ j, ((a • P + b • Q) i j) * Real.log ((a • P + b • Q) i j) <
        a * ∑ i, ∑ j, P i j * Real.log (P i j) + b * ∑ i, ∑ j, Q i j * Real.log (Q i j) := by
    have hrhs :
        ∑ i, ∑ j, (a * (P i j * Real.log (P i j)) + b * (Q i j * Real.log (Q i j))) =
          a * ∑ i, ∑ j, P i j * Real.log (P i j) +
            b * ∑ i, ∑ j, Q i j * Real.log (Q i j) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [← hrhs]
    exact Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcell_le i j)
      ⟨i₀, Finset.mem_univ i₀,
        Finset.sum_lt_sum (fun j _ ↦ hcell_le i₀ j) ⟨j₀, Finset.mem_univ j₀, hcell_lt⟩⟩
  have hlin1 : ∑ i, ∑ j, C i j * (a • P + b • Q) i j =
      a * ∑ i, ∑ j, C i j * P i j + b * ∑ i, ∑ j, C i j * Q i j := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hlin2 : ∑ i, ∑ j, (a • P + b • Q) i j * Real.log (Matrix.vecMulVec p q i j) =
      a * ∑ i, ∑ j, P i j * Real.log (Matrix.vecMulVec p q i j) +
        b * ∑ i, ∑ j, Q i j * Real.log (Matrix.vecMulVec p q i j) := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [Matrix.entropicTransportObjective_def, Matrix.relEntropy_def,
    Finset.sum_sub_distrib, smul_eq_mul]
  rw [hlin1, hlin2]
  have hmul_lt := mul_lt_mul_of_pos_left hsum_lt hε
  nlinarith

/-- **Unique Gibbs-form minimizer and KL-projection characterization of entropic OT.**
For `ε > 0` and strictly positive equal-mass marginals `p, q`, the entropic optimal transport
problem admits a unique minimizer `P* ∈ Π(p, q)` which is a strictly positive diagonal scaling
`P*_{ij} = u_i K_{ij} v_j` of the Gibbs kernel `K_{ij} = exp(-C_{ij} / ε)`, equals the KL
projection of `refGibbsKernel C ε p q` onto `Π(p, q)`, and satisfies the exact Pythagorean
identity `C.entropicTransportObjective ε p q Q = C.entropicTransportValue ε p q + ε * D_KL(Q || P*)`
for every `Q ∈ Π(p, q)`. -/
theorem entropicOT_eq_gibbs_klProjection (C : Matrix ι κ ℝ) {ε : ℝ} (hε : 0 < ε)
    {p : ι → ℝ} {q : κ → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hmass : ∑ i, p i = ∑ j, q j) :
    ∃ P : Matrix ι κ ℝ,
      P ∈ Matrix.transportPolytope p q ∧
      C.entropicTransportObjective ε p q P = C.entropicTransportValue ε p q ∧
      (∀ Q ∈ Matrix.transportPolytope p q,
        C.entropicTransportObjective ε p q Q =
          C.entropicTransportValue ε p q + ε * Matrix.relEntropy Q P) ∧
      (∀ Q ∈ Matrix.transportPolytope p q,
        C.entropicTransportObjective ε p q Q = C.entropicTransportValue ε p q → Q = P) ∧
      ∃ (u : ι → ℝ) (v : κ → ℝ),
        (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
        Matrix.IsDiagonalScaling P (gibbsKernel C ε) u v ∧
        C.entropicTransportValue ε p q = ε * Matrix.relEntropy P (refGibbsKernel C ε p q) := by
  have hKpos : ∀ i j, 0 < gibbsKernel C ε i j := gibbsKernel_pos C ε
  obtain ⟨u, v, hu, hv, hrow, hcol⟩ := Matrix.exists_sinkhorn_scaling hKpos hp hq hmass
  let P : Matrix ι κ ℝ := Matrix.of fun i j ↦ u i * gibbsKernel C ε i j * v j
  have hPdiag : Matrix.IsDiagonalScaling P (gibbsKernel C ε) u v :=
    (Matrix.isDiagonalScaling_def P (gibbsKernel C ε) u v).2 fun _ _ ↦ rfl
  have hPpos : ∀ i j, 0 < P i j := hPdiag.pos hKpos hu hv
  have hPm : Matrix.HasMarginals P p q := hPdiag.hasMarginals p q hrow hcol
  have hPmem : P ∈ Matrix.transportPolytope p q :=
    Matrix.mem_transportPolytope.2 ⟨fun i j ↦ (hPpos i j).le, hPm⟩
  have hPref := isDiagonalScaling_refGibbsKernel_of_gibbsKernel C ε
    (fun i ↦ (hp i).ne') (fun j ↦ (hq j).ne') hPdiag
  have hpyth : ∀ Q ∈ Matrix.transportPolytope p q,
      C.entropicTransportObjective ε p q Q =
        C.entropicTransportObjective ε p q P + ε * Matrix.relEntropy Q P := by
    intro Q hQ
    obtain ⟨_, hQm⟩ := Matrix.mem_transportPolytope.1 hQ
    rw [entropicTransportObjective_eq_mul_relEntropy_refGibbs C hε.ne'
          (fun i ↦ (hp i).ne') (fun j ↦ (hq j).ne') Q,
      entropicTransportObjective_eq_mul_relEntropy_refGibbs C hε.ne'
          (fun i ↦ (hp i).ne') (fun j ↦ (hq j).ne') P,
      hPref.relEntropy_eq_relEntropy_add
        (fun i j ↦ (refGibbsKernel_pos C ε hp hq i j).ne')
        (fun i ↦ (div_pos (hu i) (hp i)).ne')
        (fun j ↦ (div_pos (hv j) (hq j)).ne') hPm hQm]
    ring
  have hmin : IsMinOn (C.entropicTransportObjective ε p q) (Matrix.transportPolytope p q) P := by
    refine isMinOn_iff.2 fun Q hQ ↦ ?_
    obtain ⟨hQ0, hQm⟩ := Matrix.mem_transportPolytope.1 hQ
    rw [hpyth Q hQ]
    have hmassQP : ∑ i, ∑ j, Q i j = ∑ i, ∑ j, P i j := by
      rw [hQm.sum_sum_eq, hPm.sum_sum_eq]
    have hkl := Matrix.relEntropy_nonneg hQ0 hPpos hmassQP
    nlinarith
  have hPeq : C.entropicTransportObjective ε p q P = C.entropicTransportValue ε p q :=
    (Matrix.entropicTransportValue_eq_of_isMinOn hPmem hmin).symm
  refine ⟨P, hPmem, hPeq, fun Q hQ ↦ ?_, fun Q hQ hQeq ↦ ?_, u, v, hu, hv, hPdiag, ?_⟩
  · rw [← hPeq]
    exact hpyth Q hQ
  · obtain ⟨hQ0, hQm⟩ := Matrix.mem_transportPolytope.1 hQ
    have hkl0 : Matrix.relEntropy Q P = 0 := by
      have h1 := hpyth Q hQ
      rw [hPeq, hQeq] at h1
      nlinarith
    have hmassQP : ∑ i, ∑ j, Q i j = ∑ i, ∑ j, P i j := by
      rw [hQm.sum_sum_eq, hPm.sum_sum_eq]
    exact (Matrix.relEntropy_eq_zero_iff hQ0 hPpos hmassQP).1 hkl0
  · rw [← hPeq, entropicTransportObjective_eq_mul_relEntropy_refGibbs C hε.ne'
      (fun i ↦ (hp i).ne') (fun j ↦ (hq j).ne') P]

end StrictConvexityAndProjection

/-! ### 4. Smooth Entropic Dual Objective and Schrödinger-Potential Equations -/

section SmoothDualAndSchrodinger

variable {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]

/-- The smooth unconstrained dual objective of finite entropic optimal transport at potentials
`f : ι → ℝ` and `g : κ → ℝ`:
`∑ i, p_i f_i + ∑ j, q_j g_j + ε (∑ i, p_i - ∑_{i,j} p_i q_j exp((f_i + g_j - C_{ij}) / ε))`. -/
def entropicDualObjective (C : Matrix ι κ ℝ) (ε : ℝ) (p : ι → ℝ) (q : κ → ℝ)
    (f : ι → ℝ) (g : κ → ℝ) : ℝ :=
  ∑ i, p i * f i + ∑ j, q j * g j +
    ε * (∑ i, p i - ∑ i, ∑ j, p i * q j * Real.exp ((f i + g j - C i j) / ε))

/-- Defining formula for `entropicDualObjective`. -/
theorem entropicDualObjective_def (C : Matrix ι κ ℝ) (ε : ℝ) (p : ι → ℝ) (q : κ → ℝ)
    (f : ι → ℝ) (g : κ → ℝ) :
    entropicDualObjective C ε p q f g =
      ∑ i, p i * f i + ∑ j, q j * g j +
        ε * (∑ i, p i - ∑ i, ∑ j, p i * q j * Real.exp ((f i + g j - C i j) / ε)) :=
  (rfl)

/-- Algebraic bridge identifying `entropicDualObjective` with `ε` times the `Matrix.relEntropyDual`
of `refGibbsKernel C ε p q`. -/
theorem entropicDualObjective_eq_mul_relEntropyDual (C : Matrix ι κ ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (p : ι → ℝ) (q : κ → ℝ) (f : ι → ℝ) (g : κ → ℝ) :
    entropicDualObjective C ε p q f g =
      ε * (refGibbsKernel C ε p q).relEntropyDual p q (fun i ↦ f i / ε) (fun j ↦ g j / ε) := by
  rw [entropicDualObjective_def, Matrix.relEntropyDual_def]
  have h1 : ε * ∑ i, p i * (f i / ε) = ∑ i, p i * f i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hε]
  have h2 : ε * ∑ j, q j * (g j / ε) = ∑ j, q j * g j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hε]
  have h3 : ∑ i, ∑ j, Real.exp (f i / ε) * refGibbsKernel C ε p q i j * Real.exp (g j / ε) =
      ∑ i, ∑ j, p i * q j * Real.exp ((f i + g j - C i j) / ε) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [refGibbsKernel_apply]
    have hexp : Real.exp (f i / ε) * Real.exp (-C i j / ε) * Real.exp (g j / ε) =
        Real.exp ((f i + g j - C i j) / ε) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc Real.exp (f i / ε) * (p i * Real.exp (-C i j / ε) * q j) * Real.exp (g j / ε)
        = p i * q j * (Real.exp (f i / ε) * Real.exp (-C i j / ε) * Real.exp (g j / ε)) := by
          ring
      _ = p i * q j * Real.exp ((f i + g j - C i j) / ε) := by rw [hexp]
  rw [h3]
  linarith

/-- **Smooth entropic weak duality.**
For every `f : ι → ℝ` and `g : κ → ℝ`,
`entropicDualObjective C ε p q f g ≤ C.entropicTransportValue ε p q`. -/
theorem entropicDualObjective_le_entropicTransportValue (C : Matrix ι κ ℝ) {ε : ℝ} (hε : 0 < ε)
    {p : ι → ℝ} {q : κ → ℝ} (h : (Matrix.transportPolytope p q).Nonempty)
    (f : ι → ℝ) (g : κ → ℝ) :
    entropicDualObjective C ε p q f g ≤ C.entropicTransportValue ε p q := by
  rw [entropicDualObjective_def]
  exact Matrix.le_entropicTransportValue hε h f g

private lemma schrodinger_potential_eq_neg_mul_log {α : Type*} [Fintype α] {ε pi : ℝ}
    (hε : ε ≠ 0) (hpi : pi ≠ 0) (fi : ℝ) (g : α → ℝ) (c : α → ℝ) (q : α → ℝ)
    (hrow : ∑ j, pi * q j * Real.exp ((fi + g j - c j) / ε) = pi) :
    fi = -ε * Real.log (∑ j, q j * Real.exp ((g j - c j) / ε)) := by
  have hfact : ∑ j, pi * q j * Real.exp ((fi + g j - c j) / ε) =
      pi * Real.exp (fi / ε) * ∑ j, q j * Real.exp ((g j - c j) / ε) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsp : (fi + g j - c j) / ε = fi / ε + (g j - c j) / ε := by ring
    rw [hsp, Real.exp_add]
    ring
  rw [hfact] at hrow
  have hmul1 : Real.exp (fi / ε) * ∑ j, q j * Real.exp ((g j - c j) / ε) = 1 :=
    mul_left_cancel₀ hpi (by linarith)
  have hsum_eq : ∑ j, q j * Real.exp ((g j - c j) / ε) = Real.exp (-(fi / ε)) := by
    rw [Real.exp_neg]
    exact eq_inv_of_mul_eq_one_right hmul1
  rw [hsum_eq, Real.log_exp]
  field_simp [hε]

/-- **Strong entropic duality and Schrödinger-potential optimality equations.**
For `ε > 0` and strictly positive equal-mass marginals `p, q`, there exist Schrödinger potentials
`f : ι → ℝ` and `g : κ → ℝ` satisfying the exact soft-min (log-sum-exp) optimality equations,
achieving zero duality gap `entropicDualObjective C ε p q f g = C.entropicTransportValue ε p q`,
and generating the unique optimal Gibbs plan `P*_{ij} = p_i q_j exp((f_i + g_j - C_{ij}) / ε)`. -/
theorem exists_schrodingerPotentials_strongDuality (C : Matrix ι κ ℝ) {ε : ℝ} (hε : 0 < ε)
    {p : ι → ℝ} {q : κ → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hmass : ∑ i, p i = ∑ j, q j) :
    ∃ (f : ι → ℝ) (g : κ → ℝ),
      (∀ i, f i = -ε * Real.log (∑ j, q j * Real.exp ((g j - C i j) / ε))) ∧
      (∀ j, g j = -ε * Real.log (∑ i, p i * Real.exp ((f i - C i j) / ε))) ∧
      entropicDualObjective C ε p q f g = C.entropicTransportValue ε p q ∧
      (Matrix.of fun i j ↦ p i * q j * Real.exp ((f i + g j - C i j) / ε)) ∈
        Matrix.transportPolytope p q ∧
      C.entropicTransportObjective ε p q
          (Matrix.of fun i j ↦ p i * q j * Real.exp ((f i + g j - C i j) / ε)) =
        C.entropicTransportValue ε p q := by
  obtain ⟨P, hPmem, hPeq, -, -, u, v, hu, hv, hPdiag, hcostEq⟩ :=
    entropicOT_eq_gibbs_klProjection C hε hp hq hmass
  obtain ⟨hProw, hPcol⟩ :=
    (Matrix.hasMarginals_def P p q).1 (Matrix.mem_transportPolytope.1 hPmem).2
  let f : ι → ℝ := fun i ↦ ε * Real.log (u i / p i)
  let g : κ → ℝ := fun j ↦ ε * Real.log (v j / q j)
  have hf_div : ∀ i, f i / ε = Real.log (u i / p i) := fun i ↦ by
    dsimp only [f]
    field_simp [hε.ne']
  have hg_div : ∀ j, g j / ε = Real.log (v j / q j) := fun j ↦ by
    dsimp only [g]
    field_simp [hε.ne']
  have hP_eq_fg : ∀ i j, P i j = p i * q j * Real.exp ((f i + g j - C i j) / ε) := by
    intro i j
    have hsplit : (f i + g j - C i j) / ε = f i / ε + g j / ε + (-C i j / ε) := by ring
    rw [hsplit, Real.exp_add, Real.exp_add, hf_div, hg_div,
      Real.exp_log (div_pos (hu i) (hp i)), Real.exp_log (div_pos (hv j) (hq j)),
      (Matrix.isDiagonalScaling_def P (gibbsKernel C ε) u v).1 hPdiag i j, gibbsKernel_apply]
    have hpi := (hp i).ne'
    have hqj := (hq j).ne'
    field_simp [hpi, hqj]
  have hPmat : (Matrix.of fun i j ↦ p i * q j * Real.exp ((f i + g j - C i j) / ε)) = P :=
    Matrix.ext fun i j ↦ (hP_eq_fg i j).symm
  have hPref := isDiagonalScaling_refGibbsKernel_of_gibbsKernel C ε
    (fun i ↦ (hp i).ne') (fun j ↦ (hq j).ne') hPdiag
  have hdual_eq : entropicDualObjective C ε p q f g = C.entropicTransportValue ε p q := by
    rw [entropicDualObjective_eq_mul_relEntropyDual C hε.ne', hcostEq]
    have hfun_f : (fun i ↦ f i / ε) = fun i ↦ Real.log (u i / p i) := funext hf_div
    have hfun_g : (fun j ↦ g j / ε) = fun j ↦ Real.log (v j / q j) := funext hg_div
    rw [hfun_f, hfun_g,
      hPref.relEntropyDual_eq_relEntropy (fun i ↦ div_pos (hu i) (hp i))
        (fun j ↦ div_pos (hv j) (hq j)) (Matrix.mem_transportPolytope.1 hPmem).2]
  refine ⟨f, g, fun i ↦ ?_, fun j ↦ ?_, hdual_eq, hPmat ▸ hPmem, hPmat ▸ hPeq⟩
  · refine schrodinger_potential_eq_neg_mul_log hε.ne' (hp i).ne' (f i) g (C i) q ?_
    simpa only [← hP_eq_fg i] using hProw i
  · refine schrodinger_potential_eq_neg_mul_log hε.ne' (hq j).ne' (g j) f (fun i ↦ C i j) p ?_
    have hcol' : ∑ i, q j * p i * Real.exp ((g j + f i - C i j) / ε) = q j := by
      simpa only [mul_comm (q j) (p _), add_comm (g j) (f _), ← hP_eq_fg _ j] using hPcol j
    exact hcol'

end SmoothDualAndSchrodinger

/-! ### 5. Quantitative Regularization Sandwich and Zero-Temperature Limit -/

section RegularizationSandwich

variable {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]

private theorem neg_sum_mul_log_le_log_card [Nonempty ι] {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) :
    -(∑ i, p i * Real.log (p i)) ≤ Real.log (Fintype.card ι : ℝ) := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hinv_pos : (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹ := inv_pos.2 hcard
  have hpt : ∀ i : ι, (p i - (Fintype.card ι : ℝ)⁻¹) * (Real.log (Fintype.card ι : ℝ)⁻¹ + 1) ≤
      p i * Real.log (p i) - (Fintype.card ι : ℝ)⁻¹ * Real.log (Fintype.card ι : ℝ)⁻¹ :=
    fun i ↦ Real.mul_log_sub_mul_log_ge hinv_pos (hp i)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
  have hlhs : ∑ i : ι, (p i - (Fintype.card ι : ℝ)⁻¹) *
      (Real.log (Fintype.card ι : ℝ)⁻¹ + 1) = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hp1, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_inv_cancel₀ hcard.ne', sub_self, zero_mul]
  have hconst : ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ * Real.log (Fintype.card ι : ℝ)⁻¹ =
      -Real.log (Fintype.card ι : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hcard.ne', one_mul, Real.log_inv]
  rw [hlhs, Finset.sum_sub_distrib, hconst, sub_neg_eq_add] at hsum
  linarith

/-- Every feasible coupling `P ∈ Matrix.transportPolytope p q` has relative entropy against the
independent product coupling bounded above by `min(H(p), H(q))`. -/
theorem relEntropy_vecMulVec_le_min_entropy {p : ι → ℝ} {q : κ → ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ Matrix.transportPolytope p q) :
    Matrix.relEntropy P (Matrix.vecMulVec p q) ≤
      min (-(∑ i, p i * Real.log (p i))) (-(∑ j, q j * Real.log (q j))) := by
  obtain ⟨hP0, hPm⟩ := Matrix.mem_transportPolytope.1 hP
  obtain ⟨hProw, hPcol⟩ := (Matrix.hasMarginals_def P p q).1 hPm
  have hmarg := sum_sum_mul_log_vecMulVec hP
  have hrel : Matrix.relEntropy P (Matrix.vecMulVec p q) =
      ∑ i, ∑ j, P i j * Real.log (P i j) -
        (∑ i, p i * Real.log (p i) + ∑ j, q j * Real.log (q j)) := by
    rw [Matrix.relEntropy_def]
    simp only [Finset.sum_sub_distrib, hmarg]
  have hle_row : ∑ i, ∑ j, P i j * Real.log (P i j) ≤ ∑ i, p i * Real.log (p i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc ∑ j, P i j * Real.log (P i j)
        ≤ ∑ j, P i j * Real.log (p i) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rcases (hP0 i j).eq_or_lt with h0 | hpos
          · simp [← h0]
          · exact mul_le_mul_of_nonneg_left
              (Real.log_le_log hpos (hPm.apply_le hP0 i j).1) hpos.le
      _ = p i * Real.log (p i) := by rw [← Finset.sum_mul, hProw i]
  have hle_col : ∑ i, ∑ j, P i j * Real.log (P i j) ≤ ∑ j, q j * Real.log (q j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc ∑ i, P i j * Real.log (P i j)
        ≤ ∑ i, P i j * Real.log (q j) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rcases (hP0 i j).eq_or_lt with h0 | hpos
          · simp [← h0]
          · exact mul_le_mul_of_nonneg_left
              (Real.log_le_log hpos (hPm.apply_le hP0 i j).2) hpos.le
      _ = q j * Real.log (q j) := by rw [← Finset.sum_mul, hPcol j]
  rw [hrel, le_min_iff]
  exact ⟨by linarith, by linarith⟩

/-- Sharper Shannon-entropy upper bound on the regularization bias:
`OT_ε(p, q) - OT_0(p, q) ≤ ε * min(H(p), H(q))`. -/
theorem entropicOT_sub_unregularized_le_min_entropy (C : Matrix ι κ ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    {p : ι → ℝ} {q : κ → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1) :
    C.entropicTransportValue ε p q - unregularizedOTCost C p q ≤
      ε * min (-(∑ i, p i * Real.log (p i))) (-(∑ j, q j * Real.log (q j))) := by
  obtain ⟨P₀, hP₀mem, hP₀eq, -⟩ :=
    exists_unregularizedOTCost_attained C ⟨_, vecMulVec_mem_transportPolytope hp hq hp1 hq1⟩
  have hle := Matrix.entropicTransportValue_le_entropicTransportObjective (C := C) (ε := ε) hP₀mem
  rw [Matrix.entropicTransportObjective_def, ← discreteTransportCost_def, hP₀eq] at hle
  have hkl := mul_le_mul_of_nonneg_left (relEntropy_vecMulVec_le_min_entropy hP₀mem) hε
  linarith

/-- **Quantitative regularization sandwich for finite entropic optimal transport.**
For `ε ≥ 0` and probability vectors `p, q` on finite index sets `ι` (size `m`) and `κ` (size `n`),
`0 ≤ OT_ε(p, q) - OT_0(p, q) ≤ ε * log(m * n)`. -/
theorem entropicOT_sub_unregularized_sandwich (C : Matrix ι κ ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    {p : ι → ℝ} {q : κ → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1) :
    0 ≤ C.entropicTransportValue ε p q - unregularizedOTCost C p q ∧
      C.entropicTransportValue ε p q - unregularizedOTCost C p q ≤
        ε * Real.log ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) := by
  have hι : Nonempty ι :=
    Finset.univ_nonempty_iff.1 (Finset.nonempty_of_sum_ne_zero (by rw [hp1]; exact one_ne_zero))
  have hκ : Nonempty κ :=
    Finset.univ_nonempty_iff.1 (Finset.nonempty_of_sum_ne_zero (by rw [hq1]; exact one_ne_zero))
  have hne : (Matrix.transportPolytope p q).Nonempty :=
    ⟨_, vecMulVec_mem_transportPolytope hp hq hp1 hq1⟩
  have hlower : unregularizedOTCost C p q ≤ C.entropicTransportValue ε p q := by
    rw [Matrix.entropicTransportValue_def]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    obtain ⟨hP0, hPm⟩ := Matrix.mem_transportPolytope.1 hP
    have hprod_mem := vecMulVec_mem_transportPolytope hp hq hp1 hq1
    have hsupp : ∀ i j, Matrix.vecMulVec p q i j = 0 → P i j = 0 := by
      intro i j hij
      rw [Matrix.vecMulVec_apply, mul_eq_zero] at hij
      rcases hij with hpi | hqj
      · exact le_antisymm (hpi ▸ (hPm.apply_le hP0 i j).1) (hP0 i j)
      · exact le_antisymm (hqj ▸ (hPm.apply_le hP0 i j).2) (hP0 i j)
    have hmass : ∑ i, ∑ j, P i j = ∑ i, ∑ j, Matrix.vecMulVec p q i j := by
      rw [hPm.sum_sum_eq, (Matrix.mem_transportPolytope.1 hprod_mem).2.sum_sum_eq]
    have hkl0 : 0 ≤ Matrix.relEntropy P (Matrix.vecMulVec p q) :=
      Matrix.relEntropy_nonneg_of_nonneg hP0 (fun i j ↦ mul_nonneg (hp i) (hq j)) hsupp hmass
    have hbase := unregularizedOTCost_le C hP
    rw [Matrix.entropicTransportObjective_def, ← discreteTransportCost_def]
    nlinarith
  have hcardκ : (1 : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast Fintype.card_pos (α := κ)
  have hlogκ_nn : 0 ≤ Real.log (Fintype.card κ : ℝ) := Real.log_nonneg hcardκ
  have hsharp := entropicOT_sub_unregularized_le_min_entropy C hε hp hq hp1 hq1
  have hmin_le : min (-(∑ i, p i * Real.log (p i))) (-(∑ j, q j * Real.log (q j))) ≤
      Real.log ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) := by
    rw [Real.log_mul (by positivity) (by positivity)]
    exact (min_le_left _ _).trans
      ((neg_sum_mul_log_le_log_card hp hp1).trans (by linarith))
  refine ⟨by linarith, hsharp.trans (mul_le_mul_of_nonneg_left hmin_le hε)⟩

/-- **Zero-temperature convergence (`ε → 0⁺`).**
The entropic optimal transport cost converges to the unregularized optimal transport cost as
`ε → 0⁺`. -/
theorem tendsto_entropicTransportValue_nhdsGT_zero (C : Matrix ι κ ℝ)
    {p : ι → ℝ} {q : κ → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1) :
    Tendsto (fun ε ↦ C.entropicTransportValue ε p q) (𝓝[>] 0)
      (𝓝 (unregularizedOTCost C p q)) := by
  have hlow : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      unregularizedOTCost C p q ≤ C.entropicTransportValue ε p q := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    linarith [(entropicOT_sub_unregularized_sandwich C hε.le hp hq hp1 hq1).1]
  have hhigh : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      C.entropicTransportValue ε p q ≤
        unregularizedOTCost C p q + ε * Real.log ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    linarith [(entropicOT_sub_unregularized_sandwich C hε.le hp hq hp1 hq1).2]
  have htop_lim : Tendsto
      (fun ε : ℝ ↦
        unregularizedOTCost C p q + ε * Real.log ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)))
      (𝓝[>] 0) (𝓝 (unregularizedOTCost C p q)) := by
    have h0 : Tendsto (fun ε : ℝ ↦
        unregularizedOTCost C p q + ε * Real.log ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)))
        (𝓝 0) (𝓝 (unregularizedOTCost C p q +
          0 * Real.log ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)))) :=
      tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)
    simpa only [zero_mul, add_zero] using h0.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop_lim hlow hhigh

end RegularizationSandwich

/-! ### 6. Birkhoff Hilbert-Projective-Metric Contraction of Sinkhorn–Knopp Iterations -/

section BirkhoffSinkhornContraction

variable {ι : Type u} {κ : Type v} [Fintype ι] [Fintype κ]

private lemma sinkhorn_birkhoff_contraction_of_diam_div_four_le (C : Matrix ι κ ℝ)
    {ε r : ℝ} (hdiam : (gibbsKernel C ε).projectiveDiameter / 4 ≤ r)
    {p : ι → ℝ} {q : κ → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) :
    0 ≤ Real.tanh r ∧
      Real.tanh r < 1 ∧
      Real.tanh ((gibbsKernel C ε).projectiveDiameter / 4) ≤ Real.tanh r ∧
      (∀ (x y : κ → ℝ), (∀ j, 0 < x j) → (∀ j, 0 < y j) →
        TauCeti.hilbertProjectiveDist
            ((gibbsKernel C ε).sinkhornUpdate p x)
            ((gibbsKernel C ε).sinkhornUpdate p y) ≤
          Real.tanh r * TauCeti.hilbertProjectiveDist x y) ∧
      (∀ (u v : ι → ℝ), (∀ i, 0 < u i) → (∀ i, 0 < v i) → ∀ n : ℕ,
        TauCeti.hilbertProjectiveDist
            (((gibbsKernel C ε).sinkhornStep p q)^[n] u)
            (((gibbsKernel C ε).sinkhornStep p q)^[n] v) ≤
          Real.tanh r ^ (2 * n) * TauCeti.hilbertProjectiveDist u v) := by
  have hrate : Real.tanh ((gibbsKernel C ε).projectiveDiameter / 4) ≤ Real.tanh r :=
    Real.tanh_strictMono.monotone hdiam
  have hrate_nn : 0 ≤ Real.tanh ((gibbsKernel C ε).projectiveDiameter / 4) :=
    Matrix.tanh_projectiveDiameter_div_four_nonneg (gibbsKernel C ε)
  refine ⟨hrate_nn.trans hrate, Real.tanh_lt_one _, hrate, fun x y hx hy ↦ ?_, fun u v hu hv n ↦ ?_⟩
  · exact (Matrix.hilbertProjectiveDist_sinkhornUpdate_le (gibbsKernel_pos C ε)
      p hx hy).trans
      (mul_le_mul_of_nonneg_right hrate (TauCeti.hilbertProjectiveDist_nonneg x y))
  · exact (Matrix.hilbertProjectiveDist_sinkhornStep_iterate_le (gibbsKernel_pos C ε)
      hp hq hu hv n).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hrate_nn hrate (2 * n))
        (TauCeti.hilbertProjectiveDist_nonneg u v))

/-- **Birkhoff Hilbert-projective-metric geometric contraction of Sinkhorn–Knopp iterations
(nonnegative bounded cost `0 ≤ C_{ij} ≤ M`).**
For `ε > 0`, nonnegative cost `0 ≤ C_{ij} ≤ M`, and strictly positive marginals `p, q`, the
contraction factor satisfies `0 ≤ tanh(M / (2ε)) < 1`, each Sinkhorn half-step contracts Hilbert's
projective metric by `tanh(M / (2ε))`, and `n` full alternating Sinkhorn steps contract by
`tanh(M / (2ε)) ^ (2 * n)`. -/
theorem sinkhorn_birkhoff_hilbert_contraction (C : Matrix ι κ ℝ) {ε M : ℝ} (hε : 0 < ε)
    (hM : 0 ≤ M) (hC0 : ∀ i j, 0 ≤ C i j) (hCM : ∀ i j, C i j ≤ M)
    {p : ι → ℝ} {q : κ → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) :
    0 ≤ Real.tanh (M / (2 * ε)) ∧
      Real.tanh (M / (2 * ε)) < 1 ∧
      Real.tanh ((gibbsKernel C ε).projectiveDiameter / 4) ≤ Real.tanh (M / (2 * ε)) ∧
      (∀ (x y : κ → ℝ), (∀ j, 0 < x j) → (∀ j, 0 < y j) →
        TauCeti.hilbertProjectiveDist
            ((gibbsKernel C ε).sinkhornUpdate p x)
            ((gibbsKernel C ε).sinkhornUpdate p y) ≤
          Real.tanh (M / (2 * ε)) * TauCeti.hilbertProjectiveDist x y) ∧
      (∀ (u v : ι → ℝ), (∀ i, 0 < u i) → (∀ i, 0 < v i) → ∀ n : ℕ,
        TauCeti.hilbertProjectiveDist
            (((gibbsKernel C ε).sinkhornStep p q)^[n] u)
            (((gibbsKernel C ε).sinkhornStep p q)^[n] v) ≤
          Real.tanh (M / (2 * ε)) ^ (2 * n) * TauCeti.hilbertProjectiveDist u v) := by
  have hdiam : (gibbsKernel C ε).projectiveDiameter ≤ 2 * M / ε := by
    simpa only [sub_zero] using projectiveDiameter_gibbsKernel_le C hε hC0 hCM hM
  refine sinkhorn_birkhoff_contraction_of_diam_div_four_le C ?_ hp hq
  have hdiv : (gibbsKernel C ε).projectiveDiameter / 4 ≤ (2 * M / ε) / 4 :=
    div_le_div_of_nonneg_right hdiam (by norm_num)
  linarith [show (2 * M / ε) / 4 = M / (2 * ε) by ring]

/-- **Signed-cost Birkhoff contraction of Sinkhorn–Knopp iterations (`|C_{ij}| ≤ M`).**
For arbitrary signed costs bounded by `|C_{ij}| ≤ M`, the contraction factor satisfies
`0 ≤ tanh(M / ε) < 1`, each Sinkhorn half-step contracts Hilbert's projective metric by
`tanh(M / ε)`, and `n` full alternating Sinkhorn steps contract by `tanh(M / ε) ^ (2 * n)`. -/
theorem sinkhorn_birkhoff_hilbert_contraction_signed (C : Matrix ι κ ℝ) {ε M : ℝ} (hε : 0 < ε)
    (hM : 0 ≤ M) (hCM : ∀ i j, |C i j| ≤ M)
    {p : ι → ℝ} {q : κ → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) :
    0 ≤ Real.tanh (M / ε) ∧
      Real.tanh (M / ε) < 1 ∧
      Real.tanh ((gibbsKernel C ε).projectiveDiameter / 4) ≤ Real.tanh (M / ε) ∧
      (∀ (x y : κ → ℝ), (∀ j, 0 < x j) → (∀ j, 0 < y j) →
        TauCeti.hilbertProjectiveDist
            ((gibbsKernel C ε).sinkhornUpdate p x)
            ((gibbsKernel C ε).sinkhornUpdate p y) ≤
          Real.tanh (M / ε) * TauCeti.hilbertProjectiveDist x y) ∧
      (∀ (u v : ι → ℝ), (∀ i, 0 < u i) → (∀ i, 0 < v i) → ∀ n : ℕ,
        TauCeti.hilbertProjectiveDist
            (((gibbsKernel C ε).sinkhornStep p q)^[n] u)
            (((gibbsKernel C ε).sinkhornStep p q)^[n] v) ≤
          Real.tanh (M / ε) ^ (2 * n) * TauCeti.hilbertProjectiveDist u v) := by
  have hmin : ∀ i j, -M ≤ C i j := fun i j ↦ (abs_le.1 (hCM i j)).1
  have hmax : ∀ i j, C i j ≤ M := fun i j ↦ (abs_le.1 (hCM i j)).2
  have hdiam : (gibbsKernel C ε).projectiveDiameter ≤ 4 * M / ε := by
    have h := projectiveDiameter_gibbsKernel_le C hε hmin hmax (by linarith)
    linarith [show 2 * (M - -M) / ε = 4 * M / ε by ring]
  refine sinkhorn_birkhoff_contraction_of_diam_div_four_le C ?_ hp hq
  have hdiv : (gibbsKernel C ε).projectiveDiameter / 4 ≤ (4 * M / ε) / 4 :=
    div_le_div_of_nonneg_right hdiam (by norm_num)
  linarith [show (4 * M / ε) / 4 = M / ε by ring]

/-- **Global convergence of Sinkhorn plans to the unique entropic OT minimizer.**
From any strictly positive starting scaling vector `u₀`, the Sinkhorn plans converge entrywise to
the unique Gibbs-form minimizer `P*` of `C.entropicTransportObjective ε p q`. -/
theorem tendsto_sinkhornPlan_gibbsKernel (C : Matrix ι κ ℝ) {ε : ℝ} (hε : 0 < ε)
    {p : ι → ℝ} {q : κ → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (hmass : ∑ i, p i = ∑ j, q j) {u₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    ∃ P : Matrix ι κ ℝ,
      P ∈ Matrix.transportPolytope p q ∧
      C.entropicTransportObjective ε p q P = C.entropicTransportValue ε p q ∧
      Tendsto (fun n ↦ (gibbsKernel C ε).sinkhornPlan p q
        (((gibbsKernel C ε).sinkhornStep p q)^[n] u₀)) atTop (𝓝 P) := by
  obtain ⟨P, hPmem, hPeq, -, -, u, v, -, hv, hPdiag, -⟩ :=
    entropicOT_eq_gibbs_klProjection C hε hp hq hmass
  exact ⟨P, hPmem, hPeq,
    Matrix.tendsto_sinkhornPlan_iterate (gibbsKernel_pos C ε) hp hPdiag
      (Matrix.mem_transportPolytope.1 hPmem).2 hv hu₀⟩

/-- **Log-domain Sinkhorn correspondence for the Gibbs kernel.**
With log-kernel `L_{ij} = -C_{ij} / ε`, exponentiating the log-domain Sinkhorn plan matches the
multiplicative Sinkhorn plan for `gibbsKernel C ε`. -/
theorem exp_logSinkhornPlan_gibbsKernel [Nonempty ι] [Nonempty κ] (C : Matrix ι κ ℝ) (ε : ℝ)
    {p : ι → ℝ} {q : κ → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (f : ι → ℝ) :
    ((Matrix.of fun i j ↦ -C i j / ε).logSinkhornPlan p q f).map Real.exp =
      (gibbsKernel C ε).sinkhornPlan p q (Real.exp ∘ f) := by
  rw [Matrix.exp_logSinkhornPlan _ hp hq f, ← gibbsKernel_eq_map_exp]

/-- **Iterated log-domain Sinkhorn correspondence for the Gibbs kernel.**
With log-kernel `L_{ij} = -C_{ij} / ε`, exponentiating the `n`-th log-domain Sinkhorn plan matches
the `n`-th multiplicative Sinkhorn plan for `gibbsKernel C ε`. -/
theorem exp_logSinkhornPlan_iterate_gibbsKernel [Nonempty ι] [Nonempty κ] (C : Matrix ι κ ℝ)
    (ε : ℝ) {p : ι → ℝ} {q : κ → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j)
    (f : ι → ℝ) (n : ℕ) :
    ((Matrix.of fun i j ↦ -C i j / ε).logSinkhornPlan p q
        (((Matrix.of fun i j ↦ -C i j / ε).logSinkhornStep p q)^[n] f)).map Real.exp =
      (gibbsKernel C ε).sinkhornPlan p q
        (((gibbsKernel C ε).sinkhornStep p q)^[n] (Real.exp ∘ f)) := by
  rw [exp_logSinkhornPlan_gibbsKernel C ε hp hq,
    Matrix.exp_logSinkhornStep_iterate _ hp hq f n, ← gibbsKernel_eq_map_exp]

end BirkhoffSinkhornContraction

/-! ### 7. Sharp `2 × 2` Attainment and Regularization-Bias Sanity Examples -/

section Examples

-- Sharp `2 × 2` Hamming witness (`C = [[0, 1], [1, 0]]`, uniform `p = (1/2, 1/2)`, `ε = 1`):
-- `OT_0 = 0`, explicit closed-form Gibbs minimizer `P*`, strict bias `OT_0 < OT_1`, and exact
-- Birkhoff projective-diameter attainment `Δ(K) = 2`, `tanh(Δ(K)/4) = tanh(1/2)`.
example :
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (0 : ℝ) else 1
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let c : ℝ := (2 * (1 + Real.exp (-1)))⁻¹
    let Pstar : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then c else c * Real.exp (-1)
    unregularizedOTCost C p p = 0 ∧
      Pstar ∈ Matrix.transportPolytope p p ∧
      C.entropicTransportObjective 1 p p Pstar = C.entropicTransportValue 1 p p ∧
      unregularizedOTCost C p p < C.entropicTransportValue 1 p p ∧
      (gibbsKernel C 1).projectiveDiameter = 2 ∧
      Real.tanh ((gibbsKernel C 1).projectiveDiameter / 4) = Real.tanh (1 / (2 * 1)) := by
  intro C p c Pstar
  have hp : ∀ i : Fin 2, 0 < p i := fun _ ↦ by norm_num [p]
  have hp1 : ∑ i : Fin 2, p i = 1 := by simp [p]
  have hden_pos : 0 < 1 + Real.exp (-1) := by positivity
  have hc_pos : 0 < c := inv_pos.2 (by positivity)
  have hP0_mem : (Matrix.of fun i j : Fin 2 ↦ if i = j then (1 / 2 : ℝ) else 0) ∈
      Matrix.transportPolytope p p := by
    refine Matrix.mem_transportPolytope.2
      ⟨fun i j ↦ ?_, (Matrix.hasMarginals_def _ _ _).2 ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
    · fin_cases i <;> fin_cases j <;> norm_num
    · fin_cases i <;> simp [p]
    · fin_cases j <;> simp [p]
  have hOT0 : unregularizedOTCost C p p = 0 := by
    refine le_antisymm ?_ ?_
    · have hle := unregularizedOTCost_le C hP0_mem
      have hval : discreteTransportCost C
          (Matrix.of fun i j : Fin 2 ↦ if i = j then (1 / 2 : ℝ) else 0) = 0 := by
        simp [discreteTransportCost_def, C]
      linarith
    · obtain ⟨P₀, hP₀mem, hP₀eq, -⟩ := exists_unregularizedOTCost_attained C ⟨_, hP0_mem⟩
      rw [← hP₀eq]
      exact discreteTransportCost_nonneg
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [C])
        (Matrix.mem_transportPolytope.1 hP₀mem).1
  have hPstar_diag : Matrix.IsDiagonalScaling Pstar (gibbsKernel C 1)
      (fun _ ↦ c) (fun _ ↦ 1) := by
    rw [Matrix.isDiagonalScaling_def]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Pstar, gibbsKernel_apply, C]
  have hPstar_mem : Pstar ∈ Matrix.transportPolytope p p := by
    refine Matrix.mem_transportPolytope.2
      ⟨fun i j ↦ ?_, (Matrix.hasMarginals_def _ _ _).2 ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
    · by_cases hij : i = j
      · simp [Pstar, hij, hc_pos.le]
      · simp only [Pstar, Matrix.of_apply, hij, ↓reduceIte]
        positivity
    · have hsum : c + c * Real.exp (-1) = 1 / 2 := by dsimp [c]; field_simp [hden_pos.ne']
      fin_cases i <;> simp [Pstar, p, Fin.sum_univ_two, hsum, add_comm]
    · have hsum : c + c * Real.exp (-1) = 1 / 2 := by dsimp [c]; field_simp [hden_pos.ne']
      fin_cases j <;> simp [Pstar, p, Fin.sum_univ_two, hsum, add_comm]
  have hPstar_opt : C.entropicTransportObjective 1 p p Pstar = C.entropicTransportValue 1 p p := by
    obtain ⟨P, hPmem, hPeq, -, -, u, v, hu, hv, hPdiag, -⟩ :=
      entropicOT_eq_gibbs_klProjection C zero_lt_one hp hp rfl
    have heq : Pstar = P := hPstar_diag.eq_of_hasMarginals hPdiag (gibbsKernel_pos C 1)
      (fun _ ↦ hc_pos) (fun _ ↦ zero_lt_one) hu hv
      (Matrix.mem_transportPolytope.1 hPstar_mem).2
      (Matrix.mem_transportPolytope.1 hPmem).2
    rw [heq, hPeq]
  have hstrict : unregularizedOTCost C p p < C.entropicTransportValue 1 p p := by
    rw [hOT0, ← hPstar_opt, Matrix.entropicTransportObjective_def, ← discreteTransportCost_def]
    have hcost_pos : 0 < discreteTransportCost C Pstar := by
      have hval : discreteTransportCost C Pstar = 2 * (c * Real.exp (-1)) := by
        simp [discreteTransportCost_def, C, Pstar, Fin.sum_univ_two]
        ring
      rw [hval]
      positivity
    have hprod_mem := vecMulVec_mem_transportPolytope (fun i ↦ (hp i).le) (fun j ↦ (hp j).le)
      hp1 hp1
    have hmass : ∑ i, ∑ j, Pstar i j = ∑ i, ∑ j, Matrix.vecMulVec p p i j := by
      rw [(Matrix.mem_transportPolytope.1 hPstar_mem).2.sum_sum_eq,
        (Matrix.mem_transportPolytope.1 hprod_mem).2.sum_sum_eq]
    have hkl_nn : 0 ≤ Matrix.relEntropy Pstar (Matrix.vecMulVec p p) :=
      Matrix.relEntropy_nonneg (Matrix.mem_transportPolytope.1 hPstar_mem).1
        (fun i j ↦ mul_pos (hp i) (hp j)) hmass
    linarith
  have hdiam : (gibbsKernel C 1).projectiveDiameter = 2 := by
    rw [Matrix.projectiveDiameter_fin_two]
    have hK00 : gibbsKernel C 1 0 0 = 1 := by simp [gibbsKernel_apply, C]
    have hK11 : gibbsKernel C 1 1 1 = 1 := by simp [gibbsKernel_apply, C]
    have hK01 : gibbsKernel C 1 0 1 = Real.exp (-1) := by simp [gibbsKernel_apply, C]
    have hK10 : gibbsKernel C 1 1 0 = Real.exp (-1) := by simp [gibbsKernel_apply, C]
    rw [hK00, hK11, hK01, hK10, mul_one, ← Real.exp_add, one_div, ← Real.exp_neg, Real.log_exp]
    norm_num
  have htanh : Real.tanh ((gibbsKernel C 1).projectiveDiameter / 4) = Real.tanh (1 / (2 * 1)) := by
    rw [hdiam]
    norm_num
  exact ⟨hOT0, hPstar_mem, hPstar_opt, hstrict, hdiam, htanh⟩

end Examples

end PaperLib.ProbabilityTheory.KantorovichDuality
