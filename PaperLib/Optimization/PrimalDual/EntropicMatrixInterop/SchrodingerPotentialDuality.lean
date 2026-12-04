/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Data.Matrix.EntropicTransport
public import TauCeti.Data.Matrix.Sinkhorn.Log
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Filter.Tendsto
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.OrderClosed
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.Data.Matrix.Sinkhorn.Rate

/-!
# Schrödinger Potential Duality, Sinkhorn Dual Ascent, and Zero-Temperature Limits

This module bridges the entropically regularised finite optimal transport API of
`TauCeti.Data.Matrix.EntropicTransport` with the relative-entropy duality and Sinkhorn–Knopp
scaling theory of `TauCeti.Data.Matrix.Scaling.Basic`, `TauCeti.Data.Matrix.Sinkhorn.Basic`,
`TauCeti.Data.Matrix.Sinkhorn.Log`, and `TauCeti.Data.Matrix.Sinkhorn.Rate`.

All results are proved under standard Lean axioms for arbitrary finite index types `ι` and `κ`.

## Main results

All public declarations live in `namespace PaperLib.Optimization.PrimalDual`.

### Objective decompositions, Pythagorean identity, and strict convexity
* `entropicObjective_eq_mul_relEntropy_gibbs`: reformulation via the bare Gibbs kernel
  `exp (-C i j / ε)` up to `-ε * (∑ i, a i * log (a i) + ∑ j, b j * log (b j))`.
* `entropicObjective_pythagorean`: Bregman / Csiszár Pythagorean identity at an optimal coupling.
* `entropicObjective_strictConvexOn`: strict convexity on `transportPolytope a b` for `0 < ε`.

### Gibbs diagonal scaling and Schrödinger potential characterizations
* `isMinOn_entropicTransportObjective_iff_isDiagonalScaling_gibbs`
* `isMinOn_entropicTransportObjective_iff_isDiagonalScaling_refGibbs`
* `isMinOn_entropicTransportObjective_iff_eq_exp_schrodinger`
* `existsUnique_entropicOptimalCoupling`
* `exists_entropicOptimalCoupling_gibbs_scaling`

### Strong duality via `Matrix.relEntropyDual`
* `mul_relEntropyDual_le_entropicTransportValue`
* `isGreatest_relEntropyDual_entropicTransportValue`
* `entropicTransportValue_eq_relEntropyDual`
* `exists_schrodingerPotentials_relEntropyDual_eq`
* `entropicTransportValue_eq_relEntropyDual_gibbs`

### Exact block coordinate maximization and monotone dual ascent of Sinkhorn updates
* `isMaxOn_relEntropyDual_rowUpdate` and `isMaxOn_relEntropyDual_colUpdate`
* `relEntropyDual_rowUpdate_ge` and `relEntropyDual_colUpdate_ge`
* `relEntropyDual_sinkhornStep_ge` and `relEntropyDual_logSinkhornStep_ge`
* `monotone_relEntropyDual_sinkhornStep_iterate`
* `tendsto_relEntropyDual_sinkhornStep_iterate_entropicTransportValue`

### Quantitative zero-temperature `ε log(m n)` sandwich, convergence, and sharpness
* `relEntropy_vecMulVec_le_min_log`
* `entropicTransport_zeroTemp_gap_bound_general_mass`
* `entropicTransport_zeroTemp_gap_bound_min` and `entropicTransport_zeroTemp_gap_bound`
* `entropicOptimalCoupling_cost_sub_unregularized_le`
* `tendsto_entropicTransportValue_nhdsGT_zero`
* `not_entropicTransport_zeroTemp_lower_of_neg_eps`

## References

* R. Sinkhorn and P. Knopp, *Concerning nonnegative matrices and doubly stochastic matrices*,
  Pacific J. Math. **21** (1967), 343–348, `doi:10.2140/pjm.1967.21.343`.
* G. Carlier, V. Duval, G. Peyré, and B. Schmitzer, *Convergence of entropic schemes for optimal
  transport and gradient flows*, SIAM J. Math. Anal. **49** (2017), 1385–1418,
  `doi:10.1137/15M1050264`.
* G. Peyré and M. Cuturi, *Computational Optimal Transport*, Foundations and Trends in Machine
  Learning **11** (2019), 355–607, `doi:10.1561/9781680835519`.
* M. Nutz and J. Wiesel, *Entropic optimal transport: convergence of potentials*, Probab. Theory
  Relat. Fields **184** (2022), 401–424, `doi:10.1007/s00440-021-01096-8`.
* C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften
  **338**, Springer, 2009, `doi:10.1007/978-3-540-71050-9`.
-/

public section

namespace PaperLib.Optimization.PrimalDual

open Matrix Real Filter Topology
open scoped BigOperators

section ObjectiveAndGeometry

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {a : ι → ℝ} {b : κ → ℝ} {ε : ℝ} {C P Q : Matrix ι κ ℝ}

/-- Unfolding bridge for the opaque `Matrix.transportPolytope` set. -/
private theorem transportPolytope_eq (a : ι → ℝ) (b : κ → ℝ) :
    transportPolytope a b = {P : Matrix ι κ ℝ | (∀ i j, 0 ≤ P i j) ∧ HasMarginals P a b} :=
  Set.ext fun _ ↦ mem_transportPolytope

/-- Factor `exp ((x + y - c) / ε)` into `exp (x / ε) * exp (-c / ε) * exp (y / ε)`. -/
private theorem exp_add_sub_div_eq_mul (x y c ε : ℝ) :
    Real.exp ((x + y - c) / ε) = Real.exp (x / ε) * Real.exp (-c / ε) * Real.exp (y / ε) := by
  have harg : (x + y - c) / ε = x / ε + (-c / ε) + y / ε := by ring
  rw [harg, Real.exp_add, Real.exp_add]

/-- Recover `u * exp (-c / ε) * v` from log-scaled Schrödinger potentials
`ε * log u` and `ε * log v`. -/
private theorem exp_mul_log_add_sub_div_eq_mul {u v ε : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hε : ε ≠ 0) (c : ℝ) :
    Real.exp ((ε * Real.log u + ε * Real.log v - c) / ε) = u * Real.exp (-c / ε) * v := by
  rw [exp_add_sub_div_eq_mul, mul_div_cancel_left₀ _ hε, mul_div_cancel_left₀ _ hε,
    Real.exp_log hu, Real.exp_log hv]

/-- For any coupling `P ∈ transportPolytope a b` and nonzero temperature `ε`, the regularised
transport objective equals `ε` times the relative entropy against the bare Gibbs kernel
`exp (-C i j / ε)` minus `ε` times the sum of marginal self-entropies. -/
theorem entropicObjective_eq_mul_relEntropy_gibbs (C : Matrix ι κ ℝ) (hε : ε ≠ 0)
    (hP : P ∈ transportPolytope a b) :
    C.entropicTransportObjective ε a b P =
      ε * relEntropy P (of fun i j ↦ Real.exp (-C i j / ε)) -
        ε * (∑ i, a i * Real.log (a i) + ∑ j, b j * Real.log (b j)) := by
  obtain ⟨hP0, hPm⟩ := mem_transportPolytope.1 hP
  have hcell (i : ι) (j : κ) :
      P i j * Real.log (vecMulVec a b i j) = P i j * (Real.log (a i) + Real.log (b j)) := by
    rcases (hP0 i j).eq_or_lt with h0 | hpos
    · simp [← h0]
    have hai : 0 < a i := hpos.trans_le (hPm.apply_le hP0 i j).1
    have hbj : 0 < b j := hpos.trans_le (hPm.apply_le hP0 i j).2
    rw [vecMulVec_apply, Real.log_mul hai.ne' hbj.ne']
  have hmarg : ∑ i, ∑ j, P i j * Real.log (vecMulVec a b i j) =
      ∑ i, a i * Real.log (a i) + ∑ j, b j * Real.log (b j) := by
    simp only [hcell]
    exact hPm.sum_sum_mul_add (fun i ↦ Real.log (a i)) (fun j ↦ Real.log (b j))
  have hgibbs : ε * relEntropy P (of fun i j ↦ Real.exp (-C i j / ε)) =
      ∑ i, ∑ j, C i j * P i j + ε * ∑ i, ∑ j, P i j * Real.log (P i j) := by
    simp only [relEntropy_def, of_apply, Real.log_exp, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp
    ring
  rw [entropicTransportObjective_def, relEntropy_def, hgibbs]
  simp only [Finset.sum_sub_distrib, hmarg]
  ring

/-- **Pythagorean identity for entropic optimal transport.** If `P` minimises
`C.entropicTransportObjective ε a b` over `transportPolytope a b` for `0 < ε` and strictly
positive marginals, then every feasible coupling `Q ∈ transportPolytope a b` satisfies
`obj Q = obj P + ε * relEntropy Q P`. -/
theorem entropicObjective_pythagorean (hε : 0 < ε) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hP : P ∈ transportPolytope a b)
    (hmin : IsMinOn (C.entropicTransportObjective ε a b) (transportPolytope a b) P)
    (hQ : Q ∈ transportPolytope a b) :
    C.entropicTransportObjective ε a b Q =
      C.entropicTransportObjective ε a b P + ε * relEntropy Q P := by
  obtain ⟨_, hPm⟩ := mem_transportPolytope.1 hP
  obtain ⟨_, hQm⟩ := mem_transportPolytope.1 hQ
  obtain ⟨f, g, hPfg⟩ := (isMinOn_entropicTransportObjective_iff hε ha hb hP).1 hmin
  let K : Matrix ι κ ℝ := of fun i j ↦ a i * b j * Real.exp (-C i j / ε)
  have hK : ∀ i j, K i j ≠ 0 := fun i j ↦
    (mul_pos (mul_pos (ha i) (hb j)) (Real.exp_pos _)).ne'
  have hdiag : IsDiagonalScaling P K (fun i ↦ Real.exp (f i / ε)) (fun j ↦ Real.exp (g j / ε)) :=
    (isDiagonalScaling_def _ _ _ _).2 fun i j ↦ by
      rw [hPfg i j, exp_add_sub_div_eq_mul]
      simp only [K, of_apply]
      ring
  have hpyth := hdiag.relEntropy_eq_relEntropy_add hK
    (fun i ↦ (Real.exp_pos _).ne') (fun j ↦ (Real.exp_pos _).ne') hPm hQm
  rw [C.entropicTransportObjective_eq_mul_relEntropy hε.ne' (fun i ↦ (ha i).ne')
        (fun j ↦ (hb j).ne') Q,
      C.entropicTransportObjective_eq_mul_relEntropy hε.ne' (fun i ↦ (ha i).ne')
        (fun j ↦ (hb j).ne') P]
  change ε * relEntropy Q K = ε * relEntropy P K + ε * relEntropy Q P
  rw [hpyth]
  ring

/-- For every positive temperature `ε > 0`, the entropic optimal transport objective is strictly
convex on the transport polytope `transportPolytope a b`. -/
theorem entropicObjective_strictConvexOn (C : Matrix ι κ ℝ) (hε : 0 < ε)
    (a : ι → ℝ) (b : κ → ℝ) :
    StrictConvexOn ℝ (transportPolytope a b) (C.entropicTransportObjective ε a b) := by
  refine ⟨transportPolytope_eq a b ▸ convex_setOf_nonneg_hasMarginals a b, ?_⟩
  intro P hP Q hQ hPQ s t hs ht hst
  obtain ⟨hP0, _⟩ := mem_transportPolytope.1 hP
  obtain ⟨hQ0, _⟩ := mem_transportPolytope.1 hQ
  -- Step 1: pick a coordinate where `P` and `Q` differ and separate linear vs entropy parts.
  have hne : ∃ i j, P i j ≠ Q i j := by
    by_contra hall
    push Not at hall
    exact hPQ (Matrix.ext fun i j ↦ hall i j)
  obtain ⟨i₀, j₀, hij₀⟩ := hne
  have hlin (M : Matrix ι κ ℝ) :
      C.entropicTransportObjective ε a b M =
        (∑ i, ∑ j, (C i j - ε * Real.log (vecMulVec a b i j)) * M i j) +
          ε * ∑ i, ∑ j, M i j * Real.log (M i j) := by
    simp only [entropicTransportObjective_def, relEntropy_def, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  -- Step 2: combine entrywise convexity of `x * log x` with strict inequality at `(i₀, j₀)`.
  have hle_entry (i : ι) (j : κ) :
      (s * P i j + t * Q i j) * Real.log (s * P i j + t * Q i j) ≤
        s * (P i j * Real.log (P i j)) + t * (Q i j * Real.log (Q i j)) := by
    simpa only [smul_eq_mul] using
      Real.convexOn_mul_log.2 (Set.mem_Ici.2 (hP0 i j)) (Set.mem_Ici.2 (hQ0 i j)) hs.le ht.le hst
  have hlt_entry :
      (s * P i₀ j₀ + t * Q i₀ j₀) * Real.log (s * P i₀ j₀ + t * Q i₀ j₀) <
        s * (P i₀ j₀ * Real.log (P i₀ j₀)) + t * (Q i₀ j₀ * Real.log (Q i₀ j₀)) := by
    simpa only [smul_eq_mul] using
      Real.strictConvexOn_mul_log.2 (Set.mem_Ici.2 (hP0 i₀ j₀)) (Set.mem_Ici.2 (hQ0 i₀ j₀))
        hij₀ hs ht hst
  have hrow_lt :
      ∑ j, (s * P i₀ j + t * Q i₀ j) * Real.log (s * P i₀ j + t * Q i₀ j) <
        ∑ j, (s * (P i₀ j * Real.log (P i₀ j)) + t * (Q i₀ j * Real.log (Q i₀ j))) :=
    Finset.sum_lt_sum (fun j _ ↦ hle_entry i₀ j) ⟨j₀, Finset.mem_univ j₀, hlt_entry⟩
  have hsum_lt :
      ∑ i, ∑ j, (s • P + t • Q) i j * Real.log ((s • P + t • Q) i j) <
        s * (∑ i, ∑ j, P i j * Real.log (P i j)) +
          t * (∑ i, ∑ j, Q i j * Real.log (Q i j)) := by
    have hrhs :
        s * (∑ i, ∑ j, P i j * Real.log (P i j)) +
          t * (∑ i, ∑ j, Q i j * Real.log (Q i j)) =
          ∑ i, ∑ j, (s * (P i j * Real.log (P i j)) + t * (Q i j * Real.log (Q i j))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [hrhs]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_lt_sum
      (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hle_entry i j)
      ⟨i₀, Finset.mem_univ i₀, hrow_lt⟩
  -- Step 3: recombine the affine term with `ε > 0` times the strict entropy inequality.
  have hlin_comb :
      ∑ i, ∑ j, (C i j - ε * Real.log (vecMulVec a b i j)) * (s • P + t • Q) i j =
        s * (∑ i, ∑ j, (C i j - ε * Real.log (vecMulVec a b i j)) * P i j) +
          t * (∑ i, ∑ j, (C i j - ε * Real.log (vecMulVec a b i j)) * Q i j) := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlin (s • P + t • Q), hlin P, hlin Q, hlin_comb]
  simp only [smul_eq_mul]
  nlinarith

end ObjectiveAndGeometry

section GibbsScalingCharacterization

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {a : ι → ℝ} {b : κ → ℝ} {ε : ℝ} {C P : Matrix ι κ ℝ}

/-- Helper: strictly positive marginals of equal total mass yield a nonempty transport polytope. -/
private theorem nonempty_transportPolytope_of_pos (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hmass : ∑ i, a i = ∑ j, b j) : (transportPolytope a b).Nonempty := by
  obtain ⟨P, hP0, hPm, _⟩ := exists_relEntropy_minOn_of_pos (0 : Matrix ι κ ℝ) a b ha hb hmass
  exact ⟨P, mem_transportPolytope.2 ⟨hP0, hPm⟩⟩

/-- Optimality of a coupling `P ∈ transportPolytope a b` is equivalent to `P` being a positive
diagonal scaling of the bare Gibbs kernel `exp (-C i j / ε)`. -/
theorem isMinOn_entropicTransportObjective_iff_isDiagonalScaling_gibbs
    (hε : 0 < ε) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hP : P ∈ transportPolytope a b) :
    IsMinOn (C.entropicTransportObjective ε a b) (transportPolytope a b) P ↔
      ∃ (u : ι → ℝ) (v : κ → ℝ), (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
        IsDiagonalScaling P (of fun i j ↦ Real.exp (-C i j / ε)) u v := by
  rw [isMinOn_entropicTransportObjective_iff hε ha hb hP]
  constructor
  · rintro ⟨f, g, hfg⟩
    refine ⟨fun i ↦ a i * Real.exp (f i / ε), fun j ↦ b j * Real.exp (g j / ε),
      fun i ↦ mul_pos (ha i) (Real.exp_pos _), fun j ↦ mul_pos (hb j) (Real.exp_pos _),
      (isDiagonalScaling_def _ _ _ _).2 fun i j ↦ ?_⟩
    rw [hfg i j, of_apply, exp_add_sub_div_eq_mul]
    ring
  · rintro ⟨u, v, hu, hv, huv⟩
    refine ⟨fun i ↦ ε * Real.log (u i / a i), fun j ↦ ε * Real.log (v j / b j), fun i j ↦ ?_⟩
    rw [(isDiagonalScaling_def _ _ _ _).1 huv i j, of_apply,
      exp_mul_log_add_sub_div_eq_mul (div_pos (hu i) (ha i)) (div_pos (hv j) (hb j)) hε.ne']
    have hai := (ha i).ne'
    have hbj := (hb j).ne'
    field_simp

/-- Optimality of a coupling `P ∈ transportPolytope a b` is equivalent to `P` being a positive
diagonal scaling of the reference Gibbs kernel `a i * b j * exp (-C i j / ε)`. -/
theorem isMinOn_entropicTransportObjective_iff_isDiagonalScaling_refGibbs
    (hε : 0 < ε) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hP : P ∈ transportPolytope a b) :
    IsMinOn (C.entropicTransportObjective ε a b) (transportPolytope a b) P ↔
      ∃ (u : ι → ℝ) (v : κ → ℝ), (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
        IsDiagonalScaling P (of fun i j ↦ a i * b j * Real.exp (-C i j / ε)) u v := by
  rw [isMinOn_entropicTransportObjective_iff hε ha hb hP]
  constructor
  · rintro ⟨f, g, hfg⟩
    refine ⟨fun i ↦ Real.exp (f i / ε), fun j ↦ Real.exp (g j / ε),
      fun _ ↦ Real.exp_pos _, fun _ ↦ Real.exp_pos _,
      (isDiagonalScaling_def _ _ _ _).2 fun i j ↦ ?_⟩
    rw [hfg i j, of_apply, exp_add_sub_div_eq_mul]
    ring
  · rintro ⟨u, v, hu, hv, huv⟩
    refine ⟨fun i ↦ ε * Real.log (u i), fun j ↦ ε * Real.log (v j), fun i j ↦ ?_⟩
    rw [(isDiagonalScaling_def _ _ _ _).1 huv i j, of_apply,
      exp_mul_log_add_sub_div_eq_mul (hu i) (hv j) hε.ne']
    ring

/-- Optimality of a coupling `P ∈ transportPolytope a b` is equivalent to the unreferenced
Schrödinger Gibbs representation `P i j = exp ((f i + g j - C i j) / ε)`. -/
theorem isMinOn_entropicTransportObjective_iff_eq_exp_schrodinger
    (hε : 0 < ε) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hP : P ∈ transportPolytope a b) :
    IsMinOn (C.entropicTransportObjective ε a b) (transportPolytope a b) P ↔
      ∃ (f : ι → ℝ) (g : κ → ℝ), ∀ i j, P i j = Real.exp ((f i + g j - C i j) / ε) := by
  rw [isMinOn_entropicTransportObjective_iff_isDiagonalScaling_gibbs hε ha hb hP]
  constructor
  · rintro ⟨u, v, hu, hv, huv⟩
    refine ⟨fun i ↦ ε * Real.log (u i), fun j ↦ ε * Real.log (v j), fun i j ↦ ?_⟩
    rw [(isDiagonalScaling_def _ _ _ _).1 huv i j, of_apply,
      exp_mul_log_add_sub_div_eq_mul (hu i) (hv j) hε.ne']
  · rintro ⟨f, g, hfg⟩
    refine ⟨fun i ↦ Real.exp (f i / ε), fun j ↦ Real.exp (g j / ε),
      fun _ ↦ Real.exp_pos _, fun _ ↦ Real.exp_pos _,
      (isDiagonalScaling_def _ _ _ _).2 fun i j ↦ ?_⟩
    rw [hfg i j, of_apply, exp_add_sub_div_eq_mul]

/-- For a positive temperature and strictly positive marginals of equal total mass, there exists a
unique entropic optimal coupling in `transportPolytope a b`. -/
theorem existsUnique_entropicOptimalCoupling (C : Matrix ι κ ℝ) (hε : 0 < ε)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hmass : ∑ i, a i = ∑ j, b j) :
    ∃! P : Matrix ι κ ℝ, P ∈ transportPolytope a b ∧
      IsMinOn (C.entropicTransportObjective ε a b) (transportPolytope a b) P := by
  obtain ⟨P, hP, hmin⟩ := exists_isMinOn_entropicTransportObjective C ε
    (nonempty_transportPolytope_of_pos ha hb hmass)
  exact ⟨P, ⟨hP, hmin⟩, fun Q ⟨hQ, hQmin⟩ ↦
    eq_of_isMinOn_entropicTransportObjective hε ha hb hQ hQmin hP hmin⟩

/-- Bundled existence of the unique strictly positive entropic optimal coupling, its positive
diagonal scaling factors on the bare Gibbs kernel, and its Schrödinger potentials achieving
`C.entropicTransportValue ε a b`. -/
theorem exists_entropicOptimalCoupling_gibbs_scaling (C : Matrix ι κ ℝ) (hε : 0 < ε)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hmass : ∑ i, a i = ∑ j, b j) :
    ∃ (P : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) (f : ι → ℝ) (g : κ → ℝ),
      P ∈ transportPolytope a b ∧
      (∀ i j, 0 < P i j) ∧
      IsMinOn (C.entropicTransportObjective ε a b) (transportPolytope a b) P ∧
      (∀ Q ∈ transportPolytope a b,
        IsMinOn (C.entropicTransportObjective ε a b) (transportPolytope a b) Q → Q = P) ∧
      (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
      IsDiagonalScaling P (of fun i j ↦ Real.exp (-C i j / ε)) u v ∧
      (∀ i j, P i j = a i * b j * Real.exp ((f i + g j - C i j) / ε)) ∧
      C.entropicTransportValue ε a b = ∑ i, a i * f i + ∑ j, b j * g j := by
  obtain ⟨P, ⟨hP, hmin⟩, huniq⟩ := existsUnique_entropicOptimalCoupling C hε ha hb hmass
  have hPpos := pos_of_isMinOn_entropicTransportObjective hε ha hb hP hmin
  obtain ⟨u, v, hu, hv, huv⟩ :=
    (isMinOn_entropicTransportObjective_iff_isDiagonalScaling_gibbs hε ha hb hP).1 hmin
  obtain ⟨f, g, hfg⟩ := (isMinOn_entropicTransportObjective_iff hε ha hb hP).1 hmin
  exact ⟨P, u, v, f, g, hP, hPpos, hmin, fun Q hQ hQmin ↦ huniq Q ⟨hQ, hQmin⟩, hu, hv, huv, hfg,
    entropicTransportValue_eq_of_eq_mul_exp hε hP hfg⟩

end GibbsScalingCharacterization

section StrongDuality

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {a : ι → ℝ} {b : κ → ℝ} {ε : ℝ} {C : Matrix ι κ ℝ}

/-- **Weak duality via `Matrix.relEntropyDual`.** For a positive temperature, strictly positive
marginals, and a nonempty transport polytope, `ε` times the relative-entropy dual against the
reference Gibbs kernel bounds `C.entropicTransportValue ε a b` from below. -/
theorem mul_relEntropyDual_le_entropicTransportValue (C : Matrix ι κ ℝ) (hε : 0 < ε)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (h : (transportPolytope a b).Nonempty)
    (f : ι → ℝ) (g : κ → ℝ) :
    ε * (of fun i j ↦ a i * b j * Real.exp (-C i j / ε)).relEntropyDual a b f g ≤
      C.entropicTransportValue ε a b := by
  obtain ⟨P, hP, hmin⟩ := exists_isMinOn_entropicTransportObjective C ε h
  obtain ⟨hP0, hPm⟩ := mem_transportPolytope.1 hP
  rw [entropicTransportValue_eq_of_isMinOn hP hmin,
    C.entropicTransportObjective_eq_mul_relEntropy hε.ne' (fun i ↦ (ha i).ne')
      (fun j ↦ (hb j).ne') P]
  exact mul_le_mul_of_nonneg_left
    (relEntropyDual_le_relEntropy (fun i j ↦ mul_pos (mul_pos (ha i) (hb j)) (Real.exp_pos _))
      hP0 hPm f g) hε.le

/-- `C.entropicTransportValue ε a b` is the greatest value attained by `ε * relEntropyDual` against
the reference Gibbs kernel over all potential pairs `(f, g)`. -/
theorem isGreatest_relEntropyDual_entropicTransportValue (C : Matrix ι κ ℝ) (hε : 0 < ε)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hmass : ∑ i, a i = ∑ j, b j) :
    IsGreatest
      (Set.range fun fg : (ι → ℝ) × (κ → ℝ) ↦
        ε * (of fun i j ↦ a i * b j * Real.exp (-C i j / ε)).relEntropyDual a b fg.1 fg.2)
      (C.entropicTransportValue ε a b) := by
  have hne := nonempty_transportPolytope_of_pos ha hb hmass
  obtain ⟨P, hP, hmin⟩ := exists_isMinOn_entropicTransportObjective C ε hne
  obtain ⟨_, hPm⟩ := mem_transportPolytope.1 hP
  obtain ⟨u, v, hu, hv, huv⟩ :=
    (isMinOn_entropicTransportObjective_iff_isDiagonalScaling_refGibbs hε ha hb hP).1 hmin
  refine ⟨⟨(fun i ↦ Real.log (u i), fun j ↦ Real.log (v j)), ?_⟩, ?_⟩
  · dsimp only
    rw [huv.relEntropyDual_eq_relEntropy hu hv hPm,
      ← C.entropicTransportObjective_eq_mul_relEntropy hε.ne' (fun i ↦ (ha i).ne')
          (fun j ↦ (hb j).ne') P,
      entropicTransportValue_eq_of_isMinOn hP hmin]
  · rintro _ ⟨⟨f, g⟩, rfl⟩
    exact mul_relEntropyDual_le_entropicTransportValue C hε ha hb hne f g

/-- **Strong duality.** For a positive temperature and strictly positive marginals of equal total
mass, `C.entropicTransportValue ε a b` equals the supremum of `ε * relEntropyDual` against the
reference Gibbs kernel. -/
theorem entropicTransportValue_eq_relEntropyDual (C : Matrix ι κ ℝ) (hε : 0 < ε)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hmass : ∑ i, a i = ∑ j, b j) :
    C.entropicTransportValue ε a b =
      sSup (Set.range fun fg : (ι → ℝ) × (κ → ℝ) ↦
        ε * (of fun i j ↦ a i * b j * Real.exp (-C i j / ε)).relEntropyDual a b
          fg.1 fg.2) :=
  (isGreatest_relEntropyDual_entropicTransportValue C hε ha hb hmass).csSup_eq.symm

/-- **Strong dual attainment.** There exist discrete Schrödinger log-scaling potentials `(f, g)`
for which `ε * relEntropyDual` against the reference Gibbs kernel equals
`C.entropicTransportValue ε a b`. -/
theorem exists_schrodingerPotentials_relEntropyDual_eq (C : Matrix ι κ ℝ) (hε : 0 < ε)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hmass : ∑ i, a i = ∑ j, b j) :
    ∃ (f : ι → ℝ) (g : κ → ℝ),
      ε * (of fun i j ↦ a i * b j * Real.exp (-C i j / ε)).relEntropyDual a b f g =
        C.entropicTransportValue ε a b := by
  obtain ⟨⟨f, g⟩, hfg⟩ := (isGreatest_relEntropyDual_entropicTransportValue C hε ha hb hmass).1
  exact ⟨f, g, hfg⟩

/-- **Strong duality with the bare Gibbs kernel.** Shifting potentials by `log a` and `log b`
identifies `C.entropicTransportValue ε a b` with the supremum of `ε * relEntropyDual` against the
bare Gibbs kernel `exp (-C i j / ε)` minus `ε` times the marginal self-entropies. -/
theorem entropicTransportValue_eq_relEntropyDual_gibbs (C : Matrix ι κ ℝ) (hε : 0 < ε)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) (hmass : ∑ i, a i = ∑ j, b j) :
    C.entropicTransportValue ε a b =
      sSup (Set.range fun fg : (ι → ℝ) × (κ → ℝ) ↦
        ε * (of fun i j ↦ Real.exp (-C i j / ε)).relEntropyDual a b fg.1 fg.2) -
        ε * (∑ i, a i * Real.log (a i) + ∑ j, b j * Real.log (b j)) := by
  have hshift (f : ι → ℝ) (g : κ → ℝ) :
      (of fun i j ↦ Real.exp (-C i j / ε)).relEntropyDual a b
          (fun i ↦ f i + Real.log (a i)) (fun j ↦ g j + Real.log (b j)) =
        (of fun i j ↦ a i * b j * Real.exp (-C i j / ε)).relEntropyDual a b f g +
          (∑ i, a i * Real.log (a i) + ∑ j, b j * Real.log (b j)) := by
    simp only [relEntropyDual_def, of_apply, Real.exp_add, Real.exp_log (ha _), Real.exp_log (hb _),
      mul_add, Finset.sum_add_distrib]
    have hsum :
        ∑ i, ∑ j, Real.exp (f i) * a i * Real.exp (-C i j / ε) * (Real.exp (g j) * b j) =
          ∑ i, ∑ j, Real.exp (f i) * (a i * b j * Real.exp (-C i j / ε)) * Real.exp (g j) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    ring
  have hne := nonempty_transportPolytope_of_pos ha hb hmass
  have hgr :
      IsGreatest
        (Set.range fun fg : (ι → ℝ) × (κ → ℝ) ↦
          ε * (of fun i j ↦ Real.exp (-C i j / ε)).relEntropyDual a b fg.1 fg.2)
        (C.entropicTransportValue ε a b +
          ε * (∑ i, a i * Real.log (a i) + ∑ j, b j * Real.log (b j))) := by
    obtain ⟨f₀, g₀, hfg₀⟩ := exists_schrodingerPotentials_relEntropyDual_eq C hε ha hb hmass
    refine ⟨⟨(fun i ↦ f₀ i + Real.log (a i), fun j ↦ g₀ j + Real.log (b j)), ?_⟩, ?_⟩
    · dsimp only
      rw [hshift f₀ g₀, mul_add, hfg₀]
    · rintro _ ⟨⟨f, g⟩, rfl⟩
      dsimp only
      have hback := hshift (fun i ↦ f i - Real.log (a i)) (fun j ↦ g j - Real.log (b j))
      simp only [sub_add_cancel] at hback
      rw [hback, mul_add]
      linarith [mul_relEntropyDual_le_entropicTransportValue C hε ha hb hne
        (fun i ↦ f i - Real.log (a i)) (fun j ↦ g j - Real.log (b j))]
  rw [hgr.csSup_eq]
  ring

end StrongDuality

section SinkhornDualAscent

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Transpose symmetry of `relEntropyDual` up to the potential-independent mass difference
`∑ j, b j - ∑ i, a i`. -/
private theorem relEntropyDual_transpose (K : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (f : ι → ℝ) (g : κ → ℝ) :
    Kᵀ.relEntropyDual b a g f = K.relEntropyDual a b f g + (∑ j, b j - ∑ i, a i) := by
  simp only [relEntropyDual_def, transpose_apply]
  have hsum :
      ∑ j, ∑ i, Real.exp (g j) * K i j * Real.exp (f i) =
        ∑ i, ∑ j, Real.exp (f i) * K i j * Real.exp (g j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  ring

/-- **Exact row-block maximization.** Holding `g` fixed, the log-Sinkhorn row update
`i ↦ log (K.sinkhornUpdate a (exp ∘ g) i)` is a global maximiser of `f₁ ↦ K.relEntropyDual a b f₁ g`
over all `f₁ : ι → ℝ`. -/
theorem isMaxOn_relEntropyDual_rowUpdate [Nonempty κ] {K : Matrix ι κ ℝ}
    (hK : ∀ i j, 0 < K i j) {a : ι → ℝ} (ha : ∀ i, 0 < a i) (b : κ → ℝ) (g : κ → ℝ) :
    IsMaxOn (fun f₁ ↦ K.relEntropyDual a b f₁ g) Set.univ
      (fun i ↦ Real.log (K.sinkhornUpdate a (Real.exp ∘ g) i)) := by
  refine isMaxOn_iff.2 fun f₁ _ ↦ ?_
  let v : κ → ℝ := Real.exp ∘ g
  have hv : ∀ j, 0 < v j := fun j ↦ Real.exp_pos (g j)
  let s : ι → ℝ := K *ᵥ v
  have hs : ∀ i, 0 < s i := fun i ↦ by
    dsimp only [s]
    rw [mulVec_apply_eq_sum]
    exact Finset.sum_pos (fun j _ ↦ mul_pos (hK i j) (hv j)) Finset.univ_nonempty
  let u : ι → ℝ := K.sinkhornUpdate a v
  have hu : ∀ i, 0 < u i := fun i ↦ sinkhornUpdate_pos hK ha hv i
  have hterm (f : ι → ℝ) :
      ∑ i, ∑ j, Real.exp (f i) * K i j * Real.exp (g j) = ∑ i, Real.exp (f i) * s i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [s, v, mulVec_apply_eq_sum, Function.comp_apply, mul_assoc, ← Finset.mul_sum]
  have hrow (i : ι) :
      a i * f₁ i - Real.exp (f₁ i) * s i ≤
        a i * Real.log (u i) - Real.exp (Real.log (u i)) * s i := by
    have hexp_ge : 1 + (f₁ i - Real.log (u i)) ≤ Real.exp (f₁ i - Real.log (u i)) := by
      linarith [Real.add_one_le_exp (f₁ i - Real.log (u i))]
    have hmul := mul_le_mul_of_nonneg_left hexp_ge (ha i).le
    have hrewrite :
        a i * Real.exp (f₁ i - Real.log (u i)) = Real.exp (f₁ i) * s i := by
      rw [Real.exp_sub, Real.exp_log (hu i)]
      simp only [u, s, sinkhornUpdate_apply]
      field_simp [(ha i).ne']
    have hopt : Real.exp (Real.log (u i)) * s i = a i := by
      rw [Real.exp_log (hu i)]
      simp only [u, s, sinkhornUpdate_apply]
      exact div_mul_cancel₀ (a i) (hs i).ne'
    linarith
  have hsum_le :
      ∑ i, (a i * f₁ i - Real.exp (f₁ i) * s i) ≤
        ∑ i, (a i * Real.log (u i) - Real.exp (Real.log (u i)) * s i) :=
    Finset.sum_le_sum fun i _ ↦ hrow i
  simp only [Finset.sum_sub_distrib] at hsum_le
  rw [relEntropyDual_def, relEntropyDual_def, hterm f₁, hterm (fun i ↦ Real.log (u i))]
  linarith

/-- **Single-step row dual ascent.** Updating the row potential by the Sinkhorn row update
never decreases `K.relEntropyDual a b f g`. -/
theorem relEntropyDual_rowUpdate_ge [Nonempty κ] {K : Matrix ι κ ℝ}
    (hK : ∀ i j, 0 < K i j) {a : ι → ℝ} (ha : ∀ i, 0 < a i) (b : κ → ℝ)
    (f : ι → ℝ) (g : κ → ℝ) :
    K.relEntropyDual a b f g ≤
      K.relEntropyDual a b (fun i ↦ Real.log (K.sinkhornUpdate a (Real.exp ∘ g) i)) g :=
  isMaxOn_iff.1 (isMaxOn_relEntropyDual_rowUpdate hK ha b g) f (Set.mem_univ f)

/-- **Exact column-block maximization.** Holding `f` fixed, the log-Sinkhorn column update
`j ↦ log (Kᵀ.sinkhornUpdate b (exp ∘ f) j)` is a global maximiser of
`g₁ ↦ K.relEntropyDual a b f g₁` over all `g₁ : κ → ℝ`. -/
theorem isMaxOn_relEntropyDual_colUpdate [Nonempty ι] {K : Matrix ι κ ℝ}
    (hK : ∀ i j, 0 < K i j) (a : ι → ℝ) {b : κ → ℝ} (hb : ∀ j, 0 < b j) (f : ι → ℝ) :
    IsMaxOn (fun g₁ ↦ K.relEntropyDual a b f g₁) Set.univ
      (fun j ↦ Real.log (Kᵀ.sinkhornUpdate b (Real.exp ∘ f) j)) := by
  refine isMaxOn_iff.2 fun g₁ _ ↦ ?_
  have hKt : ∀ j i, 0 < Kᵀ j i := fun j i ↦ by simpa using hK i j
  have h := isMaxOn_iff.1 (isMaxOn_relEntropyDual_rowUpdate hKt hb a f) g₁ (Set.mem_univ g₁)
  rw [relEntropyDual_transpose, relEntropyDual_transpose] at h
  linarith

/-- **Single-step column dual ascent.** Updating the column potential by the Sinkhorn column update
never decreases `K.relEntropyDual a b f g`. -/
theorem relEntropyDual_colUpdate_ge [Nonempty ι] {K : Matrix ι κ ℝ}
    (hK : ∀ i j, 0 < K i j) (a : ι → ℝ) {b : κ → ℝ} (hb : ∀ j, 0 < b j)
    (f : ι → ℝ) (g : κ → ℝ) :
    K.relEntropyDual a b f g ≤
      K.relEntropyDual a b f (fun j ↦ Real.log (Kᵀ.sinkhornUpdate b (Real.exp ∘ f) j)) :=
  isMaxOn_iff.1 (isMaxOn_relEntropyDual_colUpdate hK a hb f) g (Set.mem_univ g)

/-- **Full alternating Sinkhorn step dual ascent.** Performing a column update followed by a row
update never decreases `K.relEntropyDual` evaluated at `(log ∘ u, g)`. -/
theorem relEntropyDual_sinkhornStep_ge [Nonempty ι] [Nonempty κ] {K : Matrix ι κ ℝ}
    (hK : ∀ i j, 0 < K i j) {a : ι → ℝ} (ha : ∀ i, 0 < a i) {b : κ → ℝ} (hb : ∀ j, 0 < b j)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) (g : κ → ℝ) :
    K.relEntropyDual a b (fun i ↦ Real.log (u i)) g ≤
      K.relEntropyDual a b
        (fun i ↦ Real.log (K.sinkhornStep a b u i))
        (fun j ↦ Real.log (Kᵀ.sinkhornUpdate b u j)) := by
  have hKt : ∀ j i, 0 < Kᵀ j i := fun j i ↦ by simpa using hK i j
  have hcol_pos : ∀ j, 0 < Kᵀ.sinkhornUpdate b u j := sinkhornUpdate_pos hKt hb hu
  have hexp_u : Real.exp ∘ (fun i ↦ Real.log (u i)) = u :=
    funext fun i ↦ Real.exp_log (hu i)
  have hexp_col : Real.exp ∘ (fun j ↦ Real.log (Kᵀ.sinkhornUpdate b u j)) =
      Kᵀ.sinkhornUpdate b u :=
    funext fun j ↦ Real.exp_log (hcol_pos j)
  have hstep1 := relEntropyDual_colUpdate_ge hK a hb (fun i ↦ Real.log (u i)) g
  rw [hexp_u] at hstep1
  have hstep2 := relEntropyDual_rowUpdate_ge hK ha b (fun i ↦ Real.log (u i))
    (fun j ↦ Real.log (Kᵀ.sinkhornUpdate b u j))
  rw [hexp_col] at hstep2
  exact hstep1.trans (by simpa only [sinkhornStep_def] using hstep2)

/-- **Log-domain Sinkhorn step dual ascent.** For any log-kernel `L`, one stabilized log-domain
Sinkhorn step never decreases `(L.map exp).relEntropyDual a b`. -/
theorem relEntropyDual_logSinkhornStep_ge [Nonempty ι] [Nonempty κ] (L : Matrix ι κ ℝ)
    {a : ι → ℝ} (ha : ∀ i, 0 < a i) {b : κ → ℝ} (hb : ∀ j, 0 < b j)
    (f : ι → ℝ) (g : κ → ℝ) :
    (L.map Real.exp).relEntropyDual a b f g ≤
      (L.map Real.exp).relEntropyDual a b (L.logSinkhornStep a b f) (Lᵀ.logSinkhornUpdate b f) := by
  have hK : ∀ i j, 0 < (L.map Real.exp) i j := fun i j ↦ Real.exp_pos (L i j)
  have h := relEntropyDual_sinkhornStep_ge hK ha hb (fun i ↦ Real.exp_pos (f i)) g
  have hf : (fun i ↦ Real.log (Real.exp (f i))) = f := funext fun i ↦ Real.log_exp (f i)
  have hstep :
      (fun i ↦ Real.log ((L.map Real.exp).sinkhornStep a b (fun i ↦ Real.exp (f i)) i)) =
        L.logSinkhornStep a b f := by
    funext i
    have hcomp := congrFun (exp_logSinkhornStep L ha hb f) i
    simp only [Function.comp_apply] at hcomp
    change Real.log ((L.map Real.exp).sinkhornStep a b (Real.exp ∘ f) i) = _
    rw [← hcomp, Real.log_exp]
  have hcol :
      (fun j ↦ Real.log ((L.map Real.exp)ᵀ.sinkhornUpdate b (fun i ↦ Real.exp (f i)) j)) =
        Lᵀ.logSinkhornUpdate b f := by
    funext j
    have hcomp := congrFun (exp_logSinkhornUpdate Lᵀ hb f) j
    simp only [Function.comp_apply, transpose_map] at hcomp
    change Real.log ((L.map Real.exp)ᵀ.sinkhornUpdate b (Real.exp ∘ f) j) = _
    rw [← hcomp, Real.log_exp]
  rw [hf, hstep, hcol] at h
  exact h

/-- **Monotone dual ascent along Sinkhorn iterates.** Along iterates of `K.sinkhornStep a b`
starting from any strictly positive vector `u₀`, the dual objective `K.relEntropyDual a b` is
monotone nondecreasing in the iteration index `n`. -/
theorem monotone_relEntropyDual_sinkhornStep_iterate {K : Matrix ι κ ℝ}
    (hK : ∀ i j, 0 < K i j) {a : ι → ℝ} (ha : ∀ i, 0 < a i) {b : κ → ℝ} (hb : ∀ j, 0 < b j)
    {u₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    Monotone fun n : ℕ ↦
      K.relEntropyDual a b
        (fun i ↦ Real.log ((K.sinkhornStep a b)^[n + 1] u₀ i))
        (fun j ↦ Real.log (Kᵀ.sinkhornUpdate b ((K.sinkhornStep a b)^[n] u₀) j)) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hsub : (K.sinkhornStep a b)^[n + 1] u₀ = (K.sinkhornStep a b)^[n] u₀ :=
      Subsingleton.elim _ _
    have hsub2 : (K.sinkhornStep a b)^[n + 1 + 1] u₀ = (K.sinkhornStep a b)^[n + 1] u₀ :=
      Subsingleton.elim _ _
    rw [hsub2, hsub]
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have hsub : Kᵀ.sinkhornUpdate b ((K.sinkhornStep a b)^[n + 1] u₀) =
        Kᵀ.sinkhornUpdate b ((K.sinkhornStep a b)^[n] u₀) :=
      Subsingleton.elim _ _
    have hstep : (K.sinkhornStep a b)^[n + 1 + 1] u₀ = (K.sinkhornStep a b)^[n + 1] u₀ := by
      calc (K.sinkhornStep a b)^[n + 1 + 1] u₀
          = K.sinkhornUpdate a (Kᵀ.sinkhornUpdate b ((K.sinkhornStep a b)^[n + 1] u₀)) := by
            rw [Function.iterate_succ_apply', sinkhornStep_def]
        _ = K.sinkhornUpdate a (Kᵀ.sinkhornUpdate b ((K.sinkhornStep a b)^[n] u₀)) := by
            rw [hsub]
        _ = (K.sinkhornStep a b)^[n + 1] u₀ := by
            rw [← sinkhornStep_def, ← Function.iterate_succ_apply' (K.sinkhornStep a b) n u₀]
    rw [hsub, hstep]
  have hun1 : ∀ i, 0 < (K.sinkhornStep a b)^[n + 1] u₀ i :=
    sinkhornStep_iterate_pos hK ha hb hu₀ (n + 1)
  have hstep := relEntropyDual_sinkhornStep_ge hK ha hb hun1
    (fun j ↦ Real.log (Kᵀ.sinkhornUpdate b ((K.sinkhornStep a b)^[n] u₀) j))
  simpa only [Function.iterate_succ_apply'] using hstep

/-- **Convergence of Sinkhorn dual values to `C.entropicTransportValue ε a b`.** Running the
Sinkhorn iteration on the reference Gibbs kernel from any strictly positive initial vector `u₀`,
`ε` times the dual objective converges monotonically to the entropic optimal transport value. -/
theorem tendsto_relEntropyDual_sinkhornStep_iterate_entropicTransportValue
    (C : Matrix ι κ ℝ) {ε : ℝ} (hε : 0 < ε) {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    {b : κ → ℝ} (hb : ∀ j, 0 < b j) (hmass : ∑ i, a i = ∑ j, b j)
    {u₀ : ι → ℝ} (hu₀ : ∀ i, 0 < u₀ i) :
    Tendsto
      (fun n : ℕ ↦
        ε * (of fun i j ↦ a i * b j * Real.exp (-C i j / ε)).relEntropyDual a b
          (fun i ↦ Real.log
            (((of fun i j ↦ a i * b j * Real.exp (-C i j / ε)).sinkhornStep a b)^[n + 1] u₀ i))
          (fun j ↦ Real.log
            ((of fun i j ↦ a i * b j * Real.exp (-C i j / ε))ᵀ.sinkhornUpdate b
              (((of fun i j ↦ a i * b j * Real.exp (-C i j / ε)).sinkhornStep a b)^[n] u₀) j)))
      atTop (𝓝 (C.entropicTransportValue ε a b)) := by
  let K : Matrix ι κ ℝ := of fun i j ↦ a i * b j * Real.exp (-C i j / ε)
  have hK : ∀ i j, 0 < K i j := fun i j ↦ mul_pos (mul_pos (ha i) (hb j)) (Real.exp_pos _)
  have hne := nonempty_transportPolytope_of_pos ha hb hmass
  obtain ⟨P, hP, hmin⟩ := exists_isMinOn_entropicTransportObjective C ε hne
  obtain ⟨_, hPm⟩ := mem_transportPolytope.1 hP
  obtain ⟨_, _, _, hv, huv⟩ :=
    (isMinOn_entropicTransportObjective_iff_isDiagonalScaling_refGibbs hε ha hb hP).1 hmin
  have hval : C.entropicTransportValue ε a b = ε * relEntropy P K := by
    rw [entropicTransportValue_eq_of_isMinOn hP hmin,
      C.entropicTransportObjective_eq_mul_relEntropy hε.ne' (fun i ↦ (ha i).ne')
        (fun j ↦ (hb j).ne') P]
  have ht0 : 0 ≤ Real.tanh (K.projectiveDiameter / 4) := tanh_projectiveDiameter_div_four_nonneg K
  have hpow : Tendsto (fun n : ℕ ↦ Real.tanh (K.projectiveDiameter / 4) ^ (2 * n)) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _)
      (pow_lt_one₀ ht0 (Real.tanh_lt_one _) two_ne_zero)
    exact h.congr fun n ↦ by ring
  have hgap_lim :
      Tendsto
        (fun n : ℕ ↦
          C.entropicTransportValue ε a b -
            ε * ((∑ i, a i) *
              (Real.tanh (K.projectiveDiameter / 4) ^ (2 * n) * K.projectiveDiameter)))
        atTop (𝓝 (C.entropicTransportValue ε a b)) := by
    have h0 :
        Tendsto
          (fun n : ℕ ↦
            ε * ((∑ i, a i) *
              (Real.tanh (K.projectiveDiameter / 4) ^ (2 * n) * K.projectiveDiameter)))
          atTop (𝓝 0) := by
      simpa only [zero_mul, mul_zero] using
        ((hpow.mul_const K.projectiveDiameter).const_mul (∑ i, a i)).const_mul ε
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hgap_lim tendsto_const_nhds (fun n ↦ ?_)
    (fun n ↦ mul_relEntropyDual_le_entropicTransportValue C hε ha hb hne _ _)
  have hrate := huv.relEntropy_sub_relEntropyDual_iterate_le hPm hK ha hv hu₀ n
  have hiter :
      (fun i ↦ Real.log ((K.sinkhornStep a b)^[n + 1] u₀ i)) =
        (fun i ↦ Real.log (K.sinkhornStep a b ((K.sinkhornStep a b)^[n] u₀) i)) := by
    funext i
    rw [Function.iterate_succ_apply']
  rw [hiter, hval]
  have hmul := mul_le_mul_of_nonneg_left hrate hε.le
  linarith

end SinkhornDualAscent

section ZeroTempSandwich

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Maximum entropy bound for probability vectors: `0 ≤ -∑ i, p i * log (p i) ≤ log (card ι)`. -/
private theorem neg_sum_mul_log_le_log_card {α : Type*} [Fintype α] [Nonempty α]
    {p : α → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    -(∑ i, p i * Real.log (p i)) ≤ Real.log (Fintype.card α) := by
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have hu_pos : (0 : ℝ) < (Fintype.card α : ℝ)⁻¹ := inv_pos.2 hcard_pos
  have hcell (i : α) :
      p i - (Fintype.card α : ℝ)⁻¹ ≤
        p i * Real.log (p i) - p i * Real.log (Fintype.card α : ℝ)⁻¹ :=
    Real.sub_le_mul_log_sub_mul_log (hp0 i) hu_pos.le (fun h ↦ absurd h hu_pos.ne')
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcell i
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_mul, hp1, mul_inv_cancel₀ hcard_pos.ne', sub_self, one_mul, Real.log_inv] at hsum
  linarith

/-- **Entropy sandwich on the transport polytope.** For any probability coupling
`P ∈ transportPolytope a b` (`∑ i, a i = 1`), the relative entropy `relEntropy P (vecMulVec a b)`
lies in `[0, min (log (card ι)) (log (card κ))]`. -/
theorem relEntropy_vecMulVec_le_min_log {a : ι → ℝ} {b : κ → ℝ} {P : Matrix ι κ ℝ}
    (hP : P ∈ transportPolytope a b) (ha1 : ∑ i, a i = 1) :
    0 ≤ relEntropy P (vecMulVec a b) ∧
      relEntropy P (vecMulVec a b) ≤
        min (Real.log (Fintype.card ι)) (Real.log (Fintype.card κ)) := by
  obtain ⟨hP0, hPm⟩ := mem_transportPolytope.1 hP
  obtain ⟨hProw, hPcol⟩ := (hasMarginals_def P a b).1 hPm
  have hb1 : ∑ j, b j = 1 := hPm.sum_eq.symm.trans ha1
  have ha0 : ∀ i, 0 ≤ a i := fun i ↦ hProw i ▸ Finset.sum_nonneg fun j _ ↦ hP0 i j
  have hb0 : ∀ j, 0 ≤ b j := fun j ↦ hPcol j ▸ Finset.sum_nonneg fun i _ ↦ hP0 i j
  have hι : Nonempty ι :=
    Finset.univ_nonempty_iff.1 (Finset.nonempty_of_sum_ne_zero (by rw [ha1]; norm_num))
  have hκ : Nonempty κ :=
    Finset.univ_nonempty_iff.1 (Finset.nonempty_of_sum_ne_zero (by rw [hb1]; norm_num))
  have hlow : 0 ≤ relEntropy P (vecMulVec a b) := by
    refine relEntropy_nonneg_of_nonneg hP0 (fun i j ↦ mul_nonneg (ha0 i) (hb0 j))
      (fun i j hab ↦ ?_) ?_
    · rw [vecMulVec_apply, mul_eq_zero] at hab
      rcases hab with hai | hbj
      · exact le_antisymm (hai ▸ (hPm.apply_le hP0 i j).1) (hP0 i j)
      · exact le_antisymm (hbj ▸ (hPm.apply_le hP0 i j).2) (hP0 i j)
    · rw [hPm.sum_sum_eq, ha1]
      simp only [vecMulVec_apply, ← Finset.mul_sum, hb1, mul_one, ha1]
  have hle_a : relEntropy P (vecMulVec a b) ≤ -(∑ i, a i * Real.log (a i)) := by
    have hcell (i : ι) (j : κ) :
        P i j * Real.log (P i j) - P i j * Real.log (vecMulVec a b i j) ≤
          -(P i j * Real.log (a i)) := by
      rcases (hP0 i j).eq_or_lt with h0 | hpos
      · simp [← h0]
      have hai : 0 < a i := hpos.trans_le (hPm.apply_le hP0 i j).1
      have hbj : 0 < b j := hpos.trans_le (hPm.apply_le hP0 i j).2
      have hlog : Real.log (P i j) ≤ Real.log (b j) :=
        Real.log_le_log hpos (hPm.apply_le hP0 i j).2
      rw [vecMulVec_apply, Real.log_mul hai.ne' hbj.ne']
      nlinarith
    calc relEntropy P (vecMulVec a b)
        = ∑ i, ∑ j, (P i j * Real.log (P i j) - P i j * Real.log (vecMulVec a b i j)) :=
          relEntropy_def P (vecMulVec a b)
      _ ≤ ∑ i, ∑ j, -(P i j * Real.log (a i)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcell i j
      _ = -(∑ i, a i * Real.log (a i)) := by
          simp only [Finset.sum_neg_distrib, ← Finset.sum_mul, hProw]
  have hle_b : relEntropy P (vecMulVec a b) ≤ -(∑ j, b j * Real.log (b j)) := by
    have hcell (i : ι) (j : κ) :
        P i j * Real.log (P i j) - P i j * Real.log (vecMulVec a b i j) ≤
          -(P i j * Real.log (b j)) := by
      rcases (hP0 i j).eq_or_lt with h0 | hpos
      · simp [← h0]
      have hai : 0 < a i := hpos.trans_le (hPm.apply_le hP0 i j).1
      have hbj : 0 < b j := hpos.trans_le (hPm.apply_le hP0 i j).2
      have hlog : Real.log (P i j) ≤ Real.log (a i) :=
        Real.log_le_log hpos (hPm.apply_le hP0 i j).1
      rw [vecMulVec_apply, Real.log_mul hai.ne' hbj.ne']
      nlinarith
    calc relEntropy P (vecMulVec a b)
        = ∑ i, ∑ j, (P i j * Real.log (P i j) - P i j * Real.log (vecMulVec a b i j)) :=
          relEntropy_def P (vecMulVec a b)
      _ ≤ ∑ i, ∑ j, -(P i j * Real.log (b j)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcell i j
      _ = -(∑ j, b j * Real.log (b j)) := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_neg_distrib, ← Finset.sum_mul, hPcol]
  exact ⟨hlow, le_min (hle_a.trans (neg_sum_mul_log_le_log_card ha0 ha1))
    (hle_b.trans (neg_sum_mul_log_le_log_card hb0 hb1))⟩

/-- General-mass entropy sandwich on `transportPolytope a b`: scaling by the total mass
`M = ∑ i, a i` shifts `relEntropy P (vecMulVec a b)` by `-M * log M`. -/
private theorem relEntropy_vecMulVec_general_mass_bounds {a : ι → ℝ} {b : κ → ℝ}
    {P : Matrix ι κ ℝ} (hP : P ∈ transportPolytope a b) :
    -((∑ i, a i) * Real.log (∑ i, a i)) ≤ relEntropy P (vecMulVec a b) ∧
      relEntropy P (vecMulVec a b) ≤
        (∑ i, a i) * (min (Real.log (Fintype.card ι)) (Real.log (Fintype.card κ)) -
          Real.log (∑ i, a i)) := by
  obtain ⟨hP0, hPm⟩ := mem_transportPolytope.1 hP
  set M : ℝ := ∑ i, a i
  have hM0 : 0 ≤ M := by
    dsimp only [M]
    rw [← hPm.sum_sum_eq]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hP0 i j
  rcases hM0.eq_or_lt with h0 | hMpos
  · have hPzero : ∀ i j, P i j = 0 := by
      have hsum0 : ∑ i, ∑ j, P i j = 0 := hPm.sum_sum_eq.trans h0.symm
      have hrow0 : ∀ i ∈ Finset.univ, ∑ j, P i j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          Finset.sum_nonneg fun j _ ↦ hP0 i j).1 hsum0
      intro i j
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hP0 i j').1
        (hrow0 i (Finset.mem_univ i)) j (Finset.mem_univ j)
    have hrel0 : relEntropy P (vecMulVec a b) = 0 := by
      simp [relEntropy_def, hPzero]
    rw [hrel0, ← h0]
    simp
  · let a' : ι → ℝ := M⁻¹ • a
    let b' : κ → ℝ := M⁻¹ • b
    let P' : Matrix ι κ ℝ := M⁻¹ • P
    have hP' : P' ∈ transportPolytope a' b' :=
      mem_transportPolytope.2
        ⟨fun i j ↦ mul_nonneg (inv_nonneg.2 hMpos.le) (hP0 i j), hPm.smul M⁻¹⟩
    have ha'1 : ∑ i, a' i = 1 := by
      simp only [a', Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hMpos.ne'
    have hscale :
        relEntropy P (vecMulVec a b) =
          M * relEntropy P' (vecMulVec a' b') - M * Real.log M := by
      have hcell (i : ι) (j : κ) :
          P i j * Real.log (P i j) - P i j * Real.log (vecMulVec a b i j) =
            M * (P' i j * Real.log (P' i j) - P' i j * Real.log (vecMulVec a' b' i j)) -
              P i j * Real.log M := by
        rcases (hP0 i j).eq_or_lt with hp0 | hppos
        · simp [P', ← hp0]
        have hai : 0 < a i := hppos.trans_le (hPm.apply_le hP0 i j).1
        have hbj : 0 < b j := hppos.trans_le (hPm.apply_le hP0 i j).2
        have hP'ij : P' i j = P i j / M := by
          simp [P', div_eq_inv_mul]
        have hlogP : Real.log (P' i j) = Real.log (P i j) - Real.log M := by
          rw [hP'ij, Real.log_div hppos.ne' hMpos.ne']
        have hlogab :
            Real.log (vecMulVec a' b' i j) =
              Real.log (vecMulVec a b i j) - 2 * Real.log M := by
          simp only [vecMulVec_apply, a', b', Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
          rw [Real.log_mul (div_pos hai hMpos).ne' (div_pos hbj hMpos).ne',
            Real.log_div hai.ne' hMpos.ne', Real.log_div hbj.ne' hMpos.ne',
            Real.log_mul hai.ne' hbj.ne']
          ring
        rw [hlogP, hlogab, hP'ij]
        have hMne := hMpos.ne'
        field_simp
        ring
      calc relEntropy P (vecMulVec a b)
          = ∑ i, ∑ j, (M * (P' i j * Real.log (P' i j) -
              P' i j * Real.log (vecMulVec a' b' i j)) - P i j * Real.log M) := by
            rw [relEntropy_def]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hcell i j
        _ = M * relEntropy P' (vecMulVec a' b') - M * Real.log M := by
            simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, relEntropy_def]
            rw [hPm.sum_sum_eq]
    obtain ⟨h1, h2⟩ := relEntropy_vecMulVec_le_min_log hP' ha'1
    rw [hscale]
    constructor
    · nlinarith
    · nlinarith

/-- **General-mass zero-temperature approximation sandwich.** For any nonnegative temperature
`0 ≤ ε` and nonempty transport polytope with total mass `M = ∑ i, a i`, the gap between
`C.entropicTransportValue ε a b` and the unregularized optimal transport value lies in
`[-ε * M * log M, ε * M * (min (log (card ι)) (log (card κ)) - log M)]`. -/
theorem entropicTransport_zeroTemp_gap_bound_general_mass (C : Matrix ι κ ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) {a : ι → ℝ} {b : κ → ℝ} (h : (transportPolytope a b).Nonempty) :
    -(ε * (∑ i, a i) * Real.log (∑ i, a i)) ≤
        C.entropicTransportValue ε a b -
          sInf ((fun P : Matrix ι κ ℝ ↦ ∑ i, ∑ j, C i j * P i j) '' transportPolytope a b) ∧
      C.entropicTransportValue ε a b -
          sInf ((fun P : Matrix ι κ ℝ ↦ ∑ i, ∑ j, C i j * P i j) '' transportPolytope a b) ≤
        ε * (∑ i, a i) *
          (min (Real.log (Fintype.card ι)) (Real.log (Fintype.card κ)) -
            Real.log (∑ i, a i)) := by
  have hcomp : IsCompact (transportPolytope a b) :=
    transportPolytope_eq a b ▸ isCompact_setOf_nonneg_hasMarginals a b
  have hcont_cost : Continuous (fun P : Matrix ι κ ℝ ↦ ∑ i, ∑ j, C i j * P i j) := by
    fun_prop
  obtain ⟨P₀, hP₀, hmin₀⟩ := hcomp.exists_isMinOn h hcont_cost.continuousOn
  obtain ⟨Pε, hPε, hminε⟩ := exists_isMinOn_entropicTransportObjective C ε h
  have hOT₀ :
      sInf ((fun P : Matrix ι κ ℝ ↦ ∑ i, ∑ j, C i j * P i j) '' transportPolytope a b) =
        ∑ i, ∑ j, C i j * P₀ i j :=
    IsLeast.csInf_eq ⟨⟨P₀, hP₀, rfl⟩, by
      rintro _ ⟨Q, hQ, rfl⟩
      exact isMinOn_iff.1 hmin₀ Q hQ⟩
  have hOTε : C.entropicTransportValue ε a b = C.entropicTransportObjective ε a b Pε :=
    entropicTransportValue_eq_of_isMinOn hPε hminε
  rw [hOT₀, hOTε]
  constructor
  · have hcost : ∑ i, ∑ j, C i j * P₀ i j ≤ ∑ i, ∑ j, C i j * Pε i j :=
      isMinOn_iff.1 hmin₀ Pε hPε
    have hlow := (relEntropy_vecMulVec_general_mass_bounds hPε).1
    rw [entropicTransportObjective_def]
    nlinarith
  · have hobj : C.entropicTransportObjective ε a b Pε ≤ C.entropicTransportObjective ε a b P₀ :=
      isMinOn_iff.1 hminε P₀ hP₀
    have hup := (relEntropy_vecMulVec_general_mass_bounds hP₀).2
    rw [entropicTransportObjective_def C ε a b P₀] at hobj
    nlinarith

/-- **Sharp zero-temperature approximation sandwich (`min (log m) (log n)`).** For probability
marginals (`∑ i, a i = 1`) and `0 ≤ ε`, the regularised value exceeds the unregularised optimal
transport value by at least `0` and at most `ε * min (log (card ι)) (log (card κ))`. -/
theorem entropicTransport_zeroTemp_gap_bound_min (C : Matrix ι κ ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) {a : ι → ℝ} {b : κ → ℝ} (h : (transportPolytope a b).Nonempty)
    (ha1 : ∑ i, a i = 1) :
    0 ≤ C.entropicTransportValue ε a b -
        sInf ((fun P : Matrix ι κ ℝ ↦ ∑ i, ∑ j, C i j * P i j) '' transportPolytope a b) ∧
      C.entropicTransportValue ε a b -
        sInf ((fun P : Matrix ι κ ℝ ↦ ∑ i, ∑ j, C i j * P i j) '' transportPolytope a b) ≤
        ε * min (Real.log (Fintype.card ι)) (Real.log (Fintype.card κ)) := by
  have hgen := entropicTransport_zeroTemp_gap_bound_general_mass C hε h
  simpa only [ha1, Real.log_one, mul_zero, neg_zero, mul_one, sub_zero] using hgen

/-- **Quantitative `ε log(m n)` zero-temperature sandwich.** For probability marginals
(`∑ i, a i = 1`) and `0 ≤ ε`,
`0 ≤ OT_ε - OT₀ ≤ ε * log ((card ι : ℝ) * card κ)`. -/
theorem entropicTransport_zeroTemp_gap_bound (C : Matrix ι κ ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) {a : ι → ℝ} {b : κ → ℝ} (h : (transportPolytope a b).Nonempty)
    (ha1 : ∑ i, a i = 1) :
    0 ≤ C.entropicTransportValue ε a b -
        sInf ((fun P : Matrix ι κ ℝ ↦ ∑ i, ∑ j, C i j * P i j) '' transportPolytope a b) ∧
      C.entropicTransportValue ε a b -
        sInf ((fun P : Matrix ι κ ℝ ↦ ∑ i, ∑ j, C i j * P i j) '' transportPolytope a b) ≤
        ε * Real.log ((Fintype.card ι : ℝ) * Fintype.card κ) := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨_, hPm⟩ := mem_transportPolytope.1 hP
  have hb1 : ∑ j, b j = 1 := hPm.sum_eq.symm.trans ha1
  have hι : Nonempty ι :=
    Finset.univ_nonempty_iff.1 (Finset.nonempty_of_sum_ne_zero (by rw [ha1]; norm_num))
  have hκ : Nonempty κ :=
    Finset.univ_nonempty_iff.1 (Finset.nonempty_of_sum_ne_zero (by rw [hb1]; norm_num))
  have hm : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  have hn : (1 : ℝ) ≤ Fintype.card κ := Nat.one_le_cast.2 Fintype.card_pos
  have hlogn : 0 ≤ Real.log (Fintype.card κ) := Real.log_nonneg hn
  have hmin_le :
      min (Real.log (Fintype.card ι)) (Real.log (Fintype.card κ)) ≤
        Real.log ((Fintype.card ι : ℝ) * Fintype.card κ) := by
    rw [Real.log_mul (by linarith) (by linarith)]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right hlogn)
  obtain ⟨hlow, hup⟩ := entropicTransport_zeroTemp_gap_bound_min C hε ⟨P, hP⟩ ha1
  exact ⟨hlow, hup.trans (mul_le_mul_of_nonneg_left hmin_le hε)⟩

/-- **Suboptimality bound for the entropic optimal coupling.** For probability marginals and
`0 ≤ ε`, the unregularised transport cost of an entropic optimal coupling `P` exceeds the
unregularised optimal transport value by at most `ε * min (log (card ι)) (log (card κ))`. -/
theorem entropicOptimalCoupling_cost_sub_unregularized_le (C : Matrix ι κ ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) {a : ι → ℝ} {b : κ → ℝ} (ha1 : ∑ i, a i = 1)
    {P : Matrix ι κ ℝ} (hP : P ∈ transportPolytope a b)
    (hmin : IsMinOn (C.entropicTransportObjective ε a b) (transportPolytope a b) P) :
    (∑ i, ∑ j, C i j * P i j) -
        sInf ((fun Q : Matrix ι κ ℝ ↦ ∑ i, ∑ j, C i j * Q i j) '' transportPolytope a b) ≤
      ε * min (Real.log (Fintype.card ι)) (Real.log (Fintype.card κ)) := by
  have hrel0 : 0 ≤ relEntropy P (vecMulVec a b) := (relEntropy_vecMulVec_le_min_log hP ha1).1
  have hup := (entropicTransport_zeroTemp_gap_bound_min C hε ⟨P, hP⟩ ha1).2
  rw [entropicTransportValue_eq_of_isMinOn hP hmin, entropicTransportObjective_def] at hup
  nlinarith

/-- **Zero-temperature convergence.** Whenever `transportPolytope a b` is nonempty,
`C.entropicTransportValue ε a b` converges to the unregularised optimal transport value as
`ε → 0⁺` (`𝓝[>] 0`). -/
theorem tendsto_entropicTransportValue_nhdsGT_zero (C : Matrix ι κ ℝ)
    {a : ι → ℝ} {b : κ → ℝ} (h : (transportPolytope a b).Nonempty) :
    Tendsto (fun ε : ℝ ↦ C.entropicTransportValue ε a b) (𝓝[>] 0)
      (𝓝 (sInf ((fun P : Matrix ι κ ℝ ↦ ∑ i, ∑ j, C i j * P i j) '' transportPolytope a b))) := by
  set OT₀ := sInf ((fun P : Matrix ι κ ℝ ↦ ∑ i, ∑ j, C i j * P i j) '' transportPolytope a b)
  set M := ∑ i, a i
  set U := M * (min (Real.log (Fintype.card ι)) (Real.log (Fintype.card κ)) - Real.log M)
  set L := -(M * Real.log M)
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlow_lim : Tendsto (fun ε : ℝ ↦ OT₀ + ε * L) (𝓝[>] 0) (𝓝 OT₀) := by
    simpa only [zero_mul, add_zero] using (tendsto_const_nhds (x := OT₀)).add (hid.mul_const L)
  have hup_lim : Tendsto (fun ε : ℝ ↦ OT₀ + ε * U) (𝓝[>] 0) (𝓝 OT₀) := by
    simpa only [zero_mul, add_zero] using (tendsto_const_nhds (x := OT₀)).add (hid.mul_const U)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
  · refine eventually_nhdsWithin_of_forall fun ε hε ↦ ?_
    have hbound := (entropicTransport_zeroTemp_gap_bound_general_mass C (le_of_lt hε) h).1
    dsimp only [OT₀, M, L] at hbound ⊢
    linarith
  · refine eventually_nhdsWithin_of_forall fun ε hε ↦ ?_
    have hbound := (entropicTransport_zeroTemp_gap_bound_general_mass C (le_of_lt hε) h).2
    dsimp only [OT₀, M, U] at hbound ⊢
    linarith

end ZeroTempSandwich

section Witnesses

/-- The scaled identity coupling `(1/2) I₂` lies in `transportPolytope ![1/2, 1/2] ![1/2, 1/2]`. -/
private theorem mem_transportPolytope_half_diag :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (1 / 2 : ℝ) else 0) ∈
      transportPolytope (![1 / 2, 1 / 2] : Fin 2 → ℝ) (![1 / 2, 1 / 2] : Fin 2 → ℝ) := by
  refine mem_transportPolytope.2
    ⟨fun i j ↦ ?_, (hasMarginals_def _ _ _).2 ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> simp
  · fin_cases j <;> simp

/-- **Concrete 2×2 non-vacuity witness** uniting the strictly positive entropic optimal coupling,
bare Gibbs diagonal scaling, strong Schrödinger dual attainment, strict single-step Sinkhorn dual
ascent, and a strict non-degenerate zero-temperature gap on `Fin 2 × Fin 2` with cost
`Matrix.of fun i j ↦ if i = j then (0 : ℝ) else 1`, uniform probability marginals `![1/2, 1/2]`,
and temperature `ε = 1`. -/
private theorem finTwo_schrodinger_duality_witness :
    ∃ (C P : Matrix (Fin 2) (Fin 2) ℝ) (a b u v f g : Fin 2 → ℝ),
      (∀ i, 0 < a i) ∧ (∀ j, 0 < b j) ∧ (∑ i, a i = 1) ∧ (∑ j, b j = 1) ∧
      P ∈ transportPolytope a b ∧ (∀ i j, 0 < P i j) ∧
      IsMinOn (C.entropicTransportObjective 1 a b) (transportPolytope a b) P ∧
      (∀ i, 0 < u i) ∧ (∀ j, 0 < v j) ∧
      IsDiagonalScaling P (of fun i j ↦ Real.exp (-C i j / 1)) u v ∧
      (of fun i j ↦ a i * b j * Real.exp (-C i j / 1)).relEntropyDual a b 0 0 <
        (of fun i j ↦ a i * b j * Real.exp (-C i j / 1)).relEntropyDual a b
          (fun i ↦ Real.log
            ((of fun i j ↦ a i * b j * Real.exp (-C i j / 1)).sinkhornUpdate a
              (Real.exp ∘ (0 : Fin 2 → ℝ)) i)) 0 ∧
      1 * (of fun i j ↦ a i * b j * Real.exp (-C i j / 1)).relEntropyDual a b f g =
        C.entropicTransportValue 1 a b ∧
      0 < C.entropicTransportValue 1 a b -
        sInf ((fun Q : Matrix (Fin 2) (Fin 2) ℝ ↦ ∑ i, ∑ j, C i j * Q i j) ''
          transportPolytope a b) ∧
      C.entropicTransportValue 1 a b -
        sInf ((fun Q : Matrix (Fin 2) (Fin 2) ℝ ↦ ∑ i, ∑ j, C i j * Q i j) ''
          transportPolytope a b) ≤
        1 * Real.log ((Fintype.card (Fin 2) : ℝ) * Fintype.card (Fin 2)) := by
  -- Step 1: define the symmetric 2×2 cost, uniform marginals, and Gibbs optimal coupling.
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let a : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let Z : ℝ := 1 + Real.exp (-1)
  have hZpos : 0 < Z := by positivity
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hZlt2 : Z < 2 := by dsimp [Z]; linarith
  let P : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then 1 / (2 * Z) else Real.exp (-1) / (2 * Z)
  let u : Fin 2 → ℝ := ![1 / (2 * Z), 1 / (2 * Z)]
  let v : Fin 2 → ℝ := ![1, 1]
  let f : Fin 2 → ℝ := ![Real.log (2 / Z), Real.log (2 / Z)]
  let g : Fin 2 → ℝ := ![0, 0]
  have ha : ∀ i, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have hb : ∀ j, 0 < b j := fun j ↦ by fin_cases j <;> norm_num [b]
  have ha1 : ∑ i, a i = 1 := by norm_num [Fin.sum_univ_two, a]
  have hb1 : ∑ j, b j = 1 := by norm_num [Fin.sum_univ_two, b]
  have hPpos : ∀ i j, 0 < P i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [P] <;> positivity
  have hPmem : P ∈ transportPolytope a b := by
    refine mem_transportPolytope.2
      ⟨fun i j ↦ (hPpos i j).le, (hasMarginals_def P a b).2 ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
    · fin_cases i
      all_goals
        simp only [Fin.sum_univ_two, P, a, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
          Fin.isValue, zero_ne_one, one_ne_zero, ite_true, ite_false, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        field_simp [hZpos.ne']
        grind
    · fin_cases j
      all_goals
        simp only [Fin.sum_univ_two, P, b, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
          Fin.isValue, zero_ne_one, one_ne_zero, ite_true, ite_false, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        field_simp [hZpos.ne']
        grind
  -- Step 2: verify the Schrödinger Gibbs representation, optimality, and bare Gibbs scaling.
  have hPfg : ∀ i j, P i j = a i * b j * Real.exp ((f i + g j - C i j) / 1) := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [P, C, a, b, f, g]
    · rw [add_zero, sub_zero, div_one, Real.exp_log (div_pos two_pos hZpos)]
      field_simp
    · rw [add_zero, div_one, Real.exp_sub, Real.exp_log (div_pos two_pos hZpos), Real.exp_neg]
      field_simp
    · rw [add_zero, div_one, Real.exp_sub, Real.exp_log (div_pos two_pos hZpos), Real.exp_neg]
      field_simp
    · rw [add_zero, sub_zero, div_one, Real.exp_log (div_pos two_pos hZpos)]
      field_simp
  have hmin : IsMinOn (C.entropicTransportObjective 1 a b) (transportPolytope a b) P :=
    isMinOn_entropicTransportObjective_of_eq_mul_exp one_pos hPmem hPfg
  have hu : ∀ i, 0 < u i := fun i ↦ by fin_cases i <;> dsimp [u] <;> positivity
  have hv : ∀ j, 0 < v j := fun j ↦ by fin_cases j <;> norm_num [v]
  have hdiag : IsDiagonalScaling P (of fun i j ↦ Real.exp (-C i j / 1)) u v :=
    (isDiagonalScaling_def _ _ _ _).2 fun i j ↦ by
      fin_cases i <;> fin_cases j
      all_goals
        simp only [P, C, u, v, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          zero_ne_one, one_ne_zero, ite_true, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one,
          neg_zero, Real.exp_zero, div_one]
        ring
  have hval : C.entropicTransportValue 1 a b = Real.log (2 / Z) := by
    rw [entropicTransportValue_eq_of_eq_mul_exp one_pos hPmem hPfg]
    simp only [Fin.sum_univ_two, a, b, f, g, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  -- Step 3: verify strong dual attainment and strict single-step Sinkhorn dual ascent.
  let Kref : Matrix (Fin 2) (Fin 2) ℝ := of fun i j ↦ a i * b j * Real.exp (-C i j / 1)
  have hdual_fg : Kref.relEntropyDual a b f g = Real.log (2 / Z) := by
    have hKsum : ∑ i, ∑ j, Real.exp (f i) * Kref i j * Real.exp (g j) = 1 := by
      simp only [Fin.sum_univ_two, Kref, C, a, b, f, g, Matrix.of_apply, ite_true, ite_false,
        Fin.isValue, zero_ne_one, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        neg_zero, Real.exp_zero, div_one, Real.exp_log (div_pos two_pos hZpos)]
      field_simp [hZpos.ne']
      dsimp [Z]
      ring
    rw [relEntropyDual_def, hKsum, ha1]
    simp only [Fin.sum_univ_two, a, b, f, g, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hdual_00 : Kref.relEntropyDual a b 0 0 = 1 - Z / 2 := by
    rw [relEntropyDual_def, ha1]
    simp only [Fin.sum_univ_two, Kref, C, a, b, Matrix.of_apply, ite_true, ite_false, Fin.isValue,
      zero_ne_one, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
      mul_zero, add_zero, neg_zero, Real.exp_zero, div_one, one_mul, mul_one]
    dsimp [Z]
    ring
  have hupd_eq :
      (fun i ↦ Real.log (Kref.sinkhornUpdate a (Real.exp ∘ (0 : Fin 2 → ℝ)) i)) = f := by
    funext i
    have hmulVec : (Kref *ᵥ (Real.exp ∘ (0 : Fin 2 → ℝ))) i = Z / 4 := by
      fin_cases i
      all_goals
        simp only [mulVec_apply_eq_sum, Fin.sum_univ_two, Kref, C, a, b, Matrix.of_apply,
          Function.comp_apply, Pi.zero_apply, Real.exp_zero, Fin.zero_eta, Fin.mk_one,
          Fin.isValue, zero_ne_one, one_ne_zero, ite_true, ite_false, Matrix.cons_val_zero,
          Matrix.cons_val_one, neg_zero, div_one, mul_one]
        dsimp [Z]
        ring
    rw [sinkhornUpdate_apply, hmulVec]
    fin_cases i
    all_goals
      simp only [a, f, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      congr 1
      field_simp [hZpos.ne']
      ring
  have hg0 : (0 : Fin 2 → ℝ) = g := funext fun j ↦ by
    fin_cases j <;> simp [g]
  have hascent : Kref.relEntropyDual a b 0 0 <
      Kref.relEntropyDual a b
        (fun i ↦ Real.log (Kref.sinkhornUpdate a (Real.exp ∘ (0 : Fin 2 → ℝ)) i)) 0 := by
    rw [hupd_eq, hg0, hdual_fg, ← hg0, hdual_00]
    have hxpos : 0 < Z / 2 := by linarith
    have hxne : Z / 2 ≠ 1 := by linarith
    have hlog := Real.log_lt_sub_one_of_pos hxpos hxne
    have hinv : Real.log (2 / Z) = -Real.log (Z / 2) := by
      rw [← Real.log_inv, inv_div]
    linarith
  -- Step 4: compute `OT₀ = 0` via the identity coupling and verify the strict gap sandwich.
  have hOT₀ :
      sInf ((fun Q : Matrix (Fin 2) (Fin 2) ℝ ↦ ∑ i, ∑ j, C i j * Q i j) ''
        transportPolytope a b) = 0 := by
    let P₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (1 / 2 : ℝ) else 0
    refine IsLeast.csInf_eq ⟨⟨P₀, mem_transportPolytope_half_diag, by simp [C, P₀]⟩, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    obtain ⟨hQ0, _⟩ := mem_transportPolytope.1 hQ
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (hQ0 i j)
    fin_cases i <;> fin_cases j <;> norm_num [C]
  have hgap_pos : 0 < C.entropicTransportValue 1 a b -
      sInf ((fun Q : Matrix (Fin 2) (Fin 2) ℝ ↦ ∑ i, ∑ j, C i j * Q i j) ''
        transportPolytope a b) := by
    rw [hOT₀, sub_zero, hval]
    exact Real.log_pos (by rw [one_lt_div hZpos]; exact hZlt2)
  have hgap_up := (entropicTransport_zeroTemp_gap_bound C zero_le_one ⟨P, hPmem⟩ ha1).2
  exact ⟨C, P, a, b, u, v, f, g, ha, hb, ha1, hb1, hPmem, hPpos, hmin, hu, hv, hdiag,
    hascent, by rw [one_mul, hdual_fg, hval], hgap_pos, hgap_up⟩

/-- **Sharpness counterexample for `0 ≤ ε`.** For every strictly negative temperature `ε < 0`,
the zero-cost uniform problem on `Fin 2 × Fin 2` violates the lower zero-temperature sandwich
bound `0 ≤ OT_ε - OT₀`. -/
theorem not_entropicTransport_zeroTemp_lower_of_neg_eps {ε : ℝ} (hε : ε < 0) :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ),
      (∀ i, 0 < a i) ∧ (∀ j, 0 < b j) ∧ (∑ i, a i = 1) ∧ (∑ j, b j = 1) ∧
      ¬ (0 ≤ C.entropicTransportValue ε a b -
          sInf ((fun P : Matrix (Fin 2) (Fin 2) ℝ ↦ ∑ i, ∑ j, C i j * P i j) ''
            transportPolytope a b)) := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := 0
  let a : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (1 / 2 : ℝ) else 0
  have ha : ∀ i, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have hb : ∀ j, 0 < b j := fun j ↦ by fin_cases j <;> norm_num [b]
  have ha1 : ∑ i, a i = 1 := by norm_num [Fin.sum_univ_two, a]
  have hb1 : ∑ j, b j = 1 := by norm_num [Fin.sum_univ_two, b]
  have hP₀mem : P₀ ∈ transportPolytope a b := mem_transportPolytope_half_diag
  have hOT₀ :
      sInf ((fun P : Matrix (Fin 2) (Fin 2) ℝ ↦ ∑ i, ∑ j, C i j * P i j) ''
        transportPolytope a b) = 0 :=
    IsLeast.csInf_eq ⟨⟨P₀, hP₀mem, by simp [C]⟩, by rintro _ ⟨Q, _, rfl⟩; simp [C]⟩
  have hrel : relEntropy P₀ (vecMulVec a b) = Real.log 2 := by
    simp only [relEntropy_def, Fin.sum_univ_two, P₀, vecMulVec_apply, a, b, Matrix.of_apply,
      ite_true, ite_false, one_ne_zero, zero_ne_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, sub_self, add_zero, zero_add]
    have hlog2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by simp
    have hlog4 : Real.log ((1 / 2 : ℝ) * (1 / 2)) = -(2 * Real.log 2) := by
      rw [Real.log_mul (by norm_num) (by norm_num), hlog2]
      ring
    rw [hlog2, hlog4]
    ring
  have hval_le : C.entropicTransportValue ε a b ≤ ε * Real.log 2 := by
    calc C.entropicTransportValue ε a b
        ≤ C.entropicTransportObjective ε a b P₀ :=
          entropicTransportValue_le_entropicTransportObjective hP₀mem
      _ = ε * Real.log 2 := by
          rw [entropicTransportObjective_def, hrel]
          simp [C]
  have hneg : C.entropicTransportValue ε a b < 0 :=
    lt_of_le_of_lt hval_le (mul_neg_of_neg_of_pos hε (Real.log_pos one_lt_two))
  refine ⟨C, a, b, ha, hb, ha1, hb1, ?_⟩
  rw [hOT₀, sub_zero]
  linarith

end Witnesses

end PaperLib.Optimization.PrimalDual
