/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.RateDistortion.LatticeQuantizer.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.Extr

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.InformationTheory.RateDistortion.LatticeQuantizer.Basic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Minimum Message Length, Wallace--Freeman Asymptotics, and Optimal Quantizers

Foundational mathematical theory of Minimum Message Length (MML) inductive inference on finite
alphabets, regular parametric statistical models, and Euclidean parameter spaces, formalized
under standard Lean axioms:

1. **Two-part MML and Strict Minimum Message Length (SMML)**: two-part codelength, MML minimizers,
   discrete SMML cell probabilities and expected codelength, and Shannon's source-coding entropy
   lower bound.
2. **Wallace--Freeman (MML87) codelength and penalized M-estimation**: asymptotic Wallace--Freeman
   codelength and sample-size-independent complexity penalty, exact algebraic reduction to
   penalized empirical negative log-likelihood, minimizer equivalence, and the BIC asymptotic
   expansion.
3. **High-rate quantizer volume optimization and local SMML convergence**: exact cell-volume
   optimization inequality with unique extremal characterization, second-order Taylor prior-mass
   error estimate on centered bounded cells, logarithmic Jacobian-determinant prior-mass
   asymptotic, and convergence of local SMML expected codelength to the Wallace--Freeman
   codelength.
4. **Optimal lattice quantizer constants**: exact optimal normalized second moments in dimensions
   `1` (`ℤ`), `2` (`A₂`), and `3` (`A₃*`), strict positivity on `{1, 2, 3}`, and bridge to
   `PaperLib.InformationTheory.voronoiNSM (ZLattice.stdEuclideanLattice 1)`.

## Main definitions

- `PaperLib.InformationTheory.twoPartCodelength`, `PaperLib.InformationTheory.IsMMLMinimizer`:
  two-part MML codelength and minimizer predicate.
- `PaperLib.InformationTheory.smmlCellProb`, `PaperLib.InformationTheory.smmlExpectedCodelength`:
  discrete SMML cell probability mass and expected codelength.
- `PaperLib.InformationTheory.wallaceFreemanCodelength`,
  `PaperLib.InformationTheory.wallaceFreemanPenalty`:
  Wallace--Freeman (MML87) asymptotic codelength and complexity penalty.
- `PaperLib.InformationTheory.smmlLocalCodelength`:
  local SMML expected codelength on a normalized quantizer cell.
- `PaperLib.InformationTheory.optimalLatticeNSM`:
  optimal Euclidean lattice normalized second moments in dimensions `1`, `2`, and `3`.

## Main results

- `PaperLib.InformationTheory.smmlExpectedCodelength_ge_entropy`:
  Shannon/Gibbs source-coding lower bound on expected discrete SMML codelength.
- `PaperLib.InformationTheory.wallaceFreemanCodelength_eq_penalizedCriterion`,
  `PaperLib.InformationTheory.isMinOn_wallaceFreemanCodelength_iff`:
  exact algebraic and minimizer equivalence with penalized empirical negative log-likelihood.
- `PaperLib.InformationTheory.tendsto_wallaceFreemanCodelength_sub_bic`:
  BIC asymptotic expansion of the Wallace--Freeman codelength.
- `PaperLib.InformationTheory.neg_log_add_nsm_volume_ge`,
  `PaperLib.InformationTheory.neg_log_add_nsm_volume_eq_iff`:
  high-rate quantizer cell-volume optimization inequality and unique extremizer `v = κ^(-d/2)`.
- `PaperLib.InformationTheory.integral_prior_affine_cell_error`,
  `PaperLib.InformationTheory.neg_log_integral_prior_cell_asymptotic`:
  second-order Taylor prior-mass estimate and logarithmic Jacobian-determinant asymptotic.
- `PaperLib.InformationTheory.tendsto_smmlLocalCodelength_sub_wallaceFreeman`:
  convergence of local SMML expected codelength to the Wallace--Freeman codelength.
- `PaperLib.InformationTheory.optimalLatticeNSM_pos`,
  `PaperLib.InformationTheory.optimalLatticeNSM_one_eq_voronoiNSM`:
  positivity and one-dimensional Voronoi NSM bridge.

## References

- C. S. Wallace and P. R. Freeman, *Estimation and Inference by Compact Coding*, Journal of the
  Royal Statistical Society: Series B (Methodological) **49** (1987), no. 3, 240–252,
  doi:10.1111/j.2517-6161.1987.tb01695.x.
- J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer,
  New York, 1999, ISBN 978-0-387-98585-5, doi:10.1007/978-1-4757-6568-7.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006, ISBN 978-0-471-24195-9, doi:10.1002/047174882x.
-/

public section

open Filter Function InformationTheory MeasureTheory Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator NNReal Topology

noncomputable section

namespace PaperLib.InformationTheory

/-! ### Section 1: Two-Part MML and Strict Minimum Message Length (SMML) -/

section TwoPartAndSMML

/-- Two-part Minimum Message Length (MML) total codelength `L(θ, x) = assertionLen θ - logLik x θ`
combining assertion codelength and negative log-likelihood. -/
@[expose] def twoPartCodelength {X Θ : Type*} (assertionLen : Θ → ℝ) (logLik : X → Θ → ℝ)
    (x : X) (θ : Θ) : ℝ :=
  assertionLen θ - logLik x θ

/-- Pointwise evaluation of `PaperLib.InformationTheory.twoPartCodelength`. -/
theorem twoPartCodelength_apply {X Θ : Type*} (assertionLen : Θ → ℝ)
    (logLik : X → Θ → ℝ) (x : X) (θ : Θ) :
    twoPartCodelength assertionLen logLik x θ = assertionLen θ - logLik x θ := rfl

/-- Adding a parameter-independent constant to the assertion codelength shifts
`twoPartCodelength` by that constant. -/
theorem twoPartCodelength_add_const {X Θ : Type*} (assertionLen : Θ → ℝ) (logLik : X → Θ → ℝ)
    (c : ℝ) (x : X) (θ : Θ) :
    twoPartCodelength (fun ϑ ↦ assertionLen ϑ + c) logLik x θ =
      twoPartCodelength assertionLen logLik x θ + c := by
  rw [twoPartCodelength_apply, twoPartCodelength_apply]
  ring

/-- Predicate asserting that parameter `θ` minimizes the two-part MML codelength over the
feasible parameter set `s` for observed data `x`. -/
@[expose] def IsMMLMinimizer {X Θ : Type*} (assertionLen : Θ → ℝ) (logLik : X → Θ → ℝ)
    (s : Set Θ) (x : X) (θ : Θ) : Prop :=
  IsMinOn (twoPartCodelength assertionLen logLik x) s θ

/-- Characterization of `PaperLib.InformationTheory.IsMMLMinimizer` via `IsMinOn`. -/
theorem isMMLMinimizer_iff {X Θ : Type*} (assertionLen : Θ → ℝ)
    (logLik : X → Θ → ℝ) (s : Set Θ) (x : X) (θ : Θ) :
    IsMMLMinimizer assertionLen logLik s x θ ↔
      IsMinOn (fun ϑ ↦ assertionLen ϑ - logLik x ϑ) s θ := Iff.rfl

/-- Shifting the assertion codelength by a parameter-independent constant preserves MML
minimizers. -/
theorem isMMLMinimizer_add_const_iff {X Θ : Type*} (assertionLen : Θ → ℝ) (logLik : X → Θ → ℝ)
    (c : ℝ) (s : Set Θ) (x : X) (θ : Θ) :
    IsMMLMinimizer (fun ϑ ↦ assertionLen ϑ + c) logLik s x θ ↔
      IsMMLMinimizer assertionLen logLik s x θ := by
  simp only [isMMLMinimizer_iff, isMinOn_iff, add_sub_right_comm]
  constructor
  · intro h ϑ hϑ
    exact le_of_add_le_add_right (h ϑ hϑ)
  · intro h ϑ hϑ
    exact add_le_add (h ϑ hϑ) le_rfl

/-- Total probability mass `∑ x ∈ P, r x` of a partition cell `P` under data distribution `r`. -/
@[expose] def smmlCellProb {X : Type*} (r : X → ℝ) (P : Finset X) : ℝ :=
  ∑ x ∈ P, r x

/-- Pointwise evaluation of `PaperLib.InformationTheory.smmlCellProb`. -/
theorem smmlCellProb_apply {X : Type*} (r : X → ℝ) (P : Finset X) :
    smmlCellProb r P = ∑ x ∈ P, r x := rfl

/-- The SMML probability mass of the empty cell is `0`. -/
@[simp] theorem smmlCellProb_empty {X : Type*} (r : X → ℝ) :
    smmlCellProb r ∅ = 0 := by
  simp [smmlCellProb_apply]

/-- The SMML probability mass of a singleton cell `{x}` is `r x`. -/
@[simp] theorem smmlCellProb_singleton {X : Type*} (r : X → ℝ) (x : X) :
    smmlCellProb r {x} = r x := by
  simp [smmlCellProb_apply]

/-- Nonnegativity of `PaperLib.InformationTheory.smmlCellProb` for nonnegative weights. -/
theorem smmlCellProb_nonneg {X : Type*} {r : X → ℝ} {P : Finset X} (hr : ∀ x ∈ P, 0 ≤ r x) :
    0 ≤ smmlCellProb r P :=
  Finset.sum_nonneg hr

/-- Monotonicity of `PaperLib.InformationTheory.smmlCellProb` under cell inclusion. -/
@[gcongr] theorem smmlCellProb_mono {X : Type*} {r : X → ℝ} {P Q : Finset X}
    (hPQ : P ⊆ Q) (hr : ∀ x ∈ Q, 0 ≤ r x) :
    smmlCellProb r P ≤ smmlCellProb r Q :=
  Finset.sum_le_sum_of_subset_of_nonneg hPQ fun x hx _ ↦ hr x hx

/-- Finite additivity of `PaperLib.InformationTheory.smmlCellProb` on disjoint cells. -/
theorem smmlCellProb_union_disjoint {X : Type*} [DecidableEq X] (r : X → ℝ)
    {P Q : Finset X} (hPQ : Disjoint P Q) :
    smmlCellProb r (P ∪ Q) = smmlCellProb r P + smmlCellProb r Q :=
  Finset.sum_union hPQ

/-- Expected codelength of a discrete Strict Minimum Message Length (SMML) partition code with
data distribution `r`, model log-likelihood `logLik`, partition `cells`, and cell representatives
`rep`. -/
@[expose] def smmlExpectedCodelength {X Θ : Type*} (r : X → ℝ) (logLik : X → Θ → ℝ)
    (cells : Finset (Finset X)) (rep : Finset X → Θ) : ℝ :=
  -∑ P ∈ cells, smmlCellProb r P * Real.log (smmlCellProb r P) -
    ∑ P ∈ cells, ∑ x ∈ P, r x * logLik x (rep P)

/-- Pointwise evaluation of `PaperLib.InformationTheory.smmlExpectedCodelength`. -/
theorem smmlExpectedCodelength_apply {X Θ : Type*} (r : X → ℝ)
    (logLik : X → Θ → ℝ) (cells : Finset (Finset X)) (rep : Finset X → Θ) :
    smmlExpectedCodelength r logLik cells rep =
      -∑ P ∈ cells, (∑ x ∈ P, r x) * Real.log (∑ x ∈ P, r x) -
        ∑ P ∈ cells, ∑ x ∈ P, r x * logLik x (rep P) := rfl

/-- **Shannon/Gibbs source-coding lower bound for SMML**: for any probability mass function `r` on
a finite alphabet `X`, any partition `cells` of `Finset.univ`, and any cell representatives `rep`
whose conditional models are sub-normalized (`∑ x ∈ P, exp (logLik x (rep P)) ≤ 1` on each cell),
the expected SMML codelength is at least the Shannon entropy `-∑ x, r x * Real.log (r x)`. -/
theorem smmlExpectedCodelength_ge_entropy {X Θ : Type*} [Fintype X] [DecidableEq X]
    {r : X → ℝ} (hr0 : ∀ x, 0 ≤ r x) (hr1 : ∑ x, r x = 1)
    {logLik : X → Θ → ℝ} {cells : Finset (Finset X)}
    (hdisj : (cells : Set (Finset X)).PairwiseDisjoint id)
    (huniv : cells.biUnion id = Finset.univ)
    {rep : Finset X → Θ}
    (hsub : ∀ P ∈ cells, ∑ x ∈ P, Real.exp (logLik x (rep P)) ≤ 1) :
    -∑ x : X, r x * Real.log (r x) ≤ smmlExpectedCodelength r logLik cells rep := by
  classical
  -- Step 1: Isolate the active support `s` of `r` and assign each symbol to its unique cell.
  let s : Finset X := Finset.univ.filter (fun x ↦ 0 < r x)
  have hs_ne : s.Nonempty := by
    by_contra hs_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hs_empty
    have hzero : ∀ x : X, r x = 0 := fun x ↦ by
      have hx_not : x ∉ s := hs_empty ▸ Finset.notMem_empty x
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx_not
      exact le_antisymm hx_not (hr0 x)
    have hsum0 : ∑ x : X, r x = 0 := Finset.sum_eq_zero fun x _ ↦ hzero x
    linarith
  have hex_cell : ∀ x : X, ∃ P ∈ cells, x ∈ P := fun x ↦ by
    have hx : x ∈ cells.biUnion id := huniv ▸ Finset.mem_univ x
    simpa [Finset.mem_biUnion] using hx
  let cell : X → Finset X := fun x ↦ Classical.choose (hex_cell x)
  have hcell_mem : ∀ x, cell x ∈ cells := fun x ↦ (Classical.choose_spec (hex_cell x)).1
  have hx_cell : ∀ x, x ∈ cell x := fun x ↦ (Classical.choose_spec (hex_cell x)).2
  have hcell_eq : ∀ P ∈ cells, ∀ x ∈ P, cell x = P := fun P hP x hxP ↦
    hdisj.eq (hcell_mem x) hP (Finset.not_disjoint_iff.mpr ⟨x, hx_cell x, hxP⟩)
  -- Step 2: Build the sub-probability weights `b` and apply the finite log-sum inequality.
  let b : X → ℝ := fun x ↦ smmlCellProb r (cell x) * Real.exp (logLik x (rep (cell x)))
  have hb_nonneg : ∀ x, 0 ≤ b x := fun x ↦
    mul_nonneg (Finset.sum_nonneg fun y _ ↦ hr0 y) (Real.exp_pos _).le
  have hb_pos : ∀ x ∈ s, 0 < b x := fun x hx ↦ by
    have hrx : 0 < r x := (Finset.mem_filter.mp hx).2
    have hcell_pos : 0 < smmlCellProb r (cell x) :=
      lt_of_lt_of_le hrx (Finset.single_le_sum (fun y _ ↦ hr0 y) (hx_cell x))
    exact mul_pos hcell_pos (Real.exp_pos _)
  have hlogsum := sum_mul_log_div_le hs_ne (fun x _ ↦ hr0 x) hb_pos
  have hrs_eq : ∑ x ∈ s, r x = 1 := by
    rw [← hr1]
    exact Finset.sum_filter_of_ne fun x _ hx ↦
      lt_of_le_of_ne (hr0 x) (Ne.symm hx)
  have hbs_le : ∑ x ∈ s, b x ≤ 1 := by
    calc ∑ x ∈ s, b x
        ≤ ∑ x : X, b x :=
          Finset.sum_le_univ_sum_of_nonneg hb_nonneg
      _ = ∑ P ∈ cells, ∑ x ∈ P, b x := by
          rw [← huniv, Finset.sum_biUnion hdisj]
          exact Finset.sum_congr rfl fun P _ ↦ rfl
      _ = ∑ P ∈ cells, smmlCellProb r P * ∑ x ∈ P, Real.exp (logLik x (rep P)) := by
          refine Finset.sum_congr rfl fun P hP ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x hxP ↦ by simp [b, hcell_eq P hP x hxP]
      _ ≤ ∑ P ∈ cells, smmlCellProb r P * 1 := by
          refine Finset.sum_le_sum fun P hP ↦ ?_
          exact mul_le_mul_of_nonneg_left (hsub P hP) (Finset.sum_nonneg fun y _ ↦ hr0 y)
      _ = ∑ P ∈ cells, ∑ x ∈ P, r x :=
          Finset.sum_congr rfl fun P _ ↦ mul_one _
      _ = ∑ x : X, r x := by
          rw [← huniv, Finset.sum_biUnion hdisj]
          exact Finset.sum_congr rfl fun P _ ↦ rfl
      _ = 1 := hr1
  have hbs_pos : 0 < ∑ x ∈ s, b x := Finset.sum_pos hb_pos hs_ne
  have hlog_nonneg : 0 ≤ (∑ x ∈ s, r x) * Real.log ((∑ x ∈ s, r x) / ∑ x ∈ s, b x) := by
    rw [hrs_eq, one_mul]
    exact Real.log_nonneg ((one_le_div hbs_pos).mpr hbs_le)
  -- Step 3: Expand `∑ x ∈ s, r x * log (r x / b x)` into entropy minus expected SMML codelength.
  have hrhs_eq : ∑ x ∈ s, r x * Real.log (r x / b x) =
      (∑ x : X, r x * Real.log (r x)) -
        (∑ P ∈ cells, smmlCellProb r P * Real.log (smmlCellProb r P)) -
        (∑ P ∈ cells, ∑ x ∈ P, r x * logLik x (rep P)) := by
    have hsplit : ∑ x ∈ s, r x * Real.log (r x / b x) =
        ∑ x ∈ s, (r x * Real.log (r x) - r x * Real.log (smmlCellProb r (cell x)) -
          r x * logLik x (rep (cell x))) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hrx : 0 < r x := (Finset.mem_filter.mp hx).2
      have hcell_pos : 0 < smmlCellProb r (cell x) :=
        lt_of_lt_of_le hrx (Finset.single_le_sum (fun y _ ↦ hr0 y) (hx_cell x))
      rw [Real.log_div hrx.ne' (hb_pos x hx).ne',
        Real.log_mul hcell_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hs_all : ∀ (f : X → ℝ), (∀ x, r x = 0 → f x = 0) → ∑ x ∈ s, f x = ∑ x : X, f x :=
      fun f hf ↦ Finset.sum_filter_of_ne fun x _ hx0 ↦
        lt_of_le_of_ne (hr0 x) (fun h ↦ hx0 (hf x h.symm))
    have hsum_entropy : ∑ x ∈ s, r x * Real.log (r x) = ∑ x : X, r x * Real.log (r x) :=
      hs_all _ fun x hx0 ↦ by simp [hx0]
    have hsum_cell_log : ∑ x ∈ s, r x * Real.log (smmlCellProb r (cell x)) =
        ∑ P ∈ cells, smmlCellProb r P * Real.log (smmlCellProb r P) := by
      rw [hs_all _ fun x hx0 ↦ by simp [hx0], ← huniv, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun P hP ↦ ?_
      change (∑ x ∈ P, r x * Real.log (smmlCellProb r (cell x))) = _
      rw [Finset.sum_congr rfl fun x hxP ↦ by rw [hcell_eq P hP x hxP], ← Finset.sum_mul]
      rfl
    have hsum_logLik : ∑ x ∈ s, r x * logLik x (rep (cell x)) =
        ∑ P ∈ cells, ∑ x ∈ P, r x * logLik x (rep P) := by
      rw [hs_all _ fun x hx0 ↦ by simp [hx0], ← huniv, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun P hP ↦ ?_
      exact Finset.sum_congr rfl fun x hxP ↦ by rw [hcell_eq P hP x hxP]
    rw [hsum_entropy, hsum_cell_log, hsum_logLik]
  have hineq := hlog_nonneg.trans (hlogsum.trans_eq hrhs_eq)
  rw [smmlExpectedCodelength_apply]
  simp_rw [smmlCellProb_apply] at hineq
  linarith [hineq]

end TwoPartAndSMML

/-! ### Section 2: Wallace--Freeman Codelength and Penalized M-Estimation Equivalence -/

section WallaceFreeman

/-- Wallace--Freeman (MML87) asymptotic codelength
`-log prior(θ) + (1/2) log fisherDet(θ) + (d/2) log kappa_d + d/2 - logLik x θ`. -/
@[expose] def wallaceFreemanCodelength {X Θ : Type*} (prior : Θ → ℝ) (fisherDet : Θ → ℝ)
    (kappa_d : ℝ) (d : ℕ) (logLik : X → Θ → ℝ) (x : X) (θ : Θ) : ℝ :=
  -Real.log (prior θ) + (1 / 2 : ℝ) * Real.log (fisherDet θ) +
    ((d : ℝ) / 2) * Real.log kappa_d + (d : ℝ) / 2 - logLik x θ

/-- Pointwise evaluation of `PaperLib.InformationTheory.wallaceFreemanCodelength`. -/
theorem wallaceFreemanCodelength_apply {X Θ : Type*} (prior : Θ → ℝ)
    (fisherDet : Θ → ℝ) (kappa_d : ℝ) (d : ℕ) (logLik : X → Θ → ℝ) (x : X) (θ : Θ) :
    wallaceFreemanCodelength prior fisherDet kappa_d d logLik x θ =
      -Real.log (prior θ) + (1 / 2 : ℝ) * Real.log (fisherDet θ) +
        ((d : ℝ) / 2) * Real.log kappa_d + (d : ℝ) / 2 - logLik x θ := rfl

/-- Sample-size-independent Wallace--Freeman model complexity penalty
`-log prior(θ) + (1/2) log perFisherDet(θ)`. -/
@[expose] def wallaceFreemanPenalty {Θ : Type*} (prior : Θ → ℝ) (perFisherDet : Θ → ℝ)
    (θ : Θ) : ℝ :=
  -Real.log (prior θ) + (1 / 2 : ℝ) * Real.log (perFisherDet θ)

/-- Pointwise evaluation of `PaperLib.InformationTheory.wallaceFreemanPenalty`. -/
theorem wallaceFreemanPenalty_apply {Θ : Type*} (prior : Θ → ℝ)
    (perFisherDet : Θ → ℝ) (θ : Θ) :
    wallaceFreemanPenalty prior perFisherDet θ =
      -Real.log (prior θ) + (1 / 2 : ℝ) * Real.log (perFisherDet θ) := rfl

/-- Exact algebraic equivalence between the sample-averaged Wallace--Freeman codelength and the
penalized empirical negative log-likelihood criterion when `fisherDet θ = n^d * perFisherDet θ` and
`logLik x θ = ∑ i : Fin n, logLik1 (x i) θ`. -/
theorem wallaceFreemanCodelength_eq_penalizedCriterion {Y Θ : Type*} {n : ℕ} (hn : 0 < n)
    (prior fisherDet perFisherDet : Θ → ℝ) (kappa_d : ℝ) (d : ℕ)
    (logLik : (Fin n → Y) → Θ → ℝ) (logLik1 : Y → Θ → ℝ) (x : Fin n → Y) (θ : Θ)
    (_hprior : 0 < prior θ) (hper : 0 < perFisherDet θ) (_hkappa : 0 < kappa_d)
    (hfisher : fisherDet θ = (n : ℝ) ^ d * perFisherDet θ)
    (hlik : logLik x θ = ∑ i : Fin n, logLik1 (x i) θ) :
    (n : ℝ)⁻¹ * wallaceFreemanCodelength prior fisherDet kappa_d d logLik x θ =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (-logLik1 (x i) θ) +
        (n : ℝ)⁻¹ * wallaceFreemanPenalty prior perFisherDet θ) +
        ((d : ℝ) / (2 * (n : ℝ))) * Real.log n +
        ((d : ℝ) / (2 * (n : ℝ))) * (Real.log kappa_d + 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_det : Real.log (fisherDet θ) = (d : ℝ) * Real.log n + Real.log (perFisherDet θ) := by
    rw [hfisher, Real.log_mul (pow_pos hn_pos d).ne' hper.ne', Real.log_pow]
  rw [wallaceFreemanCodelength_apply, wallaceFreemanPenalty_apply, hlog_det, hlik,
    Finset.sum_neg_distrib]
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  field_simp
  ring

/-- Exact minimizer equivalence between the Wallace--Freeman codelength and the sample-averaged
penalized negative log-likelihood criterion on a parameter set `s` under regular Fisher-determinant
scaling. -/
theorem isMinOn_wallaceFreemanCodelength_iff {Y Θ : Type*} {n : ℕ} (hn : 0 < n)
    {prior fisherDet perFisherDet : Θ → ℝ} {kappa_d : ℝ} (hkappa : 0 < kappa_d)
    (d : ℕ) {logLik : (Fin n → Y) → Θ → ℝ} {logLik1 : Y → Θ → ℝ} {x : Fin n → Y}
    {s : Set Θ} {θ : Θ} (hθ : θ ∈ s)
    (hprior : ∀ ϑ ∈ s, 0 < prior ϑ) (hper : ∀ ϑ ∈ s, 0 < perFisherDet ϑ)
    (hfisher : ∀ ϑ ∈ s, fisherDet ϑ = (n : ℝ) ^ d * perFisherDet ϑ)
    (hlik : ∀ ϑ ∈ s, logLik x ϑ = ∑ i : Fin n, logLik1 (x i) ϑ) :
    IsMinOn (wallaceFreemanCodelength prior fisherDet kappa_d d logLik x) s θ ↔
      IsMinOn (fun ϑ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (-logLik1 (x i) ϑ) +
        (n : ℝ)⁻¹ * wallaceFreemanPenalty prior perFisherDet ϑ) s θ := by
  let c : ℝ := ((d : ℝ) / (2 * (n : ℝ))) * Real.log n +
    ((d : ℝ) / (2 * (n : ℝ))) * (Real.log kappa_d + 1)
  have heq : ∀ ϑ ∈ s,
      (n : ℝ)⁻¹ * wallaceFreemanCodelength prior fisherDet kappa_d d logLik x ϑ =
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (-logLik1 (x i) ϑ) +
          (n : ℝ)⁻¹ * wallaceFreemanPenalty prior perFisherDet ϑ) + c := fun ϑ hϑ ↦ by
    rw [wallaceFreemanCodelength_eq_penalizedCriterion hn prior fisherDet perFisherDet
      kappa_d d logLik logLik1 x ϑ (hprior ϑ hϑ) (hper ϑ hϑ) hkappa (hfisher ϑ hϑ) (hlik ϑ hϑ)]
    simp only [c, add_assoc]
  have hinv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
  refine ⟨fun hmin ϑ hϑ ↦ ?_, fun hmin ϑ hϑ ↦ ?_⟩
  · have hle : (n : ℝ)⁻¹ * wallaceFreemanCodelength prior fisherDet kappa_d d logLik x θ ≤
        (n : ℝ)⁻¹ * wallaceFreemanCodelength prior fisherDet kappa_d d logLik x ϑ :=
      mul_le_mul_of_nonneg_left (hmin hϑ) hinv_pos.le
    rw [heq θ hθ, heq ϑ hϑ] at hle
    exact le_of_add_le_add_right hle
  · have hle :
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (-logLik1 (x i) θ) +
          (n : ℝ)⁻¹ * wallaceFreemanPenalty prior perFisherDet θ) + c ≤
        ((n : ℝ)⁻¹ * ∑ i : Fin n, (-logLik1 (x i) ϑ) +
          (n : ℝ)⁻¹ * wallaceFreemanPenalty prior perFisherDet ϑ) + c :=
      add_le_add (hmin hϑ) (le_refl c)
    rw [← heq θ hθ, ← heq ϑ hϑ] at hle
    exact (mul_le_mul_iff_right₀ hinv_pos).mp hle

/-- **BIC asymptotic expansion of Wallace--Freeman codelength**: as `n → ∞`, subtracting the BIC
criterion `-logLik n (x n) θ + (d / 2) log n` from `wallaceFreemanCodelength` converges to
`-log prior(θ) + (1/2) log perFisherDet(θ) + (d / 2) (log kappa_d + 1)`. -/
theorem tendsto_wallaceFreemanCodelength_sub_bic {Θ : Type*} {X : ℕ → Type*}
    {prior : Θ → ℝ} {fisherDet : ℕ → Θ → ℝ} {perFisherDet : Θ → ℝ}
    {kappa_d : ℝ} (d : ℕ) {logLik : ∀ n, X n → Θ → ℝ} (x : ∀ n, X n) {θ : Θ}
    (hprior : 0 < prior θ) (hper : 0 < perFisherDet θ) (hkappa : 0 < kappa_d)
    (hfisher : ∀ n, 0 < n → fisherDet n θ = (n : ℝ) ^ d * perFisherDet θ) :
    Tendsto (fun n : ℕ ↦
      wallaceFreemanCodelength prior (fisherDet n) kappa_d d (logLik n) (x n) θ -
        (-logLik n (x n) θ + ((d : ℝ) / 2) * Real.log n))
      atTop
      (nhds (-Real.log (prior θ) + (1 / 2 : ℝ) * Real.log (perFisherDet θ) +
        ((d : ℝ) / 2) * (Real.log kappa_d + 1))) := by
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hn_pos : 0 < n := hn
  have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn_ne : (n : ℝ) ≠ 0 := hn_rpos.ne'
  let x' : Fin n → ℝ := fun i ↦ if i = ⟨0, hn_pos⟩ then logLik n (x n) θ else 0
  have hlik' : logLik n (x n) θ = ∑ i : Fin n, (fun y (_ : Θ) ↦ y) (x' i) θ := by
    simp [x', Finset.sum_ite_eq']
  have hcrit := wallaceFreemanCodelength_eq_penalizedCriterion hn_pos prior (fisherDet n)
    perFisherDet kappa_d d (fun _ ϑ ↦ logLik n (x n) ϑ) (fun y _ ↦ y) x' θ
    hprior hper hkappa (hfisher n hn_pos) hlik'
  have hsum_neg : ∑ i : Fin n, -x' i = -logLik n (x n) θ := by
    rw [Finset.sum_neg_distrib, ← hlik']
  rw [wallaceFreemanPenalty_apply, hsum_neg] at hcrit
  have hmul := congrArg (fun t : ℝ ↦ (n : ℝ) * t) hcrit
  change (n : ℝ) * ((n : ℝ)⁻¹ *
      wallaceFreemanCodelength prior (fisherDet n) kappa_d d (logLik n) (x n) θ) = _ at hmul
  rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul] at hmul
  dsimp only
  rw [hmul]
  field_simp
  ring

end WallaceFreeman

/-! ### Section 3: High-Rate Cell Volume Optimization and Local SMML Convergence -/

section LocalAsymptotics

private lemma neg_log_add_nsm_volume_eq {d : ℕ} (hd : 0 < d) {κ v : ℝ}
    (hκ : 0 < κ) (hv : 0 < v) :
    -Real.log v + ((d : ℝ) * κ / 2) * v ^ ((2 : ℝ) / d) =
      (d : ℝ) / 2 * Real.log κ + (d : ℝ) / 2 +
        (d : ℝ) / 2 * (Real.exp ((2 / (d : ℝ)) * Real.log (v * κ ^ ((d : ℝ) / 2))) -
          (2 / (d : ℝ)) * Real.log (v * κ ^ ((d : ℝ) / 2)) - 1) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  set t : ℝ := (2 / (d : ℝ)) * Real.log (v * κ ^ ((d : ℝ) / 2))
  have hvk_pos : 0 < v * κ ^ ((d : ℝ) / 2) := mul_pos hv (Real.rpow_pos_of_pos hκ _)
  have hexp_eq : Real.exp ((d : ℝ) * t / 2) = v * κ ^ ((d : ℝ) / 2) := by
    rw [show (d : ℝ) * t / 2 = Real.log (v * κ ^ ((d : ℝ) / 2)) by dsimp [t]; field_simp,
      Real.exp_log hvk_pos]
  have hv_eq : v = κ ^ (-(d : ℝ) / 2) * Real.exp ((d : ℝ) * t / 2) := by
    rw [hexp_eq, mul_comm v, ← mul_assoc, ← Real.rpow_add hκ,
      show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  have hlog_v : -Real.log v = (d : ℝ) / 2 * Real.log κ - (d : ℝ) * t / 2 := by
    rw [hv_eq, Real.log_mul (Real.rpow_pos_of_pos hκ _).ne' (Real.exp_pos _).ne',
      Real.log_rpow hκ, Real.log_exp]
    ring
  have hrpow_v : ((d : ℝ) * κ / 2) * v ^ ((2 : ℝ) / d) = ((d : ℝ) / 2) * Real.exp t := by
    rw [hv_eq, Real.mul_rpow (Real.rpow_pos_of_pos hκ _).le (Real.exp_pos _).le,
      ← Real.rpow_mul hκ.le, show (-(d : ℝ) / 2) * ((2 : ℝ) / d) = -1 by field_simp,
      Real.rpow_neg_one, ← Real.exp_mul,
      show (d : ℝ) * t / 2 * ((2 : ℝ) / d) = t by field_simp]
    have hκ_ne : κ ≠ 0 := hκ.ne'
    field_simp
  rw [hlog_v, hrpow_v]
  ring

/-- **High-rate quantizer volume optimization inequality**: for positive dimension `d`, positive
normalized second moment `κ`, and positive cell volume `v`,
`(d / 2) log κ + d / 2 ≤ -log v + (d κ / 2) v^(2/d)`. -/
theorem neg_log_add_nsm_volume_ge {d : ℕ} (hd : 0 < d) {κ v : ℝ} (hκ : 0 < κ) (hv : 0 < v) :
    (d : ℝ) / 2 * Real.log κ + (d : ℝ) / 2 ≤
      -Real.log v + ((d : ℝ) * κ / 2) * v ^ ((2 : ℝ) / d) := by
  rw [neg_log_add_nsm_volume_eq hd hκ hv]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hexp_bound := Real.add_one_le_exp ((2 / (d : ℝ)) * Real.log (v * κ ^ ((d : ℝ) / 2)))
  nlinarith [hd_pos, hexp_bound]

/-- **Unique extremal volume characterization**: equality holds in
`PaperLib.InformationTheory.neg_log_add_nsm_volume_ge` if and only if `v = κ^(-d / 2)`. -/
theorem neg_log_add_nsm_volume_eq_iff {d : ℕ} (hd : 0 < d) {κ v : ℝ} (hκ : 0 < κ) (hv : 0 < v) :
    -Real.log v + ((d : ℝ) * κ / 2) * v ^ ((2 : ℝ) / d) =
      (d : ℝ) / 2 * Real.log κ + (d : ℝ) / 2 ↔ v = κ ^ (-(d : ℝ) / 2) := by
  rw [neg_log_add_nsm_volume_eq hd hκ hv]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set t : ℝ := (2 / (d : ℝ)) * Real.log (v * κ ^ ((d : ℝ) / 2))
  have hvk_pos : 0 < v * κ ^ ((d : ℝ) / 2) := mul_pos hv (Real.rpow_pos_of_pos hκ _)
  have hiff_t : (d : ℝ) / 2 * Real.log κ + (d : ℝ) / 2 +
      (d : ℝ) / 2 * (Real.exp t - t - 1) =
      (d : ℝ) / 2 * Real.log κ + (d : ℝ) / 2 ↔ t = 0 := by
    refine ⟨fun heq ↦ ?_, fun ht ↦ by simp [ht]⟩
    by_contra ht
    have hlt := Real.add_one_lt_exp ht
    nlinarith
  rw [hiff_t]
  have hlog_iff : Real.log (v * κ ^ ((d : ℝ) / 2)) = 0 ↔ v * κ ^ ((d : ℝ) / 2) = 1 := by
    rw [Real.log_eq_zero]
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inl h)⟩
    rcases h with h0 | h1 | hm1
    · exact absurd h0 hvk_pos.ne'
    · exact h1
    · linarith
  calc t = 0
      ↔ Real.log (v * κ ^ ((d : ℝ) / 2)) = 0 := by
          dsimp [t]; rw [mul_eq_zero, or_iff_right (by positivity)]
    _ ↔ v * κ ^ ((d : ℝ) / 2) = 1 := hlog_iff
    _ ↔ v = κ ^ (-(d : ℝ) / 2) := by
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · have hmul := congrArg (fun u ↦ u * κ ^ (-(d : ℝ) / 2)) h
            rw [one_mul, mul_assoc, ← Real.rpow_add hκ,
              show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, mul_one] at hmul
            exact hmul
          · rw [h, ← Real.rpow_add hκ, show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring,
              Real.rpow_zero]

private lemma norm_toEuclideanLin_le {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin S u‖ ≤ ‖S‖ * ‖u‖ :=
  (Matrix.toEuclideanLin S).toContinuousLinearMap.le_opNorm u

private lemma taylor_second_order_ball_bound {d : ℕ} {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} {r K : ℝ}
    (hπ : ContDiffOn ℝ 2 π (Metric.ball θ r))
    (hK : ∀ y ∈ Metric.ball θ r, ‖fderiv ℝ (fderiv ℝ π) y‖ ≤ K)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ < r) :
    |π (θ + v) - π θ - fderiv ℝ π θ v| ≤ (1 / 2 : ℝ) * K * ‖v‖ ^ 2 := by
  -- Step 1: Restrict `π` to the segment `φ(t) = θ + t • v` inside `Metric.ball θ r`.
  let φ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ θ + t • v
  let g : ℝ → ℝ := π ∘ φ
  let U : Set ℝ := φ ⁻¹' Metric.ball θ r
  have hφ_cont : Continuous φ := continuous_const.add (continuous_id.smul continuous_const)
  have hU_open : IsOpen U := Metric.isOpen_ball.preimage hφ_cont
  have hIcc_sub : Icc (0 : ℝ) 1 ⊆ U := fun t ht ↦ by
    simp only [U, Set.mem_preimage, Metric.mem_ball, dist_eq_norm, φ, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc t * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)
      _ = ‖v‖ := one_mul _
      _ < r := hv
  have hg_contDiff : ContDiffOn ℝ 2 g (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (hπ.comp (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
      (Set.mapsTo_preimage _ _)).mono hIcc_sub
  -- Step 2: Apply Taylor's theorem with Lagrange remainder and identify the first two derivatives.
  obtain ⟨ξ, hξ_mem, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (zero_ne_one' ℝ) hg_contDiff
  have hξ_Icc : ξ ∈ Icc (0 : ℝ) 1 := (uIcc_of_le (zero_le_one' ℝ)) ▸ Ioo_subset_Icc_self hξ_mem
  have hderiv_eq : ∀ t ∈ U, HasDerivAt g (fderiv ℝ π (φ t) v) t := fun t ht ↦ by
    have hπ_at : ContDiffAt ℝ 2 π (φ t) := hπ.contDiffAt (Metric.isOpen_ball.mem_nhds ht)
    have hfderiv : HasFDerivAt π (fderiv ℝ π (φ t)) (φ t) :=
      (hπ_at.differentiableAt (by norm_num)).hasFDerivAt
    have hφ_at : HasDerivAt φ v t := by
      simpa [φ] using (hasDerivAt_id t).smul_const v |>.const_add θ
    exact hfderiv.comp_hasDerivAt t hφ_at
  have htaylor : taylorWithinEval g 1 (uIcc (0 : ℝ) 1) 0 1 = π θ + fderiv ℝ π θ v := by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, Nat.cast_zero, zero_add,
      Nat.factorial_zero, Nat.cast_one, mul_one, inv_one, sub_zero, pow_one, one_smul,
      iteratedDerivWithin_one]
    have h0U : (0 : ℝ) ∈ U := hIcc_sub (left_mem_Icc.mpr zero_le_one)
    have hd0 : DifferentiableAt ℝ g 0 := (hderiv_eq 0 h0U).differentiableAt
    rw [hd0.derivWithin ((uniqueDiffOn_uIcc (zero_ne_one' ℝ)).uniqueDiffWithinAt
      left_mem_uIcc), (hderiv_eq 0 h0U).deriv]
    simp [g, φ]
  have hderiv2 : iteratedDeriv 2 g ξ = (fderiv ℝ (fderiv ℝ π) (φ ξ) v) v := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hξU : ξ ∈ U := hIcc_sub hξ_Icc
    have hev : deriv g =ᶠ[𝓝 ξ] fun t ↦ fderiv ℝ π (φ t) v := by
      filter_upwards [hU_open.mem_nhds hξU] with t ht
      exact (hderiv_eq t ht).deriv
    rw [hev.deriv_eq]
    have hπ_at : ContDiffAt ℝ 2 π (φ ξ) := hπ.contDiffAt (Metric.isOpen_ball.mem_nhds hξU)
    have hfd2 : HasFDerivAt (fderiv ℝ π) (fderiv ℝ (fderiv ℝ π) (φ ξ)) (φ ξ) :=
      (hπ_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num) |>.hasFDerivAt
    have hφ_at : HasDerivAt φ v ξ := by
      simpa [φ] using (hasDerivAt_id ξ).smul_const v |>.const_add θ
    have hcomp : HasDerivAt (fun t ↦ fderiv ℝ π (φ t)) (fderiv ℝ (fderiv ℝ π) (φ ξ) v) ξ :=
      hfd2.comp_hasDerivAt ξ hφ_at
    simpa using (hcomp.clm_apply (hasDerivAt_const ξ v)).deriv
  -- Step 3: Bound the second-order Lagrange remainder via the Hessian operator norm `K`.
  have hg1 : g 1 = π (θ + v) := by simp [g, φ]
  rw [hg1, htaylor] at hrem
  have hsub_eq : π (θ + v) - π θ - fderiv ℝ π θ v =
      (1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ π) (φ ξ) v) v := by
    rw [← sub_sub] at hrem
    rw [hrem, hderiv2]
    norm_num [Nat.factorial]
    ring
  rw [hsub_eq, abs_mul, abs_of_nonneg (by norm_num)]
  have hhess_bound : |(fderiv ℝ (fderiv ℝ π) (φ ξ) v) v| ≤
      ‖fderiv ℝ (fderiv ℝ π) (φ ξ)‖ * ‖v‖ ^ 2 := by
    rw [← Real.norm_eq_abs]
    calc ‖(fderiv ℝ (fderiv ℝ π) (φ ξ) v) v‖
        ≤ ‖fderiv ℝ (fderiv ℝ π) (φ ξ) v‖ * ‖v‖ :=
          (fderiv ℝ (fderiv ℝ π) (φ ξ) v).le_opNorm v
      _ ≤ (‖fderiv ℝ (fderiv ℝ π) (φ ξ)‖ * ‖v‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ π) (φ ξ)).le_opNorm v) (norm_nonneg v)
      _ = ‖fderiv ℝ (fderiv ℝ π) (φ ξ)‖ * ‖v‖ ^ 2 := by ring
  have hKξ : ‖fderiv ℝ (fderiv ℝ π) (φ ξ)‖ ≤ K := hK (φ ξ) (hIcc_sub hξ_Icc)
  calc (1 / 2 : ℝ) * |(fderiv ℝ (fderiv ℝ π) (φ ξ) v) v|
      ≤ (1 / 2 : ℝ) * (‖fderiv ℝ (fderiv ℝ π) (φ ξ)‖ * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hhess_bound (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (K * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKξ (sq_nonneg _)) (by norm_num)
    _ = (1 / 2 : ℝ) * K * ‖v‖ ^ 2 := by ring

/-- **Second-order Taylor prior-mass error estimate on centered bounded cells**: for a $C^2$ prior
`π` on `Metric.ball θ r` with Hessian operator norm bounded by `K`, and a measurable centered
bounded cell `C ⊆ Metric.ball 0 R` (`∫ u in C, u = 0`) scaled by `S` with `‖S‖ * R ≤ r`,
`|(∫ u in C, π (θ + S.toEuclideanLin u)) - π θ * volume.real C| ≤
(1 / 2) * K * R ^ 2 * ‖S‖ ^ 2 * volume.real C`. -/
theorem integral_prior_affine_cell_error {d : ℕ} {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} {r K : ℝ} (hr : 0 < r)
    (hπ : ContDiffOn ℝ 2 π (Metric.ball θ r))
    (hK : ∀ y ∈ Metric.ball θ r, ‖fderiv ℝ (fderiv ℝ π) y‖ ≤ K)
    {S : Matrix (Fin d) (Fin d) ℝ} {C : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    (hC_meas : MeasurableSet C) (hC_sub : C ⊆ Metric.ball 0 R)
    (hC_cent : ∫ u in C, u = 0) (hSR : ‖S‖ * R ≤ r) :
    |(∫ u in C, π (θ + Matrix.toEuclideanLin S u)) - π θ * volume.real C| ≤
      (1 / 2 : ℝ) * K * R ^ 2 * ‖S‖ ^ 2 * volume.real C := by
  -- Step 1: Handle `C = ∅`, then bound `‖S u‖ < r` and annihilate the linear term via centering.
  by_cases hC_empty : C = ∅
  · subst hC_empty
    simp
  have hC_ne : C.Nonempty := Set.nonempty_iff_ne_empty.mpr hC_empty
  obtain ⟨u₀, hu₀⟩ := hC_ne
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg u₀) (mem_ball_zero_iff.mp (hC_sub hu₀))
  have hvol_lt : volume C < ⊤ :=
    (measure_mono (hC_sub.trans Metric.ball_subset_closedBall)).trans_lt
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).measure_lt_top
  have hSu_lt : ∀ u ∈ C, ‖Matrix.toEuclideanLin S u‖ < r := fun u hu ↦ by
    have hu_lt : ‖u‖ < R := mem_ball_zero_iff.mp (hC_sub hu)
    by_cases hS0 : ‖S‖ = 0
    · exact (norm_toEuclideanLin_le S u).trans_lt (by simpa [hS0] using hr)
    · have hS_pos : 0 < ‖S‖ := lt_of_le_of_ne (norm_nonneg S) (Ne.symm hS0)
      exact (norm_toEuclideanLin_le S u).trans_lt
        ((mul_lt_mul_of_pos_left hu_lt hS_pos).trans_le hSR)
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (fderiv ℝ π θ).comp (Matrix.toEuclideanLin S).toContinuousLinearMap
  have hL_apply : ∀ u, L u = fderiv ℝ π θ (Matrix.toEuclideanLin S u) := fun _ ↦ rfl
  have hint_id : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ u) C volume := by
    refine IntegrableOn.of_bound hvol_lt continuous_id.aestronglyMeasurable R ?_
    filter_upwards [ae_restrict_mem hC_meas] with u hu
    exact (mem_ball_zero_iff.mp (hC_sub hu)).le
  have hint_L_zero : ∫ u in C, L u = 0 := by
    rw [L.integral_comp_comm hint_id, hC_cent, map_zero]
  have hint_L : IntegrableOn L C volume := L.integrable_comp hint_id
  have hint_const : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ π θ) C volume :=
    integrableOn_const hvol_lt.ne
  -- Step 2: Establish the uniform quadratic pointwise remainder bound and integrability on `C`.
  have hball_mem : ∀ u ∈ C, θ + Matrix.toEuclideanLin S u ∈ Metric.ball θ r := fun u hu ↦ by
    simpa [Metric.mem_ball, dist_eq_norm] using hSu_lt u hu
  have hK_nn : 0 ≤ K :=
    (norm_nonneg (fderiv ℝ (fderiv ℝ π) θ)).trans (hK θ (Metric.mem_ball_self hr))
  have hpt_bound : ∀ u ∈ C, |π (θ + Matrix.toEuclideanLin S u) - π θ - L u| ≤
      (1 / 2 : ℝ) * K * R ^ 2 * ‖S‖ ^ 2 := fun u hu ↦ by
    have htay := taylor_second_order_ball_bound hπ hK (hSu_lt u hu)
    have hnorm_sq : ‖Matrix.toEuclideanLin S u‖ ^ 2 ≤ (‖S‖ * R) ^ 2 := by
      refine sq_le_sq' ?_ ((norm_toEuclideanLin_le S u).trans
        (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp (hC_sub hu)).le (norm_nonneg S)))
      linarith [norm_nonneg (Matrix.toEuclideanLin S u),
        mul_nonneg (norm_nonneg S) hR_pos.le]
    calc |π (θ + Matrix.toEuclideanLin S u) - π θ - L u|
        ≤ (1 / 2 : ℝ) * K * ‖Matrix.toEuclideanLin S u‖ ^ 2 := htay
      _ ≤ (1 / 2 : ℝ) * K * (‖S‖ * R) ^ 2 :=
          mul_le_mul_of_nonneg_left hnorm_sq (by positivity)
      _ = (1 / 2 : ℝ) * K * R ^ 2 * ‖S‖ ^ 2 := by ring
  have hint_f : IntegrableOn (fun u ↦ π (θ + Matrix.toEuclideanLin S u)) C volume := by
    have hcont : ContinuousOn (fun u ↦ π (θ + Matrix.toEuclideanLin S u)) C := by
      refine hπ.continuousOn.comp ?_ hball_mem
      exact continuous_const.add (Matrix.toEuclideanLin S).toContinuousLinearMap.continuous
        |>.continuousOn
    let B : ℝ := |π θ| + ‖fderiv ℝ π θ‖ * r + (1 / 2 : ℝ) * K * R ^ 2 * ‖S‖ ^ 2
    refine IntegrableOn.of_bound hvol_lt (hcont.aestronglyMeasurable hC_meas) B ?_
    filter_upwards [ae_restrict_mem hC_meas] with u hu
    rw [Real.norm_eq_abs]
    have hrem_bound := hpt_bound u hu
    have hlin_bound : |L u| ≤ ‖fderiv ℝ π θ‖ * r := by
      rw [← Real.norm_eq_abs, hL_apply]
      exact ((fderiv ℝ π θ).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hSu_lt u hu).le (norm_nonneg _))
    have htri := abs_add_three (π (θ + Matrix.toEuclideanLin S u) - π θ - L u) (π θ) (L u)
    have heq_f : (π (θ + Matrix.toEuclideanLin S u) - π θ - L u) + π θ + L u =
        π (θ + Matrix.toEuclideanLin S u) := by ring
    rw [heq_f] at htri
    dsimp only [B]
    linarith
  -- Step 3: Integrate the remainder over `C` using `∫ u in C, L u = 0`.
  have hint_diff : (∫ u in C, π (θ + Matrix.toEuclideanLin S u)) - π θ * volume.real C =
      ∫ u in C, (π (θ + Matrix.toEuclideanLin S u) - π θ - L u) := by
    symm
    calc ∫ u in C, (π (θ + Matrix.toEuclideanLin S u) - π θ - L u)
        = (∫ u in C, (π (θ + Matrix.toEuclideanLin S u) - π θ)) - ∫ u in C, L u :=
          integral_sub (hint_f.sub hint_const) hint_L
      _ = ((∫ u in C, π (θ + Matrix.toEuclideanLin S u)) - ∫ _u in C, π θ) - 0 := by
          rw [integral_sub hint_f hint_const, hint_L_zero]
      _ = (∫ u in C, π (θ + Matrix.toEuclideanLin S u)) - π θ * volume.real C := by
          rw [sub_zero, setIntegral_const, smul_eq_mul, mul_comm (volume.real C)]
  rw [hint_diff, ← Real.norm_eq_abs]
  calc ‖∫ u in C, (π (θ + Matrix.toEuclideanLin S u) - π θ - L u)‖
      ≤ ∫ u in C, ‖π (θ + Matrix.toEuclideanLin S u) - π θ - L u‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _u in C, (1 / 2 : ℝ) * K * R ^ 2 * ‖S‖ ^ 2 := by
        refine setIntegral_mono_on ((hint_f.sub hint_const).sub hint_L).norm
          (integrableOn_const hvol_lt.ne) hC_meas fun u hu ↦ ?_
        rw [Real.norm_eq_abs]
        exact hpt_bound u hu
    _ = (1 / 2 : ℝ) * K * R ^ 2 * ‖S‖ ^ 2 * volume.real C := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]

private lemma abs_det_eq_rpow_neg_half {d : ℕ} {J S : Matrix (Fin d) (Fin d) ℝ}
    (hJ : J.PosDef) (hS : S * Sᵀ = J⁻¹) :
    |S.det| = J.det ^ (-1 / 2 : ℝ) := by
  have hJ_pos : 0 < J.det := hJ.det_pos
  have hdet_sq : S.det * S.det = (J.det)⁻¹ := by
    calc S.det * S.det
        = S.det * Sᵀ.det := by rw [Matrix.det_transpose]
      _ = (S * Sᵀ).det := (Matrix.det_mul S Sᵀ).symm
      _ = (J⁻¹).det := by rw [hS]
      _ = (J.det)⁻¹ := by rw [Matrix.det_nonsing_inv J, Ring.inverse_eq_inv]
  calc |S.det|
      = Real.sqrt (S.det * S.det) := (Real.sqrt_mul_self_eq_abs S.det).symm
    _ = Real.sqrt ((J.det)⁻¹) := by rw [hdet_sq]
    _ = ((J.det)⁻¹) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    _ = (J.det ^ (1 / 2 : ℝ))⁻¹ := Real.inv_rpow hJ_pos.le _
    _ = J.det ^ (-(1 / 2 : ℝ)) := (Real.rpow_neg hJ_pos.le _).symm
    _ = J.det ^ (-1 / 2 : ℝ) := by norm_num

private lemma setIntegral_affine_cell {d : ℕ} (π : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS_det : S.det ≠ 0)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC_meas : MeasurableSet C) :
    ∫ y in (fun u ↦ θ + Matrix.toEuclideanLin S u) '' C, π y =
      |S.det| * ∫ u in C, π (θ + Matrix.toEuclideanLin S u) := by
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (LinearEquiv.ofLinearMap (Matrix.toEuclideanLin S) (Matrix.toEuclideanLin S⁻¹)
      (by rw [← Matrix.toLpLin_mul_same, Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS_det),
        Matrix.toLpLin_one])
      (by rw [← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS_det),
        Matrix.toLpLin_one])).toContinuousLinearEquiv
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := e
  have hL_eq : ∀ u, L u = Matrix.toEuclideanLin S u := fun _ ↦ rfl
  have hdet : LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      S.det := by
    change LinearMap.det (Matrix.toEuclideanLin S) = S.det
    rw [LinearMap.det_toLpLin]
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun u ↦ θ + L u
  have hφ_eq : φ = fun u ↦ θ + Matrix.toEuclideanLin S u := rfl
  have hφ_deriv : ∀ u ∈ C, HasFDerivWithinAt φ L C u := fun u _ ↦
    (L.hasFDerivAt.const_add θ).hasFDerivWithinAt
  have hφ_inj : InjOn φ C := fun u₁ _ u₂ _ h ↦
    e.injective (add_left_cancel h)
  rw [← hφ_eq, integral_image_eq_integral_abs_det_fderiv_smul volume hC_meas hφ_deriv hφ_inj]
  change ∫ u in C, |LinearMap.det (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))| •
      π (θ + L u) = _
  simp_rw [hdet, smul_eq_mul, integral_const_mul, hL_eq]

/-- **Logarithmic Jacobian-determinant prior-mass asymptotic**: under `q_n / ∫_{W_n} π → 1`,
`J_n.PosDef`, `S_n * S_nᵀ = J_n⁻¹`, and `‖S_n‖ → 0` on centered bounded cells `C_n`,
`-log q_n - (-log π(θ) + (1/2) log det J_n - log vol(C_n)) → 0`. -/
theorem neg_log_integral_prior_cell_asymptotic {d : ℕ} {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} {r K : ℝ} (hr : 0 < r) (hπ_pos : 0 < π θ)
    (hπ_smooth : ContDiffOn ℝ 2 π (Metric.ball θ r))
    (hπ_hess : ∀ y ∈ Metric.ball θ r, ‖fderiv ℝ (fderiv ℝ π) y‖ ≤ K)
    {J S : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hJ : ∀ n, (J n).PosDef) (hS : ∀ n, S n * (S n)ᵀ = (J n)⁻¹)
    (hS_norm : Tendsto (fun n ↦ ‖S n‖) atTop (nhds 0))
    {q : ℕ → ℝ} {C : ℕ → Set (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    (hC_meas : ∀ n, MeasurableSet (C n)) (hC_pos : ∀ n, 0 < volume.real (C n))
    (hC_cent : ∀ n, ∫ u in C n, u = 0) (hC_bdd : ∀ n, C n ⊆ Metric.ball 0 R)
    (hq : Tendsto
      (fun n ↦ q n / ∫ y in (fun u ↦ θ + Matrix.toEuclideanLin (S n) u) '' C n, π y)
      atTop (nhds 1)) :
    Tendsto (fun n : ℕ ↦
      -Real.log (q n) -
        (-Real.log (π θ) + (1 / 2 : ℝ) * Real.log (J n).det - Real.log (volume.real (C n))))
      atTop (nhds 0) := by
  -- Step 1: Relate `|(S n).det|` to `(J n).det ^ (-1/2)` and show cell averages converge to `π θ`.
  have hS_det_abs : ∀ n, |(S n).det| = (J n).det ^ (-1 / 2 : ℝ) :=
    fun n ↦ abs_det_eq_rpow_neg_half (hJ n) (hS n)
  have hS_det_ne : ∀ n, (S n).det ≠ 0 := fun n ↦ by
    rw [← abs_ne_zero, hS_det_abs n]
    exact (Real.rpow_pos_of_pos (hJ n).det_pos _).ne'
  have hSR_tendsto : Tendsto (fun n : ℕ ↦ ‖S n‖ * R) atTop (nhds 0) := by
    simpa using hS_norm.mul_const R
  have hev_SR : ∀ᶠ n in atTop, ‖S n‖ * R ≤ r :=
    (tendsto_order.1 hSR_tendsto).2 r hr |>.mono fun _ h ↦ h.le
  let M : ℝ := (1 / 2 : ℝ) * K
  have herr_tendsto : Tendsto (fun n : ℕ ↦ M * R ^ 2 * ‖S n‖ ^ 2) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (hS_norm.pow 2)
  have havg_tendsto : Tendsto
      (fun n ↦ (∫ u in C n, π (θ + Matrix.toEuclideanLin (S n) u)) / volume.real (C n))
      atTop (nhds (π θ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hev_SR, (Metric.tendsto_nhds.1 herr_tendsto) ε hε] with n hn_SR hn_err
    have herr := integral_prior_affine_cell_error hr hπ_smooth hπ_hess
      (hC_meas n) (hC_bdd n) (hC_cent n) hn_SR
    have hvol_pos : 0 < volume.real (C n) := hC_pos n
    have hvol_ne : volume.real (C n) ≠ 0 := hvol_pos.ne'
    rw [Real.dist_eq, show (∫ u in C n, π (θ + Matrix.toEuclideanLin (S n) u)) / volume.real (C n) -
        π θ = ((∫ u in C n, π (θ + Matrix.toEuclideanLin (S n) u)) - π θ * volume.real (C n)) /
          volume.real (C n) by field_simp,
      abs_div, abs_of_pos hvol_pos, div_lt_iff₀ hvol_pos]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
      have hK0 : 0 ≤ K :=
        (norm_nonneg (fderiv ℝ (fderiv ℝ π) θ)).trans (hπ_hess θ (Metric.mem_ball_self hr))
      dsimp [M]; positivity)] at hn_err
    exact lt_of_le_of_lt herr ((mul_lt_mul_iff_left₀ hvol_pos).mpr hn_err)
  -- Step 2: Change variables to `W n`, transferring convergence to
  -- `q n / (|(S n).det| * vol (C n))`.
  let W : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun n ↦ (fun u ↦ θ + Matrix.toEuclideanLin (S n) u) '' C n
  have hW_ratio : ∀ n, (∫ y in W n, π y) / (|(S n).det| * volume.real (C n)) =
      (∫ u in C n, π (θ + Matrix.toEuclideanLin (S n) u)) / volume.real (C n) := fun n ↦ by
    rw [setIntegral_affine_cell π θ (hS_det_ne n) (hC_meas n)]
    have hdet_ne : |(S n).det| ≠ 0 := abs_ne_zero.mpr (hS_det_ne n)
    field_simp
  have hW_tendsto : Tendsto (fun n ↦ (∫ y in W n, π y) / (|(S n).det| * volume.real (C n)))
      atTop (nhds (π θ)) :=
    havg_tendsto.congr fun n ↦ (hW_ratio n).symm
  have hq_ratio_tendsto : Tendsto (fun n ↦ q n / (|(S n).det| * volume.real (C n)))
      atTop (nhds (π θ)) := by
    have hprod := hq.mul hW_tendsto
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [(tendsto_order.1 hW_tendsto).1 0 hπ_pos] with n hn_W
    have hden_pos : 0 < |(S n).det| * volume.real (C n) :=
      mul_pos (abs_pos.mpr (hS_det_ne n)) (hC_pos n)
    have hInt_ne : ∫ y in W n, π y ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hn_W
      linarith
    dsimp only [W] at hInt_ne ⊢
    field_simp
  -- Step 3: Take logarithms at `π θ > 0` and rearrange to the target asymptotic difference.
  have hlog_tendsto : Tendsto
      (fun n ↦ Real.log (q n / (|(S n).det| * volume.real (C n))))
      atTop (nhds (Real.log (π θ))) :=
    (Real.continuousAt_log hπ_pos.ne').tendsto.comp hq_ratio_tendsto
  have hev_eq : ∀ᶠ n in atTop,
      -Real.log (q n) -
        (-Real.log (π θ) + (1 / 2 : ℝ) * Real.log (J n).det - Real.log (volume.real (C n))) =
      Real.log (π θ) - Real.log (q n / (|(S n).det| * volume.real (C n))) := by
    filter_upwards [(tendsto_order.1 hq_ratio_tendsto).1 0 hπ_pos] with n hn_pos
    have hden_pos : 0 < |(S n).det| * volume.real (C n) :=
      mul_pos (abs_pos.mpr (hS_det_ne n)) (hC_pos n)
    have hq_pos : 0 < q n := (div_pos_iff_of_pos_right hden_pos).mp hn_pos
    have hlog_det : Real.log |(S n).det| = -(1 / 2 : ℝ) * Real.log (J n).det := by
      rw [hS_det_abs n, Real.log_rpow (hJ n).det_pos]
      ring
    rw [Real.log_div hq_pos.ne' hden_pos.ne',
      Real.log_mul (abs_pos.mpr (hS_det_ne n)).ne' (hC_pos n).ne', hlog_det]
    ring
  have hsub_tendsto : Tendsto
      (fun n : ℕ ↦ Real.log (π θ) - Real.log (q n / (|(S n).det| * volume.real (C n))))
      atTop (nhds 0) := by
    simpa [sub_self] using (tendsto_const_nhds (x := Real.log (π θ))).sub hlog_tendsto
  exact hsub_tendsto.congr' (hev_eq.mono fun _ h ↦ h.symm)

/-- Local SMML expected codelength `-log q - logLik + vol(C)⁻¹ ∫_{C} Δ` on a normalized
quantizer cell `C`. -/
@[expose] def smmlLocalCodelength {d : ℕ} (q logLik : ℝ) (C : Set (EuclideanSpace ℝ (Fin d)))
    (Δ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  -Real.log q - logLik + (volume.real C)⁻¹ * ∫ u in C, Δ u

/-- Pointwise evaluation of `PaperLib.InformationTheory.smmlLocalCodelength`. -/
theorem smmlLocalCodelength_apply {d : ℕ} (q logLik : ℝ)
    (C : Set (EuclideanSpace ℝ (Fin d))) (Δ : EuclideanSpace ℝ (Fin d) → ℝ) :
    smmlLocalCodelength q logLik C Δ =
      -Real.log q - logLik + (volume.real C)⁻¹ * ∫ u in C, Δ u := rfl

/-- **Local SMML-to-Wallace--Freeman convergence**: combining the assertion-mass expansion, the
expected excess detail codelength expansion on normalized cells `C_n`, NSM convergence `κ_n → κ_d`,
and cell volume convergence `vol(C_n) → κ_d^(-d / 2)`, the local SMML expected codelength
converges to `wallaceFreemanCodelength`. -/
theorem tendsto_smmlLocalCodelength_sub_wallaceFreeman {d : ℕ} (hd : 0 < d)
    {X : ℕ → Type*} (logLik : ∀ n, X n → EuclideanSpace ℝ (Fin d) → ℝ) (x : ∀ n, X n)
    {π : EuclideanSpace ℝ (Fin d) → ℝ} {θ : EuclideanSpace ℝ (Fin d)} {r K : ℝ}
    (hr : 0 < r) (hπ_pos : 0 < π θ)
    (hπ_smooth : ContDiffOn ℝ 2 π (Metric.ball θ r))
    (hπ_hess : ∀ y ∈ Metric.ball θ r, ‖fderiv ℝ (fderiv ℝ π) y‖ ≤ K)
    {J S : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hJ : ∀ n, (J n).PosDef) (hS : ∀ n, S n * (S n)ᵀ = (J n)⁻¹)
    (hS_norm : Tendsto (fun n ↦ ‖S n‖) atTop (nhds 0))
    {q : ℕ → ℝ} {C : ℕ → Set (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    (hC_meas : ∀ n, MeasurableSet (C n)) (hC_pos : ∀ n, 0 < volume.real (C n))
    (hC_cent : ∀ n, ∫ u in C n, u = 0) (hC_bdd : ∀ n, C n ⊆ Metric.ball 0 R)
    (hq : Tendsto
      (fun n ↦ q n / ∫ y in (fun u ↦ θ + Matrix.toEuclideanLin (S n) u) '' C n, π y)
      atTop (nhds 1))
    {Δ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {κ : ℕ → ℝ} {κ_d : ℝ} (hκ_pos : 0 < κ_d)
    (hΔ : Tendsto (fun n ↦ (volume.real (C n))⁻¹ * (∫ u in C n, Δ n u) -
      ((d : ℝ) * κ n / 2) * (volume.real (C n)) ^ ((2 : ℝ) / d)) atTop (nhds 0))
    (hκ : Tendsto κ atTop (nhds κ_d))
    (hvol : Tendsto (fun n ↦ volume.real (C n)) atTop (nhds (κ_d ^ (-(d : ℝ) / 2)))) :
    Tendsto (fun n : ℕ ↦
      smmlLocalCodelength (q n) (logLik n (x n) θ) (C n) (Δ n) -
        wallaceFreemanCodelength π (fun _ ↦ (J n).det) κ_d d (logLik n) (x n) θ)
      atTop (nhds 0) := by
  have h_assert := neg_log_integral_prior_cell_asymptotic hr hπ_pos hπ_smooth hπ_hess
    hJ hS hS_norm hC_meas hC_pos hC_cent hC_bdd hq
  let vOpt : ℝ := κ_d ^ (-(d : ℝ) / 2)
  have hvOpt_pos : 0 < vOpt := Real.rpow_pos_of_pos hκ_pos _
  have hvOpt_eq : -Real.log vOpt + ((d : ℝ) * κ_d / 2) * vOpt ^ ((2 : ℝ) / d) =
      (d : ℝ) / 2 * Real.log κ_d + (d : ℝ) / 2 :=
    (neg_log_add_nsm_volume_eq_iff hd hκ_pos hvOpt_pos).mpr rfl
  have hvol_term : Tendsto (fun n : ℕ ↦
      -Real.log (volume.real (C n)) +
        ((d : ℝ) * κ n / 2) * (volume.real (C n)) ^ ((2 : ℝ) / d))
      atTop (nhds ((d : ℝ) / 2 * Real.log κ_d + (d : ℝ) / 2)) := by
    rw [← hvOpt_eq]
    refine Tendsto.add ((Real.continuousAt_log hvOpt_pos.ne').tendsto.comp hvol).neg ?_
    refine Tendsto.mul ?_ ((Real.continuousAt_rpow_const _ _ (Or.inl hvOpt_pos.ne')).tendsto.comp
      hvol)
    exact ((tendsto_const_nhds.mul hκ).div_const 2)
  have hvol_sub : Tendsto (fun n : ℕ ↦
      (-Real.log (volume.real (C n)) +
        ((d : ℝ) * κ n / 2) * (volume.real (C n)) ^ ((2 : ℝ) / d)) -
      ((d : ℝ) / 2 * Real.log κ_d + (d : ℝ) / 2)) atTop (nhds 0) := by
    simpa [sub_self] using
      hvol_term.sub (tendsto_const_nhds (x := (d : ℝ) / 2 * Real.log κ_d + (d : ℝ) / 2))
  have hsum := (h_assert.add hΔ).add hvol_sub
  rw [zero_add, zero_add] at hsum
  refine hsum.congr fun n ↦ ?_
  rw [smmlLocalCodelength_apply, wallaceFreemanCodelength_apply]
  ring

end LocalAsymptotics

/-! ### Section 4: Optimal Lattice Quantizer Constants and Non-Vacuity Witnesses -/

section LatticeConstantsAndWitnesses

/-- Optimal lattice normalized second moment `κ_d` in dimensions `1` (`ℤ`), `2` (`A₂` hexagonal
lattice), and `3` (`A₃*` body-centered cubic lattice), defaulting to `0` in other dimensions. -/
@[expose] def optimalLatticeNSM : ℕ → ℝ
  | 1 => 1 / 12
  | 2 => 5 / (36 * Real.sqrt 3)
  | 3 => 19 / (192 * (2 : ℝ) ^ (1 / 3 : ℝ))
  | _ => 0

/-- Optimal lattice NSM in dimension `0` defaults to `0`. -/
@[simp, grind =] theorem optimalLatticeNSM_zero : optimalLatticeNSM 0 = 0 := rfl

/-- Optimal lattice NSM in dimension `1` (`ℤ`): `κ₁ = 1 / 12`. -/
@[simp, grind =] theorem optimalLatticeNSM_one : optimalLatticeNSM 1 = 1 / 12 := rfl

/-- Optimal lattice NSM in dimension `2` (`A₂`): `κ₂ = 5 / (36 √3)`. -/
@[simp, grind =] theorem optimalLatticeNSM_two :
    optimalLatticeNSM 2 = 5 / (36 * Real.sqrt 3) := rfl

/-- Optimal lattice NSM in dimension `3` (`A₃*`): `κ₃ = 19 / (192 · 2^(1/3))`. -/
@[simp, grind =] theorem optimalLatticeNSM_three :
    optimalLatticeNSM 3 = 19 / (192 * (2 : ℝ) ^ (1 / 3 : ℝ)) := rfl

/-- Strict positivity of `PaperLib.InformationTheory.optimalLatticeNSM d` for `d ∈ {1, 2, 3}`. -/
theorem optimalLatticeNSM_pos {d : ℕ} (hd : d ∈ ({1, 2, 3} : Set ℕ)) :
    0 < optimalLatticeNSM d := by
  rcases hd with rfl | rfl | rfl
  · rw [optimalLatticeNSM_one]; norm_num
  · rw [optimalLatticeNSM_two]; positivity
  · rw [optimalLatticeNSM_three]; positivity

/-- Exact bridge in dimension `1`: `optimalLatticeNSM 1` equals the Voronoi normalized second
moment of the standard integer lattice `ZLattice.stdEuclideanLattice 1`. -/
theorem optimalLatticeNSM_one_eq_voronoiNSM :
    optimalLatticeNSM 1 = voronoiNSM (ZLattice.stdEuclideanLattice 1) := by
  rw [optimalLatticeNSM_one, voronoiNSM_stdEuclideanLattice_one]

private lemma mml_minimizer_witness :
    ∃ (prior fisherDet perFisherDet : Bool → ℝ) (logLik : (Fin 2 → Bool) → Bool → ℝ)
      (logLik1 : Bool → Bool → ℝ) (x : Fin 2 → Bool),
      (∀ ϑ, 0 < prior ϑ) ∧ (∀ ϑ, 0 < perFisherDet ϑ) ∧
      (∀ ϑ, fisherDet ϑ = (2 : ℝ) ^ 1 * perFisherDet ϑ) ∧
      (∀ ϑ, logLik x ϑ = ∑ i : Fin 2, logLik1 (x i) ϑ) ∧
      IsMMLMinimizer
        (fun ϑ ↦ -Real.log (prior ϑ) + (1 / 2 : ℝ) * Real.log (fisherDet ϑ) +
          ((1 : ℕ) : ℝ) / 2 * Real.log (optimalLatticeNSM 1) + ((1 : ℕ) : ℝ) / 2)
        logLik Set.univ x true ∧
      ¬ IsMMLMinimizer
        (fun ϑ ↦ -Real.log (prior ϑ) + (1 / 2 : ℝ) * Real.log (fisherDet ϑ) +
          ((1 : ℕ) : ℝ) / 2 * Real.log (optimalLatticeNSM 1) + ((1 : ℕ) : ℝ) / 2)
        logLik Set.univ x false := by
  let prior : Bool → ℝ := fun _ ↦ 1 / 2
  let perFisherDet : Bool → ℝ := fun _ ↦ 4
  let fisherDet : Bool → ℝ := fun ϑ ↦ (2 : ℝ) ^ 1 * perFisherDet ϑ
  let logLik1 : Bool → Bool → ℝ := fun y ϑ ↦ if y = ϑ then Real.log (3 / 4) else Real.log (1 / 4)
  let logLik : (Fin 2 → Bool) → Bool → ℝ := fun x ϑ ↦ ∑ i : Fin 2, logLik1 (x i) ϑ
  let x : Fin 2 → Bool := fun _ ↦ true
  refine ⟨prior, fisherDet, perFisherDet, logLik, logLik1, x,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_⟩
  · have hlt : -Real.log (prior true) + (1 / 2 : ℝ) * Real.log (fisherDet true) +
        ((1 : ℕ) : ℝ) / 2 * Real.log (optimalLatticeNSM 1) + ((1 : ℕ) : ℝ) / 2 -
          logLik x true <
        -Real.log (prior false) + (1 / 2 : ℝ) * Real.log (fisherDet false) +
        ((1 : ℕ) : ℝ) / 2 * Real.log (optimalLatticeNSM 1) + ((1 : ℕ) : ℝ) / 2 -
          logLik x false := by
      simp only [prior, fisherDet, perFisherDet, logLik, logLik1, x, Fin.sum_univ_two,
        ↓reduceIte, Bool.true_eq_false]
      have hlog : Real.log (1 / 4 : ℝ) < Real.log (3 / 4 : ℝ) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      linarith
    rw [isMMLMinimizer_iff]
    intro ϑ _
    rcases ϑ with rfl | rfl
    · exact hlt.le
    · exact le_rfl
  · rw [isMMLMinimizer_iff]
    intro hmin
    have hle := hmin (Set.mem_univ true)
    rw [Set.mem_ofPred_eq] at hle
    simp only [prior, fisherDet, perFisherDet, logLik, logLik1, x, Fin.sum_univ_two,
      ↓reduceIte, Bool.true_eq_false] at hle
    have hlog : Real.log (1 / 4 : ℝ) < Real.log (3 / 4 : ℝ) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    linarith

private lemma smml_shannon_bound_witness :
    ∃ (r : Bool → ℝ) (logLik : Bool → Bool → ℝ)
      (cells₁ cells₂ : Finset (Finset Bool)) (rep₁ rep₂ : Finset Bool → Bool),
      (∀ x, 0 ≤ r x) ∧ (∑ x, r x = 1) ∧
      (cells₁ : Set (Finset Bool)).PairwiseDisjoint id ∧
      cells₁.biUnion id = Finset.univ ∧
      (∀ P ∈ cells₁, ∑ x ∈ P, Real.exp (logLik x (rep₁ P)) ≤ 1) ∧
      -∑ x, r x * Real.log (r x) = smmlExpectedCodelength r logLik cells₁ rep₁ ∧
      (cells₂ : Set (Finset Bool)).PairwiseDisjoint id ∧
      cells₂.biUnion id = Finset.univ ∧
      (∀ P ∈ cells₂, ∑ x ∈ P, Real.exp (logLik x (rep₂ P)) ≤ 1) ∧
      -∑ x, r x * Real.log (r x) < smmlExpectedCodelength r logLik cells₂ rep₂ := by
  let r : Bool → ℝ := fun b ↦ if b then 1 / 4 else 3 / 4
  let logLik : Bool → Bool → ℝ := fun x ϑ ↦ if ϑ then Real.log (r x) else Real.log (1 / 2)
  let cells : Finset (Finset Bool) := {Finset.univ}
  let rep₁ : Finset Bool → Bool := fun _ ↦ true
  let rep₂ : Finset Bool → Bool := fun _ ↦ false
  have hr0 : ∀ x, 0 ≤ r x := fun b ↦ by cases b <;> norm_num [r]
  have hr1 : ∑ x, r x = 1 := by simp [r]; norm_num
  have hdisj : (cells : Set (Finset Bool)).PairwiseDisjoint id := by
    simp [cells]
  have huniv : cells.biUnion id = Finset.univ := by
    ext b; simp [cells]
  have hsub₁ : ∀ P ∈ cells, ∑ x ∈ P, Real.exp (logLik x (rep₁ P)) ≤ 1 := by
    intro P hP
    rw [Finset.mem_singleton.mp hP, Fintype.sum_bool]
    simp only [rep₁, logLik, r, ↓reduceIte]
    rw [show (if false = true then (1 / 4 : ℝ) else 3 / 4) = 3 / 4 from rfl,
      Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    norm_num
  have heq₁ : -∑ x, r x * Real.log (r x) = smmlExpectedCodelength r logLik cells rep₁ := by
    simp only [smmlExpectedCodelength_apply, cells, rep₁, logLik, ↓reduceIte,
      Finset.sum_singleton]
    rw [hr1, Real.log_one, mul_zero, neg_zero, zero_sub]
  have hsub₂ : ∀ P ∈ cells, ∑ x ∈ P, Real.exp (logLik x (rep₂ P)) ≤ 1 := by
    intro P hP
    rw [Finset.mem_singleton.mp hP, Fintype.sum_bool]
    simp only [rep₂, logLik, Bool.false_eq_true, ↓reduceIte,
      Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  have hlt₂ : -∑ x, r x * Real.log (r x) < smmlExpectedCodelength r logLik cells rep₂ := by
    have hge := smmlExpectedCodelength_ge_entropy hr0 hr1 hdisj huniv hsub₂
    refine lt_of_le_of_ne hge fun heq ↦ ?_
    simp only [smmlExpectedCodelength_apply, cells, rep₂, logLik, Bool.false_eq_true, ↓reduceIte,
      Finset.sum_singleton] at heq
    simp_rw [Fintype.sum_bool] at heq
    simp only [r, ↓reduceIte, Bool.false_eq_true] at heq
    have hlog34 : Real.log (3 / 4 : ℝ) = Real.log 3 - Real.log 4 :=
      Real.log_div (by norm_num) (by norm_num)
    have hlog14 : Real.log (1 / 4 : ℝ) = -Real.log 4 := by
      rw [one_div, Real.log_inv]
    have hlog12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      norm_num
    have hpow : Real.log ((2 : ℝ) ^ 4) < Real.log ((3 : ℝ) ^ 3) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hpow
    norm_num at hpow
    rw [hlog34, hlog14, hlog12, hlog4, show (1 / 4 + 3 / 4 : ℝ) = 1 by norm_num,
      Real.log_one] at heq
    linarith
  exact ⟨r, logLik, cells, cells, rep₁, rep₂,
    hr0, hr1, hdisj, huniv, hsub₁, heq₁, hdisj, huniv, hsub₂, hlt₂⟩

private lemma nsm_volume_opt_witness :
    let κ := optimalLatticeNSM 2;
    let vOpt := κ ^ (-(2 : ℝ) / (2 : ℝ));
    -Real.log vOpt + ((2 : ℝ) * κ / 2) * vOpt ^ ((2 : ℝ) / (2 : ℝ)) =
      (2 : ℝ) / 2 * Real.log κ + (2 : ℝ) / 2 ∧
    (2 : ℝ) / 2 * Real.log κ + (2 : ℝ) / 2 <
      -Real.log 1 + ((2 : ℝ) * κ / 2) * (1 : ℝ) ^ ((2 : ℝ) / (2 : ℝ)) := by
  dsimp only
  have hκ2 : 0 < optimalLatticeNSM 2 := optimalLatticeNSM_pos (by simp)
  have hvOpt_pos : 0 < optimalLatticeNSM 2 ^ (-(2 : ℝ) / (2 : ℝ)) :=
    Real.rpow_pos_of_pos hκ2 _
  have heq : -Real.log (optimalLatticeNSM 2 ^ (-(2 : ℝ) / (2 : ℝ))) +
      ((2 : ℝ) * optimalLatticeNSM 2 / 2) *
        (optimalLatticeNSM 2 ^ (-(2 : ℝ) / (2 : ℝ))) ^ ((2 : ℝ) / (2 : ℝ)) =
      (2 : ℝ) / 2 * Real.log (optimalLatticeNSM 2) + (2 : ℝ) / 2 := by
    simpa using (neg_log_add_nsm_volume_eq_iff (by norm_num : 0 < 2) hκ2 hvOpt_pos).mpr rfl
  have hge : (2 : ℝ) / 2 * Real.log (optimalLatticeNSM 2) + (2 : ℝ) / 2 ≤
      -Real.log 1 + ((2 : ℝ) * optimalLatticeNSM 2 / 2) * (1 : ℝ) ^ ((2 : ℝ) / (2 : ℝ)) := by
    simpa using neg_log_add_nsm_volume_ge (by norm_num : 0 < 2) hκ2 one_pos
  have hne : (1 : ℝ) ≠ optimalLatticeNSM 2 ^ (-(2 : ℝ) / (2 : ℝ)) := by
    have hκ_eq : optimalLatticeNSM 2 = 5 / (36 * Real.sqrt 3) := optimalLatticeNSM_two
    have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hlt_one : optimalLatticeNSM 2 < 1 := by
      rw [hκ_eq, div_lt_one (by positivity)]
      nlinarith [show (1 : ℝ) < Real.sqrt 3 by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)]
    rw [show -(2 : ℝ) / (2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    exact (one_lt_inv₀ hκ2 |>.mpr hlt_one).ne
  refine ⟨heq, lt_of_le_of_ne hge fun h_eq ↦ hne ?_⟩
  have h_eq' : -Real.log 1 +
      ((2 : ℝ) * optimalLatticeNSM 2 / 2) * (1 : ℝ) ^ ((2 : ℝ) / (2 : ℝ)) =
      (2 : ℝ) / 2 * Real.log (optimalLatticeNSM 2) + (2 : ℝ) / 2 := by
    simpa using h_eq.symm
  exact (neg_log_add_nsm_volume_eq_iff (by norm_num : 0 < 2) hκ2 one_pos).mp
    (by simpa using h_eq')

-- Non-degenerate positive and negative witnesses for MML minimization, SMML source-coding excess,
-- and high-rate lattice cell volume optimization.
example :
    (∃ (prior fisherDet perFisherDet : Bool → ℝ) (logLik : (Fin 2 → Bool) → Bool → ℝ)
        (logLik1 : Bool → Bool → ℝ) (x : Fin 2 → Bool),
      (∀ ϑ, 0 < prior ϑ) ∧ (∀ ϑ, 0 < perFisherDet ϑ) ∧
      (∀ ϑ, fisherDet ϑ = (2 : ℝ) ^ 1 * perFisherDet ϑ) ∧
      (∀ ϑ, logLik x ϑ = ∑ i : Fin 2, logLik1 (x i) ϑ) ∧
      IsMMLMinimizer
        (fun ϑ ↦ -Real.log (prior ϑ) + (1 / 2 : ℝ) * Real.log (fisherDet ϑ) +
          ((1 : ℕ) : ℝ) / 2 * Real.log (optimalLatticeNSM 1) + ((1 : ℕ) : ℝ) / 2)
        logLik Set.univ x true ∧
      ¬ IsMMLMinimizer
        (fun ϑ ↦ -Real.log (prior ϑ) + (1 / 2 : ℝ) * Real.log (fisherDet ϑ) +
          ((1 : ℕ) : ℝ) / 2 * Real.log (optimalLatticeNSM 1) + ((1 : ℕ) : ℝ) / 2)
        logLik Set.univ x false) ∧
    (∃ (r : Bool → ℝ) (logLik : Bool → Bool → ℝ)
        (cells₁ cells₂ : Finset (Finset Bool)) (rep₁ rep₂ : Finset Bool → Bool),
      (∀ x, 0 ≤ r x) ∧ (∑ x, r x = 1) ∧
      (cells₁ : Set (Finset Bool)).PairwiseDisjoint id ∧
      cells₁.biUnion id = Finset.univ ∧
      (∀ P ∈ cells₁, ∑ x ∈ P, Real.exp (logLik x (rep₁ P)) ≤ 1) ∧
      -∑ x, r x * Real.log (r x) = smmlExpectedCodelength r logLik cells₁ rep₁ ∧
      (cells₂ : Set (Finset Bool)).PairwiseDisjoint id ∧
      cells₂.biUnion id = Finset.univ ∧
      (∀ P ∈ cells₂, ∑ x ∈ P, Real.exp (logLik x (rep₂ P)) ≤ 1) ∧
      -∑ x, r x * Real.log (r x) < smmlExpectedCodelength r logLik cells₂ rep₂) ∧
    (let κ := optimalLatticeNSM 2;
     let vOpt := κ ^ (-(2 : ℝ) / (2 : ℝ));
     -Real.log vOpt + ((2 : ℝ) * κ / 2) * vOpt ^ ((2 : ℝ) / (2 : ℝ)) =
       (2 : ℝ) / 2 * Real.log κ + (2 : ℝ) / 2 ∧
     (2 : ℝ) / 2 * Real.log κ + (2 : ℝ) / 2 <
       -Real.log 1 + ((2 : ℝ) * κ / 2) * (1 : ℝ) ^ ((2 : ℝ) / (2 : ℝ))) :=
  ⟨mml_minimizer_witness, smml_shannon_bound_witness, nsm_volume_opt_witness⟩

end LatticeConstantsAndWitnesses

end PaperLib.InformationTheory
end
