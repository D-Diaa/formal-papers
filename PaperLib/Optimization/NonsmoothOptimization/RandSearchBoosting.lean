/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NonsmoothOptimization.RandSearchPotential

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus

/-!
# Multi-Epoch Probability Boosting for `RandSearch`

Formalizes independent multi-epoch probability boosting for Davis, Drusvyatskiy, Lee,
Padmanabhan, and Ye (NeurIPS 2022, Corollary 5) on top of
`PaperLib.Optimization.NonsmoothOptimization.GoldsteinRandSearch` and
`PaperLib.Optimization.NonsmoothOptimization.RandSearchPotential` under standard Lean axioms.
Private non-vacuity checks also verify the single- and multi-epoch guarantees on `h(x) = |x|`
and `h(x) = x` on `ℝ` with `clarkeGradSet`.

## Main definitions

- `PaperLib.Optimization.NonsmoothOptimization.randSearchMultiEpochMeasure`: product probability
  measure `Measure.pi (fun _ : Fin R ↦ randSearchEpochMeasure z δ t)` for `R` independent epochs
  of `t` ray-update steps (`≤ t + 1` evaluations per epoch).
- `PaperLib.Optimization.NonsmoothOptimization.selectSuccessfulEpoch`: first-success epoch selector
  returning the first certificate satisfying
  `‖r.dir‖ ≤ ε ∨ δ * ‖r.dir‖ / 4 ≤ h z - h (z - δ • ((‖r.dir‖)⁻¹ • r.dir))` while
  accumulating evaluation counts across executed epochs.
- `PaperLib.Optimization.NonsmoothOptimization.randSearchMultiEpoch`: executes `R` epochs of
  `randSearchEpoch` with perturbation radius `randSearchRadius M` and descent factor `1 / 4`,
  applying `selectSuccessfulEpoch`.

## Main results

- `PaperLib.Optimization.NonsmoothOptimization.randSearchMultiEpochMeasure_def` and
  `PaperLib.Optimization.NonsmoothOptimization.isProbabilityMeasure_randSearchMultiEpochMeasure`:
  definitional unfolding and probability-measure instance for `randSearchMultiEpochMeasure`.
- `PaperLib.Optimization.NonsmoothOptimization.selectSuccessfulEpoch_nil`,
  `PaperLib.Optimization.NonsmoothOptimization.selectSuccessfulEpoch_singleton`,
  `PaperLib.Optimization.NonsmoothOptimization.selectSuccessfulEpoch_cons_cons`, and
  `PaperLib.Optimization.NonsmoothOptimization.selectSuccessfulEpoch_spec`: base/recursive
  unfolding identities and correctness plus evaluation-budget bound for `selectSuccessfulEpoch`.
- `PaperLib.Optimization.NonsmoothOptimization.randSearchMultiEpoch_def`: definitional unfolding
  of `randSearchMultiEpoch`.
- `PaperLib.Optimization.NonsmoothOptimization.rpow_two_log_one_div_le`: tail inequality
  `(1 / 2) ^ ⌈2 * Real.log (1 / τ)⌉ ≤ τ` for `0 < τ ≤ 1`.
- `PaperLib.Optimization.NonsmoothOptimization.randSearchMultiEpoch_spec`: taking
  `K = ⌈64 * M ^ 2 / ε ^ 2⌉` (`1 ≤ K`) evaluations per epoch (`K - 1` ray steps) and
  `R = ⌈2 * Real.log (1 / τ)⌉` for `τ ∈ (0, 1)` produces an `IsRandSearchCert` certificate within
  total evaluation budget `K * R` with probability at least `1 - τ`.

## References

- D. Davis, D. Drusvyatskiy, Y. T. Lee, S. Padmanabhan, and G. Ye, *A gradient sampling method
  with complexity guarantees for Lipschitz functions in high and low dimensions*, NeurIPS 2022.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set TauCeti.Probability Topology
open NonsmoothOptimization
open scoped ENNReal NNReal RealInnerProductSpace

namespace PaperLib.Optimization.NonsmoothOptimization

/-! ### 1. Multi-Epoch Product Measure and Algorithm -/

section MultiEpochDefs

variable {E : Type*}

/-- Product measure `(Fin R → E × (Fin t → E × ℝ))` for `R` independent epochs of `RandSearch`,
each with `t` ray-update steps (`≤ t + 1` evaluations). -/
def randSearchMultiEpochMeasure [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (z : E) (δ : ℝ) (R t : ℕ) : Measure (Fin R → E × (Fin t → E × ℝ)) :=
  Measure.pi fun _ : Fin R ↦ randSearchEpochMeasure z δ t

/-- Definitional unfolding of `randSearchMultiEpochMeasure`. -/
theorem randSearchMultiEpochMeasure_def [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (z : E) (δ : ℝ) (R t : ℕ) :
    randSearchMultiEpochMeasure z δ R t =
      Measure.pi fun _ : Fin R ↦ randSearchEpochMeasure z δ t := by
  unfold randSearchMultiEpochMeasure; rfl

/-- `randSearchMultiEpochMeasure z δ R t` is a probability measure whenever `0 ≤ δ`. -/
theorem isProbabilityMeasure_randSearchMultiEpochMeasure [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {z : E} {δ : ℝ} (hδ : 0 ≤ δ) (R t : ℕ) :
    IsProbabilityMeasure (randSearchMultiEpochMeasure z δ R t) := by
  have := isProbabilityMeasure_randSearchEpochMeasure (E := E) (z := z) hδ t
  exact Measure.pi.instIsProbabilityMeasure _

/-- Helper selecting the first successful epoch result from a list of epoch certificates,
accumulating evaluation counts across all inspected epochs. -/
def selectSuccessfulEpoch [NormedAddCommGroup E] [SMul ℝ E]
    (h : E → ℝ) (z : E) (δ ε : ℝ) : List (RandSearchResult E) → RandSearchResult E
  | [] =>
    { dir := 0
      evals := 0
      numPts := 0
      pts := Fin.elim0
      weights := Fin.elim0
      subgrads := Fin.elim0 }
  | [r] => r
  | r :: rs =>
    if ‖r.dir‖ ≤ ε ∨ δ * ‖r.dir‖ / 4 ≤ h z - h (z - δ • ((‖r.dir‖)⁻¹ • r.dir)) then r
    else
      let rest := selectSuccessfulEpoch h z δ ε rs
      { dir := rest.dir
        evals := r.evals + rest.evals
        numPts := rest.numPts
        pts := rest.pts
        weights := rest.weights
        subgrads := rest.subgrads }

/-- Base case of `selectSuccessfulEpoch` on the empty list. -/
@[simp]
theorem selectSuccessfulEpoch_nil [NormedAddCommGroup E] [SMul ℝ E]
    (h : E → ℝ) (z : E) (δ ε : ℝ) :
    selectSuccessfulEpoch h z δ ε [] =
      { dir := 0
        evals := 0
        numPts := 0
        pts := Fin.elim0
        weights := Fin.elim0
        subgrads := Fin.elim0 } := by
  unfold selectSuccessfulEpoch; rfl

/-- Singleton base case of `selectSuccessfulEpoch`. -/
@[simp]
theorem selectSuccessfulEpoch_singleton [NormedAddCommGroup E] [SMul ℝ E]
    (h : E → ℝ) (z : E) (δ ε : ℝ) (r : RandSearchResult E) :
    selectSuccessfulEpoch h z δ ε [r] = r := by
  unfold selectSuccessfulEpoch; rfl

/-- Recursive unfolding of `selectSuccessfulEpoch` on lists of length at least two. -/
theorem selectSuccessfulEpoch_cons_cons [NormedAddCommGroup E] [SMul ℝ E]
    (h : E → ℝ) (z : E) (δ ε : ℝ) (r r2 : RandSearchResult E)
    (rs2 : List (RandSearchResult E)) :
    selectSuccessfulEpoch h z δ ε (r :: r2 :: rs2) =
      if ‖r.dir‖ ≤ ε ∨ δ * ‖r.dir‖ / 4 ≤ h z - h (z - δ • ((‖r.dir‖)⁻¹ • r.dir)) then r
      else
        let rest := selectSuccessfulEpoch h z δ ε (r2 :: rs2)
        { dir := rest.dir
          evals := r.evals + rest.evals
          numPts := rest.numPts
          pts := rest.pts
          weights := rest.weights
          subgrads := rest.subgrads } := by
  cases rs2 <;> rfl

/-- Correctness and evaluation bound for `selectSuccessfulEpoch` whenever the epoch list is
nonempty, each epoch uses at most `T` evaluations, and at least one epoch succeeds. -/
theorem selectSuccessfulEpoch_spec [NormedAddCommGroup E] [SMul ℝ E]
    (h : E → ℝ) (z : E) (δ ε : ℝ) {T : ℕ} {rs : List (RandSearchResult E)} (hne : rs ≠ [])
    (hbound : ∀ r ∈ rs, r.evals ≤ T)
    (hsuc : ∃ r ∈ rs,
      ‖r.dir‖ ≤ ε ∨ δ * ‖r.dir‖ / 4 ≤ h z - h (z - δ • ((‖r.dir‖)⁻¹ • r.dir))) :
    let out := selectSuccessfulEpoch h z δ ε rs
    (out.evals ≤ rs.length * T) ∧
      ∃ r ∈ rs,
        out.dir = r.dir ∧ out.numPts = r.numPts ∧
          (∀ hlen : out.numPts = r.numPts, ∀ i,
            out.pts (Fin.cast hlen.symm i) = r.pts i ∧
            out.weights (Fin.cast hlen.symm i) = r.weights i ∧
            out.subgrads (Fin.cast hlen.symm i) = r.subgrads i) ∧
          (‖out.dir‖ ≤ ε ∨
            δ * ‖out.dir‖ / 4 ≤ h z - h (z - δ • ((‖out.dir‖)⁻¹ • out.dir))) := by
  induction rs with
  | nil => exact (hne rfl).elim
  | cons r rs ih =>
    cases rs with
    | nil =>
      dsimp only [List.length_singleton]
      rw [selectSuccessfulEpoch_singleton, one_mul]
      obtain ⟨r', hr', hs⟩ := hsuc
      rw [List.mem_singleton] at hr'
      subst hr'
      exact ⟨hbound r' (List.mem_singleton.2 rfl), r', List.mem_singleton.2 rfl, rfl, rfl,
        fun _ i ↦ ⟨rfl, rfl, rfl⟩, hs⟩
    | cons r2 rs2 =>
      dsimp only
      by_cases hr : ‖r.dir‖ ≤ ε ∨ δ * ‖r.dir‖ / 4 ≤ h z - h (z - δ • ((‖r.dir‖)⁻¹ • r.dir))
      · have hout : selectSuccessfulEpoch h z δ ε (r :: r2 :: rs2) = r := by
          rw [selectSuccessfulEpoch_cons_cons]
          simp [hr]
        rw [hout]
        refine ⟨?_, r, List.mem_cons_self, rfl, rfl, fun _ i ↦ ⟨rfl, rfl, rfl⟩, hr⟩
        have hlen : 1 ≤ (r :: r2 :: rs2).length := by simp
        exact (hbound r List.mem_cons_self).trans (Nat.le_mul_of_pos_left T hlen)
      · have hout : selectSuccessfulEpoch h z δ ε (r :: r2 :: rs2) =
            let rest := selectSuccessfulEpoch h z δ ε (r2 :: rs2)
            { dir := rest.dir
              evals := r.evals + rest.evals
              numPts := rest.numPts
              pts := rest.pts
              weights := rest.weights
              subgrads := rest.subgrads } := by
          rw [selectSuccessfulEpoch_cons_cons]
          simp [hr]
        rw [hout]
        have hsuc' : ∃ r' ∈ (r2 :: rs2),
            ‖r'.dir‖ ≤ ε ∨ δ * ‖r'.dir‖ / 4 ≤ h z - h (z - δ • ((‖r'.dir‖)⁻¹ • r'.dir)) := by
          obtain ⟨r', hr', hok⟩ := hsuc
          rcases List.mem_cons.1 hr' with rfl | hmem
          · exact (hr hok).elim
          · exact ⟨r', hmem, hok⟩
        obtain ⟨hevals, r', hr', hdir, hnum, hpts, hok⟩ := ih (List.cons_ne_nil r2 rs2)
          (fun x hx ↦ hbound x (List.mem_cons_of_mem r hx)) hsuc'
        refine ⟨?_, r', List.mem_cons_of_mem r hr', hdir, hnum, fun hlen i ↦ hpts hlen i, hok⟩
        have hlen : (r :: r2 :: rs2).length = 1 + (r2 :: rs2).length := by simp [Nat.add_comm]
        rw [hlen, Nat.add_mul, one_mul]
        exact Nat.add_le_add (hbound r List.mem_cons_self) hevals

/-- Multi-epoch `RandSearch` executing up to `R` independent epochs of `t` ray-update steps
(`≤ t + 1` evaluations per epoch) and returning the first successful epoch certificate (summing
evaluations across executed epochs). -/
def randSearchMultiEpoch [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : E → ℝ) (Gh : E → E) (z : E) (δ ε M : ℝ) (R t : ℕ)
    (ω : Fin R → E × (Fin t → E × ℝ)) : RandSearchResult E :=
  selectSuccessfulEpoch h z δ ε
    (List.ofFn fun j : Fin R ↦
      randSearchEpoch h Gh (randSearchRadius M) z δ ε (1 / 4) t (ω j))

/-- Definitional unfolding of `randSearchMultiEpoch`. -/
theorem randSearchMultiEpoch_def [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : E → ℝ) (Gh : E → E) (z : E) (δ ε M : ℝ) (R t : ℕ)
    (ω : Fin R → E × (Fin t → E × ℝ)) :
    randSearchMultiEpoch h Gh z δ ε M R t ω =
      selectSuccessfulEpoch h z δ ε
        (List.ofFn fun j : Fin R ↦
          randSearchEpoch h Gh (randSearchRadius M) z δ ε (1 / 4) t (ω j)) := by
  unfold randSearchMultiEpoch; rfl

end MultiEpochDefs

/-! ### 2. Multi-Epoch Probability Boosting Theorem -/

section MultiEpochTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Probability boosting tail inequality: `(1 / 2) ^ ⌈2 log (1 / τ)⌉ ≤ τ` for `0 < τ ≤ 1`. -/
theorem rpow_two_log_one_div_le {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    (1 / 2 : ℝ) ^ (Nat.ceil (2 * Real.log (1 / τ))) ≤ τ := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hexp_ge : Real.log (1 / τ) ≤ (Nat.ceil (2 * Real.log (1 / τ)) : ℝ) * Real.log 2 := by
    have h1 : 2 * Real.log (1 / τ) ≤ (Nat.ceil (2 * Real.log (1 / τ)) : ℝ) := Nat.le_ceil _
    have hlog_nonneg : 0 ≤ Real.log (1 / τ) := Real.log_nonneg ((one_le_div hτ0).2 hτ1)
    nlinarith
  rw [one_div, inv_pow, inv_le_comm₀ (by positivity) hτ0, ← Real.log_le_log_iff (inv_pos.2 hτ0)
    (by positivity), Real.log_pow, one_div]
  simpa using hexp_ge

private lemma randSearchMultiEpoch_general
    {subdiff : (E → ℝ) → E → Set E} {h : E → ℝ} {Gh : E → E}
    {z : E} {δ ε M τ : ℝ} {K R : ℕ}
    (hδ : 0 < δ) (hτ0 : 0 < τ)
    (hGh_mem : ∀ y ∈ closedBall z δ, Gh y ∈ subdiff h y)
    (hGh_bd : ∀ y ∈ closedBall z δ, ‖Gh y‖ ≤ M)
    (hK_pos : 1 ≤ K) (hR_pos : 1 ≤ R)
    (hR_pow : (1 / 2 : ℝ) ^ R ≤ τ)
    (S_fail : Set (E × (Fin (K - 1) → E × ℝ)))
    (hS_le : (randSearchEpochMeasure z δ (K - 1)) S_fail ≤ ENNReal.ofReal (1 / 2))
    (hae_S : ∀ᵐ ω ∂randSearchEpochMeasure z δ (K - 1), ω ∉ S_fail →
      IsRandSearchCert subdiff h Gh z δ ε K
        (randSearchEpoch h Gh (randSearchRadius M) z δ ε (1 / 4) (K - 1) ω)) :
    ENNReal.ofReal (1 - τ) ≤
      (randSearchMultiEpochMeasure z δ R (K - 1))
        {ω | IsRandSearchCert subdiff h Gh z δ ε (K * R)
          (randSearchMultiEpoch h Gh z δ ε M R (K - 1) ω)} := by
  have hK_eq : (K - 1) + 1 = K := Nat.sub_add_cancel hK_pos
  have hprob_epoch := isProbabilityMeasure_randSearchEpochMeasure (E := E) (z := z) hδ.le (K - 1)
  have hsf_epoch : SigmaFinite (randSearchEpochMeasure z δ (K - 1)) := inferInstance
  have hqmp : ∀ j : Fin R, QuasiMeasurePreserving (Function.eval j)
      (Measure.pi fun _ : Fin R ↦ randSearchEpochMeasure z δ (K - 1))
      (randSearchEpochMeasure z δ (K - 1)) :=
    fun j ↦ @Measure.quasiMeasurePreserving_eval _ _ _ _ _ (fun _ ↦ hsf_epoch) j
  have hae_inv : ∀ᵐ ω₁ ∂randSearchEpochMeasure z δ (K - 1),
      let res := randSearchEpoch h Gh (randSearchRadius M) z δ ε (1 / 4) (K - 1) ω₁
      res.evals ≤ (K - 1) + 1 ∧
        res.dir ∈ genGoldsteinSubdiff subdiff h δ z ∧
        (∀ i, res.pts i ∈ closedBall z δ) ∧
        (∀ i, 0 ≤ res.weights i) ∧
        (∑ i, res.weights i = 1) ∧
        (∑ i, res.weights i • Gh (res.pts i) = res.dir) ∧
        ‖res.dir‖ ≤ M :=
    randSearchEpoch_invariants_ae (randSearchRadius M) hδ.le hGh_mem hGh_bd (K - 1)
  have hpi_inv : ∀ᵐ ω ∂randSearchMultiEpochMeasure z δ R (K - 1),
      ∀ j : Fin R,
        let res := randSearchEpoch h Gh (randSearchRadius M) z δ ε (1 / 4) (K - 1) (ω j)
        res.evals ≤ (K - 1) + 1 ∧
          res.dir ∈ genGoldsteinSubdiff subdiff h δ z ∧
          (∀ i, res.pts i ∈ closedBall z δ) ∧
          (∀ i, 0 ≤ res.weights i) ∧
          (∑ i, res.weights i = 1) ∧
          (∑ i, res.weights i • Gh (res.pts i) = res.dir) ∧
          ‖res.dir‖ ≤ M := by
    rw [randSearchMultiEpochMeasure_def]
    exact ae_all_iff.2 fun j ↦ (hqmp j).ae hae_inv
  have hpi_ok : ∀ᵐ ω ∂randSearchMultiEpochMeasure z δ R (K - 1),
      ∀ j : Fin R, ω j ∉ S_fail →
        let dir :=
          (randSearchEpoch h Gh (randSearchRadius M) z δ ε (1 / 4) (K - 1) (ω j)).dir
        ‖dir‖ ≤ ε ∨ δ * ‖dir‖ / 4 ≤ h z - h (z - δ • ((‖dir‖)⁻¹ • dir)) := by
    rw [randSearchMultiEpochMeasure_def]
    exact ae_all_iff.2 fun j ↦
      (hqmp j).ae (hae_S.mono fun _ hω hnf ↦ (isRandSearchCert_iff.1 (hω hnf)).2.2.2.2.2.2)
  let goodMulti : Set (Fin R → E × (Fin (K - 1) → E × ℝ)) :=
    {ω | IsRandSearchCert subdiff h Gh z δ ε (K * R)
      (randSearchMultiEpoch h Gh z δ ε M R (K - 1) ω)}
  have hae_good : ∀ᵐ ω ∂randSearchMultiEpochMeasure z δ R (K - 1),
      (∃ j : Fin R, ω j ∉ S_fail) → ω ∈ goodMulti := by
    filter_upwards [hpi_inv, hpi_ok] with ω hall hok ⟨j₀, hj₀⟩
    let rs := List.ofFn fun j : Fin R ↦
      randSearchEpoch h Gh (randSearchRadius M) z δ ε (1 / 4) (K - 1) (ω j)
    have hne_list : rs ≠ [] := by simp [rs, Nat.ne_of_gt hR_pos]
    have hbound : ∀ r ∈ rs, r.evals ≤ K := by
      intro r hr
      rw [List.mem_ofFn] at hr
      obtain ⟨j, rfl⟩ := hr
      exact (hall j).1.trans_eq hK_eq
    have hsuc : ∃ r ∈ rs,
        ‖r.dir‖ ≤ ε ∨ δ * ‖r.dir‖ / 4 ≤ h z - h (z - δ • ((‖r.dir‖)⁻¹ • r.dir)) :=
      ⟨randSearchEpoch h Gh (randSearchRadius M) z δ ε (1 / 4) (K - 1) (ω j₀),
        List.mem_ofFn.2 ⟨j₀, rfl⟩, hok j₀ hj₀⟩
    obtain ⟨hevals, r, hr, hdir, hnum, hpts, hok_out⟩ :=
      selectSuccessfulEpoch_spec h z δ ε hne_list hbound hsuc
    rw [List.mem_ofFn] at hr
    obtain ⟨j, rfl⟩ := hr
    obtain ⟨_, hj_mem, hj_pts, hj_w, hj_sum1, hj_sum, _⟩ := hall j
    have hlen : rs.length = R := by simp [rs]
    have hevals' : (randSearchMultiEpoch h Gh z δ ε M R (K - 1) ω).evals ≤ K * R := by
      rw [randSearchMultiEpoch_def]
      rwa [hlen, mul_comm] at hevals
    change IsRandSearchCert subdiff h Gh z δ ε (K * R)
      (randSearchMultiEpoch h Gh z δ ε M R (K - 1) ω)
    rw [isRandSearchCert_iff]
    have hdir' : (randSearchMultiEpoch h Gh z δ ε M R (K - 1) ω).dir =
        (randSearchEpoch h Gh (randSearchRadius M) z δ ε (1 / 4) (K - 1) (ω j)).dir := by
      rw [randSearchMultiEpoch_def]; exact hdir
    have hnum' : (randSearchMultiEpoch h Gh z δ ε M R (K - 1) ω).numPts =
        (randSearchEpoch h Gh (randSearchRadius M) z δ ε (1 / 4) (K - 1) (ω j)).numPts := by
      rw [randSearchMultiEpoch_def]; exact hnum
    have hpts' :
        ∀ i : Fin (randSearchEpoch h Gh (randSearchRadius M) z δ ε (1 / 4) (K - 1) (ω j)).numPts,
          (randSearchMultiEpoch h Gh z δ ε M R (K - 1) ω).pts (Fin.cast hnum'.symm i) =
            (randSearchEpoch h Gh (randSearchRadius M) z δ ε (1 / 4) (K - 1) (ω j)).pts i :=
      fun i ↦ (hpts hnum i).1
    have hw' :
        ∀ i : Fin (randSearchEpoch h Gh (randSearchRadius M) z δ ε (1 / 4) (K - 1) (ω j)).numPts,
          (randSearchMultiEpoch h Gh z δ ε M R (K - 1) ω).weights (Fin.cast hnum'.symm i) =
            (randSearchEpoch h Gh (randSearchRadius M) z δ ε (1 / 4) (K - 1) (ω j)).weights i :=
      fun i ↦ (hpts hnum i).2.1
    refine ⟨hevals', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdir']; exact hj_mem
    · intro i
      have heq := hpts' (Fin.cast hnum' i)
      simp only [Fin.cast_cast, Fin.cast_refl, id_eq] at heq
      rw [heq]; exact hj_pts (Fin.cast hnum' i)
    · intro i
      have heq := hw' (Fin.cast hnum' i)
      simp only [Fin.cast_cast, Fin.cast_refl, id_eq] at heq
      rw [heq]; exact hj_w (Fin.cast hnum' i)
    · rw [← hj_sum1]
      exact Finset.sum_equiv (Fin.castOrderIso hnum').toEquiv (fun _ ↦ by simp) fun i _ ↦ by
        dsimp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply]
        have heq := hw' (Fin.cast hnum' i)
        simp only [Fin.cast_cast, Fin.cast_refl, id_eq] at heq
        exact heq
    · rw [hdir', ← hj_sum]
      exact Finset.sum_equiv (Fin.castOrderIso hnum').toEquiv (fun _ ↦ by simp) fun i _ ↦ by
        dsimp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply]
        have hp1 := hpts' (Fin.cast hnum' i)
        have hp2 := hw' (Fin.cast hnum' i)
        simp only [Fin.cast_cast, Fin.cast_refl, id_eq] at hp1 hp2
        rw [hp1, hp2]
        rfl
    · simpa only [randSearchMultiEpoch_def] using hok_out
  let failAll : Set (Fin R → E × (Fin (K - 1) → E × ℝ)) := Set.univ.pi fun _ ↦ S_fail
  have hfailAll_measure :
      (randSearchMultiEpochMeasure z δ R (K - 1)) failAll =
        ∏ _ : Fin R, (randSearchEpochMeasure z δ (K - 1)) S_fail := by
    rw [randSearchMultiEpochMeasure_def]
    exact @Measure.pi_pi _ _ _ _ (fun _ : Fin R ↦ randSearchEpochMeasure z δ (K - 1))
      (fun _ ↦ hsf_epoch) (fun _ ↦ S_fail)
  have hfailAll_le :
      (randSearchMultiEpochMeasure z δ R (K - 1)) failAll ≤ ENNReal.ofReal τ := by
    rw [hfailAll_measure, Finset.prod_const, Finset.card_fin]
    have hpow1 :
        ((randSearchEpochMeasure z δ (K - 1)) S_fail) ^ R ≤ (ENNReal.ofReal (1 / 2)) ^ R :=
      pow_left_mono R hS_le
    have hpow2 : (ENNReal.ofReal (1 / 2)) ^ R = ENNReal.ofReal ((1 / 2 : ℝ) ^ R) := by
      rw [ENNReal.ofReal_pow (by norm_num)]
    have hpow3 : ENNReal.ofReal ((1 / 2 : ℝ) ^ R) ≤ ENNReal.ofReal τ :=
      (ENNReal.ofReal_le_ofReal_iff hτ0.le).2 hR_pow
    exact hpow1.trans (hpow2 ▸ hpow3)
  have hdiff_null :
      (randSearchMultiEpochMeasure z δ R (K - 1)) (goodMultiᶜ \ failAll) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae_good] with ω hω ⟨hng, hfail⟩
    have hex : ∃ j : Fin R, ω j ∉ S_fail := by
      by_contra hall
      push Not at hall
      exact hfail fun j _ ↦ hall j
    exact hng (hω hex)
  have hgood_compl_le :
      (randSearchMultiEpochMeasure z δ R (K - 1)) (goodMultiᶜ) ≤ ENNReal.ofReal τ := by
    calc (randSearchMultiEpochMeasure z δ R (K - 1)) (goodMultiᶜ)
        ≤ (randSearchMultiEpochMeasure z δ R (K - 1)) (failAll ∪ (goodMultiᶜ \ failAll)) :=
          measure_mono fun ω hω ↦ by
            by_cases hf : ω ∈ failAll
            · exact Or.inl hf
            · exact Or.inr ⟨hω, hf⟩
      _ ≤ (randSearchMultiEpochMeasure z δ R (K - 1)) failAll +
          (randSearchMultiEpochMeasure z δ R (K - 1)) (goodMultiᶜ \ failAll) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal τ + 0 := add_le_add hfailAll_le hdiff_null.le
      _ = ENNReal.ofReal τ := add_zero _
  have hprob_multi :=
    isProbabilityMeasure_randSearchMultiEpochMeasure (E := E) (z := z) hδ.le R (K - 1)
  have hprob_sum :
      (1 : ℝ≥0∞) ≤ (randSearchMultiEpochMeasure z δ R (K - 1)) goodMulti +
        (randSearchMultiEpochMeasure z δ R (K - 1)) (goodMultiᶜ) := by
    calc (1 : ℝ≥0∞) = (randSearchMultiEpochMeasure z δ R (K - 1)) Set.univ := measure_univ.symm
      _ = (randSearchMultiEpochMeasure z δ R (K - 1)) (goodMulti ∪ goodMultiᶜ) := by
          rw [Set.union_compl_self]
      _ ≤ (randSearchMultiEpochMeasure z δ R (K - 1)) goodMulti +
          (randSearchMultiEpochMeasure z δ R (K - 1)) (goodMultiᶜ) := measure_union_le _ _
  have hsub1 : (1 : ℝ≥0∞) - ENNReal.ofReal τ = ENNReal.ofReal (1 - τ) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hτ0.le]
  change (ENNReal.ofReal (1 - τ)) ≤ (randSearchMultiEpochMeasure z δ R (K - 1)) goodMulti
  rw [← hsub1]
  exact tsub_le_iff_right.2 (hprob_sum.trans (add_le_add le_rfl hgood_compl_le))

/-- **Multi-epoch `RandSearch` (Davis, Drusvyatskiy, Lee, Padmanabhan, and Ye, NeurIPS 2022,
Corollary 5)**: given `0 < δ`, `0 < ε`, `0 < M`, `0 < τ < 1`, `h : E → ℝ` `M`-Lipschitz on
`closedBall z δ`, and an a.e. gradient oracle `Gh` bounded by `M` on `closedBall z δ` agreeing with
`subdiff h` on `closedBall z δ`, let `K = ⌈64 * M ^ 2 / ε ^ 2⌉` (`1 ≤ K`) and
`R = ⌈2 * Real.log (1 / τ)⌉`. Then over `randSearchMultiEpochMeasure z δ R (K - 1)` (`K - 1` ray
steps per epoch, at most `1 + (K - 1) = K` evaluations per epoch), with probability at least
`1 - τ`, `randSearchMultiEpoch` satisfies `IsRandSearchCert subdiff h Gh z δ ε (K * R)`. -/
theorem randSearchMultiEpoch_spec
    {subdiff : (E → ℝ) → E → Set E} {h : E → ℝ} {Gh : E → E}
    {z : E} {δ ε M τ : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hM : 0 < M) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hlip : LipschitzOnWith ⟨M, hM.le⟩ h (closedBall z δ))
    (hGrad : ∀ᵐ w ∂volume, w ∈ ball z δ → HasGradientAt h (Gh w) w)
    (hGh_mem : ∀ y ∈ closedBall z δ, Gh y ∈ subdiff h y)
    (hGh_bd : ∀ y ∈ closedBall z δ, ‖Gh y‖ ≤ M) :
    let K := Nat.ceil (64 * M ^ 2 / ε ^ 2)
    let R := Nat.ceil (2 * Real.log (1 / τ))
    ENNReal.ofReal (1 - τ) ≤
      (randSearchMultiEpochMeasure z δ R (K - 1))
        {ω | IsRandSearchCert subdiff h Gh z δ ε (K * R)
          (randSearchMultiEpoch h Gh z δ ε M R (K - 1) ω)} := by
  intro K R
  have hlog_pos : 0 < 2 * Real.log (1 / τ) :=
    mul_pos two_pos (Real.log_pos ((one_lt_div hτ0).2 hτ1))
  have hR_pos : 1 ≤ R := Nat.one_le_iff_ne_zero.2 fun h0 ↦ by
    have hR_ge : 2 * Real.log (1 / τ) ≤ (R : ℝ) := Nat.le_ceil _
    rw [h0, Nat.cast_zero] at hR_ge
    linarith
  have hK_ge : 64 * M ^ 2 / ε ^ 2 ≤ (K : ℝ) := Nat.le_ceil _
  have hK_pos : 1 ≤ K := Nat.one_le_iff_ne_zero.2 fun h0 ↦ by
    have hp : (0 : ℝ) < 64 * M ^ 2 / ε ^ 2 := by positivity
    rw [h0, Nat.cast_zero] at hK_ge
    linarith
  obtain ⟨S_fail, _, hS_le, hae_S⟩ :=
    randSearchEpoch_failSet_spec (subdiff := subdiff) hδ hε hM hlip hGrad hGh_mem hGh_bd
  exact randSearchMultiEpoch_general hδ hτ0 hGh_mem hGh_bd hK_pos hR_pos
    (rpow_two_log_one_div_le hτ0 hτ1.le) S_fail hS_le hae_S

end MultiEpochTheorem

/-! ### 3. Non-Vacuous Domain Witnesses -/

section Witnesses

/-- Domain witness 1: `randSearchMultiEpoch_spec` instantiated on the nonsmooth absolute-value
function `h(x) = |x|` on `ℝ` (`z = 0`, `δ = 1`, `ε = 1 / 2`, `M = 1`, `τ = 1 / 4`, `subdiff =
clarkeGradSet`). -/
private theorem randSearch_abs_witness :
    let h : ℝ → ℝ := fun x ↦ |x|
    let Gh : ℝ → ℝ := fun w ↦ if w = 0 then 0 else if 0 < w then 1 else -1
    let K := Nat.ceil (64 * (1 : ℝ) ^ 2 / (1 / 2 : ℝ) ^ 2)
    let R := Nat.ceil (2 * Real.log (1 / (1 / 4 : ℝ)))
    ENNReal.ofReal (1 - (1 / 4 : ℝ)) ≤
      (randSearchMultiEpochMeasure (0 : ℝ) 1 R (K - 1))
        {ω | IsRandSearchCert clarkeGradSet h Gh 0 1 (1 / 2) (K * R)
          (randSearchMultiEpoch h Gh 0 1 (1 / 2) 1 R (K - 1) ω)} := by
  intro h Gh K R
  have hlip : LipschitzOnWith ⟨1, zero_le_one⟩ h (closedBall (0 : ℝ) 1) :=
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      change |h x - h y| ≤ 1 * |x - y|
      rw [one_mul]; exact abs_abs_sub_abs_le_abs_sub x y).lipschitzOnWith
  have hGrad : ∀ᵐ w : ℝ ∂volume, w ∈ ball (0 : ℝ) 1 → HasGradientAt h (Gh w) w := by
    filter_upwards [show ∀ᵐ w : ℝ ∂volume, w ≠ 0 by simp [ae_iff]] with w hw _
    rcases lt_or_gt_of_ne hw with hw_neg | hw_pos
    · simpa [h, Gh, hw, hw_neg.not_gt] using (hasDerivAt_abs_neg hw_neg).hasGradientAt'
    · simpa [h, Gh, hw, hw_pos] using (hasDerivAt_abs_pos hw_pos).hasGradientAt'
  have hGh_mem : ∀ y ∈ closedBall (0 : ℝ) 1, Gh y ∈ clarkeGradSet h y := by
    intro y _
    by_cases hy0 : y = 0
    · subst hy0
      have hneg_mem : (-Gh 0) ∈ clarkeGradSet (-h) 0 := by
        rw [mem_clarkeGradSet_iff]
        have heq_neg : (-h) = fun t : ℝ ↦ -|t| := rfl
        rw [heq_neg, VariationalAnalysis.clarkeSubdiff_neg_abs_zero]
        simp [Gh]
      rw [clarkeGradSet_neg] at hneg_mem
      simpa using hneg_mem
    · rcases lt_or_gt_of_ne hy0 with hy_neg | hy_pos
      · have hs : HasStrictFDerivAt h (InnerProductSpace.toDual ℝ ℝ (Gh y)) y := by
          have hd : HasStrictDerivAt (fun t : ℝ ↦ |t|) (-1) y :=
            (hasStrictDerivAt_neg y).congr_of_eventuallyEq
              (by filter_upwards [isOpen_Iio.mem_nhds hy_neg] with t ht; exact (abs_of_neg ht).symm)
          have hgh : Gh y = -1 := by simp [Gh, hy0, hy_neg.not_gt]
          have hdual : ContinuousLinearMap.toSpanSingleton ℝ (-1 : ℝ) =
              InnerProductSpace.toDual ℝ ℝ (Gh y) := by
            ext; simp [hgh, InnerProductSpace.toDual_apply_apply]
          have hs' := hd.hasStrictFDerivAt
          rw [hdual] at hs'
          exact hs'
        rw [hs.clarkeGradSet_eq_singleton]
        rfl
      · have hs : HasStrictFDerivAt h (InnerProductSpace.toDual ℝ ℝ (Gh y)) y := by
          have hd : HasStrictDerivAt (fun t : ℝ ↦ |t|) 1 y :=
            (hasStrictDerivAt_id y).congr_of_eventuallyEq
              (by filter_upwards [isOpen_Ioi.mem_nhds hy_pos] with t ht; exact (abs_of_pos ht).symm)
          have hgh : Gh y = 1 := by simp [Gh, hy0, hy_pos]
          have hdual : ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) =
              InnerProductSpace.toDual ℝ ℝ (Gh y) := by
            ext; simp [hgh, InnerProductSpace.toDual_apply_apply]
          have hs' := hd.hasStrictFDerivAt
          rw [hdual] at hs'
          exact hs'
        rw [hs.clarkeGradSet_eq_singleton]
        rfl
  have hGh_bd : ∀ y ∈ closedBall (0 : ℝ) 1, ‖Gh y‖ ≤ 1 := fun y _ ↦ by
    dsimp only [Gh]; split_ifs <;> norm_num
  exact randSearchMultiEpoch_spec (E := ℝ) (subdiff := clarkeGradSet)
    (h := h) (Gh := Gh) (z := (0 : ℝ)) (δ := (1 : ℝ)) (ε := (1 / 2 : ℝ)) (M := (1 : ℝ))
    (τ := (1 / 4 : ℝ)) zero_lt_one (by norm_num) zero_lt_one (by norm_num) (by norm_num)
    hlip hGrad hGh_mem hGh_bd

/-- Domain witness 2: `randSearchEpoch_spec` on a differentiable linear function `h(x) = x` on `ℝ`
(`z = 0`, `δ = 1`, `ε = 1 / 2`, `M = 1`), where `Gh(w) = 1 ∈ clarkeGradSet h w`. -/
private theorem randSearch_linear_witness :
    let h : ℝ → ℝ := fun x ↦ x
    let Gh : ℝ → ℝ := fun _ ↦ 1
    let K := Nat.ceil (64 * (1 : ℝ) ^ 2 / (1 / 2 : ℝ) ^ 2)
    (1 / 2 : ℝ≥0∞) ≤
      (randSearchEpochMeasure (0 : ℝ) 1 (K - 1))
        {ω | IsRandSearchCert clarkeGradSet h Gh 0 1 (1 / 2) K
          (randSearchEpoch h Gh (randSearchRadius 1) 0 1 (1 / 2) (1 / 4) (K - 1) ω)} := by
  intro h Gh K
  have hlip : LipschitzOnWith ⟨1, zero_le_one⟩ h (closedBall (0 : ℝ) 1) :=
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      change |x - y| ≤ 1 * |x - y|; rw [one_mul]).lipschitzOnWith
  have hGrad : ∀ᵐ w : ℝ ∂volume, w ∈ ball (0 : ℝ) 1 → HasGradientAt h (Gh w) w :=
    Eventually.of_forall fun w _ ↦ (hasDerivAt_id w).hasGradientAt'
  have hGh_mem : ∀ y ∈ closedBall (0 : ℝ) 1, Gh y ∈ clarkeGradSet h y := fun y _ ↦ by
    have hs : HasStrictFDerivAt h (InnerProductSpace.toDual ℝ ℝ (1 : ℝ)) y := by
      have hdual : ContinuousLinearMap.id ℝ ℝ = InnerProductSpace.toDual ℝ ℝ (1 : ℝ) := by
        ext; simp [InnerProductSpace.toDual_apply_apply]
      have hs' : HasStrictFDerivAt h (ContinuousLinearMap.id ℝ ℝ) y := hasStrictFDerivAt_id y
      rw [hdual] at hs'
      exact hs'
    rw [hs.clarkeGradSet_eq_singleton]
    rfl
  exact randSearchEpoch_spec (E := ℝ) (subdiff := clarkeGradSet)
    (h := h) (Gh := Gh) (z := (0 : ℝ)) (δ := (1 : ℝ)) (ε := (1 / 2 : ℝ)) (M := (1 : ℝ))
    zero_lt_one (by norm_num) zero_lt_one hlip hGrad hGh_mem fun _ _ ↦ by simp [Gh]

end Witnesses

end PaperLib.Optimization.NonsmoothOptimization
