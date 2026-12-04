module

public import PaperLib.Probability.MarkovChain.CutoffLogSobolev
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Discrete Log-Sobolev Tensorization, Bakry–Émery Criteria, and Mixing Counterexamples

Companion module to `PaperLib.Probability.MarkovChain.CutoffLogSobolev` under standard Lean
axioms:

1. **Discrete Log-Sobolev Tensorization and Hypercube Mixing**:
   Subadditivity of `discreteEntropy` (`ProbabilityTheory.discreteEntropy_piWeight_le_sum`) yields
   `IsDiscreteLogSobolev` tensorization for finite product Markov chains
   (`Matrix.productMarkovChain`) with `α / Fintype.card ι` scaling and an $O(n \log n)$ mixing
   bound on the continuous-time $n$-dimensional hypercube
   (`Matrix.ctmcMixingTime_hypercubeWalkMatrix_le`).
2. **Bakry–Émery `Γ_2` Criterion Bridge & Sharpness Counterexamples**:
   We define `ProbabilityTheory.Kernel.IsDiscreteBakryEmery` via `markovCarreDuChamp` and
   `markovCarreDuChampIter` on bounded measurable observables, deduce `ρ ≤ κ.spectralGap π` when
   `0 < κ.spectralGap π`, and establish positive two-point curvature witnesses together with
   sharpness counterexamples: failure of cut-off for the periodic two-cycle `swapMatrixFinTwo`,
   and exponential separation between `spectralGap` and `discreteLogSobolevConst`.

## Main declarations

* `ProbabilityTheory.discreteEntropy_piWeight_le_sum`: subadditivity (tensorization) of
  `discreteEntropy` under product probability distributions.
* `Matrix.productMarkovChain`, `Matrix.isStochasticMatrix_productMarkovChain`,
  `Matrix.isReversibleMeasure_productMarkovChain`, `Matrix.dirichletEnergy_productMarkovChain`:
  finite product Markov chain updating one uniform coordinate per step, stochasticity,
  reversibility, and Dirichlet energy decomposition.
* `Matrix.isDiscreteLogSobolev_productMarkovChain`: discrete Log-Sobolev tensorization with
  `α / Fintype.card ι` scaling.
* `Matrix.boolFlipMatrix`, `Matrix.isDiscreteLogSobolev_boolFlipMatrix`,
  `Matrix.hypercubeWalkMatrix`, `Matrix.isDiscreteLogSobolev_hypercubeWalkMatrix`,
  `Matrix.ctmcMixingTime_hypercubeWalkMatrix_le`: two-point flip chain, $n$-dimensional
  hypercube random walk, and $O(n \log n)$ continuous-time mixing bound.
* `ProbabilityTheory.Kernel.IsDiscreteBakryEmery`,
  `ProbabilityTheory.Kernel.IsDiscreteBakryEmery.mono`,
  `ProbabilityTheory.Kernel.isDiscreteBakryEmery_zero`,
  `ProbabilityTheory.Kernel.IsReversible.le_spectralGap_of_isDiscreteBakryEmery`: discrete
  Bakry–Émery $\mathrm{CD}(\rho, \infty)$ condition on bounded measurable observables and
  spectral-gap lower bound `ρ ≤ κ.spectralGap π`.
* `ProbabilityTheory.isDiscreteBakryEmery_boolFlipKernel`,
  `ProbabilityTheory.exists_bakryEmery_spectralGap_witness`: two-state Bakry–Émery curvature
  `CD(2p, ∞)` and sharpness witness at `p = 1 / 2`.
* `ProbabilityTheory.not_hasCutoff_swapMatrixFinTwo`,
  `ProbabilityTheory.exists_spectralGap_logSobolev_separation`: periodic two-cycle non-cut-off
  witness and exponential separation between `spectralGap` and `discreteLogSobolevConst`.
-/

public section

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators Matrix

/-! ### 4. Discrete Log-Sobolev Tensorization and Hypercube Mixing -/

section ProductLogSobolev

private def piSplitAtEquiv {ι S : Type*} [DecidableEq ι] (i : ι) :
    S × ({j : ι // j ≠ i} → S) ≃ (ι → S) where
  toFun p j := if h : j = i then p.1 else p.2 ⟨j, h⟩
  invFun ω := (ω i, fun j ↦ ω j.1)
  left_inv p := by ext x <;> [simp; simp [x.2]]
  right_inv ω := by ext j; by_cases h : j = i <;> simp [h]

private lemma prod_piSplitAtEquiv {ι S : Type*} [Fintype ι] [DecidableEq ι]
    (π : ι → S → ℝ) (i : ι) (s : S) (ω' : {j : ι // j ≠ i} → S) :
    (∏ j : ι, π j (piSplitAtEquiv i (s, ω') j)) =
      π i s * ∏ j : {j : ι // j ≠ i}, π j.1 (ω' j) := by
  simp only [piSplitAtEquiv, Equiv.coe_fn_mk]
  rw [← Finset.mul_prod_erase univ (fun j ↦ π j (if h : j = i then s else ω' ⟨j, h⟩))
    (mem_univ i), dite_eq_left rfl]
  congr 1
  rw [Finset.prod_subtype (univ.erase i)
    (fun j ↦ Finset.mem_erase.trans (and_iff_left (mem_univ j)))
    (fun j ↦ π j (if h : j = i then s else ω' ⟨j, h⟩))]
  exact Finset.prod_congr rfl fun j _ ↦ by
    have hne : j.1 ≠ i := j.2
    split_ifs with h
    · exact absurd h hne
    · rfl

private lemma piSplitAtEquiv_update {ι S : Type*} [DecidableEq ι]
    (i : ι) (s t : S) (ω' : {j : ι // j ≠ i} → S) :
    Function.update (piSplitAtEquiv i (s, ω')) i t = piSplitAtEquiv i (t, ω') := by
  ext j; by_cases h : j = i <;> simp [piSplitAtEquiv, h]

private lemma isProbDist_prod {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S]
    {π : ι → S → ℝ} (hπ : ∀ i, IsProbDist (π i)) :
    IsProbDist (fun ω : ι → S ↦ ∏ i : ι, π i (ω i)) :=
  ⟨fun _ ↦ Finset.prod_nonneg fun i _ ↦ (hπ i).nonneg _, by
    simp only [← Fintype.prod_sum, (hπ _).sum_eq_one, Finset.prod_const_one]⟩

private lemma discreteEntropy_prod_le {A B : Type*} [Fintype A] [Fintype B]
    {π₁ : A → ℝ} {π₂ : B → ℝ} (hπ₁ : IsProbDist π₁) (hπ₂ : IsProbDist π₂) (g : A × B → ℝ) :
    Matrix.discreteEntropy (fun p : A × B ↦ π₁ p.1 * π₂ p.2) g ≤
      (∑ a : A, π₁ a * Matrix.discreteEntropy π₂ (fun b ↦ g (a, b))) +
        (∑ b : B, π₂ b * Matrix.discreteEntropy π₁ (fun a ↦ g (a, b))) := by
  by_cases hcond : (∀ p, 0 ≤ g p) ∧ 0 < ∑ p : A × B, (π₁ p.1 * π₂ p.2) * g p
  · rcases hcond with ⟨hg, hm⟩
    set m : ℝ := ∑ p : A × B, (π₁ p.1 * π₂ p.2) * g p
    let g₁ : A → ℝ := fun a ↦ ∑ b : B, π₂ b * g (a, b)
    let g₂ : B → ℝ := fun b ↦ ∑ a : A, π₁ a * g (a, b)
    have hm1 : ∑ a : A, π₁ a * g₁ a = m := by
      simp only [g₁, m, Fintype.sum_prod_type, Finset.mul_sum]
      exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
    have hm2 : ∑ b : B, π₂ b * g₂ b = m := by
      simp only [g₂, m, Fintype.sum_prod_type, Finset.mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
    have hg₁_nn (a : A) : 0 ≤ g₁ a := sum_nonneg fun b _ ↦ mul_nonneg (hπ₂.nonneg b) (hg _)
    have hg₂_nn (b : B) : 0 ≤ g₂ b := sum_nonneg fun a _ ↦ mul_nonneg (hπ₁.nonneg a) (hg _)
    have hE1 (a : A) : Matrix.discreteEntropy π₂ (fun b ↦ g (a, b)) =
        ∑ b : B, π₂ b * g (a, b) * Real.log (g (a, b)) - g₁ a * Real.log (g₁ a) := by
      rcases eq_or_lt_of_le (hg₁_nn a) with ha0 | hapos
      · have hz (b : B) : π₂ b * g (a, b) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
            mul_nonneg (hπ₂.nonneg y) (hg _)).mp ha0.symm b (mem_univ b)
        rw [Matrix.discreteEntropy_eq_zero_of_neg (fun h ↦ by linarith [h.2, ha0])]
        simp [← ha0, hz]
      · exact Matrix.discreteEntropy_eq_sum_sub (fun b ↦ hg (a, b)) hapos
    have hE2 (b : B) : Matrix.discreteEntropy π₁ (fun a ↦ g (a, b)) =
        ∑ a : A, π₁ a * g (a, b) * Real.log (g (a, b)) - g₂ b * Real.log (g₂ b) := by
      rcases eq_or_lt_of_le (hg₂_nn b) with hb0 | hbpos
      · have hz (a : A) : π₁ a * g (a, b) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
            mul_nonneg (hπ₁.nonneg x) (hg _)).mp hb0.symm a (mem_univ a)
        rw [Matrix.discreteEntropy_eq_zero_of_neg (fun h ↦ by linarith [h.2, hb0])]
        simp [← hb0, hz]
      · exact Matrix.discreteEntropy_eq_sum_sub (fun a ↦ hg (a, b)) hbpos
    have hpt (a : A) (b : B) :
        (π₁ a * π₂ b * g (a, b)) / m - (π₁ a * g₁ a / m) * (π₂ b * g₂ b / m) ≤
          (π₁ a * π₂ b * g (a, b)) / m *
            (Real.log (g (a, b)) - Real.log (g₁ a) - Real.log (g₂ b) + Real.log m) := by
      set p := (π₁ a * π₂ b * g (a, b)) / m
      set q := (π₁ a * g₁ a / m) * (π₂ b * g₂ b / m)
      have hp_nn : 0 ≤ p := div_nonneg (mul_nonneg (mul_nonneg (hπ₁.nonneg a) (hπ₂.nonneg b))
        (hg _)) hm.le
      have hq_nn : 0 ≤ q := mul_nonneg (div_nonneg (mul_nonneg (hπ₁.nonneg a) (hg₁_nn a)) hm.le)
        (div_nonneg (mul_nonneg (hπ₂.nonneg b) (hg₂_nn b)) hm.le)
      rcases eq_or_lt_of_le hp_nn with hp0 | hppos
      · rw [← hp0, zero_sub, zero_mul, neg_nonpos]; exact hq_nn
      · have hπ₁pos : 0 < π₁ a := lt_of_le_of_ne (hπ₁.nonneg a) fun h ↦ by simp [p, ← h] at hppos
        have hπ₂pos : 0 < π₂ b := lt_of_le_of_ne (hπ₂.nonneg b) fun h ↦ by simp [p, ← h] at hppos
        have hgpos : 0 < g (a, b) := lt_of_le_of_ne (hg _) fun h ↦ by simp [p, ← h] at hppos
        have hg₁pos : 0 < g₁ a := lt_of_lt_of_le (mul_pos hπ₂pos hgpos)
          (Finset.single_le_sum (fun y _ ↦ mul_nonneg (hπ₂.nonneg y) (hg _)) (mem_univ b))
        have hg₂pos : 0 < g₂ b := lt_of_lt_of_le (mul_pos hπ₁pos hgpos)
          (Finset.single_le_sum (f := fun x ↦ π₁ x * g (x, b))
            (fun x _ ↦ mul_nonneg (hπ₁.nonneg x) (hg _)) (mem_univ a))
        have hqpos : 0 < q := mul_pos (div_pos (mul_pos hπ₁pos hg₁pos) hm)
          (div_pos (mul_pos hπ₂pos hg₂pos) hm)
        have hnl := Real.negMulLog_le_one_sub_self (div_nonneg hp_nn hq_nn)
        rw [Real.negMulLog_eq_neg] at hnl
        have h1 := mul_le_mul_of_nonneg_left (show p / q - 1 ≤ p / q * Real.log (p / q) by linarith)
          hqpos.le
        rw [show q * (p / q - 1) = p - q by field_simp [hqpos.ne'],
          show q * (p / q * Real.log (p / q)) = p * Real.log (p / q) by field_simp [hqpos.ne'],
          show p / q = (g (a, b) * m) / (g₁ a * g₂ b) by
            dsimp [p, q]; field_simp [hm.ne', hπ₁pos.ne', hπ₂pos.ne', hg₁pos.ne', hg₂pos.ne'],
          Real.log_div (mul_pos hgpos hm).ne' (mul_pos hg₁pos hg₂pos).ne',
          Real.log_mul hgpos.ne' hm.ne', Real.log_mul hg₁pos.ne' hg₂pos.ne'] at h1
        linarith
    have hsum_pq : (0 : ℝ) ≤ ∑ a : A, ∑ b : B, (π₁ a * π₂ b * g (a, b)) / m *
        (Real.log (g (a, b)) - Real.log (g₁ a) - Real.log (g₂ b) + Real.log m) := by
      have h0 : ∑ a : A, ∑ b : B,
          ((π₁ a * π₂ b * g (a, b)) / m - (π₁ a * g₁ a / m) * (π₂ b * g₂ b / m)) = 0 := by
        simp_rw [Finset.sum_sub_distrib, ← Finset.sum_div]
        exact sub_eq_zero.mpr (by
          rw [show (∑ a : A, ∑ b : B, (π₁ a * g₁ a / m) * (π₂ b * g₂ b / m)) = 1 by
            simp_rw [← Finset.mul_sum]
            simp_rw [← Finset.sum_mul, ← Finset.sum_div, hm1, hm2, div_self hm.ne', mul_one],
            show (∑ x : A, ∑ y : B, π₁ x * π₂ y * g (x, y)) = m by
              simp [m, Fintype.sum_prod_type, mul_assoc],
            div_self hm.ne'])
      exact h0 ▸ sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ hpt a b
    have hmul := mul_nonneg hm.le hsum_pq
    have hdiff : m * (∑ a : A, ∑ b : B, (π₁ a * π₂ b * g (a, b)) / m *
        (Real.log (g (a, b)) - Real.log (g₁ a) - Real.log (g₂ b) + Real.log m)) =
        (∑ a : A, π₁ a * Matrix.discreteEntropy π₂ (fun b ↦ g (a, b))) +
          (∑ b : B, π₂ b * Matrix.discreteEntropy π₁ (fun a ↦ g (a, b))) -
          Matrix.discreteEntropy (fun p : A × B ↦ π₁ p.1 * π₂ p.2) g := by
      have s1 : ∑ a : A, ∑ b : B, π₁ a * (π₂ b * g (a, b) * Real.log (g (a, b))) =
          ∑ a : A, ∑ b : B, π₁ a * π₂ b * g (a, b) * Real.log (g (a, b)) :=
        sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
      have s2 : ∑ b : B, ∑ a : A, π₂ b * (π₁ a * g (a, b) * Real.log (g (a, b))) =
          ∑ a : A, ∑ b : B, π₁ a * π₂ b * g (a, b) * Real.log (g (a, b)) := by
        rw [sum_comm]; exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
      have s3 : ∑ a : A, ∑ b : B, π₁ a * π₂ b * g (a, b) * Real.log (g₁ a) =
          ∑ a : A, π₁ a * (g₁ a * Real.log (g₁ a)) := sum_congr rfl fun a _ ↦ by
        simp_rw [show ∀ b : B, π₁ a * π₂ b * g (a, b) * Real.log (g₁ a) =
          π₁ a * ((π₂ b * g (a, b)) * Real.log (g₁ a)) by intro b; ring, ← mul_sum, ← sum_mul]
        rfl
      have s4 : ∑ a : A, ∑ b : B, π₁ a * π₂ b * g (a, b) * Real.log (g₂ b) =
          ∑ b : B, π₂ b * (g₂ b * Real.log (g₂ b)) := by
        rw [sum_comm]; exact sum_congr rfl fun b _ ↦ by
          simp_rw [show ∀ a : A, π₁ a * π₂ b * g (a, b) * Real.log (g₂ b) =
            π₂ b * ((π₁ a * g (a, b)) * Real.log (g₂ b)) by intro a; ring, ← mul_sum, ← sum_mul]
          rfl
      have s5 : ∑ a : A, ∑ b : B, π₁ a * π₂ b * g (a, b) * Real.log m = m * Real.log m := by
        simp_rw [← Finset.sum_mul]
        rw [show (∑ a : A, ∑ b : B, π₁ a * π₂ b * g (a, b)) = m by
          simp [m, Fintype.sum_prod_type, mul_assoc]]
      have hLHS : m * (∑ a : A, ∑ b : B, (π₁ a * π₂ b * g (a, b)) / m *
          (Real.log (g (a, b)) - Real.log (g₁ a) - Real.log (g₂ b) + Real.log m)) =
          (∑ a : A, ∑ b : B, π₁ a * π₂ b * g (a, b) * Real.log (g (a, b))) -
          (∑ a : A, ∑ b : B, π₁ a * π₂ b * g (a, b) * Real.log (g₁ a)) -
          (∑ a : A, ∑ b : B, π₁ a * π₂ b * g (a, b) * Real.log (g₂ b)) +
          (∑ a : A, ∑ b : B, π₁ a * π₂ b * g (a, b) * Real.log m) := by
        rw [Finset.mul_sum]
        have h1 : ∀ a : A, m * ∑ b : B, (π₁ a * π₂ b * g (a, b)) / m *
            (Real.log (g (a, b)) - Real.log (g₁ a) - Real.log (g₂ b) + Real.log m) =
            (∑ b : B, π₁ a * π₂ b * g (a, b) * Real.log (g (a, b))) -
            (∑ b : B, π₁ a * π₂ b * g (a, b) * Real.log (g₁ a)) -
            (∑ b : B, π₁ a * π₂ b * g (a, b) * Real.log (g₂ b)) +
            (∑ b : B, π₁ a * π₂ b * g (a, b) * Real.log m) := fun a ↦ by
          rw [Finset.mul_sum]
          have h2 : ∀ b : B, m * ((π₁ a * π₂ b * g (a, b)) / m *
              (Real.log (g (a, b)) - Real.log (g₁ a) - Real.log (g₂ b) + Real.log m)) =
              π₁ a * π₂ b * g (a, b) * Real.log (g (a, b)) -
              π₁ a * π₂ b * g (a, b) * Real.log (g₁ a) -
              π₁ a * π₂ b * g (a, b) * Real.log (g₂ b) +
              π₁ a * π₂ b * g (a, b) * Real.log m := fun b ↦ by
            field_simp [hm.ne']
          simp_rw [h2]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        simp_rw [h1]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      rw [hLHS, Matrix.discreteEntropy_eq_sum_sub hg hm, Fintype.sum_prod_type]
      simp_rw [hE1, hE2, mul_sub, sum_sub_distrib, mul_sum]
      rw [s1, s2, ← s3, ← s4, ← s5]
      ring
    linarith
  · rw [Matrix.discreteEntropy_eq_zero_of_neg hcond]
    exact add_nonneg (sum_nonneg fun a _ ↦ mul_nonneg (hπ₁.nonneg a)
        (Matrix.discreteEntropy_nonneg hπ₂ _))
      (sum_nonneg fun b _ ↦ mul_nonneg (hπ₂.nonneg b) (Matrix.discreteEntropy_nonneg hπ₁ _))

namespace ProbabilityTheory

/-- **Subadditivity (tensorization) of discrete entropy**: for a product probability distribution
`fun ω ↦ ∏ i, π i (ω i)` on `ι → S` and any observable `g : (ι → S) → ℝ`,
`discreteEntropy (fun ω ↦ ∏ i, π i (ω i)) g ≤
  ∑ i, ∑ ω, (∏ j, π j (ω j)) * discreteEntropy (π i) (fun s ↦ g (update ω i s))`. -/
theorem discreteEntropy_piWeight_le_sum {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S]
    {π : ι → S → ℝ} (hπ : ∀ i, IsProbDist (π i)) (g : (ι → S) → ℝ) :
    Matrix.discreteEntropy (fun ω : ι → S ↦ ∏ i : ι, π i (ω i)) g ≤
      ∑ i : ι, ∑ ω : ι → S, (∏ j : ι, π j (ω j)) *
        Matrix.discreteEntropy (π i) (fun s ↦ g (Function.update ω i s)) := by
  suffices h : ∀ n : ℕ, ∀ (ι' : Type _) [Fintype ι'] [DecidableEq ι'], Fintype.card ι' = n →
      ∀ (π' : ι' → S → ℝ), (∀ i, IsProbDist (π' i)) → ∀ (g' : (ι' → S) → ℝ),
      Matrix.discreteEntropy (fun ω : ι' → S ↦ ∏ i : ι', π' i (ω i)) g' ≤
        ∑ i : ι', ∑ ω : ι' → S, (∏ j : ι', π' j (ω j)) *
          Matrix.discreteEntropy (π' i) (fun s ↦ g' (Function.update ω i s)) from
    h (Fintype.card ι) ι rfl π hπ g
  intro n; induction n with
  | zero =>
    intro ι' _ _ hcard π' hπ' g'
    have hE : IsEmpty ι' := Fintype.card_eq_zero_iff.mp hcard
    have hgconst : g' = fun _ ↦ g' (fun i ↦ IsEmpty.elim hE i) :=
      funext fun ω ↦ congrArg g' (funext fun i ↦ IsEmpty.elim hE i)
    rw [hgconst, Matrix.discreteEntropy_const (isProbDist_prod hπ')]; simp
  | succ m ih =>
    intro ι' _ _ hcard π' hπ' g'
    have hne : Nonempty ι' := Fintype.card_pos_iff.mp (by omega)
    let i₀ : ι' := Classical.arbitrary ι'; let ι'' := {j : ι' // j ≠ i₀}
    have hcard'' : Fintype.card ι'' = m := by
      simp [ι'', hcard]
    let e := piSplitAtEquiv (S := S) i₀; let π'' : ι'' → S → ℝ := fun j ↦ π' j.1
    have hπ'' : ∀ j, IsProbDist (π'' j) := fun j ↦ hπ' j.1
    have hprod_prob := isProbDist_prod hπ''
    have hsum_e : ∑ p : S × (ι'' → S), (π' i₀ p.1 * ∏ j : ι'', π'' j (p.2 j)) * g' (e p) =
        ∑ ω : ι' → S, (∏ j : ι', π' j (ω j)) * g' ω :=
      Fintype.sum_equiv e _ _ fun p ↦ by rw [prod_piSplitAtEquiv]
    have hent_eq : Matrix.discreteEntropy (fun ω : ι' → S ↦ ∏ j : ι', π' j (ω j)) g' =
        Matrix.discreteEntropy (fun p : S × (ι'' → S) ↦ π' i₀ p.1 * ∏ j : ι'', π'' j (p.2 j))
          (fun p ↦ g' (e p)) := by
      by_cases hcond : (∀ ω, 0 ≤ g' ω) ∧ 0 < ∑ ω : ι' → S, (∏ j : ι', π' j (ω j)) * g' ω
      · have hcond' : (∀ p, 0 ≤ g' (e p)) ∧ 0 < ∑ p : S × (ι'' → S),
            (π' i₀ p.1 * ∏ j : ι'', π'' j (p.2 j)) * g' (e p) :=
          ⟨fun p ↦ hcond.1 (e p), hsum_e.symm ▸ hcond.2⟩
        rw [Matrix.discreteEntropy_eq_sum hcond.1 hcond.2,
          Matrix.discreteEntropy_eq_sum hcond'.1 hcond'.2, hsum_e]
        exact (Fintype.sum_equiv e _ _ fun p ↦ by rw [prod_piSplitAtEquiv]).symm
      · have hcond' : ¬ ((∀ p, 0 ≤ g' (e p)) ∧ 0 < ∑ p : S × (ι'' → S),
            (π' i₀ p.1 * ∏ j : ι'', π'' j (p.2 j)) * g' (e p)) :=
          fun ⟨h1, h2⟩ ↦ hcond ⟨fun ω ↦ by simpa using h1 (e.symm ω), hsum_e ▸ h2⟩
        rw [Matrix.discreteEntropy_eq_zero_of_neg hcond,
          Matrix.discreteEntropy_eq_zero_of_neg hcond']
    have h2 := discreteEntropy_prod_le (hπ' i₀) hprod_prob (fun p ↦ g' (e p))
    have ht1 : ∑ s : S, π' i₀ s * Matrix.discreteEntropy (fun ω' : ι'' → S ↦
          ∏ j : ι'', π'' j (ω' j)) (fun ω' ↦ g' (e (s, ω'))) ≤
        ∑ j : ι'', ∑ ω : ι' → S, (∏ k : ι', π' k (ω k)) *
          Matrix.discreteEntropy (π' j.1) (fun t ↦ g' (Function.update ω j.1 t)) := by
      calc ∑ s : S, π' i₀ s * Matrix.discreteEntropy (fun ω' : ι'' → S ↦
              ∏ j : ι'', π'' j (ω' j)) (fun ω' ↦ g' (e (s, ω')))
          ≤ ∑ s : S, π' i₀ s * ∑ j : ι'', ∑ ω' : ι'' → S, (∏ k : ι'', π'' k (ω' k)) *
              Matrix.discreteEntropy (π'' j) (fun t ↦ g' (e (s, Function.update ω' j t))) :=
            sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
              (ih ι'' hcard'' π'' hπ'' (fun ω' ↦ g' (e (s, ω')))) ((hπ' i₀).nonneg s)
        _ = ∑ j : ι'', ∑ s : S, ∑ ω' : ι'' → S, (π' i₀ s * ∏ k : ι'', π'' k (ω' k)) *
              Matrix.discreteEntropy (π' j.1)
                (fun t ↦ g' (Function.update (e (s, ω')) j.1 t)) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun ω' _ ↦ ?_
            have hupd (t : S) : e (s, Function.update ω' j t) =
                Function.update (e (s, ω')) j.1 t := by
              ext k; by_cases hk1 : k = j.1
              · subst hk1; simp [e, piSplitAtEquiv, j.2]
              · by_cases hk2 : k = i₀
                · subst hk2; simp [e, piSplitAtEquiv, hk1, Function.update_of_ne]
                · simp only [e, piSplitAtEquiv, Equiv.coe_fn_mk, dite_eq_right hk2,
                    Function.update_of_ne hk1]
                  rw [Function.update_of_ne]; intro h; exact hk1 (congrArg Subtype.val h)
            simp only [hupd, π'', mul_assoc]
        _ = ∑ j : ι'', ∑ ω : ι' → S, (∏ k : ι', π' k (ω k)) *
              Matrix.discreteEntropy (π' j.1) (fun t ↦ g' (Function.update ω j.1 t)) :=
            sum_congr rfl fun j _ ↦ by
              rw [← Fintype.sum_prod_type']
              exact Fintype.sum_equiv e _ _ fun p ↦ by rw [prod_piSplitAtEquiv]
    have ht2 : ∑ ω' : ι'' → S, (∏ j : ι'', π'' j (ω' j)) *
          Matrix.discreteEntropy (π' i₀) (fun s ↦ g' (e (s, ω'))) =
        ∑ ω : ι' → S, (∏ j : ι', π' j (ω j)) *
          Matrix.discreteEntropy (π' i₀) (fun s ↦ g' (Function.update ω i₀ s)) := by
      have h1 : ∑ ω' : ι'' → S, (∏ j : ι'', π'' j (ω' j)) *
            Matrix.discreteEntropy (π' i₀) (fun s ↦ g' (e (s, ω'))) =
          ∑ p : S × (ι'' → S), (π' i₀ p.1 * ∏ j : ι'', π'' j (p.2 j)) *
            Matrix.discreteEntropy (π' i₀) (fun s ↦ g' (Function.update (e p) i₀ s)) := by
        rw [Fintype.sum_prod_type]
        simp_rw [show ∀ s ω', (π' i₀ s * ∏ j : ι'', π'' j (ω' j)) *
            Matrix.discreteEntropy (π' i₀) (fun t ↦ g' (Function.update (e (s, ω')) i₀ t)) =
            π' i₀ s * ((∏ j : ι'', π'' j (ω' j)) *
              Matrix.discreteEntropy (π' i₀) (fun t ↦ g' (e (t, ω'))))
          from fun s ω' ↦ by dsimp [e]; simp_rw [piSplitAtEquiv_update]; ring,
          ← Finset.mul_sum, ← Finset.sum_mul, (hπ' i₀).sum_eq_one, one_mul]
      rw [h1]; exact Fintype.sum_equiv e _ _ fun p ↦ by rw [prod_piSplitAtEquiv]
    have hsum_split : ∑ i : ι', ∑ ω : ι' → S, (∏ k : ι', π' k (ω k)) *
          Matrix.discreteEntropy (π' i) (fun s ↦ g' (Function.update ω i s)) =
        (∑ ω : ι' → S, (∏ k : ι', π' k (ω k)) *
          Matrix.discreteEntropy (π' i₀) (fun s ↦ g' (Function.update ω i₀ s))) +
        ∑ j : ι'', ∑ ω : ι' → S, (∏ k : ι', π' k (ω k)) *
          Matrix.discreteEntropy (π' j.1) (fun t ↦ g' (Function.update ω j.1 t)) := by
      rw [← Finset.add_sum_erase univ _ (mem_univ i₀)]; congr 1
      exact Finset.sum_subtype (univ.erase i₀)
        (fun j ↦ Finset.mem_erase.trans (and_iff_left (mem_univ j)))
        (fun x ↦ ∑ ω : ι' → S, (∏ k : ι', π' k (ω k)) *
          Matrix.discreteEntropy (π' x) (fun s ↦ g' (Function.update ω x s)))
    linarith

end ProbabilityTheory

namespace Matrix

/-- Product Markov transition matrix on `ι → S` updating one uniformly random coordinate
`i : ι` using `P i` (identity when `Fintype.card ι = 0`). -/
@[expose] noncomputable def productMarkovChain {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq S] (P : ι → Matrix S S ℝ) : Matrix (ι → S) (ι → S) ℝ :=
  of fun ω τ ↦ if Fintype.card ι = 0 then (1 : Matrix (ι → S) (ι → S) ℝ) ω τ
  else ((Fintype.card ι : ℝ)⁻¹) *
    ∑ i : ι, if (∀ j, j ≠ i → τ j = ω j) then P i (ω i) (τ i) else 0

lemma productMarkovChain_def {ι S : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq S]
    (P : ι → Matrix S S ℝ) :
    productMarkovChain P = of fun ω τ ↦
      if Fintype.card ι = 0 then (1 : Matrix (ι → S) (ι → S) ℝ) ω τ
      else ((Fintype.card ι : ℝ)⁻¹) *
        ∑ i : ι, if (∀ j, j ≠ i → τ j = ω j) then P i (ω i) (τ i) else 0 := rfl

@[simp, grind =]
lemma productMarkovChain_apply {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq S] (P : ι → Matrix S S ℝ) (ω τ : ι → S) :
    productMarkovChain P ω τ =
      if Fintype.card ι = 0 then (1 : Matrix (ι → S) (ι → S) ℝ) ω τ
      else ((Fintype.card ι : ℝ)⁻¹) *
        ∑ i : ι, if (∀ j, j ≠ i → τ j = ω j) then P i (ω i) (τ i) else 0 := rfl

private lemma sum_productMarkovChain_mul {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S]
    [DecidableEq S] (hn : Fintype.card ι ≠ 0) (P : ι → Matrix S S ℝ) (ω : ι → S)
    (f : (ι → S) → ℝ) :
    ∑ τ : ι → S, productMarkovChain P ω τ * f τ =
      ((Fintype.card ι : ℝ)⁻¹) * ∑ i : ι, ∑ s : S, P i (ω i) s * f (Function.update ω i s) := by
  simp only [productMarkovChain_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hn,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (∑ x : ι → S, ((Fintype.card ι : ℝ)⁻¹ *
      if (∀ j, j ≠ i → x j = ω j) then P i (ω i) (x i) else 0) * f x) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι → S,
        if (∀ j, j ≠ i → x j = ω j) then P i (ω i) (x i) * f x else 0 by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ ↦ by split_ifs <;> ring,
    ← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_nbij' (fun τ ↦ τ i) (fun s ↦ Function.update ω i s)
    (fun _ _ ↦ mem_univ _)
    (fun s _ ↦ mem_filter.mpr ⟨mem_univ _, fun j hj ↦ Function.update_of_ne hj s ω⟩)
    (fun τ hτ ↦ by
      ext j; by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj, (mem_filter.mp hτ).2 j hj])
    (fun s _ ↦ Function.update_self i s ω)
    (fun τ hτ ↦ by
      have h2 : Function.update ω i (τ i) = τ := by
        ext j; by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj, (mem_filter.mp hτ).2 j hj]
      rw [h2])

/-- If each coordinate kernel `P i` is stochastic, then `productMarkovChain P` is stochastic. -/
theorem isStochasticMatrix_productMarkovChain {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype S] [DecidableEq S] {P : ι → Matrix S S ℝ} (hP : ∀ i, IsStochasticMatrix (P i)) :
    IsStochasticMatrix (productMarkovChain P) := by
  refine ⟨fun ω τ ↦ ?_, fun ω ↦ ?_⟩
  · simp only [productMarkovChain_apply]; split_ifs
    · by_cases h : ω = τ <;> simp [Matrix.one_apply, h]
    · refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun i _ ↦ ?_)
      split_ifs
      · exact (hP i).nonneg _ _
      · exact le_rfl
  · by_cases h0 : Fintype.card ι = 0
    · simp [productMarkovChain_apply, Matrix.one_apply, h0]
    · have h := sum_productMarkovChain_mul h0 P ω (fun _ ↦ 1)
      simp only [mul_one, (hP _).row_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
      rwa [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr h0)] at h

/-- If each `P i` is reversible with respect to `π i`, then `productMarkovChain P` is reversible
with respect to `fun ω ↦ ∏ i, π i (ω i)`. -/
theorem isReversibleMeasure_productMarkovChain {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq S] {P : ι → Matrix S S ℝ} {π : ι → S → ℝ}
    (hrev : ∀ i, IsReversibleMeasure (P i) (π i)) :
    IsReversibleMeasure (productMarkovChain P) (fun ω : ι → S ↦ ∏ i : ι, π i (ω i)) := by
  intro ω τ
  by_cases h0 : Fintype.card ι = 0
  · have hE : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    have heq : ω = τ := funext fun i ↦ IsEmpty.elim hE i
    rw [heq]
  · have hL : (fun ω ↦ ∏ i, π i (ω i)) ω * productMarkovChain P ω τ =
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (∏ j, π j (ω j)) *
          if (∀ j, j ≠ i → τ j = ω j) then P i (ω i) (τ i) else 0 := by
      simp only [productMarkovChain_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h0]
      rw [mul_left_comm, Finset.mul_sum univ _ (∏ j, π j (ω j))]
    have hR : (fun ω ↦ ∏ i, π i (ω i)) τ * productMarkovChain P τ ω =
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (∏ j, π j (τ j)) *
          if (∀ j, j ≠ i → ω j = τ j) then P i (τ i) (ω i) else 0 := by
      simp only [productMarkovChain_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h0]
      rw [mul_left_comm, Finset.mul_sum univ _ (∏ j, π j (τ j))]
    have hsum : (∑ i : ι, (∏ j, π j (ω j)) *
        if (∀ j, j ≠ i → τ j = ω j) then P i (ω i) (τ i) else 0) =
        ∑ i : ι, (∏ j, π j (τ j)) *
          if (∀ j, j ≠ i → ω j = τ j) then P i (τ i) (ω i) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hdiff : ∀ j, j ≠ i → τ j = ω j
      · have hdiff' : ∀ j, j ≠ i → ω j = τ j := fun j hj ↦ (hdiff j hj).symm
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hdiff h,
          ite_eq_left_iff.mpr fun h ↦ absurd hdiff' h]
        have hprod : ∏ j ∈ univ.erase i, π j (ω j) = ∏ j ∈ univ.erase i, π j (τ j) :=
          Finset.prod_congr rfl fun j hj ↦ by rw [hdiff j (Finset.mem_erase.mp hj).1]
        rw [← Finset.mul_prod_erase univ (fun j ↦ π j (ω j)) (mem_univ i),
          ← Finset.mul_prod_erase univ (fun j ↦ π j (τ j)) (mem_univ i), hprod]
        calc (π i (ω i) * ∏ j ∈ univ.erase i, π j (τ j)) * P i (ω i) (τ i)
            = (∏ j ∈ univ.erase i, π j (τ j)) * (π i (ω i) * P i (ω i) (τ i)) := by ring
          _ = (∏ j ∈ univ.erase i, π j (τ j)) * (π i (τ i) * P i (τ i) (ω i)) := by rw [hrev i]
          _ = (π i (τ i) * ∏ j ∈ univ.erase i, π j (τ j)) * P i (τ i) (ω i) := by ring
      · have hdiff' : ¬ ∀ j, j ≠ i → ω j = τ j := fun h ↦ hdiff fun j hj ↦ (h j hj).symm
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdiff,
          ite_eq_right_iff.mpr fun h ↦ absurd h hdiff', mul_zero, mul_zero]
    exact hL.trans ((congrArg ((Fintype.card ι : ℝ)⁻¹ * ·) hsum).trans hR.symm)

/-- Dirichlet energy decomposition for `productMarkovChain P`. -/
theorem dirichletEnergy_productMarkovChain {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype S] [DecidableEq S] [Nonempty ι] {P : ι → Matrix S S ℝ} {π : ι → S → ℝ}
    (hP : ∀ i, IsStochasticMatrix (P i)) (hstat : ∀ i, IsStationaryMeasure (P i) (π i))
    (hπ : ∀ i, IsProbDist (π i)) (f : (ι → S) → ℝ) :
    (productMarkovChain P).dirichletEnergy (fun ω : ι → S ↦ ∏ i : ι, π i (ω i)) f =
      ((Fintype.card ι : ℝ)⁻¹) * ∑ i : ι, ∑ ω : ι → S, (∏ j : ι, π j (ω j)) *
        (P i).dirichletEnergy (π i) (fun s ↦ f (Function.update ω i s)) := by
  have hprod_P := isStochasticMatrix_productMarkovChain hP
  have h0 : Fintype.card ι ≠ 0 := Fintype.card_ne_zero
  have hprod_stat : IsStationaryMeasure (productMarkovChain P)
      (fun ω : ι → S ↦ ∏ i : ι, π i (ω i)) := by
    rw [isStationaryMeasure_iff]; ext τ; simp only [vecMul, dotProduct]
    have h1 : ∑ ω : ι → S, (∏ j : ι, π j (ω j)) * productMarkovChain P ω τ =
        ((Fintype.card ι : ℝ)⁻¹) * ∑ i : ι, ∑ s : S,
          (∏ j ∈ univ.erase i, π j (τ j)) * (π i s * P i s (τ i)) := by
      have h1a : (∑ ω : ι → S, (∏ j : ι, π j (ω j)) * productMarkovChain P ω τ) =
          (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ ω : ι → S, (∏ j : ι, π j (ω j)) *
            if (∀ j, j ≠ i → τ j = ω j) then P i (ω i) (τ i) else 0 := by
        simp only [productMarkovChain_apply, ite_eq_right_iff.mpr fun h ↦ absurd h h0]
        rw [show (∑ ω : ι → S, (∏ j : ι, π j (ω j)) * ((Fintype.card ι : ℝ)⁻¹ *
            ∑ i : ι, if (∀ j, j ≠ i → τ j = ω j) then P i (ω i) (τ i) else 0)) =
            ∑ ω : ι → S, ∑ i : ι, (Fintype.card ι : ℝ)⁻¹ * ((∏ j : ι, π j (ω j)) *
              if (∀ j, j ≠ i → τ j = ω j) then P i (ω i) (τ i) else 0) from
          Finset.sum_congr rfl fun ω _ ↦ by
            rw [mul_left_comm, Finset.mul_sum univ _ (∏ j, π j (ω j)),
              Finset.mul_sum univ _ (Fintype.card ι : ℝ)⁻¹]]
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum univ _ (Fintype.card ι : ℝ)⁻¹).symm
      rw [h1a]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [show ∀ ω : ι → S, (∏ j : ι, π j (ω j)) *
          (if (∀ j, j ≠ i → τ j = ω j) then P i (ω i) (τ i) else 0) =
          if (∀ j, j ≠ i → ω j = τ j) then (∏ j : ι, π j (ω j)) * P i (ω i) (τ i) else 0 from
        fun ω ↦ by
          by_cases h : ∀ j, j ≠ i → τ j = ω j
          · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h',
              ite_eq_left_iff.mpr fun h' ↦ absurd (fun j hj ↦ (h j hj).symm) h']
          · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h,
              ite_eq_right_iff.mpr fun h' ↦ absurd (fun j hj ↦ (h' j hj).symm) h, mul_zero],
        ← Finset.sum_filter]
      refine Finset.sum_nbij' (fun ω ↦ ω i) (fun s ↦ Function.update τ i s)
        (fun _ _ ↦ mem_univ _)
        (fun s _ ↦ mem_filter.mpr ⟨mem_univ _, fun j hj ↦ Function.update_of_ne hj s τ⟩)
        (fun ω hω ↦ by
          ext j; by_cases hj : j = i
          · subst hj; simp
          · simp [Function.update_of_ne hj, (mem_filter.mp hω).2 j hj])
        (fun s _ ↦ Function.update_self i s τ)
        (fun ω hω ↦ by
          rw [← Finset.mul_prod_erase univ (fun j ↦ π j (ω j)) (mem_univ i)]
          have hp : ∏ j ∈ univ.erase i, π j (ω j) = ∏ j ∈ univ.erase i, π j (τ j) :=
            Finset.prod_congr rfl fun j hj ↦ by
              rw [(mem_filter.mp hω).2 j (Finset.mem_erase.mp hj).1]
          rw [hp]; ring)
    rw [h1]
    have h2 : ∀ i : ι, ∑ s : S, (∏ j ∈ univ.erase i, π j (τ j)) * (π i s * P i s (τ i)) =
        ∏ j : ι, π j (τ j) := fun i ↦ by
      rw [← Finset.mul_sum]
      have hs := congrFun ((isStationaryMeasure_iff (P i) (π i)).mp (hstat i)) (τ i)
      simp only [vecMul, dotProduct] at hs
      rw [hs, ← Finset.mul_prod_erase univ (fun j ↦ π j (τ j)) (mem_univ i), mul_comm]
    simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr h0), one_mul]
  rw [dirichletEnergy_eq_half_sum_sq_sub hprod_P hprod_stat]
  have hlhs : ∑ ω : ι → S, ∑ τ : ι → S,
      (∏ j : ι, π j (ω j)) * productMarkovChain P ω τ * (f ω - f τ) ^ 2 =
      ((Fintype.card ι : ℝ)⁻¹) * ∑ i : ι, ∑ ω : ι → S, (∏ j : ι, π j (ω j)) *
        ∑ t : S, P i (ω i) t * (f ω - f (Function.update ω i t)) ^ 2 := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    simp_rw [sum_productMarkovChain_mul h0 P]
    rw [show (∑ x : ι → S, (∏ j, π j (x j)) * ((Fintype.card ι : ℝ)⁻¹ *
        ∑ i, ∑ s, P i (x i) s * (f x - f (Function.update x i s)) ^ 2)) =
        (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι → S, (∏ j, π j (x j)) *
          ∑ i, ∑ s, P i (x i) s * (f x - f (Function.update x i s)) ^ 2 by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring]
    congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  rw [hlhs, mul_left_comm]; congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  let e := piSplitAtEquiv (S := S) i
  have hsum_e : ∑ p : S × ({j : ι // j ≠ i} → S),
      (π i p.1 * ∏ j : {j : ι // j ≠ i}, π j.1 (p.2 j)) *
        ((1 / 2 : ℝ) * ∑ t : S, P i p.1 t * (f (e (p.1, p.2)) - f (e (t, p.2))) ^ 2) =
      ∑ ω : ι → S, (1 / 2 : ℝ) * ((∏ j : ι, π j (ω j)) *
        ∑ t : S, P i (ω i) t * (f ω - f (Function.update ω i t)) ^ 2) :=
    Fintype.sum_equiv e _ _ fun p ↦ by
      rw [prod_piSplitAtEquiv]; dsimp [e]
      have hupd : ∀ t : S, Function.update (piSplitAtEquiv i p) i t =
          piSplitAtEquiv i (t, p.2) := fun t ↦ by
        ext j; by_cases hj : j = i
        · subst hj; simp [piSplitAtEquiv]
        · simp [piSplitAtEquiv, hj]
      simp_rw [hupd]
      rw [show (piSplitAtEquiv i p) i = p.1 by simp [piSplitAtEquiv],
        show piSplitAtEquiv i (p.1, p.2) = piSplitAtEquiv i p by ext j; simp [piSplitAtEquiv]]
      ring
  rw [← hsum_e, Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_comm]
  have hrhs : ∑ ω : ι → S, (∏ j : ι, π j (ω j)) *
      (P i).dirichletEnergy (π i) (fun s ↦ f (Function.update ω i s)) =
      ∑ ω' : {j : ι // j ≠ i} → S, (∏ j : {j : ι // j ≠ i}, π j.1 (ω' j)) *
        ((1 / 2 : ℝ) * ∑ s : S, ∑ t : S, π i s * P i s t *
          (f (e (s, ω')) - f (e (t, ω'))) ^ 2) := by
    have hstep : ∀ p : S × ({j : ι // j ≠ i} → S),
        (π i p.1 * ∏ j : {j : ι // j ≠ i}, π j.1 (p.2 j)) *
          ((1 / 2 : ℝ) * ∑ s : S, ∑ t : S, π i s * P i s t *
            (f (e (s, p.2)) - f (e (t, p.2))) ^ 2) =
        (∏ j : ι, π j (e p j)) *
          (P i).dirichletEnergy (π i) (fun s ↦ f (Function.update (e p) i s)) := fun p ↦ by
      have hfun : (fun s : S ↦ f (Function.update (e p) i s)) =
          fun s : S ↦ f (e (s, p.2)) := by
        ext s; congr 1; dsimp [e]
        ext j; by_cases hj : j = i
        · subst hj; simp [piSplitAtEquiv]
        · simp [piSplitAtEquiv, hj]
      rw [hfun, prod_piSplitAtEquiv, dirichletEnergy_eq_half_sum_sq_sub (hP i) (hstat i)]
    rw [← Fintype.sum_equiv e _ _ hstep, Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω' _ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, (hπ i).sum_eq_one, one_mul]
  rw [hrhs]
  refine Finset.sum_congr rfl fun ω' _ ↦ ?_
  have hL : ∑ x : S, (π i x * ∏ j : {j : ι // j ≠ i}, π j.1 (ω' j)) *
      ((1 / 2 : ℝ) * ∑ t : S, P i x t * (f (e (x, ω')) - f (e (t, ω'))) ^ 2) =
      (∏ j : {j : ι // j ≠ i}, π j.1 (ω' j)) *
        ((1 / 2 : ℝ) * ∑ s : S, ∑ t : S, π i s * P i s t *
          (f (e (s, ω')) - f (e (t, ω'))) ^ 2) := by
    have hL1 : ∀ s : S, (π i s * ∏ j : {j : ι // j ≠ i}, π j.1 (ω' j)) *
        ((1 / 2 : ℝ) * ∑ t : S, P i s t * (f (e (s, ω')) - f (e (t, ω'))) ^ 2) =
        (∏ j : {j : ι // j ≠ i}, π j.1 (ω' j)) * ((1 / 2 : ℝ) *
          ∑ t : S, π i s * P i s t * (f (e (s, ω')) - f (e (t, ω'))) ^ 2) := fun s ↦ by
      rw [← mul_assoc]
      have hl : ((π i s * ∏ j : {j : ι // j ≠ i}, π j.1 (ω' j)) * (1 / 2 : ℝ)) *
          ∑ t : S, P i s t * (f (e (s, ω')) - f (e (t, ω'))) ^ 2 =
          ∑ t : S, ((π i s * ∏ j : {j : ι // j ≠ i}, π j.1 (ω' j)) * (1 / 2 : ℝ)) *
            (P i s t * (f (e (s, ω')) - f (e (t, ω'))) ^ 2) := Finset.mul_sum _ _ _
      have hr : (∏ j : {j : ι // j ≠ i}, π j.1 (ω' j)) * ((1 / 2 : ℝ) *
          ∑ t : S, π i s * P i s t * (f (e (s, ω')) - f (e (t, ω'))) ^ 2) =
          ∑ t : S, ((∏ j : {j : ι // j ≠ i}, π j.1 (ω' j)) * (1 / 2 : ℝ)) *
            (π i s * P i s t * (f (e (s, ω')) - f (e (t, ω'))) ^ 2) := by
        rw [← mul_assoc]
        exact Finset.mul_sum univ _ ((∏ j : {j : ι // j ≠ i}, π j.1 (ω' j)) * (1 / 2 : ℝ))
      rw [hl, hr]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [Finset.sum_congr rfl fun s _ ↦ hL1 s, ← Finset.mul_sum]
    congr 1
    exact (Finset.mul_sum univ _ (1 / 2 : ℝ)).symm
  exact hL

/-- **Discrete Log-Sobolev Tensorization**: if each coordinate kernel `P i` satisfies
`IsDiscreteLogSobolev (π i) α` on a nonempty finite index type `ι`, then `productMarkovChain P`
satisfies `IsDiscreteLogSobolev (fun ω ↦ ∏ i, π i (ω i)) (α / Fintype.card ι)`. -/
theorem isDiscreteLogSobolev_productMarkovChain {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype S] [DecidableEq S] [Nonempty ι] {P : ι → Matrix S S ℝ} {π : ι → S → ℝ} {α : ℝ}
    (hP : ∀ i, IsStochasticMatrix (P i)) (hrev : ∀ i, IsReversibleMeasure (P i) (π i))
    (hπ : ∀ i, IsProbDist (π i)) (hLSI : ∀ i, (P i).IsDiscreteLogSobolev (π i) α) :
    (productMarkovChain P).IsDiscreteLogSobolev
      (fun ω : ι → S ↦ ∏ i : ι, π i (ω i)) (α / Fintype.card ι) := by
  intro f
  have hprob := isProbDist_prod hπ
  have hstat : ∀ i, IsStationaryMeasure (P i) (π i) := fun i ↦ (hrev i).isStationaryMeasure (hP i)
  rcases le_or_gt α 0 with hα | hα
  · exact (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hα (Nat.cast_nonneg _))
      (discreteEntropy_nonneg hprob _)).trans
      (dirichletEnergy_nonneg (isStochasticMatrix_productMarkovChain hP)
        ((isReversibleMeasure_productMarkovChain hrev).isStationaryMeasure
          (isStochasticMatrix_productMarkovChain hP)) hprob.nonneg f)
  · have hent := ProbabilityTheory.discreteEntropy_piWeight_le_sum hπ (fun ω ↦ f ω ^ 2)
    rw [dirichletEnergy_productMarkovChain hP hstat hπ f, div_eq_inv_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    calc α * discreteEntropy (fun ω : ι → S ↦ ∏ i : ι, π i (ω i)) (fun ω ↦ f ω ^ 2)
        ≤ α * ∑ i : ι, ∑ ω : ι → S, (∏ j : ι, π j (ω j)) *
            discreteEntropy (π i) (fun s ↦ f (Function.update ω i s) ^ 2) :=
          mul_le_mul_of_nonneg_left hent hα.le
      _ = ∑ i : ι, ∑ ω : ι → S, (∏ j : ι, π j (ω j)) *
            (α * discreteEntropy (π i) (fun s ↦ f (Function.update ω i s) ^ 2)) := by
          simp_rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ i : ι, ∑ ω : ι → S, (∏ j : ι, π j (ω j)) *
            (P i).dirichletEnergy (π i) (fun s ↦ f (Function.update ω i s)) :=
          sum_le_sum fun i _ ↦ sum_le_sum fun ω _ ↦
            mul_le_mul_of_nonneg_left (hLSI i _) (hprob.nonneg ω)

/-- Symmetric flip matrix on `Bool`: swaps `false ↔ true` with probability `1`. -/
@[expose] def boolFlipMatrix : Matrix Bool Bool ℝ :=
  of fun a b ↦ if a = b then 0 else 1

lemma boolFlipMatrix_def : boolFlipMatrix = of fun a b : Bool ↦ if a = b then 0 else 1 := rfl

@[simp, grind =]
lemma boolFlipMatrix_apply (a b : Bool) : boolFlipMatrix a b = if a = b then 0 else 1 := rfl

lemma isStochasticMatrix_boolFlipMatrix : IsStochasticMatrix boolFlipMatrix :=
  ⟨fun a b ↦ by simp; split_ifs <;> norm_num, fun a ↦ by cases a <;> simp⟩

lemma isReversibleMeasure_boolFlipMatrix :
    IsReversibleMeasure boolFlipMatrix (fun _ : Bool ↦ (1 / 2 : ℝ)) := fun a b ↦ by
  cases a <;> cases b <;> norm_num

private lemma two_point_lsi_ratio {t : ℝ} (ht : 1 ≤ t) :
    t ^ 2 * Real.log (t ^ 2) - (t ^ 2 + 1) * Real.log ((t ^ 2 + 1) / 2) ≤ (t - 1) ^ 2 := by
  let ψ : ℝ → ℝ := fun u ↦ 1 - u - Real.log 2 + Real.log (1 + u ^ 2)
  have hψ_deriv (u : ℝ) : HasDerivAt ψ (-(u - 1) ^ 2 / (1 + u ^ 2)) u := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s - Real.log 2) (-1) u := by
      simpa using ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).sub_const (Real.log 2)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s ^ 2)) (2 * u / (1 + u ^ 2)) u := by
      have hp : 0 < 1 + u ^ 2 := by positivity
      simpa using (((hasDerivAt_pow 2 u).const_add 1).log hp.ne')
    exact (h1.add h2).congr_deriv (by
      have hp : 0 < 1 + u ^ 2 := by positivity
      field_simp [hp.ne']; ring)
  have hψ_anti : AntitoneOn ψ (Set.Ioc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
      (((continuousOn_const.sub continuousOn_id).sub continuousOn_const).add
        (ContinuousOn.log (continuousOn_const.add (continuousOn_id.pow 2)) fun u _ ↦ by positivity))
      (fun u _ ↦ (hψ_deriv u).differentiableAt.differentiableWithinAt)
      fun u _ ↦ by
        rw [(hψ_deriv u).deriv]
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hψ_nn {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) : 0 ≤ ψ u := by
    have h1 := hψ_anti ⟨hu0, hu1⟩ ⟨by norm_num, le_rfl⟩ hu1
    have hψ1 : ψ 1 = 0 := by dsimp [ψ]; norm_num
    linarith
  let φ : ℝ → ℝ := fun r ↦ (r - 1) ^ 2 - (r ^ 2 * Real.log (r ^ 2) -
    (r ^ 2 + 1) * Real.log ((r ^ 2 + 1) / 2))
  have hφ_deriv {r : ℝ} (hr : 0 < r) : HasDerivAt φ (2 * r * ψ (1 / r)) r := by
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr; have hr21 : 0 < (r ^ 2 + 1) / 2 := by positivity
    have hd1 : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) (2 * (r - 1)) r := by
      simpa using (((hasDerivAt_id r).sub_const 1).pow 2).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by simp)
    have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * Real.log (s ^ 2))
        (2 * r * Real.log (r ^ 2) + 2 * r) r := by
      have hl : HasDerivAt (fun s : ℝ ↦ Real.log (s ^ 2)) (2 * r / r ^ 2) r := by
        simpa using (hasDerivAt_pow 2 r).log hr2.ne'
      exact ((hasDerivAt_pow 2 r).mul hl).congr_deriv (by field_simp [hr.ne']; ring)
    have hd3 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 + 1) * Real.log ((s ^ 2 + 1) / 2))
        (2 * r * Real.log ((r ^ 2 + 1) / 2) + 2 * r) r := by
      have hl : HasDerivAt (fun s : ℝ ↦ Real.log ((s ^ 2 + 1) / 2))
          (2 * r / 2 / ((r ^ 2 + 1) / 2)) r := by
        simpa using (((hasDerivAt_pow 2 r).add_const 1).div_const 2).log hr21.ne'
      exact (((hasDerivAt_pow 2 r).add_const 1).mul hl).congr_deriv (by
        field_simp [hr21.ne']; ring)
    refine (hd1.sub (hd2.sub hd3)).congr_deriv ?_
    dsimp [ψ]
    rw [show 1 + (1 / r) ^ 2 = (r ^ 2 + 1) / r ^ 2 by field_simp [hr.ne'],
      Real.log_div (by positivity) hr2.ne', Real.log_div (by positivity) (by norm_num)]
    field_simp [hr.ne']; ring
  have hφ_mono : MonotoneOn φ (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
    · refine ((continuousOn_id.sub continuousOn_const).pow 2).sub
        (((continuousOn_id.pow 2).mul (ContinuousOn.log (continuousOn_id.pow 2)
          fun r hr ↦ pow_ne_zero 2 (by dsimp; linarith [Set.mem_Ici.mp hr]))).sub
          (((continuousOn_id.pow 2).add continuousOn_const).mul
            (ContinuousOn.log (((continuousOn_id.pow 2).add continuousOn_const).div_const 2)
              fun r _ ↦ by positivity)))
    · intro r hr; rw [interior_Ici] at hr
      exact (hφ_deriv (by linarith [Set.mem_Ioi.mp hr])).differentiableAt.differentiableWithinAt
    · intro r hr; rw [interior_Ici] at hr; have hr1 : 1 < r := Set.mem_Ioi.mp hr
      rw [(hφ_deriv (by linarith)).deriv]
      exact mul_nonneg (by positivity) (hψ_nn (one_div_pos.mpr (by linarith))
        (div_le_one_of_le₀ hr1.le (by positivity)))
  have h0 := hφ_mono (le_rfl : (1 : ℝ) ∈ Set.Ici 1) ht ht
  have hφ1 : φ 1 = 0 := by dsimp [φ]; norm_num
  linarith

private lemma scalar_two_point_lsi {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * Real.log x + y * Real.log y - (x + y) * Real.log ((x + y) / 2) ≤ (√x - √y) ^ 2 := by
  wlog hyx : y ≤ x generalizing x y
  · have h := this hy hx (le_of_not_ge hyx)
    rw [add_comm y x] at h
    linarith [h, show (√y - √x) ^ 2 = (√x - √y) ^ 2 by ring]
  rcases eq_or_lt_of_le hy with rfl | hypos
  · rcases eq_or_lt_of_le hx with rfl | hxpos
    · simp
    · have hlog2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [Real.sqrt_zero, sub_zero, Real.sq_sqrt hx, add_zero, zero_mul, add_zero,
        Real.log_div hxpos.ne' (by norm_num), mul_sub, sub_sub_cancel]
      exact mul_le_of_le_one_right hx hlog2
  · have hxpos : 0 < x := hypos.trans_le hyx
    set t : ℝ := √x / √y
    have ht : 1 ≤ t := (one_le_div (Real.sqrt_pos.mpr hypos)).mpr (Real.sqrt_le_sqrt hyx)
    have hxy : x = y * t ^ 2 := by
      rw [show t ^ 2 = x / y by rw [div_pow, Real.sq_sqrt hx, Real.sq_sqrt hypos.le]]
      field_simp [hypos.ne']
    have hsq : (√x - √y) ^ 2 = y * (t - 1) ^ 2 := by
      rw [show √x = t * √y by dsimp [t]; field_simp [(Real.sqrt_pos.mpr hypos).ne'],
        show (t * √y - √y) ^ 2 = (√y) ^ 2 * (t - 1) ^ 2 by ring, Real.sq_sqrt hypos.le]
    have hmul := mul_le_mul_of_nonneg_left (two_point_lsi_ratio ht) hypos.le
    rw [← hsq] at hmul
    refine le_trans ?_ hmul
    rw [hxy, Real.log_mul hypos.ne' (pow_ne_zero 2 (by positivity)),
      show (y * t ^ 2 + y) / 2 = y * ((t ^ 2 + 1) / 2) by ring,
      Real.log_mul hypos.ne' (by positivity)]
    ring_nf; linarith

/-- `boolFlipMatrix` satisfies the discrete Log-Sobolev inequality with constant `1`
with respect to the uniform distribution on `Bool`. -/
theorem isDiscreteLogSobolev_boolFlipMatrix :
    boolFlipMatrix.IsDiscreteLogSobolev (fun _ : Bool ↦ (1 / 2 : ℝ)) 1 := by
  intro f; rw [one_mul]
  have hstat := isReversibleMeasure_boolFlipMatrix.isStationaryMeasure
    isStochasticMatrix_boolFlipMatrix
  rw [dirichletEnergy_eq_half_sum_sq_sub isStochasticMatrix_boolFlipMatrix hstat]
  have hdir : (1 / 2 : ℝ) * ∑ a : Bool, ∑ b : Bool,
      (1 / 2 : ℝ) * boolFlipMatrix a b * (f a - f b) ^ 2 =
        (1 / 2 : ℝ) * (f false - f true) ^ 2 := by
    simp; ring
  rw [hdir]
  by_cases hm : 0 < ∑ y : Bool, (1 / 2 : ℝ) * f y ^ 2
  · rw [discreteEntropy_eq_sum_sub (fun _ ↦ sq_nonneg _) hm, Fintype.sum_bool, Fintype.sum_bool]
    have hs := scalar_two_point_lsi (sq_nonneg (f false)) (sq_nonneg (f true))
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs] at hs
    have habs : (|f false| - |f true|) ^ 2 ≤ (f false - f true) ^ 2 := by
      have h1 := abs_abs_sub_abs_le (f false) (f true)
      nlinarith [sq_abs (|f false| - |f true|), sq_abs (f false - f true),
        abs_nonneg (|f false| - |f true|)]
    have h1 := mul_le_mul_of_nonneg_left (hs.trans habs) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [show (1 / 2 : ℝ) * (f false ^ 2 * Real.log (f false ^ 2) +
        f true ^ 2 * Real.log (f true ^ 2) -
        (f false ^ 2 + f true ^ 2) * Real.log ((f false ^ 2 + f true ^ 2) / 2)) =
      (1 / 2 * f true ^ 2 * Real.log (f true ^ 2) + 1 / 2 * f false ^ 2 * Real.log (f false ^ 2)) -
        (1 / 2 * f true ^ 2 + 1 / 2 * f false ^ 2) *
          Real.log (1 / 2 * f true ^ 2 + 1 / 2 * f false ^ 2) by ring_nf] at h1
    exact h1
  · rw [discreteEntropy_eq_zero_of_neg fun h ↦ hm h.2]; positivity

/-- Simple random walk transition matrix on the `n`-dimensional hypercube `Fin n → Bool`. -/
@[expose] noncomputable def hypercubeWalkMatrix (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  productMarkovChain (fun _ : Fin n ↦ boolFlipMatrix)

lemma hypercubeWalkMatrix_def (n : ℕ) :
    hypercubeWalkMatrix n = productMarkovChain (fun _ : Fin n ↦ boolFlipMatrix) := rfl

lemma isStochasticMatrix_hypercubeWalkMatrix (n : ℕ) :
    IsStochasticMatrix (hypercubeWalkMatrix n) :=
  isStochasticMatrix_productMarkovChain fun _ ↦ isStochasticMatrix_boolFlipMatrix

lemma isReversibleMeasure_hypercubeWalkMatrix (n : ℕ) :
    IsReversibleMeasure (hypercubeWalkMatrix n) (fun _ : Fin n → Bool ↦ (1 / 2 : ℝ) ^ n) := by
  have heq : (fun ω : Fin n → Bool ↦ ∏ _ : Fin n, (1 / 2 : ℝ)) =
      fun _ ↦ (1 / 2 : ℝ) ^ n := by ext; simp
  exact heq ▸ isReversibleMeasure_productMarkovChain
    (π := fun _ : Fin n ↦ fun _ : Bool ↦ (1 / 2 : ℝ)) fun _ ↦ isReversibleMeasure_boolFlipMatrix

theorem isDiscreteLogSobolev_hypercubeWalkMatrix {n : ℕ} (hn : 1 ≤ n) :
    (hypercubeWalkMatrix n).IsDiscreteLogSobolev
      (fun _ : Fin n → Bool ↦ (1 / 2 : ℝ) ^ n) (1 / n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have heq : (fun ω : Fin n → Bool ↦ ∏ _ : Fin n, (1 / 2 : ℝ)) =
      fun _ ↦ (1 / 2 : ℝ) ^ n := by ext; simp
  simpa [hypercubeWalkMatrix, Fintype.card_fin, heq] using isDiscreteLogSobolev_productMarkovChain
    (fun _ : Fin n ↦ isStochasticMatrix_boolFlipMatrix)
    (fun _ : Fin n ↦ isReversibleMeasure_boolFlipMatrix)
    (fun _ : Fin n ↦ (⟨fun _ ↦ by norm_num, by simp⟩ :
      IsProbDist (fun _ : Bool ↦ (1 / 2 : ℝ))))
    (fun _ : Fin n ↦ isDiscreteLogSobolev_boolFlipMatrix)

/-- **Hypercube $O(n \log n)$ Continuous-Time Mixing Bound**: for `1 ≤ n` and `0 < ε`, the
continuous-time hypercube walk `(hypercubeWalkMatrix n - 1)` mixes to the uniform distribution in
time at most `n * ((1 / 4) * Real.log n + (1 / 2) * max 0 (1 + Real.log (1 / (2 * ε))))`. -/
theorem ctmcMixingTime_hypercubeWalkMatrix_le {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (hypercubeWalkMatrix n - 1).ctmcMixingTime (fun _ : Fin n → Bool ↦ (1 / 2 : ℝ) ^ n) ε ≤
      (n : ℝ) * ((1 / 4 : ℝ) * Real.log n +
        (1 / 2 : ℝ) * max 0 (1 + Real.log (1 / (2 * ε)))) := by
  let πu : (Fin n → Bool) → ℝ := fun _ ↦ (1 / 2 : ℝ) ^ n
  have hprob : IsProbDist πu := ⟨fun _ ↦ by positivity, by simp [πu]⟩
  have hπ_pos (ω : Fin n → Bool) : 0 < πu ω := by dsimp [πu]; positivity
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (Fin n → Bool) := ⟨⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ by
    have := congrFun h ⟨0, hn⟩; cases this⟩⟩
  have hP := isStochasticMatrix_hypercubeWalkMatrix n
  have hrev := isReversibleMeasure_hypercubeWalkMatrix n
  have hLSI := isDiscreteLogSobolev_hypercubeWalkMatrix hn
  have hdsc := ctmcMixingTime_sub_one_le_log_log hP hrev hprob hπ_pos
    (by positivity : (0 : ℝ) < 1 / n) hLSI hε
  have hgap : (2 : ℝ) / n ≤ (hypercubeWalkMatrix n).spectralGap := by
    simpa [div_eq_mul_inv] using
      two_mul_le_spectralGap_of_isDiscreteLogSobolev hP hrev hprob hπ_pos hLSI
  have hinf : univ.inf' univ_nonempty πu = (1 / 2 : ℝ) ^ n :=
    Finset.inf'_const univ_nonempty ((1 / 2 : ℝ) ^ n)
  have hlog1 : max 0 ((1 / (4 * (1 / (n : ℝ)))) *
      Real.log (Real.log (1 / (univ.inf' univ_nonempty πu)))) ≤
      (n : ℝ) * ((1 / 4) * Real.log n) := by
    rw [hinf, show 1 / (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ n by simp, Real.log_pow,
      show 1 / (4 * (1 / (n : ℝ))) = (n : ℝ) * (1 / 4) by field_simp]
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine max_le (mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (by norm_num)
      (Real.log_nonneg (by exact_mod_cast hn)))) ?_
    have hle : Real.log ((n : ℝ) * Real.log 2) ≤ Real.log n :=
      Real.log_le_log (mul_pos (by positivity) (Real.log_pos (by norm_num)))
        (mul_le_of_le_one_right (Nat.cast_nonneg n) hlog2)
    calc (n : ℝ) * (1 / 4) * Real.log (↑n * Real.log 2)
        ≤ (n : ℝ) * (1 / 4) * Real.log n :=
          mul_le_mul_of_nonneg_left hle (mul_nonneg (Nat.cast_nonneg n) (by norm_num))
      _ = (n : ℝ) * ((1 / 4) * Real.log n) := by ring
  have hgap_inv : 1 / (hypercubeWalkMatrix n).spectralGap ≤ (n : ℝ) * (1 / 2) := by
    simpa [one_div_div, div_eq_mul_inv, mul_comm] using
      one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2 / n) hgap
  have hterm2 : (1 / (hypercubeWalkMatrix n).spectralGap) * max 0 (1 + Real.log (1 / (2 * ε))) ≤
      (n : ℝ) * ((1 / 2 : ℝ) * max 0 (1 + Real.log (1 / (2 * ε)))) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hgap_inv (le_max_left _ _)
  linarith

end Matrix

end ProductLogSobolev

/-! ### 5. Discrete Bakry–Émery `Γ_2` Criterion, Witnesses, and Mixing Counterexamples -/

section BakryEmeryAndWitnesses

namespace ProbabilityTheory

namespace Kernel

/-- A Markov transition kernel `κ` satisfies the **discrete Bakry–Émery curvature condition**
`CD(ρ, ∞)` (`IsDiscreteBakryEmery κ ρ`) if `ρ * Γ_κ(f, f)(x) ≤ Γ_{2,κ}(f, f)(x)` pointwise for
every bounded measurable observable `f : E → ℝ` and every state `x : E`. -/
@[expose] def IsDiscreteBakryEmery {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) (ρ : ℝ) : Prop :=
  ∀ (f : E → ℝ), IsBoundedMeasurable f → ∀ (x : E),
    ρ * markovCarreDuChamp κ f f x ≤ markovCarreDuChampIter κ f f x

/-- Definitional equality for `ProbabilityTheory.Kernel.IsDiscreteBakryEmery`. -/
lemma isDiscreteBakryEmery_def {E : Type*} [MeasurableSpace E] (κ : Kernel E E) (ρ : ℝ) :
    κ.IsDiscreteBakryEmery ρ =
      ∀ (f : E → ℝ), IsBoundedMeasurable f → ∀ (x : E),
        ρ * markovCarreDuChamp κ f f x ≤ markovCarreDuChampIter κ f f x :=
  rfl

/-- Characterization of `ProbabilityTheory.Kernel.IsDiscreteBakryEmery`. -/
lemma isDiscreteBakryEmery_iff {E : Type*} [MeasurableSpace E] (κ : Kernel E E) (ρ : ℝ) :
    κ.IsDiscreteBakryEmery ρ ↔
      ∀ (f : E → ℝ), IsBoundedMeasurable f → ∀ (x : E),
        ρ * markovCarreDuChamp κ f f x ≤ markovCarreDuChampIter κ f f x :=
  Iff.rfl

/-- Monotonicity of `IsDiscreteBakryEmery` in the curvature parameter `ρ`. -/
lemma IsDiscreteBakryEmery.mono {E : Type*} [MeasurableSpace E] {κ : Kernel E E}
    [IsMarkovKernel κ] {ρ₁ ρ₂ : ℝ} (h : κ.IsDiscreteBakryEmery ρ₂) (hle : ρ₁ ≤ ρ₂) :
    κ.IsDiscreteBakryEmery ρ₁ :=
  fun f hf x ↦ (mul_le_mul_of_nonneg_right hle
    (markovCarreDuChamp_self_nonneg κ hf.integrable_finite
      (hf.pow 2).integrable_finite)).trans (h f hf x)

/-- Curvature `0` holds whenever the iterated carré du champ `Γ_{2,κ}(f, f)` is pointwise
nonnegative on bounded measurable observables. -/
lemma isDiscreteBakryEmery_zero {E : Type*} [MeasurableSpace E] (κ : Kernel E E)
    (hnn : ∀ (f : E → ℝ), IsBoundedMeasurable f → ∀ (x : E),
      0 ≤ markovCarreDuChampIter κ f f x) :
    κ.IsDiscreteBakryEmery 0 := fun f hf x ↦ by
  rw [zero_mul]
  exact hnn f hf x

/-- **Bakry–Émery Spectral Gap Bound**: on a nontrivial finite state space `S`, if a reversible
Markov kernel `κ` with strictly positive stationary probability measure `π` satisfies
`IsDiscreteBakryEmery κ ρ` and `0 < κ.spectralGap π`, then `ρ ≤ κ.spectralGap π`. -/
theorem IsReversible.le_spectralGap_of_isDiscreteBakryEmery
    {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Nontrivial S] {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ_pos : ∀ x, 0 < π.real {x}) (hrev : κ.IsReversible π)
    {ρ : ℝ} (hBE : κ.IsDiscreteBakryEmery ρ) (hgap : 0 < κ.spectralGap π) :
    ρ ≤ κ.spectralGap π := by
  classical
  let P := κ.toRealMatrix
  let p : S → ℝ := fun x ↦ π.real {x}
  have hP : IsStochasticMatrix P := κ.isStochasticMatrix_toRealMatrix
  have hp_prob : IsProbDist p := isProbDist_measureReal_singleton π
  have hrevM : IsReversibleMeasure P p :=
    (Kernel.isReversible_iff_isReversibleMeasure_toRealMatrix κ π).mp hrev
  obtain ⟨j₀, _, hj₀⟩ := exists_mem_eq_sup' (Matrix.meanZeroFin_nonempty hp_prob)
    (Matrix.meanZeroEigenvalues hP hrevM hπ_pos)
  set u : EuclideanSpace ℝ S :=
    (Matrix.meanZeroEigenvectorBasis hP hrevM hπ_pos j₀ : EuclideanSpace ℝ S)
  let f : S → ℝ := fun x ↦ u x / √(p x)
  have hmul (x : S) : √(p x) * f x = u x :=
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hπ_pos x)).ne'
  have hlp : (WithLp.toLp 2 (fun x ↦ √(p x) * f x) : EuclideanSpace ℝ S) = u := by
    ext x; exact hmul x
  have hnorm : l2Inner p f f = 1 := by
    rw [Matrix.l2Inner_eq_inner_mul_sqrt hp_prob.nonneg f f, hlp, real_inner_self_eq_norm_sq,
      show ‖u‖ = 1 from
        (Matrix.meanZeroEigenvectorBasis hP hrevM hπ_pos).orthonormal.norm_eq_one j₀, one_pow]
  have heig : P *ᵥ f = P.secondEigenvalue • f := by
    rw [Matrix.secondEigenvalue_eq_sup'_meanZeroEigenvalues hP hrevM hp_prob hπ_pos, hj₀,
      Matrix.mulVec_eq_smul_iff_symmetrizedMarkov hπ_pos, funext hmul]
    exact Matrix.mulVec_meanZeroEigenvectorBasis hP hrevM hπ_pos j₀
  set γ : ℝ := κ.spectralGap π
  have hγ_eq : γ = 1 - P.secondEigenvalue := by
    rw [show γ = κ.spectralGap π from rfl,
      Kernel.spectralGap_eq_toRealMatrix_spectralGap κ π hrev hπ_pos, Matrix.spectralGap_def]
  have hLf : markovDiffGenerator κ f = (-γ) • f := by
    ext x
    have hstep : markovStepOp κ f x = (P *ᵥ f) x :=
      congrFun (Kernel.markovStepOp_eq_toRealMatrix_mulVec κ f) x
    rw [markovDiffGenerator_apply, hstep, heig, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, hγ_eq]
    ring
  have hint_zero : ∀ g : S → ℝ, ∫ x, markovDiffGenerator κ g x ∂π = 0 := fun g ↦ by
    have hsub : (fun x ↦ markovDiffGenerator κ g x) =
        fun x ↦ markovStepOp κ g x - g x := rfl
    rw [hsub, integral_sub Integrable.of_finite Integrable.of_finite,
      ← Kernel.stationaryMean_eq_integral π (markovStepOp κ g),
      ← Kernel.stationaryMean_eq_integral π g,
      hrev.invariant.stationaryMean_markovStepOp g, sub_self]
  have hΓ_int : ∫ x, markovCarreDuChamp κ f f x ∂π = γ := by
    have hpt : (fun x ↦ markovCarreDuChamp κ f f x) =
        fun x ↦ (1 / 2 : ℝ) * markovDiffGenerator κ (f ^ 2) x + γ * (f x * f x) := by
      ext x
      rw [markovCarreDuChamp_self_eq, hLf, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hpt, integral_add Integrable.of_finite Integrable.of_finite,
      integral_const_mul, hint_zero (f ^ 2), mul_zero, zero_add, integral_const_mul,
      ← Kernel.stationaryMean_eq_integral π (fun x ↦ f x * f x), Kernel.stationaryMean_def]
    have hinner : ∑ x : S, π.real {x} * (f x * f x) = 1 := by
      simpa [l2Inner_def, p] using hnorm
    rw [hinner, mul_one]
  have hΓ2_int : ∫ x, markovCarreDuChampIter κ f f x ∂π = γ * γ := by
    have hpt : (fun x ↦ markovCarreDuChampIter κ f f x) =
        fun x ↦ (1 / 2 : ℝ) * markovDiffGenerator κ (markovCarreDuChamp κ f f) x +
          γ * markovCarreDuChamp κ f f x := by
      ext x
      rw [markovCarreDuChampIter_self_eq, hLf, markovCarreDuChamp_smul_right]
      ring
    rw [hpt, integral_add Integrable.of_finite Integrable.of_finite,
      integral_const_mul, hint_zero (markovCarreDuChamp κ f f), mul_zero, zero_add,
      integral_const_mul, hΓ_int]
  have hineq : ρ * γ ≤ γ * γ := by
    have hm := integral_mono (Integrable.of_finite : Integrable (fun x ↦
      ρ * markovCarreDuChamp κ f f x) π) Integrable.of_finite
      (hBE f (isBoundedMeasurable_of_discrete f))
    rwa [integral_const_mul, hΓ_int, hΓ2_int] at hm
  exact le_of_mul_le_mul_right hineq hgap

end Kernel

/-- For `p ∈ [0, 1]`, `boolFlipKernel p` satisfies the discrete Bakry–Émery curvature condition
`IsDiscreteBakryEmery (boolFlipKernel p) (2 * p)`. -/
theorem isDiscreteBakryEmery_boolFlipKernel {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (boolFlipKernel p).IsDiscreteBakryEmery (2 * p) := fun f _ b ↦ by
  rw [markovCarreDuChampIter_boolFlipKernel_eq hp0 hp1 f b]

/-- **Bakry–Émery Spectral Gap Witness & Sharpness**: on `Bool` with uniform probability measure
`μ`, `boolFlipKernel (1 / 2)` attains positive Bakry–Émery curvature `ρ = 1 = spectralGap` (strictly
sharp for `ρ > 1`), while `Kernel.id` witnesses `spectralGap = 0`. -/
theorem exists_bakryEmery_spectralGap_witness :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (κ₁ κ₀ : Kernel Bool Bool) (_ : IsMarkovKernel κ₁) (_ : IsMarkovKernel κ₀),
      κ₁.IsReversible μ ∧ κ₁.IsDiscreteBakryEmery 1 ∧ κ₁.spectralGap μ = 1 ∧
        (∀ ρ : ℝ, 1 < ρ → ¬ κ₁.IsDiscreteBakryEmery ρ) ∧
        κ₀.IsReversible μ ∧ κ₀.IsDiscreteBakryEmery 0 ∧ κ₀.spectralGap μ = 0 := by
  have hp : IsProbDist (fun _ : Bool ↦ (1 / 2 : ℝ)) :=
    ⟨fun _ ↦ by norm_num, by simp⟩
  let μ : Measure Bool := hp.toPMF.toMeasure
  let κ₁ : Kernel Bool Bool := boolFlipKernel (1 / 2)
  let κ₀ : Kernel Bool Bool := Kernel.id
  have hκ₁ : IsMarkovKernel κ₁ := isMarkovKernel_boolFlipKernel (by norm_num) (by norm_num)
  have hκ₀ : IsMarkovKernel κ₀ := inferInstance
  have hμ_real (b : Bool) : μ.real {b} = 1 / 2 := by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (by norm_num)]
  have hμ_pos : ∀ b : Bool, 0 < μ.real {b} := fun b ↦ by
    rw [hμ_real b]; norm_num
  have hκ₁_mat : ∀ a b : Bool, κ₁.toRealMatrix a b = 1 / 2 := fun a b ↦ by
    rw [Kernel.toRealMatrix_apply, measureReal_def, boolFlipKernel_apply, add_apply,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    cases a <;> cases b <;> simp <;> norm_num
  have hrev₁ : κ₁.IsReversible μ := by
    rw [Kernel.isReversible_iff_isReversibleMeasure_toRealMatrix]
    intro a b
    simp only [hμ_real, hκ₁_mat]
  have hBE₁ : κ₁.IsDiscreteBakryEmery 1 := by
    have h := isDiscreteBakryEmery_boolFlipKernel (p := 1 / 2) (by norm_num) (by norm_num)
    rwa [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at h
  have hgap₁ : κ₁.spectralGap μ = 1 := by
    rw [Kernel.spectralGap_eq_toRealMatrix_spectralGap κ₁ μ hrev₁ hμ_pos,
      Matrix.spectralGap_two_state κ₁.isStochasticMatrix_toRealMatrix Fintype.card_bool
        Bool.false_ne_true, hκ₁_mat, hκ₁_mat]
    norm_num
  have hsharp₁ : ∀ ρ : ℝ, 1 < ρ → ¬ κ₁.IsDiscreteBakryEmery ρ := by
    intro ρ hρ hBE
    let f : Bool → ℝ := fun b ↦ if b then 1 else 0
    have hpos : 0 < markovCarreDuChamp κ₁ f f false := markovCarreDuChamp_boolFlipKernel_pos
    have hineq := hBE f (isBoundedMeasurable_of_bool f) false
    rw [markovCarreDuChampIter_boolFlipKernel_eq (by norm_num) (by norm_num) f false] at hineq
    have hlt : 1 * markovCarreDuChamp κ₁ f f false < ρ * markovCarreDuChamp κ₁ f f false :=
      mul_lt_mul_of_pos_right hρ hpos
    linarith
  have hrev₀ : κ₀.IsReversible μ := by
    rw [Kernel.isReversible_iff_isReversibleMeasure_toRealMatrix]
    intro a b
    simp only [hμ_real, show κ₀ = Kernel.id from rfl, Kernel.toRealMatrix_id,
      Matrix.one_apply, eq_comm]
  have hBE₀ : κ₀.IsDiscreteBakryEmery 0 := Kernel.isDiscreteBakryEmery_zero κ₀ fun f _ b ↦ by
    have hΓ : markovCarreDuChamp κ₀ f f = 0 := by
      ext x
      rw [markovCarreDuChamp_self_eq,
        markovDiffGenerator_id (f ^ 2) x Measurable.of_discrete,
        markovDiffGenerator_id f x Measurable.of_discrete]
      simp
    have hLf : markovDiffGenerator κ₀ f = 0 :=
      funext fun x ↦ markovDiffGenerator_id f x Measurable.of_discrete
    rw [markovCarreDuChampIter_self_eq, hΓ, hLf, markovDiffGenerator_zero,
      markovCarreDuChamp_zero_right]
    norm_num
  have hgap₀ : κ₀.spectralGap μ = 0 := by
    rw [Kernel.spectralGap_eq_toRealMatrix_spectralGap κ₀ μ hrev₀ hμ_pos,
      Matrix.spectralGap_two_state κ₀.isStochasticMatrix_toRealMatrix Fintype.card_bool
        Bool.false_ne_true, show κ₀ = Kernel.id from rfl, Kernel.toRealMatrix_id,
      Matrix.one_apply, Matrix.one_apply]
    norm_num
  exact ⟨μ, inferInstance, κ₁, κ₀, hκ₁, hκ₀, hrev₁, hBE₁, hgap₁, hsharp₁, hrev₀, hBE₀, hgap₀⟩

private lemma swapMatrixFinTwo_pow_apply (k : ℕ) (i j : Fin 2) :
    (swapMatrixFinTwo ^ k) i j = if k % 2 = 0 then (if i = j then 1 else 0)
      else (if i ≠ j then 1 else 0) := by
  induction k generalizing i j with
  | zero => simp [Matrix.one_apply]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
      fin_cases i <;> fin_cases j <;> simp [ih, swapMatrixFinTwo_apply, hm] <;> omega

private lemma maxTvDist_swapMatrixFinTwo_eq (k : ℕ) :
    swapMatrixFinTwo.maxTvDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) k = 1 / 2 := by
  rw [Matrix.maxTvDist_eq_sup']
  have hrow : ∀ x : Fin 2, tvDistVec ((swapMatrixFinTwo ^ k) x) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) =
      1 / 2 := fun x ↦ by
    rw [tvDistVec_apply, Fin.sum_univ_two]
    fin_cases x <;> simp only [swapMatrixFinTwo_pow_apply] <;> split_ifs <;> norm_num
  simp_rw [hrow]
  exact Finset.sup'_const univ_nonempty _

/-- **Periodic Two-Cycle Non-Cut-Off Witness**: the periodic two-state swap matrix
`swapMatrixFinTwo` has constant total-variation distance `1 / 2` to uniform at every step `k`
and therefore fails total-variation cut-off at every scale `t : ℕ → ℝ`. -/
theorem not_hasCutoff_swapMatrixFinTwo :
    ∀ t : ℕ → ℝ,
      ¬ HasCutoff (fun _ k ↦ swapMatrixFinTwo.maxTvDist (fun _ : Fin 2 ↦ 1 / 2) k) t := by
  intro t hc
  have ht := hc.tendsto_upper (ε := 1 / 2) (by norm_num) (by norm_num)
  simp_rw [maxTvDist_swapMatrixFinTwo_eq] at ht
  have h0 : (1 / 2 : ℝ) = 0 := tendsto_const_nhds_iff.mp ht
  norm_num at h0

/-- **Spectral-Gap vs. Log-Sobolev Exponential Separation**: on `Bool`, the rank-one skewed
reversible chain `P n x y = π n y` with `π n = (1 - 2^{-(n+2)}, 2^{-(n+2)})` maintains
`spectralGap = 1` for all `n` while
`discreteLogSobolevConst ≤ (1 - π n true) / log (1 / π n true) → 0`. -/
theorem exists_spectralGap_logSobolev_separation :
    ∃ (P : ℕ → Matrix Bool Bool ℝ) (π : ℕ → Bool → ℝ),
      (∀ n, IsStochasticMatrix (P n)) ∧
      (∀ n, IsReversibleMeasure (P n) (π n)) ∧
      (∀ n, IsProbDist (π n)) ∧
      (∀ n, 1 ≤ (P n).spectralGap) ∧
      (∀ n, (P n).discreteLogSobolevConst (π n) ≤
        (1 - π n true) / Real.log (1 / π n true)) ∧
      Tendsto (fun n ↦ π n true) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (P n).discreteLogSobolevConst (π n)) atTop (𝓝 0) := by
  let p : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 2)
  let π : ℕ → Bool → ℝ := fun n b ↦ if b then p n else 1 - p n
  let P : ℕ → Matrix Bool Bool ℝ := fun n ↦ Matrix.of fun _ y ↦ π n y
  have hp_pos : ∀ n, 0 < p n := fun n ↦ by dsimp [p]; positivity
  have hp_le : ∀ n, p n ≤ 1 / 4 := fun n ↦ by
    dsimp [p]
    calc (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  have hπ : ∀ n, IsProbDist (π n) := fun n ↦ ⟨fun b ↦ by
    cases b <;> simp only [π, ↓reduceIte, Bool.false_eq_true]
    · linarith [hp_le n]
    · exact (hp_pos n).le,
    by simp [π]⟩
  have hP : ∀ n, IsStochasticMatrix (P n) := fun n ↦
    ⟨fun _ y ↦ (hπ n).nonneg y, fun _ ↦ (hπ n).sum_eq_one⟩
  have hrev : ∀ n, IsReversibleMeasure (P n) (π n) := fun n x y ↦ by
    simp only [P, Matrix.of_apply]; ring
  have hgap : ∀ n, 1 ≤ (P n).spectralGap := fun n ↦ by
    rw [Matrix.spectralGap_two_state (hP n) Fintype.card_bool Bool.false_ne_true]
    simp only [P, Matrix.of_apply, π, ↓reduceIte, Bool.false_eq_true]
    linarith
  have hlog_pos : ∀ n, 0 < Real.log (1 / π n true) := fun n ↦ by
    have hgt : 1 < 1 / π n true := by
      simp only [π, ↓reduceIte]
      exact (one_lt_div (hp_pos n)).mpr (by linarith [hp_le n])
    exact Real.log_pos hgt
  have hlsi_le : ∀ n, (P n).discreteLogSobolevConst (π n) ≤
      (1 - π n true) / Real.log (1 / π n true) := fun n ↦ by
    classical
    let f : Bool → ℝ := fun b ↦ if b then 1 else 0
    have hm : ∑ y : Bool, π n y * f y ^ 2 = p n := by
      simp [π, f]
    have hent : Matrix.discreteEntropy (π n) (fun b ↦ f b ^ 2) =
        p n * Real.log (1 / p n) := by
      rw [Matrix.discreteEntropy_eq_sum (fun _ ↦ sq_nonneg _) (hm ▸ hp_pos n),
        hm, Fintype.sum_bool]
      simp [π, f, one_div]
    have hent_pos : 0 < Matrix.discreteEntropy (π n) (fun b ↦ f b ^ 2) := by
      rw [hent]
      exact mul_pos (hp_pos n) (by simpa [π] using hlog_pos n)
    have hdir : (P n).dirichletEnergy (π n) f = p n * (1 - p n) := by
      rw [Matrix.dirichletEnergy_eq_half_sum_sq_sub (hP n)
        ((hrev n).isStationaryMeasure (hP n))]
      simp only [Fintype.sum_bool, P, Matrix.of_apply, π, f, ↓reduceIte, Bool.false_eq_true]
      ring
    have hbdd : BddBelow ((fun g : Bool → ℝ ↦ (P n).dirichletEnergy (π n) g /
        Matrix.discreteEntropy (π n) (fun b ↦ g b ^ 2)) ''
        {g : Bool → ℝ | 0 < Matrix.discreteEntropy (π n) (fun b ↦ g b ^ 2)}) :=
      ⟨0, fun _ ⟨g, hg, h⟩ ↦ h ▸ div_nonneg (Matrix.dirichletEnergy_nonneg (hP n)
        ((hrev n).isStationaryMeasure (hP n)) (hπ n).nonneg g) hg.le⟩
    rw [Matrix.discreteLogSobolevConst_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨f, hent_pos⟩ h]
    calc sInf ((fun g : Bool → ℝ ↦ (P n).dirichletEnergy (π n) g /
            Matrix.discreteEntropy (π n) (fun b ↦ g b ^ 2)) ''
            {g : Bool → ℝ | 0 < Matrix.discreteEntropy (π n) (fun b ↦ g b ^ 2)})
        ≤ (P n).dirichletEnergy (π n) f /
            Matrix.discreteEntropy (π n) (fun b ↦ f b ^ 2) :=
          csInf_le hbdd ⟨f, hent_pos, rfl⟩
      _ = (p n * (1 - p n)) / (p n * Real.log (1 / p n)) := by rw [hdir, hent]
      _ = (1 - π n true) / Real.log (1 / π n true) := by
          rw [mul_div_mul_left _ _ (hp_pos n).ne']
          simp [π]
  have htend_p : Tendsto (fun n ↦ π n true) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h2 : (fun n ↦ π n true) = fun n ↦ (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ 2 :=
      funext fun n ↦ by simp only [π, p, ↓reduceIte, pow_add]
    rw [h2, ← zero_mul ((1 / 2 : ℝ) ^ 2)]
    exact h1.mul_const ((1 / 2 : ℝ) ^ 2)
  have htend_lsi : Tendsto (fun n ↦ (P n).discreteLogSobolevConst (π n)) atTop (𝓝 0) := by
    have hdom : Tendsto (fun n : ℕ ↦ 1 / (((n : ℝ) + 2) * Real.log 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2) * Real.log 2) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
          (Real.log_pos (by norm_num))
      exact tendsto_const_nhds.div_atTop h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom
      (fun n ↦ Matrix.discreteLogSobolevConst_nonneg (hP n)
        ((hrev n).isStationaryMeasure (hP n)) (hπ n).nonneg)
      fun n ↦ (hlsi_le n).trans ?_
    have hlog_eq : Real.log (1 / π n true) = ((n : ℝ) + 2) * Real.log 2 := by
      simp only [π, p, ↓reduceIte, one_div, inv_pow, inv_inv, Real.log_pow]
      push_cast; ring
    rw [hlog_eq]
    exact div_le_div_of_nonneg_right (by simp only [π, ↓reduceIte]; linarith [hp_pos n])
      (by positivity)
  exact ⟨P, π, hP, hrev, hπ, hgap, hlsi_le, htend_p, htend_lsi⟩

end ProbabilityTheory

end BakryEmeryAndWitnesses
