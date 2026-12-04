/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.ParabolicSPDE.LatticeBranching

/-!
# Discrete Martingale and Uniform Mass Moments

This file develops the discrete-time martingale theory for the lattice branching-walk Markov chain
`chainState` constructed in `LatticeBranching.lean`:

1. **Observables**: test-function pairings `chainPair`, total mass `chainMass`, drift increments
   `chainDriftInc`, martingale increments `chainMartInc`, discrete martingale `chainMart`, and
   predictable quadratic variation `chainQV`.
2. **Uniform mass moments**: exact conservation `E[M_k] = μ(ℝ^d)` and exponential uniform-in-`n`
   fourth-moment bound `E[1 + M_k^4] ≤ exp(5000 (1 + C_g^2) k δ_n) (1 + M_0^4)`.
3. **Martingale & quadratic variation identities**: orthogonality of `chainMart` and
   `chainMart^2 - chainQV` increments against bounded past-measurable functionals.
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### 1. Discrete Process Observables and Basic Properties -/

section DiscreteProcess

/-- Test-function pairing `⟨Y_k, f⟩ = ∑ z, Y_k(z) f(x_z)` on `ChainΩ d n`. -/
noncomputable def chainPair (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℕ) (ω : ChainΩ d n) : ℝ :=
  ∑ z : Lat d n, chainState d n μ C_g h k ω z * f (gridPt d n z)

/-- Total mass `M_k = ∑ z, Y_k(z)` on `ChainΩ d n`. -/
noncomputable def chainMass (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ) (ω : ChainΩ d n) : ℝ :=
  ∑ z : Lat d n, chainState d n μ C_g h k ω z

/-- One-step drift increment `⟨Y_k, rwOp f - f⟩`. -/
noncomputable def chainDriftInc (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℕ) (ω : ChainΩ d n) : ℝ :=
  ∑ z : Lat d n, chainState d n μ C_g h k ω z * (rwOp d n C_g f z - f (gridPt d n z))

/-- One-step martingale increment `⟨Y_{k+1}, f⟩ - ⟨Y_k, rwOp f⟩`. -/
noncomputable def chainMartInc (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℕ) (ω : ChainΩ d n) : ℝ :=
  chainPair d n μ C_g h f (k + 1) ω -
    ∑ z : Lat d n, chainState d n μ C_g h k ω z * rwOp d n C_g f z

/-- Discrete martingale `M_k(f) = ∑_{j < k} chainMartInc f j`. -/
noncomputable def chainMart (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℕ) (ω : ChainΩ d n) : ℝ :=
  ∑ j ∈ Finset.range k, chainMartInc d n μ C_g h f j ω

/-- One-step predictable quadratic variation increment matching `integral_chainStep_pairing_sub_sq`.
-/
noncomputable def chainQVInc (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℕ) (ω : ChainΩ d n) : ℝ :=
  timeStep d n C_g *
    (∑ z : Lat d n, chainState d n μ C_g h k ω z * (rwOp d n C_g f z) ^ 2) +
  timeStep d n C_g *
    (∑ z : Lat d n, ∑ w : Lat d n,
      chainState d n μ C_g h k ω z * chainState d n μ C_g h k ω w *
        rwOp d n C_g f z * rwOp d n C_g f w *
        truncCov h n (gridPt d n z) (gridPt d n w)) +
  (timeStep d n C_g) ^ 2 *
    (∑ z : Lat d n,
      chainState d n μ C_g h k ω z * (rwOp d n C_g f z) ^ 2 *
        truncCov h n (gridPt d n z) (gridPt d n z))

/-- Discrete predictable quadratic variation `⟨M(f)⟩_k = ∑_{j < k} chainQVInc f j`. -/
noncomputable def chainQV (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℕ) (ω : ChainΩ d n) : ℝ :=
  ∑ j ∈ Finset.range k, chainQVInc d n μ C_g h f j ω

@[simp]
lemma chainPair_constOne (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ) (ω : ChainΩ d n) :
    chainPair d n μ C_g h (fun _ ↦ 1) k ω = chainMass d n μ C_g h k ω := by
  simp [chainPair, chainMass]

@[simp]
lemma chainPair_zero (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (ω : ChainΩ d n) :
    chainPair d n μ C_g h f 0 ω = ∑ z : Lat d n, initWeights d n μ z * f (gridPt d n z) := by
  simp [chainPair, chainState_zero]

@[simp]
lemma chainMass_zero (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (C_g : ℝ) (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (ω : ChainΩ d n) :
    chainMass d n μ C_g h 0 ω = (μ Set.univ).toReal := by
  simp [chainMass, chainState_zero, sum_initWeights]

@[simp]
lemma chainMart_zero (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (ω : ChainΩ d n) :
    chainMart d n μ C_g h f 0 ω = 0 := by
  simp [chainMart]

lemma chainMart_succ (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℕ) (ω : ChainΩ d n) :
    chainMart d n μ C_g h f (k + 1) ω =
      chainMart d n μ C_g h f k ω + chainMartInc d n μ C_g h f k ω := by
  simp [chainMart, Finset.sum_range_succ]

@[simp]
lemma chainQV_zero (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (ω : ChainΩ d n) :
    chainQV d n μ C_g h f 0 ω = 0 := by
  simp [chainQV]

lemma chainQV_succ (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℕ) (ω : ChainΩ d n) :
    chainQV d n μ C_g h f (k + 1) ω =
      chainQV d n μ C_g h f k ω + chainQVInc d n μ C_g h f k ω := by
  simp [chainQV, Finset.sum_range_succ]

lemma chainPair_succ_sub (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℕ) (ω : ChainΩ d n) :
    chainPair d n μ C_g h f (k + 1) ω - chainPair d n μ C_g h f k ω =
      chainDriftInc d n μ C_g h f k ω + chainMartInc d n μ C_g h f k ω := by
  unfold chainDriftInc chainMartInc chainPair
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

lemma chainPair_sub_init_eq (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℕ) (ω : ChainΩ d n) :
    chainPair d n μ C_g h f k ω - chainPair d n μ C_g h f 0 ω =
      (∑ j ∈ Finset.range k, chainDriftInc d n μ C_g h f j ω) +
        chainMart d n μ C_g h f k ω := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, chainMart_succ]
    have hstep := chainPair_succ_sub d n μ C_g h f k ω
    linarith

lemma chainMass_nonneg {d n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {C_g : ℝ}
    {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g) (k : ℕ) (ω : ChainΩ d n) :
    0 ≤ chainMass d n μ C_g h k ω :=
  Finset.sum_nonneg fun z _ ↦ chainState_nonneg hsum k ω z

lemma chainPair_nonneg {d n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {C_g : ℝ}
    {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ x, 0 ≤ f x) (k : ℕ) (ω : ChainΩ d n) :
    0 ≤ chainPair d n μ C_g h f k ω :=
  Finset.sum_nonneg fun z _ ↦ mul_nonneg (chainState_nonneg hsum k ω z) (hf _)

lemma chainPair_mono {d n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {C_g : ℝ}
    {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ} (hle : ∀ x, f₁ x ≤ f₂ x) (k : ℕ) (ω : ChainΩ d n) :
    chainPair d n μ C_g h f₁ k ω ≤ chainPair d n μ C_g h f₂ k ω :=
  Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hle _) (chainState_nonneg hsum k ω z)

lemma chainPair_add (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℕ) (ω : ChainΩ d n) :
    chainPair d n μ C_g h (fun x ↦ f₁ x + f₂ x) k ω =
      chainPair d n μ C_g h f₁ k ω + chainPair d n μ C_g h f₂ k ω := by
  simp [chainPair, mul_add, Finset.sum_add_distrib]

lemma chainPair_smul (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℕ) (ω : ChainΩ d n) :
    chainPair d n μ C_g h (fun x ↦ c * f x) k ω = c * chainPair d n μ C_g h f k ω := by
  simp only [chainPair, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ by ring

lemma abs_chainPair_le {d n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {C_g M_f : ℝ}
    {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ x, |f x| ≤ M_f) (k : ℕ) (ω : ChainΩ d n) :
    |chainPair d n μ C_g h f k ω| ≤ M_f * chainMass d n μ C_g h k ω := by
  calc |chainPair d n μ C_g h f k ω|
      ≤ ∑ z : Lat d n, |chainState d n μ C_g h k ω z * f (gridPt d n z)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z : Lat d n, chainState d n μ C_g h k ω z * M_f := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (chainState_nonneg hsum k ω z)]
        exact mul_le_mul_of_nonneg_left (hf _) (chainState_nonneg hsum k ω z)
    _ = M_f * chainMass d n μ C_g h k ω := by
        rw [← Finset.sum_mul, mul_comm]; rfl

lemma measurable_chainPair (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ) :
    Measurable (chainPair d n μ C_g h f k) :=
  Finset.measurable_sum Finset.univ fun z _ ↦
    ((measurable_pi_apply z).comp (measurable_chainState d n μ C_g h k)).mul_const _

lemma measurable_chainMass (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ) :
    Measurable (chainMass d n μ C_g h k) :=
  Finset.measurable_sum Finset.univ fun z _ ↦
    (measurable_pi_apply z).comp (measurable_chainState d n μ C_g h k)

lemma measurable_chainDriftInc (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ) :
    Measurable (chainDriftInc d n μ C_g h f k) :=
  Finset.measurable_sum Finset.univ fun z _ ↦
    ((measurable_pi_apply z).comp (measurable_chainState d n μ C_g h k)).mul_const _

lemma measurable_chainMartInc (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ) :
    Measurable (chainMartInc d n μ C_g h f k) :=
  (measurable_chainPair d n μ C_g h f (k + 1)).sub
    (Finset.measurable_sum Finset.univ fun z _ ↦
      ((measurable_pi_apply z).comp (measurable_chainState d n μ C_g h k)).mul_const _)

lemma measurable_chainMart (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ) :
    Measurable (chainMart d n μ C_g h f k) :=
  Finset.measurable_sum (Finset.range k) fun j _ ↦ measurable_chainMartInc d n μ C_g h f j

lemma measurable_chainQVInc (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ) :
    Measurable (chainQVInc d n μ C_g h f k) := by
  have hm1 : Measurable (fun ω : ChainΩ d n ↦
      timeStep d n C_g *
        ∑ z : Lat d n, chainState d n μ C_g h k ω z * (rwOp d n C_g f z) ^ 2) :=
    (Finset.measurable_sum Finset.univ fun z _ ↦
      ((measurable_pi_apply z).comp (measurable_chainState d n μ C_g h k)).mul_const _).const_mul _
  have hm2 : Measurable (fun ω : ChainΩ d n ↦
      timeStep d n C_g *
        ∑ z : Lat d n, ∑ w : Lat d n,
          chainState d n μ C_g h k ω z * chainState d n μ C_g h k ω w *
            rwOp d n C_g f z * rwOp d n C_g f w *
            truncCov h n (gridPt d n z) (gridPt d n w)) := by
    refine (Finset.measurable_sum Finset.univ fun z _ ↦
      Finset.measurable_sum Finset.univ fun w _ ↦ ?_).const_mul _
    have hz : Measurable (fun ω : ChainΩ d n ↦ chainState d n μ C_g h k ω z) :=
      (measurable_pi_apply z).comp (measurable_chainState d n μ C_g h k)
    have hw : Measurable (fun ω : ChainΩ d n ↦ chainState d n μ C_g h k ω w) :=
      (measurable_pi_apply w).comp (measurable_chainState d n μ C_g h k)
    exact (((hz.mul hw).mul_const _).mul_const _).mul_const _
  have hm3 : Measurable (fun ω : ChainΩ d n ↦
      (timeStep d n C_g) ^ 2 *
        ∑ z : Lat d n, chainState d n μ C_g h k ω z * (rwOp d n C_g f z) ^ 2 *
          truncCov h n (gridPt d n z) (gridPt d n z)) :=
    (Finset.measurable_sum Finset.univ fun z _ ↦
      (((measurable_pi_apply z).comp
        (measurable_chainState d n μ C_g h k)).mul_const _).mul_const _).const_mul _
  exact (hm1.add hm2).add hm3

lemma measurable_chainQV (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ) :
    Measurable (chainQV d n μ C_g h f k) :=
  Finset.measurable_sum (Finset.range k) fun j _ ↦ measurable_chainQVInc d n μ C_g h f j

lemma chainPair_depends_on_past (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℕ) {ω₁ ω₂ : ChainΩ d n} (heq : ∀ i < k, ω₁ i = ω₂ i) :
    chainPair d n μ C_g h f k ω₁ = chainPair d n μ C_g h f k ω₂ := by
  unfold chainPair
  rw [chainState_depends_on_past d n μ C_g h k heq]

lemma chainMart_depends_on_past (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℕ) {ω₁ ω₂ : ChainΩ d n} (heq : ∀ i < k, ω₁ i = ω₂ i) :
    chainMart d n μ C_g h f k ω₁ = chainMart d n μ C_g h f k ω₂ := by
  unfold chainMart
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j < k := Finset.mem_range.mp hj
  unfold chainMartInc chainPair
  rw [chainState_depends_on_past d n μ C_g h (j + 1) (fun i hi ↦ heq i (lt_of_lt_of_le hi hjk)),
    chainState_depends_on_past d n μ C_g h j (fun i hi ↦ heq i (lt_trans hi hjk))]

lemma chainQV_depends_on_past (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℕ) {ω₁ ω₂ : ChainΩ d n} (heq : ∀ i < k, ω₁ i = ω₂ i) :
    chainQV d n μ C_g h f k ω₁ = chainQV d n μ C_g h f k ω₂ := by
  unfold chainQV
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j < k := Finset.mem_range.mp hj
  unfold chainQVInc
  rw [chainState_depends_on_past d n μ C_g h j (fun i hi ↦ heq i (lt_trans hi hjk))]

lemma exists_abs_chainPair_le {d n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ) :
    ∃ B ≥ 0, ∀ ω : ChainΩ d n, |chainPair d n μ C_g h f k ω| ≤ B := by
  obtain ⟨Bm, hBm, hmass⟩ := exists_sum_chainState_le (d := d) (n := n) μ hsum k
  let Bf : ℝ := ∑ z : Lat d n, |f (gridPt d n z)|
  refine ⟨Bm * Bf, mul_nonneg hBm (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), fun ω ↦ ?_⟩
  calc |chainPair d n μ C_g h f k ω|
      ≤ ∑ z : Lat d n, chainState d n μ C_g h k ω z * |f (gridPt d n z)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (chainState_nonneg hsum k ω z)]
    _ ≤ ∑ z : Lat d n, chainState d n μ C_g h k ω z * Bf := by
        refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun w : Lat d n ↦ |f (gridPt d n w)|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ z))
          (chainState_nonneg hsum k ω z)
    _ ≤ Bm * Bf := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hmass ω) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

lemma exists_abs_chainMartInc_le {d n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ) :
    ∃ B ≥ 0, ∀ ω : ChainΩ d n, |chainMartInc d n μ C_g h f k ω| ≤ B := by
  obtain ⟨B₁, hB₁, h1⟩ := exists_abs_chainPair_le (d := d) (n := n) μ hsum f (k + 1)
  obtain ⟨Bm, hBm, hmass⟩ := exists_sum_chainState_le (d := d) (n := n) μ hsum k
  let Bf : ℝ := ∑ z : Lat d n, |rwOp d n C_g f z|
  have hBf : 0 ≤ Bf := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨B₁ + Bm * Bf, by positivity, fun ω ↦ ?_⟩
  have h2 : |∑ z : Lat d n, chainState d n μ C_g h k ω z * rwOp d n C_g f z| ≤ Bm * Bf := by
    calc |∑ z : Lat d n, chainState d n μ C_g h k ω z * rwOp d n C_g f z|
        ≤ ∑ z : Lat d n, chainState d n μ C_g h k ω z * |rwOp d n C_g f z| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (chainState_nonneg hsum k ω z)]
      _ ≤ ∑ z : Lat d n, chainState d n μ C_g h k ω z * Bf :=
          Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun w : Lat d n ↦ |rwOp d n C_g f w|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ z))
            (chainState_nonneg hsum k ω z)
      _ ≤ Bm * Bf := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hmass ω) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  unfold chainMartInc
  exact (abs_sub _ _).trans (add_le_add (h1 ω) h2)

lemma exists_abs_chainMart_le {d n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ) :
    ∃ B ≥ 0, ∀ ω : ChainΩ d n, |chainMart d n μ C_g h f k ω| ≤ B := by
  induction k with
  | zero => exact ⟨0, le_rfl, fun _ ↦ by simp⟩
  | succ k ih =>
    obtain ⟨B₁, hB₁, h1⟩ := ih
    obtain ⟨B₂, hB₂, h2⟩ := exists_abs_chainMartInc_le (d := d) (n := n) μ hsum f k
    refine ⟨B₁ + B₂, add_nonneg hB₁ hB₂, fun ω ↦ ?_⟩
    rw [chainMart_succ]
    exact (abs_add_le _ _).trans (add_le_add (h1 ω) (h2 ω))

lemma exists_abs_chainQVInc_le {d n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M_f : ℝ} (hf : ∀ x, |f x| ≤ M_f) (k : ℕ) :
    ∃ B ≥ 0, ∀ ω : ChainΩ d n, |chainQVInc d n μ C_g h f k ω| ≤ B := by
  have hCg : 0 ≤ C_g := by simpa using hsum 0 0
  have hMf : 0 ≤ M_f := (abs_nonneg _).trans (hf 0)
  obtain ⟨Bm, hBm, hmass⟩ := exists_sum_chainState_le (d := d) (n := n) μ hsum k
  have hF : ∀ z : Lat d n, |rwOp d n C_g f z| ≤ M_f := fun z ↦ abs_rwOp_le hf z
  have htc : ∀ x₁ x₂, |truncCov h n x₁ x₂| ≤ C_g := abs_truncCov_le htrunc
  set δ := timeStep d n C_g
  have hδ : 0 < δ := timeStep_pos d n C_g
  refine ⟨δ * (Bm * M_f ^ 2) + δ * (Bm ^ 2 * M_f ^ 2 * C_g) + δ ^ 2 * (Bm * M_f ^ 2 * C_g),
    by positivity, fun ω ↦ ?_⟩
  have ht1 : |∑ z : Lat d n, chainState d n μ C_g h k ω z * (rwOp d n C_g f z) ^ 2| ≤
      Bm * M_f ^ 2 := by
    calc |∑ z : Lat d n, chainState d n μ C_g h k ω z * (rwOp d n C_g f z) ^ 2|
        ≤ ∑ z : Lat d n, chainState d n μ C_g h k ω z * M_f ^ 2 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (chainState_nonneg hsum k ω z), abs_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) (hF z) 2) (chainState_nonneg hsum k ω z)
      _ ≤ Bm * M_f ^ 2 := by
          rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hmass ω) (sq_nonneg M_f)
  have ht2 : |∑ z : Lat d n, ∑ w : Lat d n,
      chainState d n μ C_g h k ω z * chainState d n μ C_g h k ω w *
        rwOp d n C_g f z * rwOp d n C_g f w *
        truncCov h n (gridPt d n z) (gridPt d n w)| ≤ Bm ^ 2 * M_f ^ 2 * C_g := by
    calc |∑ z, ∑ w, _|
        ≤ ∑ z : Lat d n, ∑ w : Lat d n,
            chainState d n μ C_g h k ω z * chainState d n μ C_g h k ω w * (M_f ^ 2 * C_g) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_))
          rw [abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (chainState_nonneg hsum k ω z),
            abs_of_nonneg (chainState_nonneg hsum k ω w)]
          have hyz := chainState_nonneg (μ := μ) hsum k ω z
          have hyw := chainState_nonneg (μ := μ) hsum k ω w
          have hprod : |rwOp d n C_g f z| * |rwOp d n C_g f w| *
              |truncCov h n (gridPt d n z) (gridPt d n w)| ≤ M_f ^ 2 * C_g := by
            rw [sq]
            exact mul_le_mul (mul_le_mul (hF z) (hF w) (abs_nonneg _) hMf)
              (htc _ _) (abs_nonneg _) (mul_nonneg hMf hMf)
          nlinarith [mul_nonneg hyz hyw]
      _ = (∑ z : Lat d n, chainState d n μ C_g h k ω z) ^ 2 * (M_f ^ 2 * C_g) := by
          simp only [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring
      _ ≤ Bm ^ 2 * M_f ^ 2 * C_g := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (chainMass_nonneg hsum k ω) (hmass ω) 2)
            (mul_nonneg (sq_nonneg M_f) hCg)
  have ht3 : |∑ z : Lat d n, chainState d n μ C_g h k ω z * (rwOp d n C_g f z) ^ 2 *
      truncCov h n (gridPt d n z) (gridPt d n z)| ≤ Bm * M_f ^ 2 * C_g := by
    calc |∑ z, _|
        ≤ ∑ z : Lat d n, chainState d n μ C_g h k ω z * (M_f ^ 2 * C_g) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (chainState_nonneg hsum k ω z), abs_pow]
          have hprod : |rwOp d n C_g f z| ^ 2 * |truncCov h n (gridPt d n z) (gridPt d n z)| ≤
              M_f ^ 2 * C_g :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hF z) 2) (htc _ _)
              (abs_nonneg _) (sq_nonneg M_f)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hprod (chainState_nonneg hsum k ω z)
      _ ≤ Bm * M_f ^ 2 * C_g := by
          rw [← Finset.sum_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_right (hmass ω) (mul_nonneg (sq_nonneg M_f) hCg)
  unfold chainQVInc
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos hδ, abs_of_pos (sq_pos_of_pos hδ)]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ht1 hδ.le)
    (mul_le_mul_of_nonneg_left ht2 hδ.le))
    (mul_le_mul_of_nonneg_left ht3 (sq_nonneg δ))

lemma exists_abs_chainQV_le {d n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M_f : ℝ} (hf : ∀ x, |f x| ≤ M_f) (k : ℕ) :
    ∃ B ≥ 0, ∀ ω : ChainΩ d n, |chainQV d n μ C_g h f k ω| ≤ B := by
  induction k with
  | zero => exact ⟨0, le_rfl, fun _ ↦ by simp⟩
  | succ k ih =>
    obtain ⟨B₁, hB₁, h1⟩ := ih
    obtain ⟨B₂, hB₂, h2⟩ := exists_abs_chainQVInc_le (d := d) (n := n) μ hsum htrunc hf k
    refine ⟨B₁ + B₂, add_nonneg hB₁ hB₂, fun ω ↦ ?_⟩
    rw [chainQV_succ]
    exact (abs_add_le _ _).trans (add_le_add (h1 ω) (h2 ω))

/-- Pointwise upper bound on `chainQVInc` in terms of `chainMass`. -/
lemma chainQVInc_le {d n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {C_g M_f : ℝ}
    {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ x, |f x| ≤ M_f) (k : ℕ) (ω : ChainΩ d n) :
    chainQVInc d n μ C_g h f k ω ≤
      timeStep d n C_g * M_f ^ 2 * (1 + 2 * C_g) *
        (chainMass d n μ C_g h k ω + (chainMass d n μ C_g h k ω) ^ 2) := by
  have hCg : 0 ≤ C_g := by simpa using hsum 0 0
  have hMf : 0 ≤ M_f := (abs_nonneg _).trans (hf 0)
  have hF : ∀ z : Lat d n, |rwOp d n C_g f z| ≤ M_f := fun z ↦ abs_rwOp_le hf z
  have htc : ∀ x₁ x₂, |truncCov h n x₁ x₂| ≤ C_g := abs_truncCov_le htrunc
  set δ := timeStep d n C_g
  set M := chainMass d n μ C_g h k ω
  have hδ : 0 < δ := timeStep_pos d n C_g
  have hδ1 : δ ≤ 1 := timeStep_le_one d n C_g
  have hM : 0 ≤ M := chainMass_nonneg hsum k ω
  have h1 : ∑ z : Lat d n, chainState d n μ C_g h k ω z * (rwOp d n C_g f z) ^ 2 ≤ M * M_f ^ 2 := by
    calc ∑ z : Lat d n, chainState d n μ C_g h k ω z * (rwOp d n C_g f z) ^ 2
        ≤ ∑ z : Lat d n, chainState d n μ C_g h k ω z * M_f ^ 2 :=
          Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
            (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hF z) 2)
            (chainState_nonneg hsum k ω z)
      _ = M * M_f ^ 2 := by rw [← Finset.sum_mul]; rfl
  have h2 : ∑ z : Lat d n, ∑ w : Lat d n,
      chainState d n μ C_g h k ω z * chainState d n μ C_g h k ω w *
        rwOp d n C_g f z * rwOp d n C_g f w *
        truncCov h n (gridPt d n z) (gridPt d n w) ≤ M ^ 2 * M_f ^ 2 * C_g := by
    calc ∑ z, ∑ w, _
        ≤ ∑ z : Lat d n, ∑ w : Lat d n,
            chainState d n μ C_g h k ω z * chainState d n μ C_g h k ω w * (M_f ^ 2 * C_g) := by
          refine Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun w _ ↦ ?_
          have hle := le_abs_self (rwOp d n C_g f z * rwOp d n C_g f w *
            truncCov h n (gridPt d n z) (gridPt d n w))
          rw [abs_mul, abs_mul] at hle
          have hprod : rwOp d n C_g f z * rwOp d n C_g f w *
              truncCov h n (gridPt d n z) (gridPt d n w) ≤ M_f ^ 2 * C_g := by
            refine hle.trans ?_
            rw [sq]
            exact mul_le_mul (mul_le_mul (hF z) (hF w) (abs_nonneg _) hMf)
              (htc _ _) (abs_nonneg _) (mul_nonneg hMf hMf)
          have hnn := mul_nonneg (chainState_nonneg (μ := μ) hsum k ω z)
            (chainState_nonneg (μ := μ) hsum k ω w)
          have hrew : chainState d n μ C_g h k ω z * chainState d n μ C_g h k ω w *
              rwOp d n C_g f z * rwOp d n C_g f w *
              truncCov h n (gridPt d n z) (gridPt d n w) =
              (chainState d n μ C_g h k ω z * chainState d n μ C_g h k ω w) *
                (rwOp d n C_g f z * rwOp d n C_g f w *
                  truncCov h n (gridPt d n z) (gridPt d n w)) := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_left hprod hnn
      _ = M ^ 2 * M_f ^ 2 * C_g := by
          simp only [M, chainMass, sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun w _ ↦ by ring
  have h3 : ∑ z : Lat d n, chainState d n μ C_g h k ω z * (rwOp d n C_g f z) ^ 2 *
      truncCov h n (gridPt d n z) (gridPt d n z) ≤ M * M_f ^ 2 * C_g := by
    calc ∑ z, _
        ≤ ∑ z : Lat d n, chainState d n μ C_g h k ω z * (M_f ^ 2 * C_g) := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          have hprod : (rwOp d n C_g f z) ^ 2 * truncCov h n (gridPt d n z) (gridPt d n z) ≤
              M_f ^ 2 * C_g :=
            (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (htc _ _)) (sq_nonneg _)).trans
              (mul_le_mul_of_nonneg_right
                (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hF z) 2) hCg)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hprod (chainState_nonneg hsum k ω z)
      _ = M * M_f ^ 2 * C_g := by rw [← Finset.sum_mul, mul_assoc]; rfl
  unfold chainQVInc
  have hδ2 : δ ^ 2 ≤ δ := by nlinarith
  have hm1 := mul_le_mul_of_nonneg_left h1 hδ.le
  have hm2 := mul_le_mul_of_nonneg_left h2 hδ.le
  have hm3 : δ ^ 2 * (∑ z : Lat d n, chainState d n μ C_g h k ω z * (rwOp d n C_g f z) ^ 2 *
      truncCov h n (gridPt d n z) (gridPt d n z)) ≤ δ * (M * M_f ^ 2 * C_g) :=
    (mul_le_mul_of_nonneg_left h3 (sq_nonneg δ)).trans
      (mul_le_mul_of_nonneg_right hδ2 (by positivity))
  have hnn1 : 0 ≤ δ * M_f ^ 2 * M ^ 2 := by positivity
  have hnn2 : 0 ≤ δ * M_f ^ 2 * C_g * M := by positivity
  have hnn3 : 0 ≤ δ * M_f ^ 2 * C_g * M ^ 2 := by positivity
  nlinarith

lemma chainQVInc_nonneg {d n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {C_g : ℝ}
    {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ) (ω : ChainΩ d n) :
    0 ≤ chainQVInc d n μ C_g h f k ω := by
  have hsq := integral_chainStep_pairing_sub_sq hsum (chainState_nonneg (μ := μ) hsum k ω) f
  have heq : chainQVInc d n μ C_g h f k ω =
      ∫ ξ, ((∑ z : Lat d n, chainStep d n C_g h (chainState d n μ C_g h k ω) ξ z *
        f (gridPt d n z)) - ∑ z : Lat d n, chainState d n μ C_g h k ω z * rwOp d n C_g f z) ^ 2
        ∂stepLaw d n := hsq.symm
  rw [heq]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Sharp bound on `chainQVInc` for `0 ≤ f ≤ 1` in terms of `Z = ∑ z, Y_k(z) rwOp f z` and
`M = chainMass k`. -/
lemma chainQVInc_le_of_nonneg_le_one {d n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))} {C_g : ℝ}
    {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (k : ℕ) (ω : ChainΩ d n) :
    chainQVInc d n μ C_g h f k ω ≤
      timeStep d n C_g * (1 + C_g) *
          (∑ z : Lat d n, chainState d n μ C_g h k ω z * rwOp d n C_g f z) +
        timeStep d n C_g * C_g * chainMass d n μ C_g h k ω *
          (∑ z : Lat d n, chainState d n μ C_g h k ω z * rwOp d n C_g f z) := by
  have hCg : 0 ≤ C_g := by simpa using hsum 0 0
  have htc : ∀ x₁ x₂, |truncCov h n x₁ x₂| ≤ C_g := abs_truncCov_le htrunc
  set δ := timeStep d n C_g
  set M := chainMass d n μ C_g h k ω
  set Z := ∑ z : Lat d n, chainState d n μ C_g h k ω z * rwOp d n C_g f z
  have hδ : 0 < δ := timeStep_pos d n C_g
  have hδ1 : δ ≤ 1 := timeStep_le_one d n C_g
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun z _ ↦
    mul_nonneg (chainState_nonneg hsum k ω z) (rwOp_nonneg hf0 z)
  have hFsq : ∀ z : Lat d n, (rwOp d n C_g f z) ^ 2 ≤ rwOp d n C_g f z := fun z ↦ by
    have h0 := rwOp_nonneg (d := d) (n := n) (C_g := C_g) hf0 z
    have h1 := rwOp_le_one (d := d) (n := n) (C_g := C_g) hf1 z
    nlinarith
  have ht1 : ∑ z : Lat d n, chainState d n μ C_g h k ω z * (rwOp d n C_g f z) ^ 2 ≤ Z :=
    Finset.sum_le_sum fun z _ ↦
      mul_le_mul_of_nonneg_left (hFsq z) (chainState_nonneg hsum k ω z)
  have ht2 : ∑ z : Lat d n, ∑ w : Lat d n,
      chainState d n μ C_g h k ω z * chainState d n μ C_g h k ω w *
        rwOp d n C_g f z * rwOp d n C_g f w *
        truncCov h n (gridPt d n z) (gridPt d n w) ≤ C_g * M * Z := by
    calc ∑ z, ∑ w, _
        ≤ ∑ z : Lat d n, ∑ w : Lat d n,
            chainState d n μ C_g h k ω z * (chainState d n μ C_g h k ω w * rwOp d n C_g f w) *
              C_g := by
          refine Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun w _ ↦ ?_
          have hyz := chainState_nonneg (μ := μ) hsum k ω z
          have hyw := chainState_nonneg (μ := μ) hsum k ω w
          have hfz0 := rwOp_nonneg (d := d) (n := n) (C_g := C_g) hf0 z
          have hfz1 := rwOp_le_one (d := d) (n := n) (C_g := C_g) hf1 z
          have hfw0 := rwOp_nonneg (d := d) (n := n) (C_g := C_g) hf0 w
          have htc_le : truncCov h n (gridPt d n z) (gridPt d n w) ≤ C_g :=
            (le_abs_self _).trans (htc _ _)
          have h1 : rwOp d n C_g f z * truncCov h n (gridPt d n z) (gridPt d n w) ≤ C_g := by
            have ha : rwOp d n C_g f z * truncCov h n (gridPt d n z) (gridPt d n w) ≤
                rwOp d n C_g f z * C_g := mul_le_mul_of_nonneg_left htc_le hfz0
            exact ha.trans (by nlinarith)
          have hrew : chainState d n μ C_g h k ω z * chainState d n μ C_g h k ω w *
              rwOp d n C_g f z * rwOp d n C_g f w *
              truncCov h n (gridPt d n z) (gridPt d n w) =
              (chainState d n μ C_g h k ω z * (chainState d n μ C_g h k ω w * rwOp d n C_g f w)) *
                (rwOp d n C_g f z * truncCov h n (gridPt d n z) (gridPt d n w)) := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hyz (mul_nonneg hyw hfw0))
      _ = ∑ z : Lat d n, chainState d n μ C_g h k ω z * (Z * C_g) := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          simp only [Z, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w _ ↦ by ring
      _ = C_g * M * Z := by rw [← Finset.sum_mul]; change M * (Z * C_g) = C_g * M * Z; ring
  have ht3 : ∑ z : Lat d n, chainState d n μ C_g h k ω z * (rwOp d n C_g f z) ^ 2 *
      truncCov h n (gridPt d n z) (gridPt d n z) ≤ C_g * Z := by
    calc ∑ z, _
        ≤ ∑ z : Lat d n, chainState d n μ C_g h k ω z * rwOp d n C_g f z * C_g := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          have h1 : (rwOp d n C_g f z) ^ 2 * truncCov h n (gridPt d n z) (gridPt d n z) ≤
              rwOp d n C_g f z * C_g :=
            (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (htc _ _)) (sq_nonneg _)).trans
              (mul_le_mul_of_nonneg_right (hFsq z) hCg)
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left h1 (chainState_nonneg hsum k ω z)
      _ = C_g * Z := by rw [← Finset.sum_mul, mul_comm]
  unfold chainQVInc
  have hδ2 : δ ^ 2 ≤ δ := by nlinarith
  have hm1 := mul_le_mul_of_nonneg_left ht1 hδ.le
  have hm2 := mul_le_mul_of_nonneg_left ht2 hδ.le
  have hm3 : δ ^ 2 * (∑ z : Lat d n, chainState d n μ C_g h k ω z * (rwOp d n C_g f z) ^ 2 *
      truncCov h n (gridPt d n z) (gridPt d n z)) ≤ δ * (C_g * Z) :=
    (mul_le_mul_of_nonneg_left ht3 (sq_nonneg δ)).trans
      (mul_le_mul_of_nonneg_right hδ2 (mul_nonneg hCg hZ))
  linarith

lemma chainDriftInc_def (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℕ) (ω : ChainΩ d n) :
    chainDriftInc d n μ C_g h f k ω =
      ∑ z : Lat d n, chainState d n μ C_g h k ω z * (rwOp d n C_g f z - f (gridPt d n z)) :=
  rfl

lemma chainMartInc_def (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℕ) (ω : ChainΩ d n) :
    chainMartInc d n μ C_g h f k ω =
      chainPair d n μ C_g h f (k + 1) ω -
        ∑ z : Lat d n, chainState d n μ C_g h k ω z * rwOp d n C_g f z :=
  rfl

lemma chainPair_add_drift_eq (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : ℕ) (ω : ChainΩ d n) :
    ∑ z : Lat d n, chainState d n μ C_g h k ω z * rwOp d n C_g f z =
      chainPair d n μ C_g h f k ω + chainDriftInc d n μ C_g h f k ω := by
  unfold chainPair chainDriftInc
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ by ring

end DiscreteProcess

/-! ### 2. Uniform Mass Moments -/

section MassMoments

/-- Conservation of expected total mass: `E[chainMass k] = μ(ℝ^d)`. -/
theorem integral_chainMass {d n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g) (k : ℕ) :
    ∫ ω, chainMass d n μ C_g h k ω ∂chainP d n = (μ Set.univ).toReal := by
  induction k with
  | zero =>
    simp [chainMass_zero, probReal_univ]
  | succ k ih =>
    let G : ChainΩ d n → StepSpace d n → ℝ := fun ω ξ ↦
      ∑ z : Lat d n, chainStep d n C_g h (chainState d n μ C_g h k ω) ξ z
    have hG_meas : Measurable (Function.uncurry G) := by
      refine Finset.measurable_sum Finset.univ fun z _ ↦ ?_
      have hpair : Measurable (fun p : ChainΩ d n × StepSpace d n ↦
          (chainState d n μ C_g h k p.1, p.2)) :=
        ((measurable_chainState d n μ C_g h k).comp measurable_fst).prodMk measurable_snd
      exact (measurable_pi_apply z).comp ((measurable_chainStep d n C_g h).comp hpair)
    obtain ⟨B, hB, hmass⟩ := exists_sum_chainState_le (d := d) (n := n) μ hsum k
    have hG_bdd : ∃ C, ∀ ω ξ, |G ω ξ| ≤ C := by
      refine ⟨3 * B + (3 / 2) * (Fintype.card (Lat d n) : ℝ) * timeStep d n C_g, fun ω ξ ↦ ?_⟩
      rw [abs_of_nonneg (Finset.sum_nonneg fun z _ ↦
        chainStep_nonneg hsum (chainState d n μ C_g h k ω) ξ z)]
      exact (sum_chainStep_le hsum (chainState_nonneg hsum k ω) ξ).trans (by linarith [hmass ω])
    have hG_past : ∀ ω₁ ω₂ : ChainΩ d n, (∀ i < k, ω₁ i = ω₂ i) → ∀ ξ, G ω₁ ξ = G ω₂ ξ :=
      fun ω₁ ω₂ heq ξ ↦ by
        dsimp only [G]
        rw [chainState_depends_on_past d n μ C_g h k heq]
    have hstep : ∫ ω, chainMass d n μ C_g h (k + 1) ω ∂chainP d n =
        ∫ ω, (∫ ξ, G ω ξ ∂stepLaw d n) ∂chainP d n := by
      have heq : (fun ω ↦ chainMass d n μ C_g h (k + 1) ω) = fun ω ↦ G ω (ω k) := by
        ext ω; simp [chainMass, chainState_succ, G]
      rw [heq]
      exact integral_chainP_step k G hG_meas hG_bdd hG_past
    rw [hstep]
    have hinner : ∀ ω : ChainΩ d n, ∫ ξ, G ω ξ ∂stepLaw d n = chainMass d n μ C_g h k ω := by
      intro ω
      have hp := integral_chainStep_pairing hsum (chainState_nonneg (μ := μ) hsum k ω)
        (fun _ ↦ (1 : ℝ))
      simpa [G, chainMass, rwOp_const] using hp
    simp_rw [hinner]
    exact ih

/-- Uniform-in-`n` exponential fourth-moment bound on the total mass `chainMass`. -/
theorem integral_one_add_chainMass_pow_four_le {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g) (k : ℕ) :
    ∫ ω, (1 + (chainMass d n μ C_g h k ω) ^ 4) ∂chainP d n ≤
      Real.exp (5000 * (1 + C_g ^ 2) * ((k : ℝ) * timeStep d n C_g)) *
        (1 + (μ Set.univ).toReal ^ 4) := by
  have hCg : 0 ≤ C_g := by simpa using hsum 0 0
  set α : ℝ := 5000 * (1 + C_g ^ 2)
  set δ : ℝ := timeStep d n C_g
  have hδ : 0 < δ := timeStep_pos d n C_g
  induction k with
  | zero =>
    simp [chainMass_zero, probReal_univ]
  | succ k ih =>
    let G : ChainΩ d n → StepSpace d n → ℝ := fun ω ξ ↦
      1 + (∑ z : Lat d n, chainStep d n C_g h (chainState d n μ C_g h k ω) ξ z) ^ 4
    have hG_meas : Measurable (Function.uncurry G) := by
      have hsum_m : Measurable (fun p : ChainΩ d n × StepSpace d n ↦
          ∑ z : Lat d n, chainStep d n C_g h (chainState d n μ C_g h k p.1) p.2 z) := by
        refine Finset.measurable_sum Finset.univ fun z _ ↦ ?_
        have hpair : Measurable (fun p : ChainΩ d n × StepSpace d n ↦
            (chainState d n μ C_g h k p.1, p.2)) :=
          ((measurable_chainState d n μ C_g h k).comp measurable_fst).prodMk measurable_snd
        exact (measurable_pi_apply z).comp ((measurable_chainStep d n C_g h).comp hpair)
      exact measurable_const.add (hsum_m.pow_const 4)
    obtain ⟨B, hB, hmass⟩ := exists_sum_chainState_le (d := d) (n := n) μ hsum k
    have hG_bdd : ∃ C, ∀ ω ξ, |G ω ξ| ≤ C := by
      let B' : ℝ := 3 * B + (3 / 2) * (Fintype.card (Lat d n) : ℝ) * δ
      refine ⟨1 + B' ^ 4, fun ω ξ ↦ ?_⟩
      have hnn : 0 ≤ ∑ z : Lat d n, chainStep d n C_g h (chainState d n μ C_g h k ω) ξ z :=
        Finset.sum_nonneg fun z _ ↦ chainStep_nonneg hsum (chainState d n μ C_g h k ω) ξ z
      rw [abs_of_nonneg (by positivity)]
      have hle : ∑ z : Lat d n, chainStep d n C_g h (chainState d n μ C_g h k ω) ξ z ≤ B' :=
        (sum_chainStep_le hsum (chainState_nonneg hsum k ω) ξ).trans
          (by dsimp only [B']; linarith [hmass ω])
      exact add_le_add le_rfl (pow_le_pow_left₀ hnn hle 4)
    have hG_past : ∀ ω₁ ω₂ : ChainΩ d n, (∀ i < k, ω₁ i = ω₂ i) → ∀ ξ, G ω₁ ξ = G ω₂ ξ :=
      fun ω₁ ω₂ heq ξ ↦ by
        dsimp only [G]
        rw [chainState_depends_on_past d n μ C_g h k heq]
    have hstep : ∫ ω, (1 + (chainMass d n μ C_g h (k + 1) ω) ^ 4) ∂chainP d n =
        ∫ ω, (∫ ξ, G ω ξ ∂stepLaw d n) ∂chainP d n := by
      have heq : (fun ω ↦ 1 + (chainMass d n μ C_g h (k + 1) ω) ^ 4) = fun ω ↦ G ω (ω k) := by
        ext ω; simp [chainMass, chainState_succ, G]
      rw [heq]
      exact integral_chainP_step k G hG_meas hG_bdd hG_past
    rw [hstep]
    have hint_k : Integrable (fun ω ↦ (1 + α * δ) * (1 + (chainMass d n μ C_g h k ω) ^ 4))
        (chainP d n) := by
      refine Integrable.of_bound
        ((measurable_const.add ((measurable_chainMass d n μ C_g h k).pow_const 4)).const_mul
          _).aestronglyMeasurable
        ((1 + α * δ) * (1 + B ^ 4)) (ae_of_all _ fun ω ↦ ?_)
      have hαδ : 0 ≤ 1 + α * δ := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hαδ (by positivity))]
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (pow_le_pow_left₀ (chainMass_nonneg hsum k ω) (hmass ω) 4)) hαδ
    have hmono : ∫ ω, (∫ ξ, G ω ξ ∂stepLaw d n) ∂chainP d n ≤
        ∫ ω, (1 + α * δ) * (1 + (chainMass d n μ C_g h k ω) ^ 4) ∂chainP d n := by
      refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ integral_nonneg fun ξ ↦ by positivity)
        hint_k (ae_of_all _ fun ω ↦ ?_)
      have h4 := integral_totalMass_step_four_le hCg hsum htrunc
        (chainState_nonneg (μ := μ) hsum k ω)
      simpa only [G, chainMass, α, δ, mul_assoc] using h4
    refine hmono.trans ?_
    rw [integral_const_mul]
    have hexp_step : 1 + α * δ ≤ Real.exp (α * δ) := by
      linarith [Real.add_one_le_exp (α * δ)]
    have hmul : (1 + α * δ) * ∫ ω, (1 + (chainMass d n μ C_g h k ω) ^ 4) ∂chainP d n ≤
        Real.exp (α * δ) * (Real.exp (α * ((k : ℝ) * δ)) * (1 + (μ Set.univ).toReal ^ 4)) :=
      mul_le_mul hexp_step ih (integral_nonneg fun _ ↦ by positivity) (Real.exp_pos _).le
    refine hmul.trans_eq ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring

/-- Horizon-uniform fourth-moment constant for `1 + (chainMass k)^4`. -/
noncomputable def massMomentBound {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ)
    (T : ℕ) : ℝ :=
  Real.exp (5000 * (1 + C_g ^ 2) * ((T : ℝ) + 2)) * (1 + (μ Set.univ).toReal ^ 4)

lemma massMomentBound_pos {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (C_g : ℝ) (T : ℕ) :
    0 < massMomentBound μ C_g T := by
  unfold massMomentBound
  positivity

lemma integral_one_add_chainMass_pow_four_le_bound {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    {T k : ℕ} (hk : (k : ℝ) * timeStep d n C_g ≤ (T : ℝ) + 2) :
    ∫ ω, (1 + (chainMass d n μ C_g h k ω) ^ 4) ∂chainP d n ≤ massMomentBound μ C_g T := by
  refine (integral_one_add_chainMass_pow_four_le μ hsum htrunc k).trans ?_
  unfold massMomentBound
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left hk (by positivity)

end MassMoments

/-! ### 3. Discrete Martingale and Quadratic Variation Identities -/

section MartingaleIdentities

private lemma measurable_chainMartIncStep (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (C_g : ℝ) (h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ) :
    Measurable (fun p : ChainΩ d n × StepSpace d n ↦
      (∑ z : Lat d n, chainStep d n C_g h (chainState d n μ C_g h k p.1) p.2 z *
        f (gridPt d n z)) - ∑ z : Lat d n, chainState d n μ C_g h k p.1 z * rwOp d n C_g f z) := by
  have hpair : Measurable (fun p : ChainΩ d n × StepSpace d n ↦
      (chainState d n μ C_g h k p.1, p.2)) :=
    ((measurable_chainState d n μ C_g h k).comp measurable_fst).prodMk measurable_snd
  have hm1 : Measurable (fun p : ChainΩ d n × StepSpace d n ↦
      ∑ z : Lat d n, chainStep d n C_g h (chainState d n μ C_g h k p.1) p.2 z *
        f (gridPt d n z)) :=
    Finset.measurable_sum Finset.univ fun z _ ↦
      ((measurable_pi_apply z).comp ((measurable_chainStep d n C_g h).comp hpair)).mul_const _
  have hm2 : Measurable (fun p : ChainΩ d n × StepSpace d n ↦
      ∑ z : Lat d n, chainState d n μ C_g h k p.1 z * rwOp d n C_g f z) :=
    Finset.measurable_sum Finset.univ fun z _ ↦
      ((measurable_pi_apply z).comp
        ((measurable_chainState d n μ C_g h k).comp measurable_fst)).mul_const _
  exact hm1.sub hm2

/-- Orthogonality of a single martingale increment `chainMartInc f k` against any bounded
measurable functional depending only on coordinates `i < k`. -/
theorem integral_past_mul_chainMartInc {d n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ)
    (Φ : ChainΩ d n → ℝ) (hΦ_meas : Measurable Φ) (hΦ_bdd : ∃ C, ∀ ω, |Φ ω| ≤ C)
    (hΦ_past : ∀ ω₁ ω₂ : ChainΩ d n, (∀ i < k, ω₁ i = ω₂ i) → Φ ω₁ = Φ ω₂) :
    ∫ ω, Φ ω * chainMartInc d n μ C_g h f k ω ∂chainP d n = 0 := by
  let G : ChainΩ d n → StepSpace d n → ℝ := fun ω ξ ↦
    Φ ω * ((∑ z : Lat d n, chainStep d n C_g h (chainState d n μ C_g h k ω) ξ z *
      f (gridPt d n z)) - ∑ z : Lat d n, chainState d n μ C_g h k ω z * rwOp d n C_g f z)
  have hG_meas : Measurable (Function.uncurry G) :=
    (hΦ_meas.comp measurable_fst).mul (measurable_chainMartIncStep d n μ C_g h f k)
  obtain ⟨CΦ, hCΦ⟩ := hΦ_bdd
  obtain ⟨B, hB, hmass⟩ := exists_sum_chainState_le (d := d) (n := n) μ hsum k
  have hG_bdd : ∃ C, ∀ ω ξ, |G ω ξ| ≤ C := by
    let B' : ℝ := 3 * B + (3 / 2) * (Fintype.card (Lat d n) : ℝ) * timeStep d n C_g
    let Bf : ℝ := ∑ z : Lat d n, |f (gridPt d n z)|
    let Brw : ℝ := ∑ z : Lat d n, |rwOp d n C_g f z|
    refine ⟨max CΦ 0 * (B' * Bf + B * Brw), fun ω ξ ↦ ?_⟩
    dsimp only [G]
    rw [abs_mul]
    have h1 : |∑ z : Lat d n, chainStep d n C_g h (chainState d n μ C_g h k ω) ξ z *
        f (gridPt d n z)| ≤ B' * Bf := by
      calc |∑ z, _|
          ≤ ∑ z : Lat d n, chainStep d n C_g h (chainState d n μ C_g h k ω) ξ z * Bf := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
            have hnn := chainStep_nonneg hsum (chainState d n μ C_g h k ω) ξ z
            rw [abs_mul, abs_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun w : Lat d n ↦ |f (gridPt d n w)|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ z)) hnn
        _ ≤ B' * Bf := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right
              ((sum_chainStep_le hsum (chainState_nonneg hsum k ω) ξ).trans
                (by dsimp only [B']; linarith [hmass ω]))
              (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have h2 : |∑ z : Lat d n, chainState d n μ C_g h k ω z * rwOp d n C_g f z| ≤ B * Brw := by
      calc |∑ z, _|
          ≤ ∑ z : Lat d n, chainState d n μ C_g h k ω z * Brw := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
            rw [abs_mul, abs_of_nonneg (chainState_nonneg hsum k ω z)]
            exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun w : Lat d n ↦ |rwOp d n C_g f w|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ z))
              (chainState_nonneg hsum k ω z)
        _ ≤ B * Brw := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (hmass ω) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    exact mul_le_mul ((hCΦ ω).trans (le_max_left _ _)) ((abs_sub _ _).trans (add_le_add h1 h2))
      (abs_nonneg _) (le_max_right _ _)
  have hG_past : ∀ ω₁ ω₂ : ChainΩ d n, (∀ i < k, ω₁ i = ω₂ i) → ∀ ξ, G ω₁ ξ = G ω₂ ξ :=
    fun ω₁ ω₂ heq ξ ↦ by
      dsimp only [G]
      rw [hΦ_past ω₁ ω₂ heq, chainState_depends_on_past d n μ C_g h k heq]
  have heq : (fun ω ↦ Φ ω * chainMartInc d n μ C_g h f k ω) = fun ω ↦ G ω (ω k) := by
    ext ω; simp [chainMartInc, chainPair, chainState_succ, G]
  rw [heq, integral_chainP_step k G hG_meas hG_bdd hG_past]
  have hinner : ∀ ω : ChainΩ d n, ∫ ξ, G ω ξ ∂stepLaw d n = 0 := fun ω ↦ by
    dsimp only [G]
    rw [integral_const_mul]
    have hstep := integral_chainStep_pairing hsum (chainState_nonneg (μ := μ) hsum k ω) f
    have hsub : ∫ ξ, ((∑ z : Lat d n, chainStep d n C_g h (chainState d n μ C_g h k ω) ξ z *
          f (gridPt d n z)) -
        ∑ z : Lat d n, chainState d n μ C_g h k ω z * rwOp d n C_g f z) ∂stepLaw d n = 0 := by
      have hint1 : Integrable (fun ξ ↦ ∑ z : Lat d n,
          chainStep d n C_g h (chainState d n μ C_g h k ω) ξ z * f (gridPt d n z))
          (stepLaw d n) := by
        let B' : ℝ := 3 * B + (3 / 2) * (Fintype.card (Lat d n) : ℝ) * timeStep d n C_g
        let Bf : ℝ := ∑ z : Lat d n, |f (gridPt d n z)|
        have hm : Measurable (fun ξ : StepSpace d n ↦ ∑ z : Lat d n,
            chainStep d n C_g h (chainState d n μ C_g h k ω) ξ z * f (gridPt d n z)) :=
          Finset.measurable_sum Finset.univ fun z _ ↦
            ((measurable_pi_apply z).comp ((measurable_chainStep d n C_g h).comp
              (measurable_const.prodMk measurable_id))).mul_const _
        refine Integrable.of_bound hm.aestronglyMeasurable (B' * Bf) (ae_of_all _ fun ξ ↦ ?_)
        rw [Real.norm_eq_abs]
        calc |∑ z, _|
            ≤ ∑ z : Lat d n, chainStep d n C_g h (chainState d n μ C_g h k ω) ξ z * Bf := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
              have hnn := chainStep_nonneg hsum (chainState d n μ C_g h k ω) ξ z
              rw [abs_mul, abs_of_nonneg hnn]
              exact mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (f := fun w : Lat d n ↦ |f (gridPt d n w)|)
                  (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ z)) hnn
          _ ≤ B' * Bf := by
              rw [← Finset.sum_mul]
              exact mul_le_mul_of_nonneg_right
                ((sum_chainStep_le hsum (chainState_nonneg hsum k ω) ξ).trans
                  (by dsimp only [B']; linarith [hmass ω]))
                (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      rw [integral_sub hint1 (integrable_const _), hstep, integral_const, probReal_univ,
        smul_eq_mul, one_mul, sub_self]
    rw [hsub, mul_zero]
  simp [hinner]

/-- Conditional second moment of a single martingale increment equals `chainQVInc`. -/
theorem integral_past_mul_chainMartInc_sq {d n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : ℕ)
    (Φ : ChainΩ d n → ℝ) (hΦ_meas : Measurable Φ) (hΦ_bdd : ∃ C, ∀ ω, |Φ ω| ≤ C)
    (hΦ_past : ∀ ω₁ ω₂ : ChainΩ d n, (∀ i < k, ω₁ i = ω₂ i) → Φ ω₁ = Φ ω₂) :
    ∫ ω, Φ ω * (chainMartInc d n μ C_g h f k ω) ^ 2 ∂chainP d n =
      ∫ ω, Φ ω * chainQVInc d n μ C_g h f k ω ∂chainP d n := by
  let G : ChainΩ d n → StepSpace d n → ℝ := fun ω ξ ↦
    Φ ω * ((∑ z : Lat d n, chainStep d n C_g h (chainState d n μ C_g h k ω) ξ z *
      f (gridPt d n z)) - ∑ z : Lat d n, chainState d n μ C_g h k ω z * rwOp d n C_g f z) ^ 2
  have hG_meas : Measurable (Function.uncurry G) :=
    (hΦ_meas.comp measurable_fst).mul ((measurable_chainMartIncStep d n μ C_g h f k).pow_const 2)
  obtain ⟨CΦ, hCΦ⟩ := hΦ_bdd
  obtain ⟨B, hB, hmass⟩ := exists_sum_chainState_le (d := d) (n := n) μ hsum k
  have hG_bdd : ∃ C, ∀ ω ξ, |G ω ξ| ≤ C := by
    let B' : ℝ := 3 * B + (3 / 2) * (Fintype.card (Lat d n) : ℝ) * timeStep d n C_g
    let Bf : ℝ := ∑ z : Lat d n, |f (gridPt d n z)|
    let Brw : ℝ := ∑ z : Lat d n, |rwOp d n C_g f z|
    refine ⟨max CΦ 0 * (B' * Bf + B * Brw) ^ 2, fun ω ξ ↦ ?_⟩
    dsimp only [G]
    rw [abs_mul, abs_pow]
    have h1 : |∑ z : Lat d n, chainStep d n C_g h (chainState d n μ C_g h k ω) ξ z *
        f (gridPt d n z)| ≤ B' * Bf := by
      calc |∑ z, _|
          ≤ ∑ z : Lat d n, chainStep d n C_g h (chainState d n μ C_g h k ω) ξ z * Bf := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
            have hnn := chainStep_nonneg hsum (chainState d n μ C_g h k ω) ξ z
            rw [abs_mul, abs_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun w : Lat d n ↦ |f (gridPt d n w)|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ z)) hnn
        _ ≤ B' * Bf := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right
              ((sum_chainStep_le hsum (chainState_nonneg hsum k ω) ξ).trans
                (by dsimp only [B']; linarith [hmass ω]))
              (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have h2 : |∑ z : Lat d n, chainState d n μ C_g h k ω z * rwOp d n C_g f z| ≤ B * Brw := by
      calc |∑ z, _|
          ≤ ∑ z : Lat d n, chainState d n μ C_g h k ω z * Brw := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
            rw [abs_mul, abs_of_nonneg (chainState_nonneg hsum k ω z)]
            exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun w : Lat d n ↦ |rwOp d n C_g f w|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ z))
              (chainState_nonneg hsum k ω z)
        _ ≤ B * Brw := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (hmass ω) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    exact mul_le_mul ((hCΦ ω).trans (le_max_left _ _))
      (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add h1 h2)) 2)
      (by positivity) (le_max_right _ _)
  have hG_past : ∀ ω₁ ω₂ : ChainΩ d n, (∀ i < k, ω₁ i = ω₂ i) → ∀ ξ, G ω₁ ξ = G ω₂ ξ :=
    fun ω₁ ω₂ heq ξ ↦ by
      dsimp only [G]
      rw [hΦ_past ω₁ ω₂ heq, chainState_depends_on_past d n μ C_g h k heq]
  have heq : (fun ω ↦ Φ ω * (chainMartInc d n μ C_g h f k ω) ^ 2) = fun ω ↦ G ω (ω k) := by
    ext ω; simp [chainMartInc, chainPair, chainState_succ, G]
  rw [heq, integral_chainP_step k G hG_meas hG_bdd hG_past]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only [G]
  rw [integral_const_mul, integral_chainStep_pairing_sub_sq hsum (chainState_nonneg hsum k ω) f]
  rfl

/-- Multi-step martingale orthogonality: for `k₁ ≤ k₂` and past-measurable bounded `Φ`,
`E[Φ * (M_{k₂}(f) - M_{k₁}(f))] = 0`. -/
theorem integral_past_mul_chainMart_sub {d n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] {C_g : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (Φ : ChainΩ d n → ℝ) (hΦ_meas : Measurable Φ) (hΦ_bdd : ∃ C, ∀ ω, |Φ ω| ≤ C)
    (hΦ_past : ∀ ω₁ ω₂ : ChainΩ d n, (∀ i < k₁, ω₁ i = ω₂ i) → Φ ω₁ = Φ ω₂) :
    ∫ ω, Φ ω * (chainMart d n μ C_g h f k₂ ω - chainMart d n μ C_g h f k₁ ω) ∂chainP d n =
      0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : ∀ ω : ChainΩ d n,
        Φ ω * (chainMart d n μ C_g h f (k₁ + (m + 1)) ω - chainMart d n μ C_g h f k₁ ω) =
          Φ ω * (chainMart d n μ C_g h f (k₁ + m) ω - chainMart d n μ C_g h f k₁ ω) +
            Φ ω * chainMartInc d n μ C_g h f (k₁ + m) ω := fun ω ↦ by
      rw [show k₁ + (m + 1) = (k₁ + m) + 1 by omega, chainMart_succ]; ring
    simp_rw [hsplit]
    obtain ⟨CΦ, hCΦ⟩ := hΦ_bdd
    obtain ⟨Bm1, _, hm1⟩ := exists_abs_chainMart_le (d := d) (n := n) μ hsum f (k₁ + m)
    obtain ⟨Bm0, _, hm0⟩ := exists_abs_chainMart_le (d := d) (n := n) μ hsum f k₁
    obtain ⟨Bi, _, hmi⟩ := exists_abs_chainMartInc_le (d := d) (n := n) μ hsum f (k₁ + m)
    have hint1 : Integrable (fun ω ↦
        Φ ω * (chainMart d n μ C_g h f (k₁ + m) ω - chainMart d n μ C_g h f k₁ ω))
        (chainP d n) :=
      Integrable.of_bound
        (hΦ_meas.mul ((measurable_chainMart d n μ C_g h f (k₁ + m)).sub
          (measurable_chainMart d n μ C_g h f k₁))).aestronglyMeasurable
        (max CΦ 0 * (Bm1 + Bm0)) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((hCΦ ω).trans (le_max_left _ _))
            ((abs_sub _ _).trans (add_le_add (hm1 ω) (hm0 ω))) (abs_nonneg _) (le_max_right _ _))
    have hint2 : Integrable (fun ω ↦ Φ ω * chainMartInc d n μ C_g h f (k₁ + m) ω) (chainP d n) :=
      Integrable.of_bound
        (hΦ_meas.mul (measurable_chainMartInc d n μ C_g h f (k₁ + m))).aestronglyMeasurable
        (max CΦ 0 * Bi) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((hCΦ ω).trans (le_max_left _ _)) (hmi ω)
            (abs_nonneg _) (le_max_right _ _))
    rw [integral_add hint1 hint2, ih (Nat.le_add_right k₁ m),
      integral_past_mul_chainMartInc μ hsum f (k₁ + m) Φ hΦ_meas ⟨CΦ, hCΦ⟩
        (fun ω₁ ω₂ heq ↦ hΦ_past ω₁ ω₂ fun i hi ↦ heq i (by omega)), add_zero]

/-- Multi-step quadratic-variation martingale orthogonality: for `k₁ ≤ k₂` and past-measurable
bounded `Φ`, `E[Φ * ((M_{k₂}^2 - ⟨M⟩_{k₂}) - (M_{k₁}^2 - ⟨M⟩_{k₁}))] = 0`. -/
theorem integral_past_mul_chainMart_sq_sub_chainQV {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g M_f : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ x, |f x| ≤ M_f)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (Φ : ChainΩ d n → ℝ) (hΦ_meas : Measurable Φ) (hΦ_bdd : ∃ C, ∀ ω, |Φ ω| ≤ C)
    (hΦ_past : ∀ ω₁ ω₂ : ChainΩ d n, (∀ i < k₁, ω₁ i = ω₂ i) → Φ ω₁ = Φ ω₂) :
    ∫ ω, Φ ω * (((chainMart d n μ C_g h f k₂ ω) ^ 2 - chainQV d n μ C_g h f k₂ ω) -
        ((chainMart d n μ C_g h f k₁ ω) ^ 2 - chainQV d n μ C_g h f k₁ ω)) ∂chainP d n =
      0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨CΦ, hCΦ⟩ := hΦ_bdd
  induction m with
  | zero => simp
  | succ m ih =>
    set j := k₁ + m
    have hsplit : ∀ ω : ChainΩ d n,
        Φ ω * (((chainMart d n μ C_g h f (k₁ + (m + 1)) ω) ^ 2 -
            chainQV d n μ C_g h f (k₁ + (m + 1)) ω) -
            ((chainMart d n μ C_g h f k₁ ω) ^ 2 - chainQV d n μ C_g h f k₁ ω)) =
          Φ ω * (((chainMart d n μ C_g h f j ω) ^ 2 - chainQV d n μ C_g h f j ω) -
              ((chainMart d n μ C_g h f k₁ ω) ^ 2 - chainQV d n μ C_g h f k₁ ω)) +
          (2 * Φ ω * chainMart d n μ C_g h f j ω) * chainMartInc d n μ C_g h f j ω +
          (Φ ω * (chainMartInc d n μ C_g h f j ω) ^ 2 -
            Φ ω * chainQVInc d n μ C_g h f j ω) := fun ω ↦ by
      rw [show k₁ + (m + 1) = j + 1 by omega, chainMart_succ, chainQV_succ]
      ring
    simp_rw [hsplit]
    obtain ⟨Bmj, hBmj, hmj⟩ := exists_abs_chainMart_le (d := d) (n := n) μ hsum f j
    obtain ⟨Bm1, hBm1, hm1⟩ := exists_abs_chainMart_le (d := d) (n := n) μ hsum f k₁
    obtain ⟨Bqj, hBqj, hqj⟩ := exists_abs_chainQV_le (d := d) (n := n) μ hsum htrunc hf j
    obtain ⟨Bq1, hBq1, hq1⟩ := exists_abs_chainQV_le (d := d) (n := n) μ hsum htrunc hf k₁
    obtain ⟨Bi, hBi, hmi⟩ := exists_abs_chainMartInc_le (d := d) (n := n) μ hsum f j
    obtain ⟨Bqi, hBqi, hqi⟩ := exists_abs_chainQVInc_le (d := d) (n := n) μ hsum htrunc hf j
    have hint1 : Integrable (fun ω ↦
        Φ ω * (((chainMart d n μ C_g h f j ω) ^ 2 - chainQV d n μ C_g h f j ω) -
          ((chainMart d n μ C_g h f k₁ ω) ^ 2 - chainQV d n μ C_g h f k₁ ω))) (chainP d n) :=
      Integrable.of_bound
        (hΦ_meas.mul ((((measurable_chainMart d n μ C_g h f j).pow_const 2).sub
          (measurable_chainQV d n μ C_g h f j)).sub
          (((measurable_chainMart d n μ C_g h f k₁).pow_const 2).sub
            (measurable_chainQV d n μ C_g h f k₁)))).aestronglyMeasurable
        (max CΦ 0 * (Bmj ^ 2 + Bqj + Bm1 ^ 2 + Bq1)) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul ((hCΦ ω).trans (le_max_left _ _)) ?_ (abs_nonneg _) (le_max_right _ _)
          have ha : |(chainMart d n μ C_g h f j ω) ^ 2 - chainQV d n μ C_g h f j ω| ≤
              Bmj ^ 2 + Bqj := by
            refine (abs_sub _ _).trans (add_le_add ?_ (hqj ω))
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hmj ω) 2
          have hb : |(chainMart d n μ C_g h f k₁ ω) ^ 2 - chainQV d n μ C_g h f k₁ ω| ≤
              Bm1 ^ 2 + Bq1 := by
            refine (abs_sub _ _).trans (add_le_add ?_ (hq1 ω))
            rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hm1 ω) 2
          linarith [abs_sub ((chainMart d n μ C_g h f j ω) ^ 2 - chainQV d n μ C_g h f j ω)
            ((chainMart d n μ C_g h f k₁ ω) ^ 2 - chainQV d n μ C_g h f k₁ ω)])
    have hint2 : Integrable (fun ω ↦
        (2 * Φ ω * chainMart d n μ C_g h f j ω) * chainMartInc d n μ C_g h f j ω) (chainP d n) :=
      Integrable.of_bound
        (((hΦ_meas.const_mul 2).mul (measurable_chainMart d n μ C_g h f j)).mul
          (measurable_chainMartInc d n μ C_g h f j)).aestronglyMeasurable
        (2 * max CΦ 0 * Bmj * Bi) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ((hCΦ ω).trans (le_max_left _ _))
            two_pos.le) (hmj ω) (abs_nonneg _) (by positivity))
            (hmi ω) (abs_nonneg _) (by positivity))
    have hint3a : Integrable (fun ω ↦ Φ ω * (chainMartInc d n μ C_g h f j ω) ^ 2) (chainP d n) :=
      Integrable.of_bound
        (hΦ_meas.mul ((measurable_chainMartInc d n μ C_g h f j).pow_const 2)).aestronglyMeasurable
        (max CΦ 0 * Bi ^ 2) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_pow]
          exact mul_le_mul ((hCΦ ω).trans (le_max_left _ _))
            (pow_le_pow_left₀ (abs_nonneg _) (hmi ω) 2) (by positivity) (le_max_right _ _))
    have hint3b : Integrable (fun ω ↦ Φ ω * chainQVInc d n μ C_g h f j ω) (chainP d n) :=
      Integrable.of_bound
        (hΦ_meas.mul (measurable_chainQVInc d n μ C_g h f j)).aestronglyMeasurable
        (max CΦ 0 * Bqi) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((hCΦ ω).trans (le_max_left _ _)) (hqi ω)
            (abs_nonneg _) (le_max_right _ _))
    have hint12 : Integrable (fun ω ↦
        Φ ω * (((chainMart d n μ C_g h f j ω) ^ 2 - chainQV d n μ C_g h f j ω) -
          ((chainMart d n μ C_g h f k₁ ω) ^ 2 - chainQV d n μ C_g h f k₁ ω)) +
        (2 * Φ ω * chainMart d n μ C_g h f j ω) * chainMartInc d n μ C_g h f j ω) (chainP d n) :=
      hint1.add hint2
    have hint3 : Integrable (fun ω ↦
        Φ ω * (chainMartInc d n μ C_g h f j ω) ^ 2 - Φ ω * chainQVInc d n μ C_g h f j ω)
        (chainP d n) := hint3a.sub hint3b
    rw [integral_add hint12 hint3, integral_add hint1 hint2, integral_sub hint3a hint3b,
      ih (Nat.le_add_right k₁ m)]
    have hcross : ∫ ω, (2 * Φ ω * chainMart d n μ C_g h f j ω) *
        chainMartInc d n μ C_g h f j ω ∂chainP d n = 0 :=
      integral_past_mul_chainMartInc μ hsum f j (fun ω ↦ 2 * Φ ω * chainMart d n μ C_g h f j ω)
        ((hΦ_meas.const_mul 2).mul (measurable_chainMart d n μ C_g h f j))
        ⟨2 * max CΦ 0 * Bmj, fun ω ↦ by
          rw [abs_mul, abs_mul, abs_of_pos two_pos]
          exact mul_le_mul (mul_le_mul_of_nonneg_left ((hCΦ ω).trans (le_max_left _ _)) two_pos.le)
            (hmj ω) (abs_nonneg _) (by positivity)⟩
        (fun ω₁ ω₂ heq ↦ by
          rw [hΦ_past ω₁ ω₂ (fun i hi ↦ heq i (by omega)),
            chainMart_depends_on_past d n μ C_g h f j heq])
    have hqv := integral_past_mul_chainMartInc_sq μ hsum f j Φ hΦ_meas ⟨CΦ, hCΦ⟩
      (fun ω₁ ω₂ heq ↦ hΦ_past ω₁ ω₂ fun i hi ↦ heq i (by omega))
    rw [hcross, hqv, sub_self, add_zero, add_zero]


/-- One-step fourth-moment bound on `chainMartInc f k` integrated over `chainP d n`. -/
lemma integral_chainMartInc_pow_four_le {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {C_g M_f : ℝ} {h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsum : ∀ N x, ∑ k ∈ Finset.range N, (h k x) ^ 2 ≤ C_g)
    (htrunc : ∀ N x y, |∑ k ∈ Finset.range N, h k x * h k y| ≤ C_g)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ x, |f x| ≤ M_f)
    {T k : ℕ} (hk : (k : ℝ) * timeStep d n C_g ≤ (T : ℝ) + 2) :
    ∫ ω, (chainMartInc d n μ C_g h f k ω) ^ 4 ∂chainP d n ≤
      1600 * (timeStep d n C_g) ^ 2 * M_f ^ 4 * (1 + C_g ^ 2) * massMomentBound μ C_g T := by
  have hMf : 0 ≤ M_f := (abs_nonneg _).trans (hf 0)
  let G : ChainΩ d n → StepSpace d n → ℝ := fun ω ξ ↦
    ((∑ z : Lat d n, chainStep d n C_g h (chainState d n μ C_g h k ω) ξ z *
      f (gridPt d n z)) - ∑ z : Lat d n, chainState d n μ C_g h k ω z * rwOp d n C_g f z) ^ 4
  have hG_meas : Measurable (Function.uncurry G) :=
    (measurable_chainMartIncStep d n μ C_g h f k).pow_const 4
  obtain ⟨B, hB, hmass⟩ := exists_sum_chainState_le (d := d) (n := n) μ hsum k
  have hG_bdd : ∃ C, ∀ ω ξ, |G ω ξ| ≤ C := by
    let B' : ℝ := 3 * B + (3 / 2) * (Fintype.card (Lat d n) : ℝ) * timeStep d n C_g
    refine ⟨((B' + B) * M_f) ^ 4, fun ω ξ ↦ ?_⟩
    dsimp only [G]
    rw [abs_pow]
    have h1 : |∑ z : Lat d n, chainStep d n C_g h (chainState d n μ C_g h k ω) ξ z *
        f (gridPt d n z)| ≤ B' * M_f := by
      calc |∑ z, _|
          ≤ ∑ z : Lat d n, chainStep d n C_g h (chainState d n μ C_g h k ω) ξ z * M_f := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
            have hnn := chainStep_nonneg hsum (chainState d n μ C_g h k ω) ξ z
            rw [abs_mul, abs_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_left (hf _) hnn
        _ ≤ B' * M_f := by
            rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right
              ((sum_chainStep_le hsum (chainState_nonneg hsum k ω) ξ).trans ?_) hMf
            dsimp only [B']
            linarith [hmass ω]
    have h2 : |∑ z : Lat d n, chainState d n μ C_g h k ω z * rwOp d n C_g f z| ≤ B * M_f := by
      calc |∑ z, _|
          ≤ ∑ z : Lat d n, chainState d n μ C_g h k ω z * M_f := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
            rw [abs_mul, abs_of_nonneg (chainState_nonneg hsum k ω z)]
            exact mul_le_mul_of_nonneg_left (abs_rwOp_le hf z) (chainState_nonneg hsum k ω z)
        _ ≤ B * M_f := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hmass ω) hMf
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 4
  have hG_past : ∀ ω₁ ω₂ : ChainΩ d n, (∀ i < k, ω₁ i = ω₂ i) → ∀ ξ, G ω₁ ξ = G ω₂ ξ :=
    fun ω₁ ω₂ heq ξ ↦ by
      dsimp only [G]
      rw [chainState_depends_on_past d n μ C_g h k heq]
  have heq : (fun ω ↦ (chainMartInc d n μ C_g h f k ω) ^ 4) = fun ω ↦ G ω (ω k) := by
    ext ω; simp [chainMartInc, chainPair, chainState_succ, G]
  rw [heq, integral_chainP_step k G hG_meas hG_bdd hG_past]
  set K : ℝ := 1600 * (timeStep d n C_g) ^ 2 * M_f ^ 4 * (1 + C_g ^ 2)
  have hK : 0 ≤ K := by positivity
  have hint_rhs : Integrable (fun ω ↦ K * (1 + (chainMass d n μ C_g h k ω) ^ 4)) (chainP d n) :=
    Integrable.of_bound
      ((measurable_const.add ((measurable_chainMass d n μ C_g h k).pow_const 4)).const_mul
        K).aestronglyMeasurable
      (K * (1 + B ^ 4)) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK (by positivity))]
        exact mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (pow_le_pow_left₀ (chainMass_nonneg hsum k ω) (hmass ω) 4)) hK)
  have hmono : ∫ ω, (∫ ξ, G ω ξ ∂stepLaw d n) ∂chainP d n ≤
      ∫ ω, K * (1 + (chainMass d n μ C_g h k ω) ^ 4) ∂chainP d n := by
    refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ integral_nonneg fun ξ ↦ by positivity)
      hint_rhs (ae_of_all _ fun ω ↦ ?_)
    exact integral_chainStep_pairing_sub_four_le hMf hsum htrunc (chainState_nonneg hsum k ω) hf
  refine hmono.trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (integral_one_add_chainMass_pow_four_le_bound μ hsum htrunc hk) hK

end MartingaleIdentities

end ProbabilityTheory
