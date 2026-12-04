/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.QuantitativeRates.Metastability
public import PaperLib.Geometry.Metric.WHyperbolic.Basic

import PaperLib.Analysis.FormalizedPaper.XuRecurrence
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Quantitative Translation for Generalized Viscosity Approximation in $W$-Hyperbolic Spaces

This module formalizes Kohlenbach--Pinto's quantitative metastability translation theorem for
generalized viscosity approximation methods (Kohlenbach--Pinto 2022, Theorem 3.10) in arbitrary
$W$-hyperbolic spaces over `PaperLib.Geometry.Metric.WHyperbolic.Basic` and
`PaperLib.Analysis.QuantitativeRates.Metastability`:

Given a bounded convex subset $C$ of a $W$-hyperbolic space $(X, d, W)$ with diameter bound
$M \in \mathbb{N}^*$, a sequence of nonexpansive self-maps $(T_n : C \to C)$, an
$\alpha$-contraction $f : C \to C$ ($\alpha \in [0, 1)$), and a sequence $(\alpha_n) \subseteq
[0, 1]$ with divergent sum of rate $\sigma_1$, consider:
- the generalized viscosity approximation method (`PaperLib.Metric.genVAMSeq`)
  $x_{n+1} = W(T_n x_n, f(x_n), \alpha_n)$, and
- the anchor Halpern-type scheme (`PaperLib.Metric.anchorHPPASeq`)
  $w_0(x) = x$, $w_{n+1}(x) = W(T_n w_n(x), x, \alpha_n)$.

If $\Phi_M$ is a uniform rate of metastability for $(w_n(x))$ across all $x \in C$, then
$(x_n)$ admits the explicit Kohlenbach--Pinto rate of metastability
`PaperLib.Metric.viscosityMetaRate`, obtained via the quantitative existence principle
`PaperLib.Metric.exists_mem_Icc_dist_genVAM_le`.

## Main declarations

- `PaperLib.Metric.genVAMSeq`, `PaperLib.Metric.anchorHPPASeq`,
  `PaperLib.Metric.dist_anchorHPPASeq_le`
- `PaperLib.Metric.viscosityPhiDag`, `PaperLib.Metric.viscosityBeta`,
  `PaperLib.Metric.viscosityPsi`, `PaperLib.Metric.viscosityMetaRate`
- `PaperLib.Metric.exists_mem_Icc_dist_genVAM_le`,
  `PaperLib.Metric.isRateOfMetastability_genVAM`,
  `PaperLib.Metric.exists_mem_Icc_dist_genVAM_unbounded_le`,
  `PaperLib.Metric.isRateOfMetastability_genVAM_unbounded`
- `PaperLib.Metric.viscosityTranslation_witness_real`
-/

public section

open Finset Metric Set

namespace PaperLib.Metric

section Iterations

variable {X : Type*} [MetricSpace X] (W : WSpaceStructure X) {C : Set X}

/-- The generalized viscosity approximation sequence (`genVAM`) on a $W$-convex subset $C$:
$x_0 \in C$, $x_{n+1} = W(T_n x_n, f(x_n), \alpha_n)$. -/
noncomputable def genVAMSeq (hCconv : W.IsConvex C) (T : ℕ → C → C) (f : C → C) (αs : ℕ → ℝ)
    (x₀ : C) : ℕ → C
  | 0 => x₀
  | n + 1 => (W.restrict hCconv).combo (T n (genVAMSeq hCconv T f αs x₀ n))
      (f (genVAMSeq hCconv T f αs x₀ n)) (αs n)

@[simp, grind =]
theorem genVAMSeq_zero (hCconv : W.IsConvex C) (T : ℕ → C → C) (f : C → C) (αs : ℕ → ℝ)
    (x₀ : C) : genVAMSeq W hCconv T f αs x₀ 0 = x₀ := by
  rw [genVAMSeq]

@[simp, grind =]
theorem genVAMSeq_succ (hCconv : W.IsConvex C) (T : ℕ → C → C) (f : C → C) (αs : ℕ → ℝ)
    (x₀ : C) (n : ℕ) :
    genVAMSeq W hCconv T f αs x₀ (n + 1) =
      (W.restrict hCconv).combo (T n (genVAMSeq W hCconv T f αs x₀ n))
        (f (genVAMSeq W hCconv T f αs x₀ n)) (αs n) := by
  rw [genVAMSeq]

/-- Anchor Halpern-type sequence `(w_n(x))` on a $W$-convex subset $C$:
$w_0(x) = x$, $w_{n+1}(x) = W(T_n w_n(x), x, \alpha_n)$. -/
noncomputable def anchorHPPASeq (hCconv : W.IsConvex C) (T : ℕ → C → C) (αs : ℕ → ℝ) (x : C) :
    ℕ → C
  | 0 => x
  | n + 1 => (W.restrict hCconv).combo (T n (anchorHPPASeq hCconv T αs x n)) x (αs n)

@[simp, grind =]
theorem anchorHPPASeq_zero (hCconv : W.IsConvex C) (T : ℕ → C → C) (αs : ℕ → ℝ) (x : C) :
    anchorHPPASeq W hCconv T αs x 0 = x := by
  rw [anchorHPPASeq]

@[simp, grind =]
theorem anchorHPPASeq_succ (hCconv : W.IsConvex C) (T : ℕ → C → C) (αs : ℕ → ℝ) (x : C)
    (n : ℕ) :
    anchorHPPASeq W hCconv T αs x (n + 1) =
      (W.restrict hCconv).combo (T n (anchorHPPASeq W hCconv T αs x n)) x (αs n) := by
  rw [anchorHPPASeq]

/-- Nonexpansivity of $x \mapsto w_n(x)$ for every $n \in \mathbb{N}$. -/
theorem dist_anchorHPPASeq_le [W.IsWHyperbolic] (hCconv : W.IsConvex C) {T : ℕ → C → C}
    (hT : ∀ n, LipschitzWith 1 (T n)) {αs : ℕ → ℝ} (hαs : ∀ n, αs n ∈ Icc (0 : ℝ) 1)
    (x y : C) (n : ℕ) :
    dist (anchorHPPASeq W hCconv T αs x n : X) (anchorHPPASeq W hCconv T αs y n : X) ≤
      dist (x : X) (y : X) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [anchorHPPASeq_succ, WSpaceStructure.restrict_combo_of_mem W hCconv _ _ (hαs n)]
    have hw4 := WSpaceStructure.IsWHyperbolic.dist_combo_combo_le (W := W)
      (T n (anchorHPPASeq W hCconv T αs x n) : X) (x : X)
      (T n (anchorHPPASeq W hCconv T αs y n) : X) (y : X) (hαs n)
    have hTn : dist (T n (anchorHPPASeq W hCconv T αs x n) : X)
        (T n (anchorHPPASeq W hCconv T αs y n) : X) ≤
        dist (anchorHPPASeq W hCconv T αs x n : X) (anchorHPPASeq W hCconv T αs y n : X) := by
      rw [← Subtype.dist_eq (T n (anchorHPPASeq W hCconv T αs x n))
          (T n (anchorHPPASeq W hCconv T αs y n)),
        ← Subtype.dist_eq (anchorHPPASeq W hCconv T αs x n) (anchorHPPASeq W hCconv T αs y n)]
      exact ((hT n).dist_le_mul _ _).trans_eq (by simp)
    have h1 : 0 ≤ 1 - αs n := sub_nonneg.mpr (hαs n).2
    have h2 : 0 ≤ αs n := (hαs n).1
    nlinarith

end Iterations

section ViscosityTranslationRate

/-- Shifted-monotone metastability functional $\Phi^\dagger(k, g, n) =
\max_{0 \le i \le n} (i + \Phi_M(k, g_i))$ with $g_i(m) = i + g(i + m)$. -/
def viscosityPhiDag (Φ_M : ℕ → (ℕ → ℕ) → ℕ) (k : ℕ) (g : ℕ → ℕ) (n : ℕ) : ℕ :=
  maxPrefix (fun i ↦ i + Φ_M k (fun m ↦ i + g (i + m))) n

/-- Thresholded $\Phi^\dagger$ functional $\tilde{\Phi}(\varepsilon, g, n) =
\Phi^\dagger(\lceil \varepsilon^{-1} \rceil - 1, g, n)$. -/
noncomputable def viscosityPhiTilde (Φ_M : ℕ → (ℕ → ℕ) → ℕ) (ε : ℝ) (g : ℕ → ℕ) (n : ℕ) : ℕ :=
  viscosityPhiDag Φ_M (Nat.ceil ε⁻¹ - 1) g n

/-- Exponential decay waiting-time functional $\beta(\varepsilon, n) =
\sigma_1^+(\lceil (n + \lceil \ln(2 M / \varepsilon) \rceil) / (1 - \alpha) \rceil) + 1$. -/
noncomputable def viscosityBeta (σ₁ : ℕ → ℕ) (α : ℝ) (M : ℕ) (ε : ℝ) (n : ℕ) : ℕ :=
  maxPrefix σ₁ (Nat.ceil (((n + Nat.ceil (Real.log (2 * (M : ℝ) / ε)) : ℕ) : ℝ) / (1 - α))) + 1

private noncomputable def viscosityFIter (Φ_M : ℕ → (ℕ → ℕ) → ℕ) (σ₁ : ℕ → ℕ) (α : ℝ)
    (M : ℕ) (ε ε₀ : ℝ) (g : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, q => max (g (viscosityBeta σ₁ α M (ε / 3) q)) (viscosityBeta σ₁ α M (ε / 3) q)
  | i + 1, q =>
      max (viscosityFIter Φ_M σ₁ α M ε ε₀ g 0 q)
        (viscosityPhiTilde Φ_M ε₀ (viscosityFIter Φ_M σ₁ α M ε ε₀ g i) q)

private lemma viscosityFIter_zero (Φ_M : ℕ → (ℕ → ℕ) → ℕ) (σ₁ : ℕ → ℕ) (α : ℝ)
    (M : ℕ) (ε ε₀ : ℝ) (g : ℕ → ℕ) (q : ℕ) :
    viscosityFIter Φ_M σ₁ α M ε ε₀ g 0 q =
      max (g (viscosityBeta σ₁ α M (ε / 3) q)) (viscosityBeta σ₁ α M (ε / 3) q) := by
  rw [viscosityFIter]

private lemma viscosityFIter_succ (Φ_M : ℕ → (ℕ → ℕ) → ℕ) (σ₁ : ℕ → ℕ) (α : ℝ)
    (M : ℕ) (ε ε₀ : ℝ) (g : ℕ → ℕ) (i q : ℕ) :
    viscosityFIter Φ_M σ₁ α M ε ε₀ g (i + 1) q =
      max (viscosityFIter Φ_M σ₁ α M ε ε₀ g 0 q)
        (viscosityPhiTilde Φ_M ε₀ (viscosityFIter Φ_M σ₁ α M ε ε₀ g i) q) := by
  conv_lhs => rw [viscosityFIter]

private noncomputable def viscosityPsiIter (Φ_M : ℕ → (ℕ → ℕ) → ℕ) (σ₁ : ℕ → ℕ) (α : ℝ)
    (M : ℕ) (ε ε₀ : ℝ) (g : ℕ → ℕ) (L n : ℕ) : ℕ → ℕ
  | 0 => n
  | i + 1 =>
      viscosityPhiTilde Φ_M ε₀ (viscosityFIter Φ_M σ₁ α M ε ε₀ g (L - i))
        (viscosityPsiIter Φ_M σ₁ α M ε ε₀ g L n i)

private lemma viscosityPsiIter_zero (Φ_M : ℕ → (ℕ → ℕ) → ℕ) (σ₁ : ℕ → ℕ) (α : ℝ)
    (M : ℕ) (ε ε₀ : ℝ) (g : ℕ → ℕ) (L n : ℕ) :
    viscosityPsiIter Φ_M σ₁ α M ε ε₀ g L n 0 = n := by
  rw [viscosityPsiIter]

private lemma viscosityPsiIter_succ (Φ_M : ℕ → (ℕ → ℕ) → ℕ) (σ₁ : ℕ → ℕ) (α : ℝ)
    (M : ℕ) (ε ε₀ : ℝ) (g : ℕ → ℕ) (L n i : ℕ) :
    viscosityPsiIter Φ_M σ₁ α M ε ε₀ g L n (i + 1) =
      viscosityPhiTilde Φ_M ε₀ (viscosityFIter Φ_M σ₁ α M ε ε₀ g (L - i))
        (viscosityPsiIter Φ_M σ₁ α M ε ε₀ g L n i) := by
  conv_lhs => rw [viscosityPsiIter]

/-- Kohlenbach--Pinto functional $\Psi(\varepsilon, g, n)$ for the generalized viscosity
approximation method, with $L = 0$ when $\alpha = 0$ and
$L = \lceil \log_\alpha(\tilde{\varepsilon} / (2 M)) \rceil$ when $0 < \alpha < 1$. -/
noncomputable def viscosityPsi (Φ_M : ℕ → (ℕ → ℕ) → ℕ) (σ₁ : ℕ → ℕ) (α : ℝ) (M : ℕ)
    (ε : ℝ) (g : ℕ → ℕ) (n : ℕ) : ℕ :=
  let _ := Classical.propDecidable (α = 0)
  let εtilde := ε * (1 - α) / 9
  let ε₀ := εtilde * (1 - α) / 2
  let L := if α = 0 then 0 else Nat.ceil (Real.logb α (εtilde / (2 * (M : ℝ))))
  viscosityBeta σ₁ α M (ε / 3) (viscosityPsiIter Φ_M σ₁ α M ε ε₀ g L n (L + 1))

/-- Kohlenbach--Pinto rate of metastability $\Omega(k, g) = \Psi((k + 1)^{-1}, \tilde{g}, 0)$. -/
noncomputable def viscosityMetaRate (Φ_M : ℕ → (ℕ → ℕ) → ℕ) (σ₁ : ℕ → ℕ) (α : ℝ) (M : ℕ)
    (k : ℕ) (g : ℕ → ℕ) : ℕ :=
  viscosityPsi Φ_M σ₁ α M (1 / ((k : ℝ) + 1)) (funPlus g) 0

private lemma viscosityPhiDag_mono (Φ_M : ℕ → (ℕ → ℕ) → ℕ) (k : ℕ) (g : ℕ → ℕ) :
    Monotone (viscosityPhiDag Φ_M k g) :=
  maxPrefix_mono _

private lemma viscosityPhiTilde_mono (Φ_M : ℕ → (ℕ → ℕ) → ℕ) (ε : ℝ) (g : ℕ → ℕ) :
    Monotone (viscosityPhiTilde Φ_M ε g) :=
  viscosityPhiDag_mono Φ_M (Nat.ceil ε⁻¹ - 1) g

private lemma viscosityBeta_mono (σ₁ : ℕ → ℕ) (α : ℝ) (hα₁ : α < 1) (M : ℕ) (ε : ℝ) :
    Monotone (viscosityBeta σ₁ α M ε) := by
  intro a b hab
  dsimp only [viscosityBeta]
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  refine Nat.add_le_add_right (maxPrefix_mono σ₁ (Nat.ceil_mono ?_)) 1
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hab _) h1α.le

private lemma le_viscosityBeta {αs : ℕ → ℝ} (hαs : ∀ n, αs n ∈ Icc (0 : ℝ) 1) {σ₁ : ℕ → ℕ}
    (hσ₁ : IsRateOfDivergence αs σ₁) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (M : ℕ) (ε : ℝ)
    (n : ℕ) : n ≤ viscosityBeta σ₁ α M ε n := by
  dsimp only [viscosityBeta]
  set m : ℕ := Nat.ceil (((n + Nat.ceil (Real.log (2 * (M : ℝ) / ε)) : ℕ) : ℝ) / (1 - α))
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα₁
  have h1α_le : 1 - α ≤ 1 := by linarith
  have hn_le_m : n ≤ m := by
    have h1 : (n : ℝ) ≤ ((n + Nat.ceil (Real.log (2 * (M : ℝ) / ε)) : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right n _
    have h2 : (n : ℝ) ≤ ((n + Nat.ceil (Real.log (2 * (M : ℝ) / ε)) : ℕ) : ℝ) / (1 - α) :=
      h1.trans (le_div_self (by positivity) h1α_pos h1α_le)
    have h3 : (n : ℝ) < (m : ℝ) + 1 := (h2.trans (Nat.le_ceil _)).trans_lt (lt_add_one _)
    have h4 : n < m + 1 := by exact_mod_cast h3
    omega
  have hm_le : m - 1 ≤ maxPrefix σ₁ m :=
    (hσ₁.sub_one_le hαs m).trans (self_le_maxPrefix σ₁ m)
  omega

private lemma exists_mem_Icc_viscosityPhiTilde {X : Type*} [PseudoMetricSpace X] {x : ℕ → X}
    {Φ_M : ℕ → (ℕ → ℕ) → ℕ} (hΦ : IsRateOfMetastability x Φ_M) {ε : ℝ} (hε : 0 < ε)
    (g : ℕ → ℕ) (n : ℕ) :
    ∃ N ∈ Set.Icc n (viscosityPhiTilde Φ_M ε g n),
      ∀ i ∈ Set.Icc N (g N), ∀ j ∈ Set.Icc N (g N), dist (x i) (x j) ≤ ε := by
  have hpos : 0 < ε⁻¹ := inv_pos.mpr hε
  have hceil_pos : 1 ≤ Nat.ceil ε⁻¹ := Nat.one_le_ceil_iff.mpr hpos
  obtain ⟨N, hNmem, hN⟩ :=
    exists_mem_Icc_of_isRateOfMetastability_maxPrefix hΦ (Nat.ceil ε⁻¹ - 1) g n
  refine ⟨N, hNmem, fun i hi j hj ↦ ?_⟩
  have hi' : i ∈ Set.Icc N (N + g N) := ⟨hi.1, hi.2.trans (Nat.le_add_left _ _)⟩
  have hj' : j ∈ Set.Icc N (N + g N) := ⟨hj.1, hj.2.trans (Nat.le_add_left _ _)⟩
  have hcast : ((Nat.ceil ε⁻¹ - 1 : ℕ) + 1 : ℝ) = (Nat.ceil ε⁻¹ : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hceil_pos
  have hinv_le : 1 / ((Nat.ceil ε⁻¹ - 1 : ℕ) + 1 : ℝ) ≤ ε := by
    rw [hcast, one_div]
    exact inv_le_of_inv_le₀ hε (Nat.le_ceil ε⁻¹)
  exact (hN i hi' j hj').trans hinv_le

private lemma exp_neg_sum_viscosityBeta_le {αs : ℕ → ℝ} (hαs : ∀ n, αs n ∈ Icc (0 : ℝ) 1)
    {σ₁ : ℕ → ℕ} (hσ₁ : IsRateOfDivergence αs σ₁) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {M : ℕ} (hM : 1 ≤ M) {ε : ℝ} (hε : 0 < ε) (P k : ℕ)
    (hk : viscosityBeta σ₁ α M (ε / 3) P ≤ k) :
    P ≤ k ∧
      Real.exp (-∑ j ∈ Finset.range (k - P), (1 - α) * αs (P + j)) * (M : ℝ) ≤ ε / 6 := by
  have hP_le : P ≤ k := (le_viscosityBeta hαs hσ₁ hα₀ hα₁ M (ε / 3) P).trans hk
  refine ⟨hP_le, ?_⟩
  set K : ℕ := Nat.ceil (Real.log (2 * (M : ℝ) / (ε / 3)))
  set m : ℕ := Nat.ceil (((P + K : ℕ) : ℝ) / (1 - α))
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα₁
  have hrange_sub : Finset.range (maxPrefix σ₁ m + 1) ⊆ Finset.range k :=
    Finset.range_mono (by exact_mod_cast hk)
  have hsum_m : (m : ℝ) ≤ ∑ j ∈ Finset.range k, αs j := by
    have h1 := hσ₁.maxPrefix (fun i ↦ (hαs i).1) m
    exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hrange_sub fun i _ _ ↦ (hαs i).1)
  have hsplit : ∑ j ∈ Finset.range k, αs j =
      ∑ j ∈ Finset.range P, αs j + ∑ j ∈ Finset.range (k - P), αs (P + j) := by
    have h := Finset.sum_range_add αs P (k - P)
    rwa [Nat.add_sub_of_le hP_le] at h
  have hpref : ∑ j ∈ Finset.range P, αs j ≤ (P : ℝ) := by
    calc ∑ j ∈ Finset.range P, αs j ≤ ∑ _j ∈ Finset.range P, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ (hαs j).2
      _ = (P : ℝ) := by simp
  have hdiv_le : ((P + K : ℕ) : ℝ) / (1 - α) ≤ (m : ℝ) := Nat.le_ceil _
  have htail_ge : (K : ℝ) ≤ (1 - α) * ∑ j ∈ Finset.range (k - P), αs (P + j) := by
    have h1 : ((P + K : ℕ) : ℝ) / (1 - α) - (P : ℝ) ≤ ∑ j ∈ Finset.range (k - P), αs (P + j) := by
      linarith
    have h2 : (1 - α) * (((P + K : ℕ) : ℝ) / (1 - α) - (P : ℝ)) ≤
        (1 - α) * ∑ j ∈ Finset.range (k - P), αs (P + j) :=
      mul_le_mul_of_nonneg_left h1 h1α_pos.le
    have hlhs : (1 - α) * (((P + K : ℕ) : ℝ) / (1 - α) - (P : ℝ)) =
        (K : ℝ) + α * (P : ℝ) := by
      push_cast; field_simp; ring
    have hαP : 0 ≤ α * (P : ℝ) := mul_nonneg hα₀ (Nat.cast_nonneg P)
    linarith
  have hsum_eq : ∑ j ∈ Finset.range (k - P), (1 - α) * αs (P + j) =
      (1 - α) * ∑ j ∈ Finset.range (k - P), αs (P + j) := by
    rw [Finset.mul_sum]
  rw [hsum_eq]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hlog_le : Real.log (2 * (M : ℝ) / (ε / 3)) ≤ (K : ℝ) := Nat.le_ceil _
  have hexp_le : Real.exp (-((1 - α) * ∑ j ∈ Finset.range (k - P), αs (P + j))) ≤
      Real.exp (-Real.log (2 * (M : ℝ) / (ε / 3))) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_neg (Real.log _), Real.exp_log (by positivity)] at hexp_le
  calc Real.exp (-((1 - α) * ∑ j ∈ Finset.range (k - P), αs (P + j))) * (M : ℝ)
      ≤ (2 * (M : ℝ) / (ε / 3))⁻¹ * (M : ℝ) :=
        mul_le_mul_of_nonneg_right hexp_le hM_pos.le
    _ = ε / 6 := by field_simp; ring

private lemma genVAM_step_dist_anchorHPPA {X : Type*} [MetricSpace X] {W : WSpaceStructure X}
    [W.IsWHyperbolic] {C : Set X} (hCconv : W.IsConvex C) {T : ℕ → C → C}
    (hT : ∀ n, LipschitzWith 1 (T n)) {f : C → C} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hf : ∀ x y : C, dist (f x : X) (f y : X) ≤ α * dist (x : X) (y : X))
    {αs : ℕ → ℝ} (hαs : ∀ n, αs n ∈ Icc (0 : ℝ) 1) (x₀ y : C) (k : ℕ) :
    let x := genVAMSeq W hCconv T f αs x₀
    let w := anchorHPPASeq W hCconv T αs (f y)
    dist (x (k + 1) : X) (w (k + 1) : X) ≤
      (1 - (1 - α) * αs k) * dist (x k : X) (w k : X) +
        (1 - α) * αs k * (α / (1 - α) * dist (w k : X) (y : X)) := by
  intro x w
  simp only [x, w, genVAMSeq_succ, anchorHPPASeq_succ,
    WSpaceStructure.restrict_combo_of_mem W hCconv _ _ (hαs k)]
  have hw4 := WSpaceStructure.IsWHyperbolic.dist_combo_combo_le (W := W)
    (T k (x k) : X) (f (x k) : X) (T k (w k) : X) (f y : X) (hαs k)
  have hTk : dist (T k (x k) : X) (T k (w k) : X) ≤ dist (x k : X) (w k : X) := by
    rw [← Subtype.dist_eq (T k (x k)) (T k (w k)), ← Subtype.dist_eq (x k) (w k)]
    exact ((hT k).dist_le_mul (x k) (w k)).trans_eq (by simp)
  have hfy : dist (f (x k) : X) (f y : X) ≤ α * dist (x k : X) (y : X) := hf (x k) y
  have htri : dist (x k : X) (y : X) ≤ dist (x k : X) (w k : X) + dist (w k : X) (y : X) :=
    dist_triangle _ _ _
  have h1α : 0 ≤ 1 - αs k := sub_nonneg.mpr (hαs k).2
  have hαk : 0 ≤ αs k := (hαs k).1
  have h1_α : 1 - α ≠ 0 := sub_ne_zero.mpr hα₁.ne'
  have hstep : (1 - αs k) * dist (x k : X) (w k : X) +
      αs k * (α * (dist (x k : X) (w k : X) + dist (w k : X) (y : X))) =
      (1 - (1 - α) * αs k) * dist (x k : X) (w k : X) +
        (1 - α) * αs k * (α / (1 - α) * dist (w k : X) (y : X)) := by
    field_simp; ring
  calc dist (W.combo (T k (x k)) (f (x k)) (αs k))
        (W.combo (T k (w k)) (f y) (αs k))
      ≤ (1 - αs k) * dist (T k (x k) : X) (T k (w k) : X) +
          αs k * dist (f (x k) : X) (f y : X) := hw4
    _ ≤ (1 - αs k) * dist (x k : X) (w k : X) +
          αs k * (α * (dist (x k : X) (w k : X) + dist (w k : X) (y : X))) := by
        gcongr
        exact hfy.trans (mul_le_mul_of_nonneg_left htri hα₀)
    _ = _ := hstep

private lemma genVAM_tail_bound_exact {X : Type*} [MetricSpace X] {W : WSpaceStructure X}
    [W.IsWHyperbolic] {C : Set X} (hCconv : W.IsConvex C) {M : ℕ} (hM : 1 ≤ M)
    (hCdiam : ∀ x y : C, dist (x : X) (y : X) ≤ M) {T : ℕ → C → C}
    (hT : ∀ n, LipschitzWith 1 (T n)) {f : C → C} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hf : ∀ x y : C, dist (f x : X) (f y : X) ≤ α * dist (x : X) (y : X))
    {αs : ℕ → ℝ} (hαs : ∀ n, αs n ∈ Icc (0 : ℝ) 1) {σ₁ : ℕ → ℕ}
    (hσ₁ : IsRateOfDivergence αs σ₁) (x₀ y : C) {ε : ℝ} (hε : 0 < ε)
    {P : ℕ} {g : ℕ → ℕ}
    (hw_stab : ∀ i ∈ Set.Icc P (max (g (viscosityBeta σ₁ α M (ε / 3) P))
        (viscosityBeta σ₁ α M (ε / 3) P)),
      dist (anchorHPPASeq W hCconv T αs (f y) i : X) (y : X) ≤ (1 - α) * (ε / 6)) :
    let N := viscosityBeta σ₁ α M (ε / 3) P
    ∀ i ∈ Set.Icc N (g N),
      dist (genVAMSeq W hCconv T f αs x₀ i : X) (y : X) ≤ ε / 2 := by
  intro N i hi
  set x := genVAMSeq W hCconv T f αs x₀
  set w := anchorHPPASeq W hCconv T αs (f y)
  set F0 : ℕ := max (g N) N
  have hi_mem : i ∈ Set.Icc P F0 := by
    have hPN : P ≤ N := le_viscosityBeta hαs hσ₁ hα₀ hα₁ M (ε / 3) P
    exact ⟨hPN.trans hi.1, hi.2.trans (le_max_left _ _)⟩
  obtain ⟨hPi, hexp_le⟩ :=
    exp_neg_sum_viscosityBeta_le hαs hσ₁ hα₀ hα₁ hM hε P i hi.1
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  set δ : ℝ := α * (ε / 6)
  let U_tr : ℕ → ℝ := fun m ↦ if m ≤ i then dist (x m : X) (w m : X) else 0
  let ε_tr : ℕ → ℝ := fun m ↦ if m < i then α / (1 - α) * dist (w m : X) (y : X) else 0
  have hU_tr : U_tr i = dist (x i : X) (w i : X) := ite_eq_left le_rfl
  have hU_P : U_tr P = dist (x P : X) (w P : X) := ite_eq_left hPi
  have hdec := max_sub_le_exp_neg_sum_mul_of_rec
    (U := U_tr) (θ := fun m ↦ (1 - α) * αs m) (ε := ε_tr) (N := P) (δ := δ)
    (fun m _ ↦ mul_nonneg h1α.le (hαs m).1)
    (fun m _ ↦ by nlinarith [(hαs m).1, (hαs m).2, hα₀, hα₁])
    (fun m hm ↦ by
      dsimp only [ε_tr]
      split_ifs with hmi
      · have hm_mem : m ∈ Set.Icc P F0 := ⟨hm, (hmi.le).trans hi_mem.2⟩
        have hw := hw_stab m hm_mem
        have hmul : α / (1 - α) * dist (w m : X) (y : X) ≤ α / (1 - α) * ((1 - α) * (ε / 6)) :=
          mul_le_mul_of_nonneg_left hw (div_nonneg hα₀ h1α.le)
        rw [← mul_assoc, div_mul_cancel₀ _ h1α.ne'] at hmul
        exact hmul
      · exact mul_nonneg hα₀ (by positivity))
    (fun m _ ↦ by
      rcases lt_or_ge m i with hmi | him
      · have hm1 : m + 1 ≤ i := hmi
        dsimp only [U_tr, ε_tr]
        rw [ite_eq_left hm1, ite_eq_left hmi.le, ite_eq_left hmi]
        exact genVAM_step_dist_anchorHPPA hCconv hT hα₀ hα₁ hf hαs x₀ y m
      · have hnot : ¬ m + 1 ≤ i := by omega
        dsimp only [U_tr, ε_tr]
        rw [ite_eq_right hnot, ite_eq_right (not_lt.mpr him), mul_zero, add_zero]
        exact mul_nonneg (by nlinarith [(hαs m).1, (hαs m).2, hα₀, hα₁])
          (by split_ifs <;> positivity))
    (i - P)
  rw [Nat.add_sub_of_le hPi, hU_tr, hU_P] at hdec
  have hmax_le_M : max (dist (x P : X) (w P : X) - δ) 0 ≤ (M : ℝ) := by
    refine max_le ?_ (Nat.cast_nonneg M)
    have hdiam := hCdiam (x P) (w P)
    have hδ0 : 0 ≤ δ := mul_nonneg hα₀ (by positivity)
    linarith
  have hexp_prod : Real.exp (-∑ j ∈ Finset.range (i - P), (1 - α) * αs (P + j)) *
      max (dist (x P : X) (w P : X) - δ) 0 ≤ ε / 6 :=
    (mul_le_mul_of_nonneg_left hmax_le_M (Real.exp_pos _).le).trans hexp_le
  have hxw_le : dist (x i : X) (w i : X) ≤ ε / 6 + δ := by
    have h1 : dist (x i : X) (w i : X) - δ ≤ max (dist (x i : X) (w i : X) - δ) 0 := le_max_left _ _
    linarith
  have hδ_le : δ ≤ ε / 6 := by
    dsimp only [δ]
    nlinarith [hα₁]
  have hwi_le : dist (w i : X) (y : X) ≤ ε / 6 := by
    have h1 := hw_stab i hi_mem
    have h2 : (1 - α) * (ε / 6) ≤ 1 * (ε / 6) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have htri := dist_triangle (x i : X) (w i : X) (y : X)
  linarith

/-- **Kohlenbach--Pinto Quantitative Translation Theorem**: under uniform metastability $\Phi_M$
of the anchor HPPA sequences $(w_n(x))$, for every $\varepsilon > 0$, $n \in \mathbb{N}$, and
$g : \mathbb{N} \to \mathbb{N}$, there exist $N \in [n, \Psi(\varepsilon, g, n)]$,
$P \in [n, N]$, and $y \in C$ such that $d(y, w_P(f(y))) \le \varepsilon$ and
$d(x_i, y) \le \varepsilon / 2$ for all $i \in [N, g(N)]$. -/
theorem exists_mem_Icc_dist_genVAM_le {X : Type*} [MetricSpace X] {W : WSpaceStructure X}
    [W.IsWHyperbolic] {C : Set X} (hCconv : W.IsConvex C) {M : ℕ} (hM : 1 ≤ M)
    (hCdiam : ∀ x y : C, dist (x : X) (y : X) ≤ M) {T : ℕ → C → C}
    (hT : ∀ n, LipschitzWith 1 (T n)) {f : C → C} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hf : ∀ x y : C, dist (f x : X) (f y : X) ≤ α * dist (x : X) (y : X))
    {αs : ℕ → ℝ} (hαs : ∀ n, αs n ∈ Icc (0 : ℝ) 1) {σ₁ : ℕ → ℕ}
    (hσ₁ : IsRateOfDivergence αs σ₁) {Φ_M : ℕ → (ℕ → ℕ) → ℕ}
    (hΦ : ∀ x : C, IsRateOfMetastability (fun n ↦ (anchorHPPASeq W hCconv T αs x n : X)) Φ_M)
    (x₀ : C) {ε : ℝ} (hε : 0 < ε) (g : ℕ → ℕ) (n : ℕ) :
    ∃ N ∈ Set.Icc n (viscosityPsi Φ_M σ₁ α M ε g n), ∃ P ∈ Set.Icc n N, ∃ y : C,
      dist (y : X) (anchorHPPASeq W hCconv T αs (f y) P : X) ≤ ε ∧
        ∀ i ∈ Set.Icc N (g N),
          dist (genVAMSeq W hCconv T f αs x₀ i : X) (y : X) ≤ ε / 2 := by
  classical
  set εtilde : ℝ := ε * (1 - α) / 9
  set ε₀ : ℝ := εtilde * (1 - α) / 2
  set L : ℕ := if α = 0 then 0 else Nat.ceil (Real.logb α (εtilde / (2 * (M : ℝ))))
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hεtilde_pos : 0 < εtilde := by positivity
  have hε₀_pos : 0 < ε₀ := by positivity
  let F_it := viscosityFIter Φ_M σ₁ α M ε ε₀ g
  let Ψ_it := viscosityPsiIter Φ_M σ₁ α M ε ε₀ g L n
  rcases eq_or_lt_of_le hα₀ with rfl | hα_pos
  · have hΨ_eq : viscosityPsi Φ_M σ₁ 0 M ε g n =
        viscosityBeta σ₁ 0 M (ε / 3) (viscosityPhiTilde Φ_M ε₀ (F_it 0) n) := by
      dsimp [viscosityPsi]
      rw [ite_eq_left rfl, viscosityPsiIter_succ, viscosityPsiIter_zero, Nat.sub_zero]
    obtain ⟨P₁, hP₁_mem, hP₁⟩ :=
      exists_mem_Icc_viscosityPhiTilde (hΦ (f x₀)) hε₀_pos (F_it 0) n
    set y : C := anchorHPPASeq W hCconv T αs (f x₀) P₁
    set N : ℕ := viscosityBeta σ₁ 0 M (ε / 3) P₁
    have hfy_eq : f y = f x₀ := by
      have h0 : dist (f y : X) (f x₀ : X) ≤ 0 := by simpa using hf y x₀
      exact Subtype.ext (dist_le_zero.mp h0)
    have hPN : P₁ ≤ N := le_viscosityBeta hαs hσ₁ le_rfl hα₁ M (ε / 3) P₁
    have hN_le : N ≤ viscosityPsi Φ_M σ₁ 0 M ε g n := by
      rw [hΨ_eq]
      exact viscosityBeta_mono σ₁ 0 hα₁ M (ε / 3) hP₁_mem.2
    refine ⟨N, ⟨hP₁_mem.1.trans hPN, hN_le⟩, P₁, ⟨hP₁_mem.1, hPN⟩, y, ?_, ?_⟩
    · rw [hfy_eq]
      simpa [y] using hε.le
    · refine genVAM_tail_bound_exact hCconv hM hCdiam hT le_rfl hα₁ hf hαs hσ₁ x₀ y hε ?_
      intro i hi
      rw [hfy_eq]
      have hi' : i ∈ Set.Icc P₁ (F_it 0 P₁) := by
        dsimp [F_it]; rw [viscosityFIter_zero]; exact hi
      have hmax_le : viscosityBeta σ₁ 0 M (ε / 3) P₁ ≤ F_it 0 P₁ := by
        dsimp [F_it]; rw [viscosityFIter_zero]; exact le_max_right _ _
      have h_le := hP₁ i hi' P₁ ⟨le_rfl, (le_viscosityBeta hαs hσ₁ le_rfl hα₁ M (ε / 3) P₁).trans
        hmax_le⟩
      have hε₀_le : ε₀ ≤ (1 - 0) * (ε / 6) := by
        dsimp [ε₀, εtilde]
        linarith
      exact h_le.trans hε₀_le
  · have hind : ∀ m ≤ L + 1, ∃ (P : ℕ → ℕ) (z : ℕ → C),
        P 0 = n ∧ z 0 = x₀ ∧
        (∀ i < m, P i ≤ P (i + 1) ∧ P (i + 1) ≤ Ψ_it (i + 1) ∧
          P (i + 1) ≤ viscosityPhiTilde Φ_M ε₀ (F_it (L - i)) (P i) ∧
          (∀ a ∈ Set.Icc (P (i + 1)) (F_it (L - i) (P (i + 1))),
            ∀ b ∈ Set.Icc (P (i + 1)) (F_it (L - i) (P (i + 1))),
              dist (anchorHPPASeq W hCconv T αs (f (z i)) a : X)
                (anchorHPPASeq W hCconv T αs (f (z i)) b : X) ≤ ε₀) ∧
          z (i + 1) = anchorHPPASeq W hCconv T αs (f (z i)) (P (i + 1))) := by
      intro m
      induction m with
      | zero =>
        intro _
        exact ⟨fun _ ↦ n, fun _ ↦ x₀, rfl, rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
      | succ m ih =>
        intro hm
        obtain ⟨P, z, hP0, hz0, hprev⟩ := ih (Nat.le_of_succ_le hm)
        have hPm_le : P m ≤ Ψ_it m := by
          cases m with
          | zero => exact hP0.le
          | succ k => exact (hprev k (Nat.lt_succ_self k)).2.1
        obtain ⟨P', hP'mem, hP'⟩ :=
          exists_mem_Icc_viscosityPhiTilde (hΦ (f (z m))) hε₀_pos (F_it (L - m)) (P m)
        have hΨ_step : P' ≤ Ψ_it (m + 1) := by
          have hmono := viscosityPhiTilde_mono Φ_M ε₀ (F_it (L - m)) hPm_le
          dsimp only [Ψ_it]
          rw [viscosityPsiIter_succ]
          exact hP'mem.2.trans hmono
        let P₁ : ℕ → ℕ := fun k ↦ if k = m + 1 then P' else P k
        let z₁ : ℕ → C := fun k ↦ if k = m + 1 then
          anchorHPPASeq W hCconv T αs (f (z m)) P' else z k
        refine ⟨P₁, z₁, by simp [P₁, hP0], by simp [z₁, hz0], fun i hi ↦ ?_⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
        · have hi1 : i ≠ m + 1 := by omega
          have hi2 : i + 1 ≠ m + 1 := by omega
          have hp := hprev i hilt
          simp only [P₁, z₁, hi1, hi2, ↓reduceIte]
          exact hp
        · have hi_ne : i ≠ i + 1 := by omega
          simp only [P₁, z₁, hi_ne, ↓reduceIte]
          exact ⟨hP'mem.1, hΨ_step, hP'mem.2, hP', trivial⟩
    obtain ⟨P, z, hP0, _, hstep⟩ := hind (L + 1) le_rfl
    have hstep_dist : ∀ i < L,
        dist (z (i + 2) : X) (z (i + 1) : X) ≤ α * dist (z (i + 1) : X) (z i : X) + ε₀ := by
      intro i hiL
      have h1 := hstep i (by omega)
      have h2 := hstep (i + 1) (by omega)
      have hz2 : z (i + 2) = anchorHPPASeq W hCconv T αs (f (z (i + 1))) (P (i + 2)) := h2.2.2.2.2
      have hP2_mem : P (i + 2) ∈ Set.Icc (P (i + 1)) (F_it (L - i) (P (i + 1))) := by
        refine ⟨h2.1, ?_⟩
        have hsub : L - i = (L - (i + 1)) + 1 := by omega
        have hFi : F_it (L - i) (P (i + 1)) =
            max (F_it 0 (P (i + 1)))
              (viscosityPhiTilde Φ_M ε₀ (F_it (L - (i + 1))) (P (i + 1))) := by
          dsimp only [F_it]
          rw [hsub, viscosityFIter_succ]
        rw [hFi]
        exact h2.2.2.1.trans (le_max_right _ _)
      have hP1_mem : P (i + 1) ∈ Set.Icc (P (i + 1)) (F_it (L - i) (P (i + 1))) :=
        ⟨le_rfl, h2.1.trans hP2_mem.2⟩
      have hstab := h1.2.2.2.1 (P (i + 2)) hP2_mem (P (i + 1)) hP1_mem
      rw [← h1.2.2.2.2] at hstab
      have hlip := dist_anchorHPPASeq_le W hCconv hT hαs (f (z (i + 1))) (f (z i)) (P (i + 2))
      have hfz := hf (z (i + 1)) (z i)
      rw [← hz2] at hlip
      have htri := dist_triangle (z (i + 2) : X)
        (anchorHPPASeq W hCconv T αs (f (z i)) (P (i + 2)) : X) (z (i + 1) : X)
      linarith
    have hgeom_bound : ∀ i ≤ L,
        dist (z (i + 1) : X) (z i : X) ≤
          α ^ i * (M : ℝ) + ε₀ * ∑ j ∈ Finset.range i, α ^ j := by
      intro i
      induction i with
      | zero =>
        intro _
        simpa using hCdiam (z 1) (z 0)
      | succ i ih =>
        intro hiL
        have ih' := ih (Nat.le_of_succ_le hiL)
        have hs := hstep_dist i hiL
        have hmul := mul_le_mul_of_nonneg_left ih' hα₀
        rw [Finset.sum_range_succ']
        have hsum_step : α * (ε₀ * ∑ j ∈ Finset.range i, α ^ j) =
            ε₀ * ∑ j ∈ Finset.range i, α ^ (j + 1) := by
          rw [← mul_assoc, mul_comm α ε₀, mul_assoc]
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ (pow_succ' α j).symm
        calc dist (z (i + 1 + 1) : X) (z (i + 1) : X)
            ≤ α * dist (z (i + 1) : X) (z i : X) + ε₀ := hs
          _ ≤ α * (α ^ i * (M : ℝ) + ε₀ * ∑ j ∈ Finset.range i, α ^ j) + ε₀ := by linarith
          _ = α ^ (i + 1) * (M : ℝ) +
                ε₀ * (∑ j ∈ Finset.range i, α ^ (j + 1) + α ^ 0) := by
              rw [mul_add, ← mul_assoc, hsum_step, pow_zero, pow_succ']
              ring
    have hL_bound := hgeom_bound L le_rfl
    have hαL_le : α ^ L * (M : ℝ) ≤ εtilde / 2 := by
      rcases le_or_gt (1 : ℝ) (εtilde / (2 * (M : ℝ))) with hbig | hsmall
      · have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
        have hαL_le1 : α ^ L ≤ 1 := pow_le_one₀ hα₀ hα₁.le
        have h1 : (M : ℝ) ≤ εtilde / 2 := by
          rw [le_div_iff₀ (mul_pos two_pos hM_pos), one_mul] at hbig
          linarith
        nlinarith
      · have hL_eq : L = Nat.ceil (Real.logb α (εtilde / (2 * (M : ℝ)))) := ite_eq_right hα_pos.ne'
        have hlogb_le : Real.logb α (εtilde / (2 * (M : ℝ))) ≤ (L : ℝ) := by
          rw [hL_eq]; exact Nat.le_ceil _
        have hlogα_neg : Real.log α < 0 := Real.log_neg hα_pos hα₁
        have hmul_log : (L : ℝ) * Real.log α ≤ Real.log (εtilde / (2 * (M : ℝ))) := by
          rw [Real.logb] at hlogb_le
          have h1 := mul_le_mul_of_nonpos_right hlogb_le hlogα_neg.le
          rwa [div_mul_cancel₀ _ hlogα_neg.ne] at h1
        have hexp_le : Real.exp ((L : ℝ) * Real.log α) ≤ εtilde / (2 * (M : ℝ)) := by
          calc Real.exp ((L : ℝ) * Real.log α)
              ≤ Real.exp (Real.log (εtilde / (2 * (M : ℝ)))) := Real.exp_le_exp.mpr hmul_log
            _ = εtilde / (2 * (M : ℝ)) := Real.exp_log (by positivity)
        have hrpow : α ^ L = Real.exp ((L : ℝ) * Real.log α) := by
          rw [← Real.rpow_natCast α L, Real.rpow_def_of_pos hα_pos, mul_comm]
        rw [hrpow]
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
        calc Real.exp ((L : ℝ) * Real.log α) * (M : ℝ)
            ≤ (εtilde / (2 * (M : ℝ))) * (M : ℝ) :=
              mul_le_mul_of_nonneg_right hexp_le hM_pos.le
          _ = εtilde / 2 := by field_simp
    have hsum_geom : ε₀ * ∑ j ∈ Finset.range L, α ^ j ≤ εtilde / 2 := by
      have hgeom_eq : ∑ j ∈ Finset.range L, α ^ j = (1 - α ^ L) / (1 - α) := by
        rw [geom_sum_eq hα₁.ne]
        have hne1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα₁.ne
        have hne2 : 1 - α ≠ 0 := h1α.ne'
        field_simp; ring
      have hle_inv : ∑ j ∈ Finset.range L, α ^ j ≤ 1 / (1 - α) := by
        rw [hgeom_eq]
        refine div_le_div_of_nonneg_right ?_ h1α.le
        linarith [pow_nonneg hα₀ L]
      have hmul := mul_le_mul_of_nonneg_left hle_inv hε₀_pos.le
      have hrhs : ε₀ * (1 / (1 - α)) = εtilde / 2 := by
        dsimp [ε₀]; field_simp
      linarith
    have hstepL : dist (z L : X) (z (L + 1) : X) ≤ εtilde := by
      rw [dist_comm]
      linarith
    set P_star : ℕ := P (L + 1)
    set y : C := z L
    set N : ℕ := viscosityBeta σ₁ α M (ε / 3) P_star
    have hL_lt : L < L + 1 := Nat.lt_succ_self L
    have hPL_step := hstep L hL_lt
    have hn_le_P : n ≤ P_star := by
      have hmono : ∀ i ≤ L + 1, n ≤ P i := fun i ↦ by
        induction i with
        | zero => intro _; exact hP0.ge
        | succ k ihk =>
          intro hk
          exact (ihk (Nat.le_of_succ_le hk)).trans (hstep k hk).1
      exact hmono (L + 1) le_rfl
    have hPN : P_star ≤ N := le_viscosityBeta hαs hσ₁ hα₀ hα₁ M (ε / 3) P_star
    have hN_le : N ≤ viscosityPsi Φ_M σ₁ α M ε g n := by
      have hΨ_def : viscosityPsi Φ_M σ₁ α M ε g n = viscosityBeta σ₁ α M (ε / 3) (Ψ_it (L + 1)) :=
        rfl
      rw [hΨ_def]
      exact viscosityBeta_mono σ₁ α hα₁ M (ε / 3) hPL_step.2.1
    refine ⟨N, ⟨hn_le_P.trans hPN, hN_le⟩, P_star, ⟨hn_le_P, hPN⟩, y, ?_, ?_⟩
    · rw [← hPL_step.2.2.2.2]
      refine hstepL.trans ?_
      dsimp [εtilde]
      nlinarith
    · refine genVAM_tail_bound_exact hCconv hM hCdiam hT hα₀ hα₁ hf hαs hσ₁ x₀ y hε ?_
      intro i hi
      have hLsub : L - L = 0 := Nat.sub_self L
      have hF0_eq : F_it (L - L) P_star =
          max (g (viscosityBeta σ₁ α M (ε / 3) P_star)) (viscosityBeta σ₁ α M (ε / 3) P_star) := by
        dsimp only [F_it]; rw [hLsub, viscosityFIter_zero]
      have hi' : i ∈ Set.Icc P_star (F_it (L - L) P_star) := by
        rw [hF0_eq]; exact hi
      have hP'_mem : P_star ∈ Set.Icc P_star (F_it (L - L) P_star) := by
        rw [hF0_eq]
        exact ⟨le_rfl, (le_viscosityBeta hαs hσ₁ hα₀ hα₁ M (ε / 3) P_star).trans (le_max_right _ _)⟩
      have hstab := hPL_step.2.2.2.1 i hi' P_star hP'_mem
      rw [← hPL_step.2.2.2.2] at hstab
      have htri := dist_triangle (anchorHPPASeq W hCconv T αs (f y) i : X) (z (L + 1) : X) (y : X)
      have hsum_eps : ε₀ + εtilde ≤ (1 - α) * (ε / 6) := by
        have hid : (1 - α) * (ε / 6) - (ε₀ + εtilde) = ε * (1 - α) * α / 18 := by
          dsimp [ε₀, εtilde]; ring
        have hnn : 0 ≤ ε * (1 - α) * α / 18 := by positivity
        linarith
      rw [dist_comm (z (L + 1) : X) (y : X)] at htri
      linarith

/-- **Rate of Metastability for `genVAMSeq`**: $\Omega(k, g) = \Psi((k + 1)^{-1}, \tilde{g}, 0)$
is a rate of metastability for the generalized viscosity approximation sequence $(x_n)$. -/
theorem isRateOfMetastability_genVAM {X : Type*} [MetricSpace X] {W : WSpaceStructure X}
    [W.IsWHyperbolic] {C : Set X} (hCconv : W.IsConvex C) {M : ℕ} (hM : 1 ≤ M)
    (hCdiam : ∀ x y : C, dist (x : X) (y : X) ≤ M) {T : ℕ → C → C}
    (hT : ∀ n, LipschitzWith 1 (T n)) {f : C → C} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hf : ∀ x y : C, dist (f x : X) (f y : X) ≤ α * dist (x : X) (y : X))
    {αs : ℕ → ℝ} (hαs : ∀ n, αs n ∈ Icc (0 : ℝ) 1) {σ₁ : ℕ → ℕ}
    (hσ₁ : IsRateOfDivergence αs σ₁) {Φ_M : ℕ → (ℕ → ℕ) → ℕ}
    (hΦ : ∀ x : C, IsRateOfMetastability (fun n ↦ (anchorHPPASeq W hCconv T αs x n : X)) Φ_M)
    (x₀ : C) :
    IsRateOfMetastability (fun n ↦ (genVAMSeq W hCconv T f αs x₀ n : X))
      (viscosityMetaRate Φ_M σ₁ α M) := by
  intro k g
  obtain ⟨N, hNmem, _, _, y, _, hy_dist⟩ :=
    exists_mem_Icc_dist_genVAM_le hCconv hM hCdiam hT hα₀ hα₁ hf hαs hσ₁ hΦ x₀
      (by positivity : 0 < 1 / ((k : ℝ) + 1)) (funPlus g) 0
  refine ⟨N, hNmem.2, fun i hi j hj ↦ ?_⟩
  have h1 := hy_dist i hi
  have h2 := hy_dist j hj
  have htri := dist_triangle (genVAMSeq W hCconv T f αs x₀ i : X) (y : X)
    (genVAMSeq W hCconv T f αs x₀ j : X)
  rw [dist_comm (y : X) (genVAMSeq W hCconv T f αs x₀ j : X)] at htri
  linarith

private lemma dist_genVAMSeq_anchorHPPASeq_fx0_le {X : Type*} [MetricSpace X]
    {W : WSpaceStructure X} [W.IsWHyperbolic] {C : Set X} (hCconv : W.IsConvex C) {M : ℕ}
    {T : ℕ → C → C} (hT : ∀ n, LipschitzWith 1 (T n)) {f : C → C} {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hf : ∀ x y : C, dist (f x : X) (f y : X) ≤ α * dist (x : X) (y : X))
    {αs : ℕ → ℝ} (hαs : ∀ n, αs n ∈ Icc (0 : ℝ) 1) (x₀ : C)
    (hM_orbit : ∀ n, dist (x₀ : X) (anchorHPPASeq W hCconv T αs (f x₀) n : X) ≤ (M : ℝ))
    (n : ℕ) :
    dist (genVAMSeq W hCconv T f αs x₀ n : X)
      (anchorHPPASeq W hCconv T αs (f x₀) n : X) ≤ (M : ℝ) / (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  induction n with
  | zero =>
    rw [genVAMSeq_zero]
    have h0 : dist (x₀ : X) (anchorHPPASeq W hCconv T αs (f x₀) 0 : X) ≤ (M : ℝ) := hM_orbit 0
    have hle : (M : ℝ) ≤ (M : ℝ) / (1 - α) := by
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      exact le_div_self hM_nn h1α (by linarith)
    exact h0.trans hle
  | succ k ih =>
    have hstep := genVAM_step_dist_anchorHPPA hCconv hT hα₀ hα₁ hf hαs x₀ x₀ k
    have hwk : dist (anchorHPPASeq W hCconv T αs (f x₀) k : X) (x₀ : X) ≤ (M : ℝ) := by
      rw [dist_comm]
      exact hM_orbit k
    have hmul : (1 - α) * αs k * (α / (1 - α) *
        dist (anchorHPPASeq W hCconv T αs (f x₀) k : X) (x₀ : X)) ≤
        (1 - α) * αs k * (α * (M : ℝ) / (1 - α)) := by
      have h1 : α / (1 - α) * dist (anchorHPPASeq W hCconv T αs (f x₀) k : X) (x₀ : X) ≤
          α / (1 - α) * (M : ℝ) :=
        mul_le_mul_of_nonneg_left hwk (div_nonneg hα₀ h1α.le)
      have h2 : α / (1 - α) * (M : ℝ) = α * (M : ℝ) / (1 - α) := div_mul_eq_mul_div α (1 - α) M
      rw [← h2]
      exact mul_le_mul_of_nonneg_left h1 (mul_nonneg h1α.le (hαs k).1)
    have hcoef_nn : 0 ≤ 1 - (1 - α) * αs k := by nlinarith [(hαs k).1, (hαs k).2, hα₀, hα₁]
    have h1 : (1 - (1 - α) * αs k) * dist (genVAMSeq W hCconv T f αs x₀ k : X)
        (anchorHPPASeq W hCconv T αs (f x₀) k : X) ≤
        (1 - (1 - α) * αs k) * ((M : ℝ) / (1 - α)) :=
      mul_le_mul_of_nonneg_left ih hcoef_nn
    have h2 : (1 - (1 - α) * αs k) * ((M : ℝ) / (1 - α)) +
        (1 - α) * αs k * (α * (M : ℝ) / (1 - α)) ≤ (M : ℝ) / (1 - α) := by
      have hid : (M : ℝ) / (1 - α) - ((1 - (1 - α) * αs k) * ((M : ℝ) / (1 - α)) +
          (1 - α) * αs k * (α * (M : ℝ) / (1 - α))) =
          (1 - α) * αs k * (M : ℝ) := by
        field_simp; ring
      have hnn : 0 ≤ (1 - α) * αs k * (M : ℝ) :=
        mul_nonneg (mul_nonneg h1α.le (hαs k).1) (Nat.cast_nonneg M)
      linarith
    linarith

/-- **Unbounded Kohlenbach--Pinto Quantitative Translation Theorem**: without assuming boundedness
of $C$, if $M \in \mathbb{N}^*$ bounds $\{d(x_0, w_n(f(x_0))) \mid n \in \mathbb{N}\}$ and
$\Phi_{\tilde{M}}$ is a uniform rate of metastability for $(w_n(x))$ over all $x \in C$ with
$d(x, x_0) \le \tilde{M} \coloneqq \lceil 2 M / (1 - \alpha) \rceil$, then for every
$\varepsilon > 0$, $g : \mathbb{N} \to \mathbb{N}$, and $n \in \mathbb{N}$, there exist
$N \in [n, \Psi_{\tilde{M}}(\varepsilon, g, n)]$, $P \in [n, N]$, and $y \in C$ with
$d(y, x_0) \le M / (1 - \alpha)$ such that $d(y, w_P(f(y))) \le \varepsilon$ and
$d(x_i, y) \le \varepsilon / 2$ for all $i \in [N, g(N)]$. -/
theorem exists_mem_Icc_dist_genVAM_unbounded_le {X : Type*} [MetricSpace X]
    {W : WSpaceStructure X} [W.IsWHyperbolic] {C : Set X} (hCconv : W.IsConvex C)
    {M : ℕ} (hM : 1 ≤ M) {T : ℕ → C → C} (hT : ∀ n, LipschitzWith 1 (T n))
    {f : C → C} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hf : ∀ x y : C, dist (f x : X) (f y : X) ≤ α * dist (x : X) (y : X))
    {αs : ℕ → ℝ} (hαs : ∀ n, αs n ∈ Icc (0 : ℝ) 1) {σ₁ : ℕ → ℕ}
    (hσ₁ : IsRateOfDivergence αs σ₁) (x₀ : C)
    (hM_orbit : ∀ n, dist (x₀ : X) (anchorHPPASeq W hCconv T αs (f x₀) n : X) ≤ (M : ℝ))
    {Φ_M : ℕ → (ℕ → ℕ) → ℕ}
    (hΦ : ∀ x : C, dist (x : X) (x₀ : X) ≤ (Nat.ceil (2 * (M : ℝ) / (1 - α)) : ℝ) →
      IsRateOfMetastability (fun n ↦ (anchorHPPASeq W hCconv T αs x n : X)) Φ_M)
    {ε : ℝ} (hε : 0 < ε) (g : ℕ → ℕ) (n : ℕ) :
    let Mtilde := Nat.ceil (2 * (M : ℝ) / (1 - α))
    ∃ N ∈ Set.Icc n (viscosityPsi Φ_M σ₁ α Mtilde ε g n), ∃ P ∈ Set.Icc n N, ∃ y : C,
      dist (y : X) (x₀ : X) ≤ (M : ℝ) / (1 - α) ∧
        dist (y : X) (anchorHPPASeq W hCconv T αs (f y) P : X) ≤ ε ∧
        ∀ i ∈ Set.Icc N (g N),
          dist (genVAMSeq W hCconv T f αs x₀ i : X) (y : X) ≤ ε / 2 := by
  classical
  intro Mtilde
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hM_pos : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMtilde_ge : 2 * (M : ℝ) / (1 - α) ≤ (Mtilde : ℝ) := Nat.le_ceil _
  have hMtilde_pos : 1 ≤ Mtilde := by
    have h2 : (2 : ℝ) ≤ 2 * (M : ℝ) / (1 - α) := by
      have h1 : (2 : ℝ) ≤ 2 * (M : ℝ) := by linarith
      exact h1.trans (le_div_self (by positivity) h1α (by linarith))
    have hpos : (0 : ℝ) < 2 * (M : ℝ) / (1 - α) := by linarith
    exact Nat.one_le_ceil_iff.mpr hpos
  have hfx0_dist : dist (f x₀ : X) (x₀ : X) ≤ (M : ℝ) := by
    rw [dist_comm]
    simpa only [anchorHPPASeq_zero] using hM_orbit 0
  have hfx_ball : ∀ z : C, dist (z : X) (x₀ : X) ≤ (M : ℝ) / (1 - α) →
      dist (f z : X) (x₀ : X) ≤ (Mtilde : ℝ) := fun z hz ↦ by
    have h1 := dist_triangle (f z : X) (f x₀ : X) (x₀ : X)
    have h2 := hf z x₀
    have h3 : α * ((M : ℝ) / (1 - α)) + (M : ℝ) = (M : ℝ) / (1 - α) := by field_simp; ring
    have h4 : (M : ℝ) / (1 - α) ≤ (Mtilde : ℝ) := by
      have hle2 : (M : ℝ) / (1 - α) ≤ 2 * (M : ℝ) / (1 - α) :=
        div_le_div_of_nonneg_right (by linarith) h1α.le
      exact hle2.trans hMtilde_ge
    nlinarith
  have hw_ball : ∀ (z : C) (q : ℕ), dist (z : X) (x₀ : X) ≤ (M : ℝ) / (1 - α) →
      dist (anchorHPPASeq W hCconv T αs (f z) q : X) (x₀ : X) ≤ (M : ℝ) / (1 - α) :=
    fun z q hz ↦ by
      have htri := dist_triangle (anchorHPPASeq W hCconv T αs (f z) q : X)
        (anchorHPPASeq W hCconv T αs (f x₀) q : X) (x₀ : X)
      have hlip := dist_anchorHPPASeq_le W hCconv hT hαs (f z) (f x₀) q
      have hfz := hf z x₀
      have horb : dist (anchorHPPASeq W hCconv T αs (f x₀) q : X) (x₀ : X) ≤ (M : ℝ) := by
        rw [dist_comm]; exact hM_orbit q
      have hid : α * ((M : ℝ) / (1 - α)) + (M : ℝ) = (M : ℝ) / (1 - α) := by field_simp; ring
      nlinarith
  have hxw_bound : ∀ (y : C) (P : ℕ), dist (y : X) (x₀ : X) ≤ (M : ℝ) / (1 - α) →
      dist (genVAMSeq W hCconv T f αs x₀ P : X)
        (anchorHPPASeq W hCconv T αs (f y) P : X) ≤ (Mtilde : ℝ) := fun y P hy ↦ by
    have h1 := dist_genVAMSeq_anchorHPPASeq_fx0_le hCconv hT hα₀ hα₁ hf hαs x₀ hM_orbit P
    have h2 := dist_anchorHPPASeq_le W hCconv hT hαs (f x₀) (f y) P
    have h3 : dist (f x₀ : X) (f y : X) ≤ α * ((M : ℝ) / (1 - α)) := by
      rw [dist_comm (f x₀ : X) (f y : X)]
      exact (hf y x₀).trans (mul_le_mul_of_nonneg_left hy hα₀)
    have htri := dist_triangle (genVAMSeq W hCconv T f αs x₀ P : X)
      (anchorHPPASeq W hCconv T αs (f x₀) P : X)
      (anchorHPPASeq W hCconv T αs (f y) P : X)
    have hsum : (M : ℝ) / (1 - α) + α * ((M : ℝ) / (1 - α)) ≤ (Mtilde : ℝ) := by
      have hid : (M : ℝ) / (1 - α) + α * ((M : ℝ) / (1 - α)) = (1 + α) * (M : ℝ) / (1 - α) := by
        ring
      rw [hid]
      have hle2 : (1 + α) * (M : ℝ) / (1 - α) ≤ 2 * (M : ℝ) / (1 - α) :=
        div_le_div_of_nonneg_right (by nlinarith [hα₁, hM_pos]) h1α.le
      exact hle2.trans hMtilde_ge
    linarith
  have htail_unb : ∀ (y : C) (P : ℕ), dist (y : X) (x₀ : X) ≤ (M : ℝ) / (1 - α) →
      (∀ i ∈ Set.Icc P (max (g (viscosityBeta σ₁ α Mtilde (ε / 3) P))
          (viscosityBeta σ₁ α Mtilde (ε / 3) P)),
        dist (anchorHPPASeq W hCconv T αs (f y) i : X) (y : X) ≤ (1 - α) * (ε / 6)) →
      let N := viscosityBeta σ₁ α Mtilde (ε / 3) P
      ∀ i ∈ Set.Icc N (g N),
        dist (genVAMSeq W hCconv T f αs x₀ i : X) (y : X) ≤ ε / 2 := by
    intro y P hy hw_stab N i hi
    set x := genVAMSeq W hCconv T f αs x₀
    set w := anchorHPPASeq W hCconv T αs (f y)
    set F0 : ℕ := max (g N) N
    have hi_mem : i ∈ Set.Icc P F0 := by
      have hPN : P ≤ N := le_viscosityBeta hαs hσ₁ hα₀ hα₁ Mtilde (ε / 3) P
      exact ⟨hPN.trans hi.1, hi.2.trans (le_max_left _ _)⟩
    obtain ⟨hPi, hexp_le⟩ :=
      exp_neg_sum_viscosityBeta_le hαs hσ₁ hα₀ hα₁ hMtilde_pos hε P i hi.1
    set δ : ℝ := α * (ε / 6)
    let U_tr : ℕ → ℝ := fun m ↦ if m ≤ i then dist (x m : X) (w m : X) else 0
    let ε_tr : ℕ → ℝ := fun m ↦ if m < i then α / (1 - α) * dist (w m : X) (y : X) else 0
    have hU_tr : U_tr i = dist (x i : X) (w i : X) := ite_eq_left le_rfl
    have hU_P : U_tr P = dist (x P : X) (w P : X) := ite_eq_left hPi
    have hdec := max_sub_le_exp_neg_sum_mul_of_rec
      (U := U_tr) (θ := fun m ↦ (1 - α) * αs m) (ε := ε_tr) (N := P) (δ := δ)
      (fun m _ ↦ mul_nonneg h1α.le (hαs m).1)
      (fun m _ ↦ by nlinarith [(hαs m).1, (hαs m).2, hα₀, hα₁])
      (fun m hm ↦ by
        dsimp only [ε_tr]
        split_ifs with hmi
        · have hm_mem : m ∈ Set.Icc P F0 := ⟨hm, (hmi.le).trans hi_mem.2⟩
          have hw := hw_stab m hm_mem
          have hmul : α / (1 - α) * dist (w m : X) (y : X) ≤ α / (1 - α) * ((1 - α) * (ε / 6)) :=
            mul_le_mul_of_nonneg_left hw (div_nonneg hα₀ h1α.le)
          rw [← mul_assoc, div_mul_cancel₀ _ h1α.ne'] at hmul
          exact hmul
        · exact mul_nonneg hα₀ (by positivity))
      (fun m _ ↦ by
        rcases lt_or_ge m i with hmi | him
        · have hm1 : m + 1 ≤ i := hmi
          dsimp only [U_tr, ε_tr]
          rw [ite_eq_left hm1, ite_eq_left hmi.le, ite_eq_left hmi]
          exact genVAM_step_dist_anchorHPPA hCconv hT hα₀ hα₁ hf hαs x₀ y m
        · have hnot : ¬ m + 1 ≤ i := by omega
          dsimp only [U_tr, ε_tr]
          rw [ite_eq_right hnot, ite_eq_right (not_lt.mpr him), mul_zero, add_zero]
          exact mul_nonneg (by nlinarith [(hαs m).1, (hαs m).2, hα₀, hα₁])
            (by split_ifs <;> positivity))
      (i - P)
    rw [Nat.add_sub_of_le hPi, hU_tr, hU_P] at hdec
    have hmax_le_M : max (dist (x P : X) (w P : X) - δ) 0 ≤ (Mtilde : ℝ) := by
      refine max_le ?_ (Nat.cast_nonneg Mtilde)
      have hdiam := hxw_bound y P hy
      have hδ0 : 0 ≤ δ := mul_nonneg hα₀ (by positivity)
      linarith
    have hexp_prod : Real.exp (-∑ j ∈ Finset.range (i - P), (1 - α) * αs (P + j)) *
        max (dist (x P : X) (w P : X) - δ) 0 ≤ ε / 6 :=
      (mul_le_mul_of_nonneg_left hmax_le_M (Real.exp_pos _).le).trans hexp_le
    have hxw_le : dist (x i : X) (w i : X) ≤ ε / 6 + δ := by
      have h1 : dist (x i : X) (w i : X) - δ ≤ max (dist (x i : X) (w i : X) - δ) 0 :=
        le_max_left _ _
      linarith
    have hδ_le : δ ≤ ε / 6 := by
      dsimp only [δ]
      nlinarith [hα₁]
    have hwi_le : dist (w i : X) (y : X) ≤ ε / 6 := by
      have h1 := hw_stab i hi_mem
      have h2 : (1 - α) * (ε / 6) ≤ 1 * (ε / 6) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have htri := dist_triangle (x i : X) (w i : X) (y : X)
    linarith
  set εtilde : ℝ := ε * (1 - α) / 9
  set ε₀ : ℝ := εtilde * (1 - α) / 2
  set L : ℕ := if α = 0 then 0 else Nat.ceil (Real.logb α (εtilde / (2 * (Mtilde : ℝ))))
  have hεtilde_pos : 0 < εtilde := by positivity
  have hε₀_pos : 0 < ε₀ := by positivity
  let F_it := viscosityFIter Φ_M σ₁ α Mtilde ε ε₀ g
  let Ψ_it := viscosityPsiIter Φ_M σ₁ α Mtilde ε ε₀ g L n
  rcases eq_or_lt_of_le hα₀ with rfl | hα_pos
  · have hΨ_eq : viscosityPsi Φ_M σ₁ 0 Mtilde ε g n =
        viscosityBeta σ₁ 0 Mtilde (ε / 3) (viscosityPhiTilde Φ_M ε₀ (F_it 0) n) := by
      dsimp [viscosityPsi]
      rw [ite_eq_left rfl, viscosityPsiIter_succ, viscosityPsiIter_zero, Nat.sub_zero]
    have hfx0_Mtilde : dist (f x₀ : X) (x₀ : X) ≤ (Mtilde : ℝ) :=
      hfx_ball x₀ (by rw [dist_self]; positivity)
    obtain ⟨P₁, hP₁_mem, hP₁⟩ :=
      exists_mem_Icc_viscosityPhiTilde (hΦ (f x₀) hfx0_Mtilde) hε₀_pos (F_it 0) n
    set y : C := anchorHPPASeq W hCconv T αs (f x₀) P₁
    set N : ℕ := viscosityBeta σ₁ 0 Mtilde (ε / 3) P₁
    have hy_dist : dist (y : X) (x₀ : X) ≤ (M : ℝ) / (1 - 0) :=
      hw_ball x₀ P₁ (by rw [dist_self]; positivity)
    have hfy_eq : f y = f x₀ := by
      have h0 : dist (f y : X) (f x₀ : X) ≤ 0 := by simpa using hf y x₀
      exact Subtype.ext (dist_le_zero.mp h0)
    have hPN : P₁ ≤ N := le_viscosityBeta hαs hσ₁ le_rfl hα₁ Mtilde (ε / 3) P₁
    have hN_le : N ≤ viscosityPsi Φ_M σ₁ 0 Mtilde ε g n := by
      rw [hΨ_eq]
      exact viscosityBeta_mono σ₁ 0 hα₁ Mtilde (ε / 3) hP₁_mem.2
    refine ⟨N, ⟨hP₁_mem.1.trans hPN, hN_le⟩, P₁, ⟨hP₁_mem.1, hPN⟩, y, hy_dist, ?_, ?_⟩
    · rw [hfy_eq]
      simpa [y] using hε.le
    · refine htail_unb y P₁ hy_dist fun i hi ↦ ?_
      rw [hfy_eq]
      have hi' : i ∈ Set.Icc P₁ (F_it 0 P₁) := by
        dsimp [F_it]; rw [viscosityFIter_zero]; exact hi
      have hmax_le : viscosityBeta σ₁ 0 Mtilde (ε / 3) P₁ ≤ F_it 0 P₁ := by
        dsimp [F_it]; rw [viscosityFIter_zero]; exact le_max_right _ _
      have h_le := hP₁ i hi' P₁
        ⟨le_rfl, (le_viscosityBeta hαs hσ₁ le_rfl hα₁ Mtilde (ε / 3) P₁).trans hmax_le⟩
      have hε₀_le : ε₀ ≤ (1 - 0) * (ε / 6) := by
        dsimp [ε₀, εtilde]
        linarith
      exact h_le.trans hε₀_le
  · have hind : ∀ m ≤ L + 1, ∃ (P : ℕ → ℕ) (z : ℕ → C),
        P 0 = n ∧ z 0 = x₀ ∧ (∀ k ≤ m, dist (z k : X) (x₀ : X) ≤ (M : ℝ) / (1 - α)) ∧
        (∀ i < m, P i ≤ P (i + 1) ∧ P (i + 1) ≤ Ψ_it (i + 1) ∧
          P (i + 1) ≤ viscosityPhiTilde Φ_M ε₀ (F_it (L - i)) (P i) ∧
          (∀ a ∈ Set.Icc (P (i + 1)) (F_it (L - i) (P (i + 1))),
            ∀ b ∈ Set.Icc (P (i + 1)) (F_it (L - i) (P (i + 1))),
              dist (anchorHPPASeq W hCconv T αs (f (z i)) a : X)
                (anchorHPPASeq W hCconv T αs (f (z i)) b : X) ≤ ε₀) ∧
          z (i + 1) = anchorHPPASeq W hCconv T αs (f (z i)) (P (i + 1))) := by
      intro m
      induction m with
      | zero =>
        intro _
        refine ⟨fun _ ↦ n, fun _ ↦ x₀, rfl, rfl, fun k hk ↦ ?_,
          fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
        rw [Nat.le_zero.mp hk, dist_self]
        positivity
      | succ m ih =>
        intro hm
        obtain ⟨P, z, hP0, hz0, hrad, hprev⟩ := ih (Nat.le_of_succ_le hm)
        have hPm_le : P m ≤ Ψ_it m := by
          cases m with
          | zero => exact hP0.le
          | succ k => exact (hprev k (Nat.lt_succ_self k)).2.1
        have hzm_rad : dist (z m : X) (x₀ : X) ≤ (M : ℝ) / (1 - α) := hrad m le_rfl
        obtain ⟨P', hP'mem, hP'⟩ :=
          exists_mem_Icc_viscosityPhiTilde (hΦ (f (z m)) (hfx_ball (z m) hzm_rad))
            hε₀_pos (F_it (L - m)) (P m)
        have hΨ_step : P' ≤ Ψ_it (m + 1) := by
          have hmono := viscosityPhiTilde_mono Φ_M ε₀ (F_it (L - m)) hPm_le
          dsimp only [Ψ_it]
          rw [viscosityPsiIter_succ]
          exact hP'mem.2.trans hmono
        let P₁ : ℕ → ℕ := fun k ↦ if k = m + 1 then P' else P k
        let z₁ : ℕ → C := fun k ↦ if k = m + 1 then
          anchorHPPASeq W hCconv T αs (f (z m)) P' else z k
        refine ⟨P₁, z₁, by simp [P₁, hP0], by simp [z₁, hz0], fun k hk ↦ ?_, fun i hi ↦ ?_⟩
        · rcases lt_or_eq_of_le hk with hklt | rfl
          · have hkne : k ≠ m + 1 := by omega
            simp only [z₁, hkne, ↓reduceIte]
            exact hrad k (Nat.lt_succ_iff.mp hklt)
          · simp only [z₁, ↓reduceIte]
            exact hw_ball (z m) P' hzm_rad
        · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
          · have hi1 : i ≠ m + 1 := by omega
            have hi2 : i + 1 ≠ m + 1 := by omega
            have hp := hprev i hilt
            simp only [P₁, z₁, hi1, hi2, ↓reduceIte]
            exact hp
          · have hi_ne : i ≠ i + 1 := by omega
            simp only [P₁, z₁, hi_ne, ↓reduceIte]
            exact ⟨hP'mem.1, hΨ_step, hP'mem.2, hP', trivial⟩
    obtain ⟨P, z, hP0, hz0, hrad, hstep⟩ := hind (L + 1) le_rfl
    have hstep_dist : ∀ i < L,
        dist (z (i + 2) : X) (z (i + 1) : X) ≤ α * dist (z (i + 1) : X) (z i : X) + ε₀ := by
      intro i hiL
      have h1 := hstep i (by omega)
      have h2 := hstep (i + 1) (by omega)
      have hz2 : z (i + 2) = anchorHPPASeq W hCconv T αs (f (z (i + 1))) (P (i + 2)) := h2.2.2.2.2
      have hP2_mem : P (i + 2) ∈ Set.Icc (P (i + 1)) (F_it (L - i) (P (i + 1))) := by
        refine ⟨h2.1, ?_⟩
        have hsub : L - i = (L - (i + 1)) + 1 := by omega
        have hFi : F_it (L - i) (P (i + 1)) =
            max (F_it 0 (P (i + 1)))
              (viscosityPhiTilde Φ_M ε₀ (F_it (L - (i + 1))) (P (i + 1))) := by
          dsimp only [F_it]; rw [hsub, viscosityFIter_succ]
        rw [hFi]
        exact h2.2.2.1.trans (le_max_right _ _)
      have hP1_mem : P (i + 1) ∈ Set.Icc (P (i + 1)) (F_it (L - i) (P (i + 1))) :=
        ⟨le_rfl, h2.1.trans hP2_mem.2⟩
      have hstab := h1.2.2.2.1 (P (i + 2)) hP2_mem (P (i + 1)) hP1_mem
      rw [← h1.2.2.2.2] at hstab
      have hlip := dist_anchorHPPASeq_le W hCconv hT hαs (f (z (i + 1))) (f (z i)) (P (i + 2))
      have hfz := hf (z (i + 1)) (z i)
      rw [← hz2] at hlip
      have htri := dist_triangle (z (i + 2) : X)
        (anchorHPPASeq W hCconv T αs (f (z i)) (P (i + 2)) : X) (z (i + 1) : X)
      linarith
    have hgeom_bound : ∀ i ≤ L,
        dist (z (i + 1) : X) (z i : X) ≤
          α ^ i * (Mtilde : ℝ) + ε₀ * ∑ j ∈ Finset.range i, α ^ j := by
      intro i
      induction i with
      | zero =>
        intro _
        have hz1 := (hstep 0 (by omega)).2.2.2.2
        rw [hz1, hz0, dist_comm, pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, mul_zero,
          add_zero]
        have h1 := hM_orbit (P 1)
        have h2 : (M : ℝ) ≤ (Mtilde : ℝ) := by
          have hm1 : (M : ℝ) ≤ 2 * (M : ℝ) := by linarith
          have hm2 : 2 * (M : ℝ) ≤ 2 * (M : ℝ) / (1 - α) :=
            le_div_self (by positivity) h1α (by linarith)
          exact (hm1.trans hm2).trans hMtilde_ge
        exact h1.trans h2
      | succ i ih =>
        intro hiL
        have ih' := ih (Nat.le_of_succ_le hiL)
        have hs := hstep_dist i hiL
        have hmul := mul_le_mul_of_nonneg_left ih' hα₀
        rw [Finset.sum_range_succ']
        have hsum_step : α * (ε₀ * ∑ j ∈ Finset.range i, α ^ j) =
            ε₀ * ∑ j ∈ Finset.range i, α ^ (j + 1) := by
          rw [← mul_assoc, mul_comm α ε₀, mul_assoc]
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ (pow_succ' α j).symm
        calc dist (z (i + 1 + 1) : X) (z (i + 1) : X)
            ≤ α * dist (z (i + 1) : X) (z i : X) + ε₀ := hs
          _ ≤ α * (α ^ i * (Mtilde : ℝ) + ε₀ * ∑ j ∈ Finset.range i, α ^ j) + ε₀ := by linarith
          _ = α ^ (i + 1) * (Mtilde : ℝ) +
                ε₀ * (∑ j ∈ Finset.range i, α ^ (j + 1) + α ^ 0) := by
              rw [mul_add, ← mul_assoc, hsum_step, pow_zero, pow_succ']
              ring
    have hL_bound := hgeom_bound L le_rfl
    have hαL_le : α ^ L * (Mtilde : ℝ) ≤ εtilde / 2 := by
      rcases le_or_gt (1 : ℝ) (εtilde / (2 * (Mtilde : ℝ))) with hbig | hsmall
      · have hMt_pos : (0 : ℝ) < (Mtilde : ℝ) := by exact_mod_cast hMtilde_pos
        have hαL_le1 : α ^ L ≤ 1 := pow_le_one₀ hα₀ hα₁.le
        have h1 : (Mtilde : ℝ) ≤ εtilde / 2 := by
          rw [le_div_iff₀ (mul_pos two_pos hMt_pos), one_mul] at hbig
          linarith
        nlinarith
      · have hL_eq : L = Nat.ceil (Real.logb α (εtilde / (2 * (Mtilde : ℝ)))) :=
          ite_eq_right hα_pos.ne'
        have hlogb_le : Real.logb α (εtilde / (2 * (Mtilde : ℝ))) ≤ (L : ℝ) := by
          rw [hL_eq]; exact Nat.le_ceil _
        have hlogα_neg : Real.log α < 0 := Real.log_neg hα_pos hα₁
        have hmul_log : (L : ℝ) * Real.log α ≤ Real.log (εtilde / (2 * (Mtilde : ℝ))) := by
          rw [Real.logb] at hlogb_le
          have h1 := mul_le_mul_of_nonpos_right hlogb_le hlogα_neg.le
          rwa [div_mul_cancel₀ _ hlogα_neg.ne] at h1
        have hexp_le : Real.exp ((L : ℝ) * Real.log α) ≤ εtilde / (2 * (Mtilde : ℝ)) := by
          calc Real.exp ((L : ℝ) * Real.log α)
              ≤ Real.exp (Real.log (εtilde / (2 * (Mtilde : ℝ)))) := Real.exp_le_exp.mpr hmul_log
            _ = εtilde / (2 * (Mtilde : ℝ)) := Real.exp_log (by positivity)
        have hrpow : α ^ L = Real.exp ((L : ℝ) * Real.log α) := by
          rw [← Real.rpow_natCast α L, Real.rpow_def_of_pos hα_pos, mul_comm]
        rw [hrpow]
        have hMt_pos : (0 : ℝ) < (Mtilde : ℝ) := by exact_mod_cast hMtilde_pos
        calc Real.exp ((L : ℝ) * Real.log α) * (Mtilde : ℝ)
            ≤ (εtilde / (2 * (Mtilde : ℝ))) * (Mtilde : ℝ) :=
              mul_le_mul_of_nonneg_right hexp_le hMt_pos.le
          _ = εtilde / 2 := by field_simp
    have hsum_geom : ε₀ * ∑ j ∈ Finset.range L, α ^ j ≤ εtilde / 2 := by
      have hgeom_eq : ∑ j ∈ Finset.range L, α ^ j = (1 - α ^ L) / (1 - α) := by
        rw [geom_sum_eq hα₁.ne]
        have hne1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα₁.ne
        have hne2 : 1 - α ≠ 0 := h1α.ne'
        field_simp; ring
      have hle_inv : ∑ j ∈ Finset.range L, α ^ j ≤ 1 / (1 - α) := by
        rw [hgeom_eq]
        refine div_le_div_of_nonneg_right ?_ h1α.le
        linarith [pow_nonneg hα₀ L]
      have hmul := mul_le_mul_of_nonneg_left hle_inv hε₀_pos.le
      have hrhs : ε₀ * (1 / (1 - α)) = εtilde / 2 := by
        dsimp [ε₀]; field_simp
      linarith
    have hstepL : dist (z L : X) (z (L + 1) : X) ≤ εtilde := by
      rw [dist_comm]
      linarith
    set P_star : ℕ := P (L + 1)
    set y : C := z L
    set N : ℕ := viscosityBeta σ₁ α Mtilde (ε / 3) P_star
    have hL_lt : L < L + 1 := Nat.lt_succ_self L
    have hPL_step := hstep L hL_lt
    have hy_rad : dist (y : X) (x₀ : X) ≤ (M : ℝ) / (1 - α) := hrad L (Nat.le_succ L)
    have hn_le_P : n ≤ P_star := by
      have hmono : ∀ i ≤ L + 1, n ≤ P i := fun i ↦ by
        induction i with
        | zero => intro _; exact hP0.ge
        | succ k ihk =>
          intro hk
          exact (ihk (Nat.le_of_succ_le hk)).trans (hstep k hk).1
      exact hmono (L + 1) le_rfl
    have hPN : P_star ≤ N := le_viscosityBeta hαs hσ₁ hα₀ hα₁ Mtilde (ε / 3) P_star
    have hN_le : N ≤ viscosityPsi Φ_M σ₁ α Mtilde ε g n := by
      have hΨ_def : viscosityPsi Φ_M σ₁ α Mtilde ε g n =
          viscosityBeta σ₁ α Mtilde (ε / 3) (Ψ_it (L + 1)) := rfl
      rw [hΨ_def]
      exact viscosityBeta_mono σ₁ α hα₁ Mtilde (ε / 3) hPL_step.2.1
    refine ⟨N, ⟨hn_le_P.trans hPN, hN_le⟩, P_star, ⟨hn_le_P, hPN⟩, y, hy_rad, ?_, ?_⟩
    · rw [← hPL_step.2.2.2.2]
      refine hstepL.trans ?_
      dsimp [εtilde]
      nlinarith
    · refine htail_unb y P_star hy_rad fun i hi ↦ ?_
      have hLsub : L - L = 0 := Nat.sub_self L
      have hF0_eq : F_it (L - L) P_star =
          max (g (viscosityBeta σ₁ α Mtilde (ε / 3) P_star))
            (viscosityBeta σ₁ α Mtilde (ε / 3) P_star) := by
        dsimp only [F_it]; rw [hLsub, viscosityFIter_zero]
      have hi' : i ∈ Set.Icc P_star (F_it (L - L) P_star) := by
        rw [hF0_eq]; exact hi
      have hP'_mem : P_star ∈ Set.Icc P_star (F_it (L - L) P_star) := by
        rw [hF0_eq]
        exact ⟨le_rfl, (le_viscosityBeta hαs hσ₁ hα₀ hα₁ Mtilde (ε / 3) P_star).trans
          (le_max_right _ _)⟩
      have hstab := hPL_step.2.2.2.1 i hi' P_star hP'_mem
      rw [← hPL_step.2.2.2.2] at hstab
      have htri := dist_triangle (anchorHPPASeq W hCconv T αs (f y) i : X) (z (L + 1) : X) (y : X)
      have hsum_eps : ε₀ + εtilde ≤ (1 - α) * (ε / 6) := by
        have hid : (1 - α) * (ε / 6) - (ε₀ + εtilde) = ε * (1 - α) * α / 18 := by
          dsimp [ε₀, εtilde]; ring
        have hnn : 0 ≤ ε * (1 - α) * α / 18 := by positivity
        linarith
      rw [dist_comm (z (L + 1) : X) (y : X)] at htri
      linarith

/-- **Unbounded Rate of Metastability for `genVAMSeq`**: without assuming $C$ is bounded, if
$M \in \mathbb{N}^*$ bounds $\{d(x_0, w_n(f(x_0))) \mid n \in \mathbb{N}\}$ and $\Phi_{\tilde{M}}$
is a uniform rate of metastability for $(w_n(x))$ over all $x \in C$ with
$d(x, x_0) \le \tilde{M} \coloneqq \lceil 2 M / (1 - \alpha) \rceil$, then
`viscosityMetaRate Φ_M σ₁ α Mtilde` is a rate of metastability for $(x_n)$. -/
theorem isRateOfMetastability_genVAM_unbounded {X : Type*} [MetricSpace X]
    {W : WSpaceStructure X} [W.IsWHyperbolic] {C : Set X} (hCconv : W.IsConvex C)
    {M : ℕ} (hM : 1 ≤ M) {T : ℕ → C → C} (hT : ∀ n, LipschitzWith 1 (T n))
    {f : C → C} {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hf : ∀ x y : C, dist (f x : X) (f y : X) ≤ α * dist (x : X) (y : X))
    {αs : ℕ → ℝ} (hαs : ∀ n, αs n ∈ Icc (0 : ℝ) 1) {σ₁ : ℕ → ℕ}
    (hσ₁ : IsRateOfDivergence αs σ₁) (x₀ : C)
    (hM_orbit : ∀ n, dist (x₀ : X) (anchorHPPASeq W hCconv T αs (f x₀) n : X) ≤ (M : ℝ))
    {Φ_M : ℕ → (ℕ → ℕ) → ℕ}
    (hΦ : ∀ x : C, dist (x : X) (x₀ : X) ≤ (Nat.ceil (2 * (M : ℝ) / (1 - α)) : ℝ) →
      IsRateOfMetastability (fun n ↦ (anchorHPPASeq W hCconv T αs x n : X)) Φ_M) :
    let Mtilde := Nat.ceil (2 * (M : ℝ) / (1 - α))
    IsRateOfMetastability (fun n ↦ (genVAMSeq W hCconv T f αs x₀ n : X))
      (viscosityMetaRate Φ_M σ₁ α Mtilde) := by
  intro Mtilde k g
  obtain ⟨N, hNmem, _, _, y, _, _, hy_dist⟩ :=
    exists_mem_Icc_dist_genVAM_unbounded_le hCconv hM hT hα₀ hα₁ hf hαs hσ₁ x₀ hM_orbit hΦ
      (by positivity : 0 < 1 / ((k : ℝ) + 1)) (funPlus g) 0
  refine ⟨N, hNmem.2, fun i hi j hj ↦ ?_⟩
  have h1 := hy_dist i hi
  have h2 := hy_dist j hj
  have htri := dist_triangle (genVAMSeq W hCconv T f αs x₀ i : X) (y : X)
    (genVAMSeq W hCconv T f αs x₀ j : X)
  rw [dist_comm (y : X) (genVAMSeq W hCconv T f αs x₀ j : X)] at htri
  linarith

end ViscosityTranslationRate

section Witnesses

/-- Active witness for `PaperLib.Metric.isRateOfMetastability_genVAM` on
$C = [0, 1] \subseteq \mathbb{R}$ with constant nonexpansive operators $T_n(x) = x / 2$,
contraction $f(x) = 1 / 2$, $\alpha_n = 1$, $\sigma_1(n) = n$, and $x_0 = 0$. -/
theorem viscosityTranslation_witness_real :
    let C : Set ℝ := Icc 0 1
    let W := WSpaceStructure.ofNormedSpace ℝ
    let hCconv : W.IsConvex C := WSpaceStructure.isConvex_ofNormedSpace_iff.mpr (convex_Icc 0 1)
    let T : ℕ → C → C := fun _ x ↦ ⟨(x : ℝ) / 2, by
      have hx := x.2; constructor <;> linarith [hx.1, hx.2]⟩
    let f : C → C := fun _ ↦ ⟨1 / 2, by constructor <;> norm_num⟩
    let αs : ℕ → ℝ := fun _ ↦ 1
    let x₀ : C := ⟨0, left_mem_Icc.mpr zero_le_one⟩
    IsRateOfMetastability (fun n ↦ (genVAMSeq W hCconv T f αs x₀ n : ℝ))
      (viscosityMetaRate (fun _ _ ↦ 1) id 0 1) := by
  intro C W hCconv T f αs x₀
  refine isRateOfMetastability_genVAM (W := W) hCconv (M := 1) le_rfl ?_ ?_ (α := 0) le_rfl
    zero_lt_one ?_ ?_ ?_ ?_ x₀
  · intro x y
    have hx : (x : ℝ) ∈ Set.Icc (0 : ℝ) 1 := x.2
    have hy : (y : ℝ) ∈ Set.Icc (0 : ℝ) 1 := y.2
    rw [Real.dist_eq, abs_le, Nat.cast_one]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · intro _
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    change |((x : ℝ) / 2) - ((y : ℝ) / 2)| ≤ 1 * |(x : ℝ) - (y : ℝ)|
    rw [show ((x : ℝ) / 2) - ((y : ℝ) / 2) = ((x : ℝ) - (y : ℝ)) / 2 by ring, abs_div, abs_two]
    linarith [abs_nonneg ((x : ℝ) - (y : ℝ))]
  · intro x y
    simp [f, dist_self]
  · intro _; exact right_mem_Icc.mpr zero_le_one
  · intro n
    simp only [id_eq, αs, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.le_add_right n 1
  · intro x k g
    refine ⟨1, le_rfl, fun i hi j hj ↦ ?_⟩
    have hconst : ∀ m ≥ 1, anchorHPPASeq W hCconv T αs x m = x := fun m hm ↦ by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [Nat.add_comm]
      simp [anchorHPPASeq_succ, αs, W]
    dsimp only
    rw [hconst i hi.1, hconst j hj.1, dist_self]
    positivity

end Witnesses

end PaperLib.Metric
