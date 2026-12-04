/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.IntrinsicMetricExtra
public import PaperLib.Combinatorics.WeightedGraph.TwistedHeatSemigroup
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Integrated Maximum Principle, Twisted Heat Bounds, and Spectral Bottom Vanishing

This module proves the Bauer–Hua–Yau integrated maximum principle for Lipschitz exponential weights
with respect to an intrinsic pseudo-metric of bounded jump size on locally finite weighted graphs
$(G, \omega, c)$ (both in $\ell^2_\omega$ for bounded weights and in $\mathbb{R}_{\ge 0}^\infty$
for arbitrary Lipschitz weights), deduces the corresponding $L^2$-norm estimates for the
exponentially twisted Friedrichs heat semigroup $P_t^w = e^w P_t e^{-w}$, and proves Brooks–Sturm
vanishing of the spectral bottom $\Lambda(G, \omega, c) = 0$ under polynomial volume doubling,
together with a concrete infinite-graph witness on `SimpleGraph.natRayGraph`.

## Main declarations

- **Hyperbolic comparison inequalities**: `SimpleGraph.cosh_sub_one_div_sq_mono`,
  `SimpleGraph.cosh_sub_one_le_mul_div_sq`.
- **Integrated maximum principle and twisted semigroup norm bounds**:
  `SimpleGraph.integratedMaxPrinciple_antitone`,
  `SimpleGraph.norm_sq_expMulWeightedL2_friedrichsHeatSemigroup_le`,
  `SimpleGraph.norm_sq_twistedHeatSemigroup_apply_le`,
  `SimpleGraph.norm_twistedHeatSemigroup_le`,
  `SimpleGraph.integratedMaxPrinciple_ennreal_antitone`,
  `SimpleGraph.tsum_ennreal_exp_mul_friedrichsHeatSemigroup_le`.
- **Brooks–Sturm spectral-bottom vanishing and concrete witness**:
  `SimpleGraph.spectralBottom_eq_zero_of_volDoubling`,
  `SimpleGraph.natRayGraph_sqrt_degree_pos`,
  `SimpleGraph.spectralBottom_natRayGraph_eq_zero`.

## References

- F. Bauer, B. Hua, and S.-T. Yau, *Sharp Davies–Gaffney–Grigor'yan lemma on graphs*,
  Math. Ann. 368 (2017), 1429–1437.
- R. Brooks, *A relation between growth and the spectrum of the Laplacian*,
  Math. Z. 178 (1981), 501–508.
- E. B. Davies, *Heat Kernels and Spectral Theory*, Cambridge University Press (1989).
- M. Keller, D. Lenz, and R. K. Wojciechowski, *Graphs and Discrete Dirichlet Spaces*,
  Grundlehren der mathematischen Wissenschaften 358, Springer (2021).
- K.-T. Sturm, *Analysis on local Dirichlet spaces — I. Recurrence, conservativeness and
  $L^p$-Liouville properties*, J. Reine Angew. Math. 456 (1994), 173–196.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace LinearPMap ENNReal

namespace SimpleGraph

/-! ### 1. Bauer–Hua–Yau Integrated Maximum Principle -/

section IntegratedMaxPrinciple

private lemma abs_bdd_two_mul {V : Type*} {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M) :
    ∃ M : ℝ, ∀ x : V, |(fun y ↦ 2 * w y) x| ≤ M := by
  obtain ⟨M, hM⟩ := hw
  refine ⟨2 * M, fun x ↦ ?_⟩
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (hM x) (by norm_num)

private lemma sub_sinh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x * Real.cosh x - Real.sinh x := by
  let r : ℝ → ℝ := fun u ↦ u * Real.cosh u - Real.sinh u
  have hr_deriv : ∀ u : ℝ, HasDerivAt r (u * Real.sinh u) u := fun u ↦ by
    have h1 := ((hasDerivAt_id' u).fun_mul (Real.hasDerivAt_cosh u)).fun_sub
      (Real.hasDerivAt_sinh u)
    refine h1.congr_deriv ?_
    ring
  have hmono : MonotoneOn r (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ ↦ (hr_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hr_deriv u).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    rw [interior_Ici] at hu
    rw [(hr_deriv u).deriv]
    exact mul_nonneg hu.le (Real.sinh_nonneg_iff.mpr hu.le)
  have h0 : r 0 = 0 := by simp [r]
  simpa [r, h0] using hmono (by simp) hx hx

private lemma mul_sinh_sub_two_cosh_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x * Real.sinh x - 2 * (Real.cosh x - 1) := by
  let q : ℝ → ℝ := fun u ↦ u * Real.sinh u - 2 * (Real.cosh u - 1)
  have hq_deriv : ∀ u : ℝ, HasDerivAt q (u * Real.cosh u - Real.sinh u) u := fun u ↦ by
    have h1 := ((hasDerivAt_id' u).fun_mul (Real.hasDerivAt_sinh u)).fun_sub
      (((Real.hasDerivAt_cosh u).sub_const 1).const_mul 2)
    refine h1.congr_deriv ?_
    ring
  have hmono : MonotoneOn q (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ ↦ (hq_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hq_deriv u).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    rw [interior_Ici] at hu
    rw [(hq_deriv u).deriv]
    exact sub_sinh_nonneg hu.le
  have h0 : q 0 = 0 := by simp [q]
  simpa [q, h0] using hmono (by simp) hx hx

private lemma cosh_sub_one_div_sq_mono_unit :
    MonotoneOn (fun x : ℝ ↦ (Real.cosh x - 1) / x ^ 2) (Set.Ioi 0) := by
  let f : ℝ → ℝ := fun x ↦ (Real.cosh x - 1) / x ^ 2
  have hf_deriv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt f ((x * Real.sinh x - 2 * (Real.cosh x - 1)) / x ^ 3) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    have h1 := ((Real.hasDerivAt_cosh x).sub_const 1).fun_div ((hasDerivAt_id' x).fun_pow 2)
      (pow_ne_zero 2 hx0)
    refine h1.congr_deriv ?_
    field_simp [hx0]
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun x hx ↦ (hf_deriv x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [interior_Ioi] at hx
  rw [(hf_deriv x hx).deriv]
  exact div_nonneg (mul_sinh_sub_two_cosh_nonneg hx.le) (pow_nonneg hx.le 3)

/-- Elementary monotonicity: for $\kappa \ge 0$ and $0 < t_1 \le t_2$,
$(\cosh(\kappa t_1) - 1) / t_1^2 \le (\cosh(\kappa t_2) - 1) / t_2^2$. -/
theorem cosh_sub_one_div_sq_mono {κ t₁ t₂ : ℝ} (hκ : 0 ≤ κ) (ht₁ : 0 < t₁) (h : t₁ ≤ t₂) :
    (Real.cosh (κ * t₁) - 1) / t₁ ^ 2 ≤ (Real.cosh (κ * t₂) - 1) / t₂ ^ 2 := by
  rcases eq_or_lt_of_le hκ with rfl | hκ_pos
  · simp
  · have h1 : (Real.cosh (κ * t₁) - 1) / (κ * t₁) ^ 2 ≤
        (Real.cosh (κ * t₂) - 1) / (κ * t₂) ^ 2 :=
      cosh_sub_one_div_sq_mono_unit (mul_pos hκ_pos ht₁) (mul_pos hκ_pos (ht₁.trans_le h))
        (mul_le_mul_of_nonneg_left h hκ)
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg κ)
    have hκ0 : κ ≠ 0 := hκ_pos.ne'
    have ht₁0 : t₁ ≠ 0 := ht₁.ne'
    have ht₂0 : t₂ ≠ 0 := (ht₁.trans_le h).ne'
    have heq₁ : κ ^ 2 * ((Real.cosh (κ * t₁) - 1) / (κ * t₁) ^ 2) =
        (Real.cosh (κ * t₁) - 1) / t₁ ^ 2 := by field_simp [hκ0, ht₁0]
    have heq₂ : κ ^ 2 * ((Real.cosh (κ * t₂) - 1) / (κ * t₂) ^ 2) =
        (Real.cosh (κ * t₂) - 1) / t₂ ^ 2 := by field_simp [hκ0, ht₂0]
    rwa [heq₁, heq₂] at h2

/-- Quadratic comparison for $\cosh$: for $\kappa \ge 0$ and $0 \le t \le S$ with $S > 0$,
$\cosh(\kappa t) - 1 \le (t^2 / S^2) (\cosh(\kappa S) - 1)$. -/
theorem cosh_sub_one_le_mul_div_sq {κ t S : ℝ} (hκ : 0 ≤ κ) (ht : 0 ≤ t) (htS : t ≤ S)
    (hS : 0 < S) :
    Real.cosh (κ * t) - 1 ≤ (t ^ 2 / S ^ 2) * (Real.cosh (κ * S) - 1) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have h1 := cosh_sub_one_div_sq_mono hκ ht_pos htS
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg t)
    have ht0 : t ≠ 0 := ht_pos.ne'
    have hS0 : S ≠ 0 := hS.ne'
    have hL : t ^ 2 * ((Real.cosh (κ * t) - 1) / t ^ 2) = Real.cosh (κ * t) - 1 := by
      field_simp [ht0]
    have hR : t ^ 2 * ((Real.cosh (κ * S) - 1) / S ^ 2) =
        (t ^ 2 / S ^ 2) * (Real.cosh (κ * S) - 1) := by field_simp [hS0]
    rwa [hL, hR] at h2

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

private lemma abs_exp_sub_exp_le {a b B : ℝ} (ha : a ≤ B) (hb : b ≤ B) :
    |Real.exp a - Real.exp b| ≤ Real.exp B * |a - b| := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    have hfac : Real.exp b - Real.exp a = Real.exp b * (1 - Real.exp (a - b)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    have h1 : 1 - Real.exp (a - b) ≤ b - a := by linarith [Real.add_one_le_exp (a - b)]
    calc Real.exp b - Real.exp a
        = Real.exp b * (1 - Real.exp (a - b)) := hfac
      _ ≤ Real.exp b * (b - a) := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
      _ ≤ Real.exp B * (b - a) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) (sub_nonneg.mpr hab)
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    have hfac : Real.exp a - Real.exp b = Real.exp a * (1 - Real.exp (b - a)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    have h1 : 1 - Real.exp (b - a) ≤ a - b := by linarith [Real.add_one_le_exp (b - a)]
    calc Real.exp a - Real.exp b
        = Real.exp a * (1 - Real.exp (b - a)) := hfac
      _ ≤ Real.exp a * (a - b) := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
      _ ≤ Real.exp B * (a - b) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ha) (sub_nonneg.mpr hba)

private lemma inner_weightedLaplacianPMap_finsupp_eq_dirichlet {ω : V → ℝ}
    (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x) (φ : V →₀ ℝ) :
    ⟪finsuppToWeightedL2 ω hω φ,
      G.weightedLaplacianPMap ω hω c ⟨finsuppToWeightedL2 ω hω φ, ⟨φ, rfl⟩⟩⟫_ℝ =
      (1 / 2 : ℝ) * ∑' x : V, ∑ y ∈ G.neighborFinset x, c x y * (φ x - φ y) ^ 2 := by
  rw [real_inner_comm, G.weightedLaplacianPMap_apply_finsupp, weightedL2_inner_eq_tsum]
  simp only [finsuppToWeightedL2_apply, formalWeightedLaplacianFinsupp_apply]
  rw [G.tsum_weighted_mul_formalWeightedLaplacian_eq_half_sum hω hc φ φ]
  congr 1; exact tsum_congr fun x ↦ Finset.sum_congr rfl fun y _ ↦ by ring

private lemma dirichlet_bilinear_cauchy_schwarz {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    (u v : (G.weightedLaplacianPMap ω hω c).domain) :
    let Δ₀ := G.weightedLaplacianPMap ω hω c
    |⟪(u : WeightedL2 ω hω), Δ₀ v⟫_ℝ| ≤
      Real.sqrt ⟪(u : WeightedL2 ω hω), Δ₀ u⟫_ℝ * Real.sqrt ⟪(v : WeightedL2 ω hω), Δ₀ v⟫_ℝ := by
  intro Δ₀
  set a := ⟪(u : WeightedL2 ω hω), Δ₀ u⟫_ℝ
  set b := ⟪(u : WeightedL2 ω hω), Δ₀ v⟫_ℝ
  set d := ⟪(v : WeightedL2 ω hω), Δ₀ v⟫_ℝ
  have ha : 0 ≤ a := (G.isNonnegative_weightedLaplacianPMap hω hc hc_nonneg).inner_nonneg_real u
  have hd : 0 ≤ d := (G.isNonnegative_weightedLaplacianPMap hω hc hc_nonneg).inner_nonneg_real v
  have hsym : ⟪(v : WeightedL2 ω hω), Δ₀ u⟫_ℝ = b := by
    rw [real_inner_comm, G.isFormalAdjoint_weightedLaplacianPMap hω hc u v]
  have hquad : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * d := fun t ↦ by
    have hnn := (G.isNonnegative_weightedLaplacianPMap hω hc hc_nonneg).inner_nonneg_real
      (u + t • v)
    have hexp : ⟪((u + t • v : Δ₀.domain) : WeightedL2 ω hω), Δ₀ (u + t • v)⟫_ℝ =
        a + 2 * t * b + t ^ 2 * d := by
      rw [Submodule.coe_add, Submodule.coe_smul_of_tower, Δ₀.map_add, Δ₀.map_smul,
        inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, hsym]
      simp only [conj_trivial]
      ring
    linarith
  have hsq : b ^ 2 ≤ a * d := by
    by_cases hd0 : d = 0
    · rw [hd0, mul_zero]
      have hb0 : b = 0 := by
        by_contra hne
        have h1 := hquad (-(a + 1) / (2 * b))
        rw [hd0, mul_zero, add_zero] at h1
        have h2 : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by field_simp [hne]
        linarith
      simp [hb0]
    · have hd_pos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
      have h1 := hquad (-b / d)
      have h2 : a + 2 * (-b / d) * b + (-b / d) ^ 2 * d = a - b ^ 2 / d := by
        field_simp [hd0]; ring
      rw [h2] at h1
      have h3 : b ^ 2 / d ≤ a := by linarith
      rwa [div_le_iff₀ hd_pos] at h3
  rw [← Real.sqrt_mul ha, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

private lemma finsupp_dirichlet_expMul_bound {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {ρ : V → V → ℝ} (hρ : G.IsIntrinsicPseudoMetric (fun x ↦ (ω x) ^ 2) c ρ)
    {κ B : ℝ} {w : V → ℝ} (hw : ∀ x : V, |w x| ≤ B)
    (hlip : ∀ x y : V, |w x - w y| ≤ κ * ρ x y) (φ : V →₀ ℝ) :
    let ψ : V →₀ ℝ := finsuppMulWeight (fun x ↦ Real.exp (2 * w x)) φ
    ⟪finsuppToWeightedL2 ω hω ψ,
      G.weightedLaplacianPMap ω hω c ⟨finsuppToWeightedL2 ω hω ψ, ⟨ψ, rfl⟩⟩⟫_ℝ ≤
      2 * Real.exp (4 * B) *
        ⟪finsuppToWeightedL2 ω hω φ,
          G.weightedLaplacianPMap ω hω c ⟨finsuppToWeightedL2 ω hω φ, ⟨φ, rfl⟩⟩⟫_ℝ +
      4 * Real.exp (4 * B) * κ ^ 2 * ‖finsuppToWeightedL2 ω hω φ‖ ^ 2 := by
  classical
  intro ψ
  rw [G.inner_weightedLaplacianPMap_finsupp_eq_dirichlet hω hc ψ,
    G.inner_weightedLaplacianPMap_finsupp_eq_dirichlet hω hc φ]
  set T : Finset V := φ.support ∪ φ.support.biUnion (fun y ↦ G.neighborFinset y)
  have hvanish : ∀ (η : V →₀ ℝ), η.support ⊆ φ.support →
      ∀ x ∉ T, ∑ y ∈ G.neighborFinset x, c x y * (η x - η y) ^ 2 = 0 := by
    intro η hη x hx
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hx0 : η x = 0 := Finsupp.notMem_support_iff.mp fun h ↦
      hx (Finset.mem_union_left _ (hη h))
    have hy0 : η y = 0 := Finsupp.notMem_support_iff.mp fun h ↦
      hx (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨y, hη h, (mem_neighborFinset G y x).mpr ((mem_neighborFinset G x y).mp hy).symm⟩))
    rw [hx0, hy0, sub_self, zero_pow two_ne_zero, mul_zero]
  have hψ_supp : ψ.support ⊆ φ.support := fun x hx ↦ by
    simp only [Finsupp.mem_support_iff, ψ, finsuppMulWeight_apply, ne_eq, mul_eq_zero,
      Real.exp_ne_zero, false_or] at hx ⊢
    exact hx
  rw [tsum_eq_sum (s := T) (hvanish ψ hψ_supp),
    tsum_eq_sum (s := T) (hvanish φ Finset.Subset.rfl)]
  have hpt : ∀ x ∈ T, ∀ y ∈ G.neighborFinset x,
      c x y * (ψ x - ψ y) ^ 2 ≤
        2 * Real.exp (4 * B) * (c x y * (φ x - φ y) ^ 2) +
        8 * Real.exp (4 * B) * κ ^ 2 * (c x y * (ρ x y) ^ 2 * (φ y) ^ 2) := by
    intro x _ y hy
    have hadj : G.Adj x y := (G.mem_neighborFinset x y).mp hy
    have hc0 : 0 ≤ c x y := hc_nonneg x y hadj
    have hsplit : ψ x - ψ y =
        Real.exp (2 * w x) * (φ x - φ y) + (Real.exp (2 * w x) - Real.exp (2 * w y)) * φ y := by
      simp only [ψ, finsuppMulWeight_apply]; ring
    have hsq1 : (ψ x - ψ y) ^ 2 ≤
        2 * (Real.exp (2 * w x) * (φ x - φ y)) ^ 2 +
        2 * ((Real.exp (2 * w x) - Real.exp (2 * w y)) * φ y) ^ 2 := by
      rw [hsplit]; nlinarith [sq_nonneg (Real.exp (2 * w x) * (φ x - φ y) -
        (Real.exp (2 * w x) - Real.exp (2 * w y)) * φ y)]
    have hexp1 : (Real.exp (2 * w x)) ^ 2 ≤ Real.exp (4 * B) := by
      rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
      push_cast
      have := (le_abs_self (w x)).trans (hw x); linarith
    have hexp2 : |Real.exp (2 * w x) - Real.exp (2 * w y)| ≤
        2 * Real.exp (2 * B) * (κ * ρ x y) := by
      have h1 := abs_exp_sub_exp_le (a := 2 * w x) (b := 2 * w y) (B := 2 * B)
        (by linarith [(le_abs_self (w x)).trans (hw x)])
        (by linarith [(le_abs_self (w y)).trans (hw y)])
      have h2 : |2 * w x - 2 * w y| = 2 * |w x - w y| := by
        rw [show 2 * w x - 2 * w y = 2 * (w x - w y) by ring, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc |Real.exp (2 * w x) - Real.exp (2 * w y)|
          ≤ Real.exp (2 * B) * |2 * w x - 2 * w y| := h1
        _ = 2 * Real.exp (2 * B) * |w x - w y| := by rw [h2]; ring
        _ ≤ 2 * Real.exp (2 * B) * (κ * ρ x y) :=
            mul_le_mul_of_nonneg_left (hlip x y) (by positivity)
    have hsq2 : (Real.exp (2 * w x) - Real.exp (2 * w y)) ^ 2 ≤
        4 * Real.exp (4 * B) * κ ^ 2 * (ρ x y) ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hexp2 2
      rw [sq_abs] at h1
      have hexpB : (Real.exp (2 * B)) ^ 2 = Real.exp (4 * B) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have h2 : (2 * Real.exp (2 * B) * (κ * ρ x y)) ^ 2 =
          4 * Real.exp (4 * B) * κ ^ 2 * (ρ x y) ^ 2 := by
        calc (2 * Real.exp (2 * B) * (κ * ρ x y)) ^ 2
            = 4 * (Real.exp (2 * B)) ^ 2 * κ ^ 2 * (ρ x y) ^ 2 := by ring
          _ = 4 * Real.exp (4 * B) * κ ^ 2 * (ρ x y) ^ 2 := by rw [hexpB]
      rwa [h2] at h1
    have hstep : (ψ x - ψ y) ^ 2 ≤
        2 * Real.exp (4 * B) * (φ x - φ y) ^ 2 +
        8 * Real.exp (4 * B) * κ ^ 2 * (ρ x y) ^ 2 * (φ y) ^ 2 := by
      have ht1 : (Real.exp (2 * w x) * (φ x - φ y)) ^ 2 ≤
          Real.exp (4 * B) * (φ x - φ y) ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hexp1 (sq_nonneg _)
      have ht2 : ((Real.exp (2 * w x) - Real.exp (2 * w y)) * φ y) ^ 2 ≤
          4 * Real.exp (4 * B) * κ ^ 2 * (ρ x y) ^ 2 * (φ y) ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hsq2 (sq_nonneg _)
      linarith
    calc c x y * (ψ x - ψ y) ^ 2
        ≤ c x y * (2 * Real.exp (4 * B) * (φ x - φ y) ^ 2 +
            8 * Real.exp (4 * B) * κ ^ 2 * (ρ x y) ^ 2 * (φ y) ^ 2) :=
          mul_le_mul_of_nonneg_left hstep hc0
      _ = 2 * Real.exp (4 * B) * (c x y * (φ x - φ y) ^ 2) +
          8 * Real.exp (4 * B) * κ ^ 2 * (c x y * (ρ x y) ^ 2 * (φ y) ^ 2) := by ring
  have hsum_step :
      ∑ x ∈ T, ∑ y ∈ G.neighborFinset x, c x y * (ψ x - ψ y) ^ 2 ≤
        2 * Real.exp (4 * B) *
          (∑ x ∈ T, ∑ y ∈ G.neighborFinset x, c x y * (φ x - φ y) ^ 2) +
        8 * Real.exp (4 * B) * κ ^ 2 *
          (∑ x ∈ T, ∑ y ∈ G.neighborFinset x, c x y * (ρ x y) ^ 2 * (φ y) ^ 2) := by
    calc ∑ x ∈ T, ∑ y ∈ G.neighborFinset x, c x y * (ψ x - ψ y) ^ 2
        ≤ ∑ x ∈ T, ∑ y ∈ G.neighborFinset x,
            (2 * Real.exp (4 * B) * (c x y * (φ x - φ y) ^ 2) +
              8 * Real.exp (4 * B) * κ ^ 2 * (c x y * (ρ x y) ^ 2 * (φ y) ^ 2)) :=
          Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ hpt x hx y hy
      _ = _ := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hswap :
      ∑ x ∈ T, ∑ y ∈ G.neighborFinset x, c x y * (ρ x y) ^ 2 * (φ y) ^ 2 =
        ∑ y ∈ φ.support, (φ y) ^ 2 * ∑ x ∈ G.neighborFinset y, c y x * (ρ y x) ^ 2 := by
    have hL : ∑ x ∈ T, ∑ y ∈ G.neighborFinset x, c x y * (ρ x y) ^ 2 * (φ y) ^ 2 =
        ∑ x ∈ T, ∑ y ∈ T, if G.Adj x y then c x y * (ρ x y) ^ 2 * (φ y) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_filter]
      refine (Finset.sum_subset_zero_on_sdiff
        (fun y hy ↦ (G.mem_neighborFinset x y).mpr (Finset.mem_filter.mp hy).2)
        (fun y hy ↦ ?_) (fun _ _ ↦ rfl)).symm
      obtain ⟨hyN, hyNot⟩ := Finset.mem_sdiff.mp hy
      have hyNotT : y ∉ T := fun hT ↦
        hyNot (Finset.mem_filter.mpr ⟨hT, (G.mem_neighborFinset x y).mp hyN⟩)
      have hy0 : φ y = 0 := Finsupp.notMem_support_iff.mp fun h ↦
        hyNotT (Finset.mem_union_left _ h)
      rw [hy0, zero_pow two_ne_zero, mul_zero]
    rw [hL, Finset.sum_comm]
    have hR : ∑ y ∈ T, ∑ x ∈ T, (if G.Adj x y then c x y * (ρ x y) ^ 2 * (φ y) ^ 2 else 0) =
        ∑ y ∈ φ.support, (φ y) ^ 2 * ∑ x ∈ G.neighborFinset y, c y x * (ρ y x) ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_union_left (s₁ := φ.support))]
      · refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_subset_zero_on_sdiff
          (fun x hx ↦ (G.mem_neighborFinset y x).mpr (Finset.mem_filter.mp hx).2.symm)
          (fun x hx ↦ ?_) (fun x _ ↦ by rw [hc x y, hρ.isPseudoMetric.symm x y]; ring)
        obtain ⟨hxN, hxNot⟩ := Finset.mem_sdiff.mp hx
        exfalso; apply hxNot
        refine Finset.mem_filter.mpr ⟨?_, ((G.mem_neighborFinset y x).mp hxN).symm⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hy, hxN⟩)
      · intro y _ hyNot
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        split_ifs
        · rw [Finsupp.notMem_support_iff.mp hyNot, zero_pow two_ne_zero, mul_zero]
        · rfl
    exact hR
  have hnorm_bound :
      ∑ x ∈ T, ∑ y ∈ G.neighborFinset x, c x y * (ρ x y) ^ 2 * (φ y) ^ 2 ≤
        ‖finsuppToWeightedL2 ω hω φ‖ ^ 2 := by
    rw [hswap, weightedL2_norm_sq_eq_tsum, tsum_eq_sum (s := φ.support)]
    · refine Finset.sum_le_sum fun y _ ↦ ?_
      rw [finsuppToWeightedL2_apply, mul_comm ((ω y) ^ 2)]
      exact mul_le_mul_of_nonneg_left (hρ.sum_sq_le y) (sq_nonneg _)
    · intro y hy; rw [finsuppToWeightedL2_apply, Finsupp.notMem_support_iff.mp hy,
        zero_pow two_ne_zero, mul_zero]
  have hfinal := mul_le_mul_of_nonneg_left hsum_step (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hterm : 4 * Real.exp (4 * B) * κ ^ 2 *
      (∑ x ∈ T, ∑ y ∈ G.neighborFinset x, c x y * (ρ x y) ^ 2 * (φ y) ^ 2) ≤
      4 * Real.exp (4 * B) * κ ^ 2 * ‖finsuppToWeightedL2 ω hω φ‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hnorm_bound (by positivity)
  linarith

private lemma inner_expMul_weightedLaplacianPMap_finsupp_ge {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {ρ : V → V → ℝ} (hρ : G.IsIntrinsicPseudoMetric (fun x ↦ (ω x) ^ 2) c ρ)
    {S : ℝ} (hS : 0 < S) (hjump : G.HasJumpSizeLe ρ S)
    {κ : ℝ} (hκ : 0 ≤ κ) {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M)
    (hlip : ∀ x y : V, |w x - w y| ≤ κ * ρ x y) (φ : V →₀ ℝ) :
    (G.spectralBottom hω hc hc_nonneg - (Real.cosh (κ * S) - 1) / S ^ 2) *
        ⟪expMulWeightedL2 hω (abs_bdd_two_mul hw) (finsuppToWeightedL2 ω hω φ),
          finsuppToWeightedL2 ω hω φ⟫_ℝ ≤
      ⟪expMulWeightedL2 hω (abs_bdd_two_mul hw) (finsuppToWeightedL2 ω hω φ),
        G.weightedLaplacianPMap ω hω c ⟨finsuppToWeightedL2 ω hω φ, ⟨φ, rfl⟩⟩⟫_ℝ := by
  classical
  let ψ : V →₀ ℝ := finsuppMulWeight (fun x ↦ Real.exp (w x)) φ
  have hnorm_eq : ⟪expMulWeightedL2 hω (abs_bdd_two_mul hw) (finsuppToWeightedL2 ω hω φ),
      finsuppToWeightedL2 ω hω φ⟫_ℝ = ‖finsuppToWeightedL2 ω hω ψ‖ ^ 2 := by
    rw [weightedL2_inner_eq_tsum, weightedL2_norm_sq_eq_tsum]
    refine tsum_congr fun x ↦ ?_
    simp only [expMulWeightedL2_apply, finsuppToWeightedL2_apply, ψ, finsuppMulWeight_apply]
    rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring
  rw [hnorm_eq]
  have hL_eq : ⟪expMulWeightedL2 hω (abs_bdd_two_mul hw) (finsuppToWeightedL2 ω hω φ),
      G.weightedLaplacianPMap ω hω c ⟨finsuppToWeightedL2 ω hω φ, ⟨φ, rfl⟩⟩⟫_ℝ =
      (1 / 2 : ℝ) * ∑' x : V, ∑ y ∈ G.neighborFinset x,
        c x y * (φ x - φ y) * (Real.exp (2 * w x) * φ x - Real.exp (2 * w y) * φ y) := by
    rw [real_inner_comm, G.weightedLaplacianPMap_apply_finsupp, weightedL2_inner_eq_tsum]
    have hfn : (fun x : V ↦ (ω x) ^ 2 *
        (finsuppToWeightedL2 ω hω (G.formalWeightedLaplacianFinsupp ω c φ)) x *
        expMulWeightedL2 hω (abs_bdd_two_mul hw) (finsuppToWeightedL2 ω hω φ) x) =
        fun x : V ↦ (ω x) ^ 2 * G.formalWeightedLaplacian ω c φ x *
          (Real.exp (2 * w x) * φ x) := funext fun x ↦ by
      simp only [finsuppToWeightedL2_apply, formalWeightedLaplacianFinsupp_apply,
        expMulWeightedL2_apply]
    rw [hfn]
    exact G.tsum_weighted_mul_formalWeightedLaplacian_eq_half_sum hω hc φ
      (fun x ↦ Real.exp (2 * w x) * φ x)
  rw [hL_eq]
  set T : Finset V := φ.support ∪ φ.support.biUnion (fun y ↦ G.neighborFinset y)
  have hvan1 : ∀ x ∉ T, ∑ y ∈ G.neighborFinset x,
      c x y * (φ x - φ y) * (Real.exp (2 * w x) * φ x - Real.exp (2 * w y) * φ y) = 0 := by
    intro x hx
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hx0 : φ x = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hx (Finset.mem_union_left _ h)
    have hy0 : φ y = 0 := Finsupp.notMem_support_iff.mp fun h ↦
      hx (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨y, h, (G.mem_neighborFinset y x).mpr ((G.mem_neighborFinset x y).mp hy).symm⟩))
    rw [hx0, hy0, sub_self, mul_zero, zero_mul]
  have hvan2 : ∀ x ∉ T, ∑ y ∈ G.neighborFinset x, c x y * (ψ x - ψ y) ^ 2 = 0 := by
    intro x hx
    refine Finset.sum_eq_zero fun y hy ↦ ?_
    have hx0 : φ x = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hx (Finset.mem_union_left _ h)
    have hy0 : φ y = 0 := Finsupp.notMem_support_iff.mp fun h ↦
      hx (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨y, h, (G.mem_neighborFinset y x).mpr ((G.mem_neighborFinset x y).mp hy).symm⟩))
    simp [ψ, finsuppMulWeight_apply, hx0, hy0]
  have hpt : ∀ x ∈ T, ∀ y ∈ G.neighborFinset x,
      c x y * (ψ x - ψ y) ^ 2 -
          c x y * (Real.cosh (w x - w y) - 1) * ((ψ x) ^ 2 + (ψ y) ^ 2) ≤
        c x y * (φ x - φ y) * (Real.exp (2 * w x) * φ x - Real.exp (2 * w y) * φ y) := by
    intro x _ y hy
    have hc0 : 0 ≤ c x y := hc_nonneg x y ((G.mem_neighborFinset x y).mp hy)
    have hcosh_ge : 0 ≤ Real.cosh (w x - w y) - 1 := by linarith [Real.one_le_cosh (w x - w y)]
    have hid : (φ x - φ y) * (Real.exp (2 * w x) * φ x - Real.exp (2 * w y) * φ y) =
        (ψ x - ψ y) ^ 2 - 2 * (Real.cosh (w x - w y) - 1) * (ψ x * ψ y) := by
      simp only [ψ, finsuppMulWeight_apply, Real.cosh_eq]
      have h1 : Real.exp (2 * w x) = Real.exp (w x) * Real.exp (w x) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (2 * w y) = Real.exp (w y) * Real.exp (w y) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (w x - w y) * (Real.exp (w x) * Real.exp (w y)) =
          Real.exp (w x) * Real.exp (w x) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h4 : Real.exp (-(w x - w y)) * (Real.exp (w x) * Real.exp (w y)) =
          Real.exp (w y) * Real.exp (w y) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [h1, h2]
      linear_combination (φ x * φ y) * h3 + (φ x * φ y) * h4
    rw [mul_assoc (c x y) (φ x - φ y), hid]
    have ham : 2 * (ψ x * ψ y) ≤ (ψ x) ^ 2 + (ψ y) ^ 2 := by nlinarith [sq_nonneg (ψ x - ψ y)]
    have hmul : (Real.cosh (w x - w y) - 1) * (2 * (ψ x * ψ y)) ≤
        (Real.cosh (w x - w y) - 1) * ((ψ x) ^ 2 + (ψ y) ^ 2) :=
      mul_le_mul_of_nonneg_left ham hcosh_ge
    nlinarith
  have hsum_ge :
      (1 / 2 : ℝ) * (∑ x ∈ T, ∑ y ∈ G.neighborFinset x, c x y * (ψ x - ψ y) ^ 2) -
        (1 / 2 : ℝ) * (∑ x ∈ T, ∑ y ∈ G.neighborFinset x,
          c x y * (Real.cosh (w x - w y) - 1) * ((ψ x) ^ 2 + (ψ y) ^ 2)) ≤
      (1 / 2 : ℝ) * ∑' x : V, ∑ y ∈ G.neighborFinset x,
        c x y * (φ x - φ y) * (Real.exp (2 * w x) * φ x - Real.exp (2 * w y) * φ y) := by
    rw [tsum_eq_sum (s := T) hvan1]
    have h1 : ∑ x ∈ T, ∑ y ∈ G.neighborFinset x,
          (c x y * (ψ x - ψ y) ^ 2 -
            c x y * (Real.cosh (w x - w y) - 1) * ((ψ x) ^ 2 + (ψ y) ^ 2)) ≤
        ∑ x ∈ T, ∑ y ∈ G.neighborFinset x,
          c x y * (φ x - φ y) * (Real.exp (2 * w x) * φ x - Real.exp (2 * w y) * φ y) :=
      Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ hpt x hx y hy
    simp_rw [Finset.sum_sub_distrib] at h1
    linarith
  have hdir_ge : G.spectralBottom hω hc hc_nonneg * ‖finsuppToWeightedL2 ω hω ψ‖ ^ 2 ≤
      (1 / 2 : ℝ) * ∑ x ∈ T, ∑ y ∈ G.neighborFinset x, c x y * (ψ x - ψ y) ^ 2 := by
    have htsum : ∑' x : V, ∑ y ∈ G.neighborFinset x, c x y * (ψ x - ψ y) ^ 2 =
        ∑ x ∈ T, ∑ y ∈ G.neighborFinset x, c x y * (ψ x - ψ y) ^ 2 :=
      tsum_eq_sum hvan2
    rw [← htsum, ← G.inner_weightedLaplacianPMap_finsupp_eq_dirichlet hω hc ψ]
    have hlb := (G.hasLowerBound_friedrichsLaplacian_spectralBottom hω hc hc_nonneg).le_inner_real
      ⟨finsuppToWeightedL2 ω hω ψ,
        G.finsuppToWeightedL2_mem_friedrichsLaplacian_domain hω hc hc_nonneg ψ⟩
    simpa only [G.friedrichsLaplacian_apply_finsupp hω hc hc_nonneg ψ,
      G.weightedLaplacianPMap_apply_finsupp ω hω c ψ] using hlb
  have hcosh_sum :
      (1 / 2 : ℝ) * (∑ x ∈ T, ∑ y ∈ G.neighborFinset x,
          c x y * (Real.cosh (w x - w y) - 1) * ((ψ x) ^ 2 + (ψ y) ^ 2)) =
        ∑ x ∈ φ.support, (ψ x) ^ 2 *
          ∑ y ∈ G.neighborFinset x, c x y * (Real.cosh (w x - w y) - 1) := by
    have hL : ∑ x ∈ T, ∑ y ∈ G.neighborFinset x,
          c x y * (Real.cosh (w x - w y) - 1) * ((ψ x) ^ 2 + (ψ y) ^ 2) =
        ∑ x ∈ T, ∑ y ∈ T, if G.Adj x y then
          c x y * (Real.cosh (w x - w y) - 1) * ((ψ x) ^ 2 + (ψ y) ^ 2) else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_filter]
      refine (Finset.sum_subset_zero_on_sdiff
        (fun y hy ↦ (G.mem_neighborFinset x y).mpr (Finset.mem_filter.mp hy).2)
        (fun y hy ↦ ?_) (fun _ _ ↦ rfl)).symm
      obtain ⟨hyN, hyNot⟩ := Finset.mem_sdiff.mp hy
      have hadj : G.Adj x y := (G.mem_neighborFinset x y).mp hyN
      have hyNotT : y ∉ T := fun hT ↦ hyNot (Finset.mem_filter.mpr ⟨hT, hadj⟩)
      have hy0 : φ y = 0 := Finsupp.notMem_support_iff.mp fun h ↦
        hyNotT (Finset.mem_union_left _ h)
      have hx0 : φ x = 0 := Finsupp.notMem_support_iff.mp fun h ↦
        hyNotT (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨x, h, (G.mem_neighborFinset x y).mpr hadj⟩))
      simp [ψ, finsuppMulWeight_apply, hx0, hy0]
    rw [hL]
    have hsplit : (∑ x ∈ T, ∑ y ∈ T, if G.Adj x y then
          c x y * (Real.cosh (w x - w y) - 1) * ((ψ x) ^ 2 + (ψ y) ^ 2) else 0) =
        (∑ x ∈ T, ∑ y ∈ T, if G.Adj x y then
          c x y * (Real.cosh (w x - w y) - 1) * (ψ x) ^ 2 else 0) +
        (∑ x ∈ T, ∑ y ∈ T, if G.Adj x y then
          c x y * (Real.cosh (w x - w y) - 1) * (ψ y) ^ 2 else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
        split_ifs <;> ring
    have hsym : (∑ x ∈ T, ∑ y ∈ T, if G.Adj x y then
          c x y * (Real.cosh (w x - w y) - 1) * (ψ y) ^ 2 else 0) =
        ∑ x ∈ T, ∑ y ∈ T, if G.Adj x y then
          c x y * (Real.cosh (w x - w y) - 1) * (ψ x) ^ 2 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [G.adj_comm]
      split_ifs
      · rw [hc y x, show w y - w x = -(w x - w y) by ring, Real.cosh_neg]
      · rfl
    have hred : (∑ x ∈ T, ∑ y ∈ T, if G.Adj x y then
          c x y * (Real.cosh (w x - w y) - 1) * (ψ x) ^ 2 else 0) =
        ∑ x ∈ φ.support, (ψ x) ^ 2 *
          ∑ y ∈ G.neighborFinset x, c x y * (Real.cosh (w x - w y) - 1) := by
      rw [← Finset.sum_subset (Finset.subset_union_left (s₁ := φ.support))]
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_subset_zero_on_sdiff
          (fun y hy ↦ (G.mem_neighborFinset x y).mpr (Finset.mem_filter.mp hy).2)
          (fun y hy ↦ ?_) (fun y _ ↦ by ring)
        obtain ⟨hyN, hyNot⟩ := Finset.mem_sdiff.mp hy
        exfalso; apply hyNot
        refine Finset.mem_filter.mpr ⟨?_, (G.mem_neighborFinset x y).mp hyN⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, hyN⟩)
      · intro x _ hxNot
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        split_ifs
        · simp [ψ, finsuppMulWeight_apply, Finsupp.notMem_support_iff.mp hxNot]
        · rfl
    rw [hsplit, hsym, hred]; ring
  have hcosh_le :
      ∑ x ∈ φ.support, (ψ x) ^ 2 *
          ∑ y ∈ G.neighborFinset x, c x y * (Real.cosh (w x - w y) - 1) ≤
        ((Real.cosh (κ * S) - 1) / S ^ 2) * ‖finsuppToWeightedL2 ω hω ψ‖ ^ 2 := by
    rw [weightedL2_norm_sq_eq_tsum, tsum_eq_sum (s := φ.support)]
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [finsuppToWeightedL2_apply]
      have hinner : ∑ y ∈ G.neighborFinset x, c x y * (Real.cosh (w x - w y) - 1) ≤
          ((Real.cosh (κ * S) - 1) / S ^ 2) * (ω x) ^ 2 := by
        have hstep : ∑ y ∈ G.neighborFinset x, c x y * (Real.cosh (w x - w y) - 1) ≤
            ((Real.cosh (κ * S) - 1) / S ^ 2) *
              ∑ y ∈ G.neighborFinset x, c x y * (ρ x y) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun y hy ↦ ?_
          have hadj : G.Adj x y := (G.mem_neighborFinset x y).mp hy
          have hc0 : 0 ≤ c x y := hc_nonneg x y hadj
          have hcosh_lip : Real.cosh (w x - w y) ≤ Real.cosh (κ * ρ x y) := by
            rw [← Real.cosh_abs (w x - w y)]
            have hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → Real.cosh a ≤ Real.cosh b := by
              intro a b ha hab
              have hd : ∀ u : ℝ, HasDerivAt Real.cosh (Real.sinh u) u := Real.hasDerivAt_cosh
              have hm : MonotoneOn Real.cosh (Set.Ici 0) :=
                monotoneOn_of_deriv_nonneg (convex_Ici 0)
                  (fun u _ ↦ (hd u).continuousAt.continuousWithinAt)
                  (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt) fun u hu ↦ by
                    rw [interior_Ici] at hu; rw [(hd u).deriv]
                    exact Real.sinh_nonneg_iff.mpr hu.le
              exact hm ha (ha.trans hab) hab
            exact hmono _ _ (abs_nonneg _) (hlip x y)
          have hcmp := cosh_sub_one_le_mul_div_sq hκ (hρ.isPseudoMetric.nonneg x y)
            (hjump.le_of_adj hadj) hS
          have hbound : Real.cosh (w x - w y) - 1 ≤
              ((Real.cosh (κ * S) - 1) / S ^ 2) * (ρ x y) ^ 2 := by
            calc Real.cosh (w x - w y) - 1
                ≤ Real.cosh (κ * ρ x y) - 1 := sub_le_sub_right hcosh_lip 1
              _ ≤ ((ρ x y) ^ 2 / S ^ 2) * (Real.cosh (κ * S) - 1) := hcmp
              _ = ((Real.cosh (κ * S) - 1) / S ^ 2) * (ρ x y) ^ 2 := by ring
          calc c x y * (Real.cosh (w x - w y) - 1)
              ≤ c x y * (((Real.cosh (κ * S) - 1) / S ^ 2) * (ρ x y) ^ 2) :=
                mul_le_mul_of_nonneg_left hbound hc0
            _ = ((Real.cosh (κ * S) - 1) / S ^ 2) * (c x y * (ρ x y) ^ 2) := by ring
        have hfac : 0 ≤ (Real.cosh (κ * S) - 1) / S ^ 2 :=
          div_nonneg (by linarith [Real.one_le_cosh (κ * S)]) (sq_nonneg S)
        exact hstep.trans (mul_le_mul_of_nonneg_left (hρ.sum_sq_le x) hfac)
      calc (ψ x) ^ 2 * ∑ y ∈ G.neighborFinset x, c x y * (Real.cosh (w x - w y) - 1)
          ≤ (ψ x) ^ 2 * (((Real.cosh (κ * S) - 1) / S ^ 2) * (ω x) ^ 2) :=
            mul_le_mul_of_nonneg_left hinner (sq_nonneg _)
        _ = ((Real.cosh (κ * S) - 1) / S ^ 2) * ((ω x) ^ 2 * (ψ x) ^ 2) := by ring
    · intro x hx
      simp [ψ, finsuppMulWeight_apply, Finsupp.notMem_support_iff.mp hx]
  rw [hcosh_sum] at hsum_ge
  linarith

private lemma inner_expMul_friedrichsLaplacian_ge {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {ρ : V → V → ℝ} (hρ : G.IsIntrinsicPseudoMetric (fun x ↦ (ω x) ^ 2) c ρ)
    {S : ℝ} (hS : 0 < S) (hjump : G.HasJumpSizeLe ρ S)
    {κ : ℝ} (hκ : 0 ≤ κ) {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M)
    (hlip : ∀ x y : V, |w x - w y| ≤ κ * ρ x y)
    (u : (G.friedrichsLaplacian hω hc hc_nonneg).domain) :
    (G.spectralBottom hω hc hc_nonneg - (Real.cosh (κ * S) - 1) / S ^ 2) *
        ⟪expMulWeightedL2 hω (abs_bdd_two_mul hw) (u : WeightedL2 ω hω),
          (u : WeightedL2 ω hω)⟫_ℝ ≤
      ⟪expMulWeightedL2 hω (abs_bdd_two_mul hw) (u : WeightedL2 ω hω),
        G.friedrichsLaplacian hω hc hc_nonneg u⟫_ℝ := by
  let Δ₀ := G.weightedLaplacianPMap ω hω c
  let Δ := G.friedrichsLaplacian hω hc hc_nonneg
  let M2 := expMulWeightedL2 hω (abs_bdd_two_mul hw)
  have ⟨B, hB⟩ := hw
  obtain ⟨φ, hφ_lim, hφ_dir, hφ_cauchy⟩ := G.exists_finsupp_tendsto_energy hω hc hc_nonneg u
  have hφ_Q : Tendsto (fun n ↦ ⟪finsuppToWeightedL2 ω hω (φ n),
      Δ₀ ⟨finsuppToWeightedL2 ω hω (φ n), ⟨φ n, rfl⟩⟩⟫_ℝ) atTop
      (𝓝 ⟪(u : WeightedL2 ω hω), Δ u⟫_ℝ) :=
    hφ_dir.congr fun n ↦ (G.inner_weightedLaplacianPMap_finsupp_eq_dirichlet hω hc (φ n)).symm
  let ψ : ℕ → (V →₀ ℝ) := fun n ↦ finsuppMulWeight (fun x ↦ Real.exp (2 * w x)) (φ n)
  have hψ_eq (n : ℕ) : finsuppToWeightedL2 ω hω (ψ n) = M2 (finsuppToWeightedL2 ω hω (φ n)) :=
    weightedL2_ext fun x ↦ by simp [ψ, M2, expMulWeightedL2_apply, finsuppMulWeight_apply]
  have hQψ_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ⟪finsuppToWeightedL2 ω hω (ψ n),
        Δ₀ ⟨finsuppToWeightedL2 ω hω (ψ n), ⟨ψ n, rfl⟩⟩⟫_ℝ ≤ C := by
    have h2 : Tendsto (fun n ↦ ‖finsuppToWeightedL2 ω hω (φ n)‖ ^ 2) atTop
        (𝓝 (‖(u : WeightedL2 ω hω)‖ ^ 2)) :=
      (continuous_norm.pow 2).continuousAt.tendsto.comp hφ_lim
    have h3 : Tendsto (fun n ↦
        2 * Real.exp (4 * B) *
          ⟪finsuppToWeightedL2 ω hω (φ n),
            Δ₀ ⟨finsuppToWeightedL2 ω hω (φ n), ⟨φ n, rfl⟩⟩⟫_ℝ +
        4 * Real.exp (4 * B) * κ ^ 2 * ‖finsuppToWeightedL2 ω hω (φ n)‖ ^ 2) atTop
        (𝓝 (2 * Real.exp (4 * B) * ⟪(u : WeightedL2 ω hω), Δ u⟫_ℝ +
          4 * Real.exp (4 * B) * κ ^ 2 * ‖(u : WeightedL2 ω hω)‖ ^ 2)) :=
      (hφ_Q.const_mul _).add (h2.const_mul _)
    have hC₀ := Metric.isBounded_range_of_tendsto _ h3
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hC₀
    refine ⟨max R 0, le_max_right _ _, fun n ↦ ?_⟩
    have hle := G.finsupp_dirichlet_expMul_bound hω hc hc_nonneg hρ hB hlip (φ n)
    have hmem : 2 * Real.exp (4 * B) *
        ⟪finsuppToWeightedL2 ω hω (φ n),
          Δ₀ ⟨finsuppToWeightedL2 ω hω (φ n), ⟨φ n, rfl⟩⟩⟫_ℝ +
        4 * Real.exp (4 * B) * κ ^ 2 * ‖finsuppToWeightedL2 ω hω (φ n)‖ ^ 2 ≤ R := by
      have hball := hR ⟨n, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
      exact (le_abs_self _).trans hball
    exact hle.trans (hmem.trans (le_max_left _ _))
  obtain ⟨C, hC0, hC⟩ := hQψ_bdd
  have hdiff_lim : Tendsto (fun n ↦
      ⟪M2 (finsuppToWeightedL2 ω hω (φ n)), Δ u⟫_ℝ -
        ⟪M2 (finsuppToWeightedL2 ω hω (φ n)),
          Δ₀ ⟨finsuppToWeightedL2 ω hω (φ n), ⟨φ n, rfl⟩⟩⟫_ℝ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hδ : 0 < (ε / (Real.sqrt C + 1)) ^ 2 := by positivity
    have hφ_cauchy' : Tendsto (fun p : ℕ × ℕ ↦
        1 / 2 * ∑' x : V, ∑ y ∈ G.neighborFinset x,
            c x y * ((φ p.1 - φ p.2) x - (φ p.1 - φ p.2) y) ^ 2 +
          ‖finsuppToWeightedL2 ω hω (φ p.1 - φ p.2)‖ ^ 2) atTop (𝓝 0) := by
      rwa [← Filter.prod_atTop_atTop_eq]
    obtain ⟨⟨N₁, N₂⟩, hN⟩ :=
      Metric.tendsto_atTop.mp hφ_cauchy' ((ε / (Real.sqrt C + 1)) ^ 2) hδ
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    let x : Δ₀.domain := ⟨finsuppToWeightedL2 ω hω (ψ n), ⟨ψ n, rfl⟩⟩
    have hsym_u : ⟪M2 (finsuppToWeightedL2 ω hω (φ n)), Δ u⟫_ℝ =
        ⟪Δ₀ x, (u : WeightedL2 ω hω)⟫_ℝ := by
      rw [← hψ_eq n]
      have hle := G.le_friedrichsLaplacian hω hc hc_nonneg
      have h1 := (G.isSelfAdjoint_friedrichsLaplacian hω hc hc_nonneg).isFormalAdjoint
        ⟨finsuppToWeightedL2 ω hω (ψ n), hle.1 ⟨ψ n, rfl⟩⟩ u
      rw [← h1]
      congr 1
      exact (hle.2 (x := x) rfl).symm
    have hsym_n : ⟪M2 (finsuppToWeightedL2 ω hω (φ n)),
        Δ₀ ⟨finsuppToWeightedL2 ω hω (φ n), ⟨φ n, rfl⟩⟩⟫_ℝ =
        ⟪Δ₀ x, finsuppToWeightedL2 ω hω (φ n)⟫_ℝ := by
      rw [← hψ_eq n]
      exact (G.isFormalAdjoint_weightedLaplacianPMap hω hc x
        ⟨finsuppToWeightedL2 ω hω (φ n), ⟨φ n, rfl⟩⟩).symm
    rw [hsym_u, hsym_n]
    have hlim_m : Tendsto (fun m ↦ |⟪Δ₀ x, finsuppToWeightedL2 ω hω (φ m)⟫_ℝ -
        ⟪Δ₀ x, finsuppToWeightedL2 ω hω (φ n)⟫_ℝ|) atTop
        (𝓝 |⟪Δ₀ x, (u : WeightedL2 ω hω)⟫_ℝ - ⟪Δ₀ x, finsuppToWeightedL2 ω hω (φ n)⟫_ℝ|) := by
      have h1 : Tendsto (fun m ↦ ⟪Δ₀ x, finsuppToWeightedL2 ω hω (φ m)⟫_ℝ) atTop
          (𝓝 ⟪Δ₀ x, (u : WeightedL2 ω hω)⟫_ℝ) :=
        (continuous_const.inner continuous_id).continuousAt.tendsto.comp hφ_lim
      exact (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp h1
    have hle_eps : |⟪Δ₀ x, (u : WeightedL2 ω hω)⟫_ℝ - ⟪Δ₀ x, finsuppToWeightedL2 ω hω (φ n)⟫_ℝ| ≤
        Real.sqrt C * (ε / (Real.sqrt C + 1)) := by
      refine le_of_tendsto hlim_m ?_
      filter_upwards [Filter.eventually_ge_atTop (max N₁ N₂)] with m hm
      let d : Δ₀.domain := ⟨finsuppToWeightedL2 ω hω (φ m - φ n), ⟨φ m - φ n, rfl⟩⟩
      have hsub : ⟪Δ₀ x, finsuppToWeightedL2 ω hω (φ m)⟫_ℝ -
          ⟪Δ₀ x, finsuppToWeightedL2 ω hω (φ n)⟫_ℝ =
          ⟪(x : WeightedL2 ω hω), Δ₀ d⟫_ℝ := by
        rw [← inner_sub_right, ← map_sub, G.isFormalAdjoint_weightedLaplacianPMap hω hc x d]
      rw [hsub]
      have hcs := G.dirichlet_bilinear_cauchy_schwarz hω hc hc_nonneg x d
      have hQ_d : ⟪(d : WeightedL2 ω hω), Δ₀ d⟫_ℝ ≤ (ε / (Real.sqrt C + 1)) ^ 2 := by
        have h1 := hN (m, n) ⟨(le_max_left N₁ N₂).trans hm, (le_max_right N₁ N₂).trans hn⟩
        rw [Real.dist_eq, sub_zero] at h1
        have hdir_d := G.inner_weightedLaplacianPMap_finsupp_eq_dirichlet hω hc (φ m - φ n)
        have hnn_d : 0 ≤ ⟪(d : WeightedL2 ω hω), Δ₀ d⟫_ℝ :=
          (G.isNonnegative_weightedLaplacianPMap hω hc hc_nonneg).inner_nonneg_real d
        have hnn_norm : 0 ≤ ‖finsuppToWeightedL2 ω hω (φ m - φ n)‖ ^ 2 := sq_nonneg _
        have h2 := (le_abs_self _).trans h1.le
        change _ ≤ _ at h2
        linarith
      calc |⟪(x : WeightedL2 ω hω), Δ₀ d⟫_ℝ|
          ≤ Real.sqrt ⟪(x : WeightedL2 ω hω), Δ₀ x⟫_ℝ *
              Real.sqrt ⟪(d : WeightedL2 ω hω), Δ₀ d⟫_ℝ :=
            hcs
        _ ≤ Real.sqrt C * Real.sqrt ((ε / (Real.sqrt C + 1)) ^ 2) :=
            mul_le_mul (Real.sqrt_le_sqrt (hC n)) (Real.sqrt_le_sqrt hQ_d)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt C * (ε / (Real.sqrt C + 1)) := by
            rw [Real.sqrt_sq (by positivity)]
    have hstrict : Real.sqrt C * (ε / (Real.sqrt C + 1)) < ε := by
      have hpos : 0 < Real.sqrt C + 1 := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hpos]
      nlinarith
    exact hle_eps.trans_lt hstrict
  have hM2_lim : Tendsto (fun n ↦ M2 (finsuppToWeightedL2 ω hω (φ n))) atTop
      (𝓝 (M2 (u : WeightedL2 ω hω))) :=
    M2.continuous.continuousAt.tendsto.comp hφ_lim
  have hlim_L : Tendsto (fun n ↦
      (G.spectralBottom hω hc hc_nonneg - (Real.cosh (κ * S) - 1) / S ^ 2) *
        ⟪M2 (finsuppToWeightedL2 ω hω (φ n)), finsuppToWeightedL2 ω hω (φ n)⟫_ℝ) atTop
      (𝓝 ((G.spectralBottom hω hc hc_nonneg - (Real.cosh (κ * S) - 1) / S ^ 2) *
        ⟪M2 (u : WeightedL2 ω hω), (u : WeightedL2 ω hω)⟫_ℝ)) :=
    (hM2_lim.inner hφ_lim).const_mul _
  have hlim_R : Tendsto (fun n ↦
      ⟪M2 (finsuppToWeightedL2 ω hω (φ n)),
        Δ₀ ⟨finsuppToWeightedL2 ω hω (φ n), ⟨φ n, rfl⟩⟩⟫_ℝ) atTop
      (𝓝 ⟪M2 (u : WeightedL2 ω hω), Δ u⟫_ℝ) := by
    have h1 : Tendsto (fun n ↦ ⟪M2 (finsuppToWeightedL2 ω hω (φ n)), Δ u⟫_ℝ) atTop
        (𝓝 ⟪M2 (u : WeightedL2 ω hω), Δ u⟫_ℝ) :=
      (continuous_id.inner continuous_const).continuousAt.tendsto.comp hM2_lim
    have h2 := h1.sub hdiff_lim
    rw [sub_zero] at h2
    exact h2.congr fun n ↦ by ring
  exact le_of_tendsto_of_tendsto hlim_L hlim_R (Filter.Eventually.of_forall fun n ↦
    G.inner_expMul_weightedLaplacianPMap_finsupp_ge hω hc hc_nonneg hρ hS hjump hκ hw hlip (φ n))

/-- **Bauer–Hua–Yau integrated maximum principle** for bounded $\kappa$-Lipschitz weights:
if $\rho$ is an intrinsic pseudo-metric for $(G, \omega^2, c)$ with jump size at most $S > 0$,
$\kappa \ge 0$, and $w : V \to \mathbb{R}$ is bounded and $\kappa$-Lipschitz with respect to $\rho$,
then
$t \mapsto \exp\bigl(2\Lambda t - \frac{2}{S^2}(\cosh(\kappa S) - 1) t\bigr)
\|e^w P_t f\|_\omega^2$
is antitone on $[0, \infty)$. -/
theorem integratedMaxPrinciple_antitone {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {ρ : V → V → ℝ} (hρ : G.IsIntrinsicPseudoMetric (fun x ↦ (ω x) ^ 2) c ρ)
    {S : ℝ} (hS : 0 < S) (hjump : G.HasJumpSizeLe ρ S)
    {κ : ℝ} (hκ : 0 ≤ κ) {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M)
    (hlip : ∀ x y : V, |w x - w y| ≤ κ * ρ x y) (f : WeightedL2 ω hω) :
    AntitoneOn (fun t : ℝ ↦
        Real.exp (2 * G.spectralBottom hω hc hc_nonneg * t -
          2 / S ^ 2 * (Real.cosh (κ * S) - 1) * t) *
        ‖expMulWeightedL2 hω hw (G.friedrichsHeatSemigroup hω hc hc_nonneg t f)‖ ^ 2)
      (Set.Ici 0) := by
  set α : ℝ := 2 * G.spectralBottom hω hc hc_nonneg - 2 / S ^ 2 * (Real.cosh (κ * S) - 1)
  let g : ℝ → ℝ := fun t ↦
    ‖expMulWeightedL2 hω hw (G.friedrichsHeatSemigroup hω hc hc_nonneg t f)‖ ^ 2
  let F : ℝ → ℝ := fun t ↦ Real.exp (α * t) * g t
  have hF_eq : (fun t : ℝ ↦
      Real.exp (2 * G.spectralBottom hω hc hc_nonneg * t -
        2 / S ^ 2 * (Real.cosh (κ * S) - 1) * t) *
      ‖expMulWeightedL2 hω hw (G.friedrichsHeatSemigroup hω hc hc_nonneg t f)‖ ^ 2) = F :=
    funext fun t ↦ by simp only [F, g, α]; congr 2; ring
  rw [hF_eq]
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    (continuous_norm.pow 2).comp_continuousOn
      ((expMulWeightedL2 hω hw).continuous.comp_continuousOn
        (G.continuousOn_friedrichsHeatSemigroup_apply hω hc hc_nonneg f))
  have hF_cont : ContinuousOn F (Set.Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hg_cont
  have hF_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), ∃ d : ℝ, HasDerivAt F d t ∧ d ≤ 0 := by
    intro t ht
    let u : (G.friedrichsLaplacian hω hc hc_nonneg).domain :=
      ⟨G.friedrichsHeatSemigroup hω hc hc_nonneg t f,
        G.friedrichsHeatSemigroup_mem_domain hω hc hc_nonneg ht f⟩
    have hu_deriv := G.hasDerivAt_friedrichsHeatSemigroup hω hc hc_nonneg ht f
    have hv_deriv : HasDerivAt
        (fun s : ℝ ↦ expMulWeightedL2 hω hw (G.friedrichsHeatSemigroup hω hc hc_nonneg s f))
        (expMulWeightedL2 hω hw (-G.friedrichsLaplacian hω hc hc_nonneg u)) t :=
      (expMulWeightedL2 hω hw).hasFDerivAt.comp_hasDerivAt t hu_deriv
    have hcomp : expMulWeightedL2 hω hw (expMulWeightedL2 hω hw (u : WeightedL2 ω hω)) =
        expMulWeightedL2 hω (abs_bdd_two_mul hw) (u : WeightedL2 ω hω) :=
      weightedL2_ext fun x ↦ by
        simp only [expMulWeightedL2_apply, ← mul_assoc, ← Real.exp_add]
        congr 2; ring
    have hg_eq : g = fun s : ℝ ↦
        ⟪expMulWeightedL2 hω hw (G.friedrichsHeatSemigroup hω hc hc_nonneg s f),
          expMulWeightedL2 hω hw (G.friedrichsHeatSemigroup hω hc hc_nonneg s f)⟫_ℝ :=
      funext fun s ↦ (real_inner_self_eq_norm_sq _).symm
    have hg_deriv : HasDerivAt g
        (-2 * ⟪expMulWeightedL2 hω (abs_bdd_two_mul hw) (u : WeightedL2 ω hω),
          G.friedrichsLaplacian hω hc hc_nonneg u⟫_ℝ) t := by
      rw [hg_eq]
      have h1 := hv_deriv.inner ℝ hv_deriv
      refine h1.congr_deriv ?_
      change ⟪expMulWeightedL2 hω hw (u : WeightedL2 ω hω),
          expMulWeightedL2 hω hw (-G.friedrichsLaplacian hω hc hc_nonneg u)⟫_ℝ +
        ⟪expMulWeightedL2 hω hw (-G.friedrichsLaplacian hω hc hc_nonneg u),
          expMulWeightedL2 hω hw (u : WeightedL2 ω hω)⟫_ℝ = _
      rw [map_neg, inner_neg_right, inner_neg_left,
        real_inner_comm (expMulWeightedL2 hω hw (u : WeightedL2 ω hω)),
        ← expMulWeightedL2_symm, hcomp]
      ring
    have hexp_deriv : HasDerivAt (fun s : ℝ ↦ Real.exp (α * s)) (α * Real.exp (α * t)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ α * s) α t := by
        simpa using (hasDerivAt_id t).const_mul α
      simpa [mul_comm] using h1.exp
    refine ⟨(α * Real.exp (α * t)) * g t +
        Real.exp (α * t) * (-2 * ⟪expMulWeightedL2 hω (abs_bdd_two_mul hw) (u : WeightedL2 ω hω),
          G.friedrichsLaplacian hω hc hc_nonneg u⟫_ℝ), hexp_deriv.mul hg_deriv, ?_⟩
    have hgt : g t = ⟪expMulWeightedL2 hω (abs_bdd_two_mul hw) (u : WeightedL2 ω hω),
        (u : WeightedL2 ω hω)⟫_ℝ := by
      rw [show g t = ⟪expMulWeightedL2 hω hw (u : WeightedL2 ω hω),
          expMulWeightedL2 hω hw (u : WeightedL2 ω hω)⟫_ℝ from (real_inner_self_eq_norm_sq _).symm,
        ← expMulWeightedL2_symm, hcomp]
    have hge := G.inner_expMul_friedrichsLaplacian_ge hω hc hc_nonneg hρ hS hjump hκ hw hlip u
    have hα : α = 2 * (G.spectralBottom hω hc hc_nonneg - (Real.cosh (κ * S) - 1) / S ^ 2) := by
      simp only [α]; ring
    have hfac : (α * Real.exp (α * t)) * g t +
        Real.exp (α * t) * (-2 * ⟪expMulWeightedL2 hω (abs_bdd_two_mul hw) (u : WeightedL2 ω hω),
          G.friedrichsLaplacian hω hc hc_nonneg u⟫_ℝ) =
        2 * Real.exp (α * t) *
          ((G.spectralBottom hω hc hc_nonneg - (Real.cosh (κ * S) - 1) / S ^ 2) *
              ⟪expMulWeightedL2 hω (abs_bdd_two_mul hw) (u : WeightedL2 ω hω),
                (u : WeightedL2 ω hω)⟫_ℝ -
            ⟪expMulWeightedL2 hω (abs_bdd_two_mul hw) (u : WeightedL2 ω hω),
              G.friedrichsLaplacian hω hc hc_nonneg u⟫_ℝ) := by
      rw [hgt, hα]; ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hge)
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hF_cont ?_ ?_
  · intro t ht
    rw [interior_Ici] at ht
    obtain ⟨_, hd, _⟩ := hF_deriv t ht
    exact hd.differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    obtain ⟨d, hd, hle⟩ := hF_deriv t ht
    rwa [hd.deriv]

/-- Exponential weighted $L^2$ decay bound for the Friedrichs heat semigroup under a bounded
$\kappa$-Lipschitz weight. -/
theorem norm_sq_expMulWeightedL2_friedrichsHeatSemigroup_le {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {ρ : V → V → ℝ} (hρ : G.IsIntrinsicPseudoMetric (fun x ↦ (ω x) ^ 2) c ρ)
    {S : ℝ} (hS : 0 < S) (hjump : G.HasJumpSizeLe ρ S)
    {κ : ℝ} (hκ : 0 ≤ κ) {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M)
    (hlip : ∀ x y : V, |w x - w y| ≤ κ * ρ x y) {t : ℝ} (ht : 0 ≤ t) (f : WeightedL2 ω hω) :
    ‖expMulWeightedL2 hω hw (G.friedrichsHeatSemigroup hω hc hc_nonneg t f)‖ ^ 2 ≤
      Real.exp (-2 * G.spectralBottom hω hc hc_nonneg * t +
          2 / S ^ 2 * (Real.cosh (κ * S) - 1) * t) *
        ‖expMulWeightedL2 hω hw f‖ ^ 2 := by
  have hanti := G.integratedMaxPrinciple_antitone hω hc hc_nonneg hρ hS hjump hκ hw hlip f
    (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
  simp only [mul_zero, sub_zero, Real.exp_zero, one_mul,
    G.friedrichsHeatSemigroup_zero hω hc hc_nonneg, ContinuousLinearMap.id_apply] at hanti
  have hmul := mul_le_mul_of_nonneg_left hanti
    (Real.exp_nonneg (-2 * G.spectralBottom hω hc hc_nonneg * t +
      2 / S ^ 2 * (Real.cosh (κ * S) - 1) * t))
  rw [← mul_assoc, ← Real.exp_add] at hmul
  have hzero : (-2 * G.spectralBottom hω hc hc_nonneg * t +
      2 / S ^ 2 * (Real.cosh (κ * S) - 1) * t) +
      (2 * G.spectralBottom hω hc hc_nonneg * t -
      2 / S ^ 2 * (Real.cosh (κ * S) - 1) * t) = 0 := by ring
  simpa [hzero] using hmul

/-- Squared $L^2$ norm bound for the twisted heat semigroup $P_t^w f$. -/
theorem norm_sq_twistedHeatSemigroup_apply_le {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {ρ : V → V → ℝ} (hρ : G.IsIntrinsicPseudoMetric (fun x ↦ (ω x) ^ 2) c ρ)
    {S : ℝ} (hS : 0 < S) (hjump : G.HasJumpSizeLe ρ S)
    {κ : ℝ} (hκ : 0 ≤ κ) {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M)
    (hlip : ∀ x y : V, |w x - w y| ≤ κ * ρ x y) {t : ℝ} (ht : 0 ≤ t) (f : WeightedL2 ω hω) :
    ‖G.twistedHeatSemigroup hω hc hc_nonneg hw t f‖ ^ 2 ≤
      Real.exp (-2 * G.spectralBottom hω hc hc_nonneg * t +
          2 / S ^ 2 * (Real.cosh (κ * S) - 1) * t) * ‖f‖ ^ 2 := by
  have h1 := G.norm_sq_expMulWeightedL2_friedrichsHeatSemigroup_le hω hc hc_nonneg hρ hS hjump
    hκ hw hlip ht (expMulWeightedL2 hω (abs_bdd_neg hw) f)
  have hcancel : expMulWeightedL2 hω hw (expMulWeightedL2 hω (abs_bdd_neg hw) f) = f := by
    have h := congrArg (fun T : WeightedL2 ω hω →L[ℝ] WeightedL2 ω hω ↦ T f)
      (expMulWeightedL2_comp_neg hω hw)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
    exact h
  rw [hcancel] at h1
  simpa only [twistedHeatSemigroup_def, ContinuousLinearMap.comp_apply] using h1

/-- Operator norm bound for the twisted heat semigroup $P_t^w$:
$\|P_t^w\| \le \exp\bigl(-\Lambda t + \frac{\cosh(\kappa S) - 1}{S^2} t\bigr)$ for $t \ge 0$. -/
theorem norm_twistedHeatSemigroup_le {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x) {c : V → V → ℝ}
    (hc : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {ρ : V → V → ℝ} (hρ : G.IsIntrinsicPseudoMetric (fun x ↦ (ω x) ^ 2) c ρ)
    {S : ℝ} (hS : 0 < S) (hjump : G.HasJumpSizeLe ρ S)
    {κ : ℝ} (hκ : 0 ≤ κ) {w : V → ℝ} (hw : ∃ M : ℝ, ∀ x : V, |w x| ≤ M)
    (hlip : ∀ x y : V, |w x - w y| ≤ κ * ρ x y) {t : ℝ} (ht : 0 ≤ t) :
    ‖G.twistedHeatSemigroup hω hc hc_nonneg hw t‖ ≤
      Real.exp (-G.spectralBottom hω hc hc_nonneg * t +
        (Real.cosh (κ * S) - 1) / S ^ 2 * t) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun f ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, ← Real.exp_nat_mul]
  have hexp : (2 : ℕ) * (-G.spectralBottom hω hc hc_nonneg * t +
      (Real.cosh (κ * S) - 1) / S ^ 2 * t) =
      -2 * G.spectralBottom hω hc hc_nonneg * t +
        2 / S ^ 2 * (Real.cosh (κ * S) - 1) * t := by push_cast; ring
  rw [hexp]
  exact G.norm_sq_twistedHeatSemigroup_apply_le hω hc hc_nonneg hρ hS hjump hκ hw hlip ht f

private lemma abs_clamp_sub_clamp_le (a b u v : ℝ) :
    |max a (min u b) - max a (min v b)| ≤ |u - v| := by
  have hmax : ∀ x y : ℝ, |max a x - max a y| ≤ |x - y| := fun x y ↦ by
    rcases le_total a x with hx | hx <;> rcases le_total a y with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hx, max_eq_right hy, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · simp [max_eq_left hx, max_eq_left hy]
  have hmin : ∀ x y : ℝ, |min x b - min y b| ≤ |x - y| := fun x y ↦ by
    rcases le_total x b with hx | hx <;> rcases le_total y b with hy | hy
    · simp [min_eq_left hx, min_eq_left hy]
    · rw [min_eq_left hx, min_eq_right hy, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right hx, min_eq_left hy, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · simp [min_eq_right hx, min_eq_right hy]
  exact (hmax _ _).trans (hmin u v)

/-- **General integrated maximum principle in $\mathbb{R}_{\ge 0}^\infty$** for arbitrary
(possibly unbounded) $\kappa$-Lipschitz weights `w : V → ℝ`. -/
theorem integratedMaxPrinciple_ennreal_antitone {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {ρ : V → V → ℝ} (hρ : G.IsIntrinsicPseudoMetric (fun x ↦ (ω x) ^ 2) c ρ)
    {S : ℝ} (hS : 0 < S) (hjump : G.HasJumpSizeLe ρ S)
    {κ : ℝ} (hκ : 0 ≤ κ) {w : V → ℝ} (hlip : ∀ x y : V, |w x - w y| ≤ κ * ρ x y)
    (f : WeightedL2 ω hω) :
    AntitoneOn (fun t : ℝ ↦
        ENNReal.ofReal (Real.exp (2 * G.spectralBottom hω hc hc_nonneg * t -
            2 / S ^ 2 * (Real.cosh (κ * S) - 1) * t)) *
          ∑' x : V, ENNReal.ofReal
            ((ω x) ^ 2 * (Real.exp (w x) * G.friedrichsHeatSemigroup hω hc hc_nonneg t f x) ^ 2))
      (Set.Ici 0) := by
  classical
  intro s hs t ht hst
  set α : ℝ := 2 * G.spectralBottom hω hc hc_nonneg - 2 / S ^ 2 * (Real.cosh (κ * S) - 1)
  have hN_bound (N : ℕ) :
      Real.exp (α * t) * ∑' x : V, (ω x) ^ 2 *
          (Real.exp (min (w x) (N : ℝ)) * G.friedrichsHeatSemigroup hω hc hc_nonneg t f x) ^ 2 ≤
        Real.exp (α * s) * ∑' x : V, (ω x) ^ 2 *
          (Real.exp (min (w x) (N : ℝ)) * G.friedrichsHeatSemigroup hω hc hc_nonneg s f x) ^ 2 := by
    let wLN : ℕ → V → ℝ := fun L x ↦ max (-(L : ℝ)) (min (w x) (N : ℝ))
    have hwLN_bdd (L : ℕ) : ∃ M : ℝ, ∀ x : V, |wLN L x| ≤ M := by
      refine ⟨max (L : ℝ) (N : ℝ), fun x ↦ abs_le.mpr ⟨?_, ?_⟩⟩
      · exact le_trans (neg_le_neg (le_max_left _ _)) (le_max_left _ _)
      · have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
        have hM : (N : ℝ) ≤ max (L : ℝ) (N : ℝ) := le_max_right _ _
        have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        exact max_le (by linarith) ((min_le_right _ _).trans hM)
    have hwLN_lip (L : ℕ) (x y : V) : |wLN L x - wLN L y| ≤ κ * ρ x y :=
      (abs_clamp_sub_clamp_le _ _ (w x) (w y)).trans (hlip x y)
    have hdom (u : WeightedL2 ω hω) :
        Tendsto (fun L : ℕ ↦ ∑' x : V, (ω x) ^ 2 * (Real.exp (wLN L x) * u x) ^ 2) atTop
          (𝓝 (∑' x : V, (ω x) ^ 2 * (Real.exp (min (w x) (N : ℝ)) * u x) ^ 2)) := by
      refine tendsto_tsum_of_dominated_convergence
        (bound := fun x : V ↦ (Real.exp (N : ℝ)) ^ 2 * ((ω x) ^ 2 * (u x) ^ 2))
        ((weightedL2_summable_sq_mul_sq u).mul_left _) ?_ ?_
      · intro x
        refine tendsto_const_nhds.mul ?_
        have hconst : ∀ᶠ L : ℕ in atTop, wLN L x = min (w x) (N : ℝ) := by
          filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (-min (w x) (N : ℝ)))] with L hL
          have h1 : -(L : ℝ) ≤ min (w x) (N : ℝ) := by
            have := Nat.le_ceil (-min (w x) (N : ℝ))
            have h2 : (Nat.ceil (-min (w x) (N : ℝ)) : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL
            linarith
          exact max_eq_right h1
        exact (tendsto_const_nhds.congr' (hconst.mono fun L hL ↦ by rw [hL])).pow 2
      · refine Filter.Eventually.of_forall fun L x ↦ ?_
        rw [Real.norm_of_nonneg (by positivity)]
        have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
        have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        have hle : wLN L x ≤ (N : ℝ) := max_le (by linarith) (min_le_right _ _)
        have hexp : (Real.exp (wLN L x)) ^ 2 ≤ (Real.exp (N : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_le_exp.mpr hle) 2
        calc (ω x) ^ 2 * (Real.exp (wLN L x) * u x) ^ 2
            = (Real.exp (wLN L x)) ^ 2 * ((ω x) ^ 2 * (u x) ^ 2) := by ring
          _ ≤ (Real.exp (N : ℝ)) ^ 2 * ((ω x) ^ 2 * (u x) ^ 2) :=
              mul_le_mul_of_nonneg_right hexp (by positivity)
    refine le_of_tendsto_of_tendsto ((hdom _).const_mul _) ((hdom _).const_mul _)
      (Filter.Eventually.of_forall fun L ↦ ?_)
    have hanti := G.integratedMaxPrinciple_antitone hω hc hc_nonneg hρ hS hjump hκ
      (hwLN_bdd L) (hwLN_lip L) f hs ht hst
    have hαt : 2 * G.spectralBottom hω hc hc_nonneg * t -
        2 / S ^ 2 * (Real.cosh (κ * S) - 1) * t = α * t := by simp only [α]; ring
    have hαs : 2 * G.spectralBottom hω hc hc_nonneg * s -
        2 / S ^ 2 * (Real.cosh (κ * S) - 1) * s = α * s := by simp only [α]; ring
    dsimp only at hanti
    rw [hαt, hαs, weightedL2_norm_sq_eq_tsum, weightedL2_norm_sq_eq_tsum] at hanti
    simpa only [expMulWeightedL2_apply] using hanti
  have hsum_min (N : ℕ) (u : WeightedL2 ω hω) :
      Summable (fun x : V ↦ (ω x) ^ 2 * (Real.exp (min (w x) (N : ℝ)) * u x) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun x ↦ ?_)
      ((weightedL2_summable_sq_mul_sq u).mul_left ((Real.exp (N : ℝ)) ^ 2))
    have hexp : (Real.exp (min (w x) (N : ℝ))) ^ 2 ≤ (Real.exp (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_le_exp.mpr (min_le_right _ _)) 2
    calc (ω x) ^ 2 * (Real.exp (min (w x) (N : ℝ)) * u x) ^ 2
        = (Real.exp (min (w x) (N : ℝ))) ^ 2 * ((ω x) ^ 2 * (u x) ^ 2) := by ring
      _ ≤ (Real.exp (N : ℝ)) ^ 2 * ((ω x) ^ 2 * (u x) ^ 2) :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
  have hαt : 2 * G.spectralBottom hω hc hc_nonneg * t -
      2 / S ^ 2 * (Real.cosh (κ * S) - 1) * t = α * t := by simp only [α]; ring
  have hαs : 2 * G.spectralBottom hω hc hc_nonneg * s -
      2 / S ^ 2 * (Real.cosh (κ * S) - 1) * s = α * s := by simp only [α]; ring
  dsimp only
  rw [hαt, hαs, tsum_eq_iSup_sum, ENNReal.mul_iSup]
  refine iSup_le fun F ↦ ?_
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ x ∈ F, w x ≤ (N : ℝ) := by
    by_cases hF : F.Nonempty
    · refine ⟨Nat.ceil (F.sup' hF w), fun x hx ↦ ?_⟩
      exact (Finset.le_sup' w hx).trans (Nat.le_ceil _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hF]
      exact ⟨0, fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩
  have hF_eq : ∑ x ∈ F, ENNReal.ofReal
      ((ω x) ^ 2 * (Real.exp (w x) * G.friedrichsHeatSemigroup hω hc hc_nonneg t f x) ^ 2) =
      ∑ x ∈ F, ENNReal.ofReal
        ((ω x) ^ 2 *
          (Real.exp (min (w x) (N : ℝ)) * G.friedrichsHeatSemigroup hω hc hc_nonneg t f x) ^ 2) :=
    Finset.sum_congr rfl fun x hx ↦ by rw [min_eq_left (hN x hx)]
  rw [hF_eq]
  calc ENNReal.ofReal (Real.exp (α * t)) *
        ∑ x ∈ F, ENNReal.ofReal ((ω x) ^ 2 *
          (Real.exp (min (w x) (N : ℝ)) * G.friedrichsHeatSemigroup hω hc hc_nonneg t f x) ^ 2)
      ≤ ENNReal.ofReal (Real.exp (α * t)) *
          ∑' x : V, ENNReal.ofReal ((ω x) ^ 2 *
            (Real.exp (min (w x) (N : ℝ)) *
              G.friedrichsHeatSemigroup hω hc hc_nonneg t f x) ^ 2) :=
        by gcongr; exact sum_le_tsum F
    _ = ENNReal.ofReal (Real.exp (α * t) * ∑' x : V, (ω x) ^ 2 *
          (Real.exp (min (w x) (N : ℝ)) *
            G.friedrichsHeatSemigroup hω hc hc_nonneg t f x) ^ 2) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum_min N _),
          ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    _ ≤ ENNReal.ofReal (Real.exp (α * s) * ∑' x : V, (ω x) ^ 2 *
          (Real.exp (min (w x) (N : ℝ)) *
            G.friedrichsHeatSemigroup hω hc hc_nonneg s f x) ^ 2) :=
        ENNReal.ofReal_le_ofReal (hN_bound N)
    _ = ENNReal.ofReal (Real.exp (α * s)) *
          ∑' x : V, ENNReal.ofReal ((ω x) ^ 2 *
            (Real.exp (min (w x) (N : ℝ)) *
              G.friedrichsHeatSemigroup hω hc hc_nonneg s f x) ^ 2) := by
        rw [ENNReal.ofReal_mul (Real.exp_nonneg _),
          ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum_min N _)]
    _ ≤ ENNReal.ofReal (Real.exp (α * s)) *
          ∑' x : V, ENNReal.ofReal ((ω x) ^ 2 *
            (Real.exp (w x) * G.friedrichsHeatSemigroup hω hc hc_nonneg s f x) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        refine tsum_le_tsum fun x ↦ ENNReal.ofReal_le_ofReal ?_
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_le_exp.mpr (min_le_left _ _)) 2)
          (sq_nonneg _)

/-- General `ENNReal` exponential weighted $L^2$ bound for arbitrary (possibly unbounded)
$\kappa$-Lipschitz weights `w : V → ℝ` and all $t \ge 0$. -/
theorem tsum_ennreal_exp_mul_friedrichsHeatSemigroup_le {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {ρ : V → V → ℝ} (hρ : G.IsIntrinsicPseudoMetric (fun x ↦ (ω x) ^ 2) c ρ)
    {S : ℝ} (hS : 0 < S) (hjump : G.HasJumpSizeLe ρ S)
    {κ : ℝ} (hκ : 0 ≤ κ) {w : V → ℝ} (hlip : ∀ x y : V, |w x - w y| ≤ κ * ρ x y)
    {t : ℝ} (ht : 0 ≤ t) (f : WeightedL2 ω hω) :
    ∑' x : V, ENNReal.ofReal
        ((ω x) ^ 2 * (Real.exp (w x) * G.friedrichsHeatSemigroup hω hc hc_nonneg t f x) ^ 2) ≤
      ENNReal.ofReal (Real.exp (-2 * G.spectralBottom hω hc hc_nonneg * t +
          2 / S ^ 2 * (Real.cosh (κ * S) - 1) * t)) *
        ∑' x : V, ENNReal.ofReal ((ω x) ^ 2 * (Real.exp (w x) * f x) ^ 2) := by
  have hanti := G.integratedMaxPrinciple_ennreal_antitone hω hc hc_nonneg hρ hS hjump hκ hlip f
    (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
  simp only [mul_zero, sub_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul,
    G.friedrichsHeatSemigroup_zero hω hc hc_nonneg, ContinuousLinearMap.id_apply] at hanti
  have hmul : ENNReal.ofReal (Real.exp (-2 * G.spectralBottom hω hc hc_nonneg * t +
        2 / S ^ 2 * (Real.cosh (κ * S) - 1) * t)) *
      (ENNReal.ofReal (Real.exp (2 * G.spectralBottom hω hc hc_nonneg * t -
        2 / S ^ 2 * (Real.cosh (κ * S) - 1) * t)) *
      ∑' x : V, ENNReal.ofReal ((ω x) ^ 2 *
        (Real.exp (w x) * G.friedrichsHeatSemigroup hω hc hc_nonneg t f x) ^ 2)) ≤
      ENNReal.ofReal (Real.exp (-2 * G.spectralBottom hω hc hc_nonneg * t +
        2 / S ^ 2 * (Real.cosh (κ * S) - 1) * t)) *
      ∑' x : V, ENNReal.ofReal ((ω x) ^ 2 * (Real.exp (w x) * f x) ^ 2) := by
    gcongr
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add] at hmul
  have hzero : (-2 * G.spectralBottom hω hc hc_nonneg * t +
      2 / S ^ 2 * (Real.cosh (κ * S) - 1) * t) +
      (2 * G.spectralBottom hω hc hc_nonneg * t -
      2 / S ^ 2 * (Real.cosh (κ * S) - 1) * t) = 0 := by ring
  simpa [hzero] using hmul

end IntegratedMaxPrinciple

/-! ### 2. Brooks–Sturm Vanishing of Spectral Bottom under Volume Doubling -/

section VolumeDoubling

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- **Brooks–Sturm vanishing of the spectral bottom**: if $\rho$ is an intrinsic pseudo-metric
for $(G, \omega^2, c)$ with jump size at most $S > 0$, all closed balls around $x$ are finite,
and the vertex measure $m(y) = \omega(y)^2$ satisfies polynomial volume doubling on balls around
$x$ for all $R_1 \le r_1 \le r_2$, then $\Lambda(G, \omega, c) = 0$. -/
theorem spectralBottom_eq_zero_of_volDoubling {ω : V → ℝ} (hω : ∀ x : V, 0 < ω x)
    {c : V → V → ℝ} (hc : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, G.Adj x y → 0 ≤ c x y)
    {ρ : V → V → ℝ} (hρ : G.IsIntrinsicPseudoMetric (fun x ↦ (ω x) ^ 2) c ρ)
    {S : ℝ} (hS : 0 < S) (hjump : G.HasJumpSizeLe ρ S) (x : V)
    (hfin : ∀ R : ℝ, 0 ≤ R → (intrinsicBall ρ x R).Finite)
    {d R₁ C_D : ℝ} (hd : 0 < d) (hR₁ : 0 < R₁) (hCD : 0 < C_D)
    (hdoub : ∀ r₁ r₂ : ℝ, R₁ ≤ r₁ → r₁ ≤ r₂ →
      ∑' y : intrinsicBall ρ x r₂, (ω y) ^ 2 ≤
        C_D * (r₂ / r₁) ^ d * ∑' y : intrinsicBall ρ x r₁, (ω y) ^ 2) :
    G.spectralBottom hω hc hc_nonneg = 0 := by
  classical
  have hnonneg : 0 ≤ G.spectralBottom hω hc hc_nonneg := G.spectralBottom_nonneg hω hc hc_nonneg
  have hbound : ∀ R : ℝ, max R₁ S ≤ R →
      G.spectralBottom hω hc hc_nonneg ≤ C_D * (3 : ℝ) ^ d / (2 * R ^ 2) := by
    intro R hR
    have hR_ge_R₁ : R₁ ≤ R := (le_max_left R₁ S).trans hR
    have hR_ge_S : S ≤ R := (le_max_right R₁ S).trans hR
    have hR_pos : 0 < R := hR₁.trans_le hR_ge_R₁
    let g : V → ℝ := intrinsicCutoff ρ (intrinsicBall ρ x R) R
    have hsupp_sub : Function.support g ⊆ intrinsicBall ρ x (2 * R) := by
      have h1 := support_intrinsicCutoff_subset (ρ := ρ) (intrinsicBall ρ x R) hR_pos
      have h2 := intrinsicBallSet_intrinsicBall_subset hρ.isPseudoMetric x R R
      rw [show R + R = 2 * R by ring] at h2
      exact h1.trans h2
    have hfin_R : (intrinsicBall ρ x R).Finite := hfin R hR_pos.le
    have hfin_2R : (intrinsicBall ρ x (2 * R)).Finite := hfin (2 * R) (by positivity)
    have hfin_2RS : (intrinsicBall ρ x (2 * R + S)).Finite := hfin (2 * R + S) (by positivity)
    let φ : V →₀ ℝ := Finsupp.ofSupportFinite g (hfin_2R.subset hsupp_sub)
    have hφ_apply (y : V) : φ y = g y := rfl
    have hvol_eq (r : ℝ) (hr : (intrinsicBall ρ x r).Finite) :
        ∑' y : intrinsicBall ρ x r, (ω y) ^ 2 = ∑ y ∈ hr.toFinset, (ω y) ^ 2 := by
      let _ : Fintype (intrinsicBall ρ x r) := hr.fintype
      rw [tsum_eq_sum (s := Finset.univ)]
      · refine Finset.sum_bij (fun (y : intrinsicBall ρ x r) _ ↦ (y : V))
          (fun y _ ↦ hr.mem_toFinset.mpr y.2) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun y hy ↦ ⟨⟨y, hr.mem_toFinset.mp hy⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      · intro y hy; exact (hy (Finset.mem_univ y)).elim
    have hnorm_ge : ∑' y : intrinsicBall ρ x R, (ω y) ^ 2 ≤
        ‖finsuppToWeightedL2 ω hω φ‖ ^ 2 := by
      rw [hvol_eq R hfin_R, weightedL2_norm_sq_eq_tsum, tsum_eq_sum (s := hfin_2R.toFinset)]
      · have hsub_fin : hfin_R.toFinset ⊆ hfin_2R.toFinset := fun y hy ↦ by
          rw [Set.Finite.mem_toFinset] at hy ⊢
          exact intrinsicBall_mono x (by linarith) hy
        calc ∑ y ∈ hfin_R.toFinset, (ω y) ^ 2
            = ∑ y ∈ hfin_R.toFinset, (ω y) ^ 2 * (finsuppToWeightedL2 ω hω φ y) ^ 2 := by
              refine Finset.sum_congr rfl fun y hy ↦ ?_
              rw [finsuppToWeightedL2_apply, hφ_apply]
              simp only [g, intrinsicCutoff_eq_one_of_mem hρ.isPseudoMetric
                (hfin_R.mem_toFinset.mp hy) R, one_pow, mul_one]
          _ ≤ ∑ y ∈ hfin_2R.toFinset, (ω y) ^ 2 * (finsuppToWeightedL2 ω hω φ y) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_fin fun _ _ _ ↦ by positivity
      · intro y hy
        have hnot : y ∉ Function.support g := fun h ↦
          hy (hfin_2R.mem_toFinset.mpr (hsupp_sub h))
        rw [finsuppToWeightedL2_apply, hφ_apply, Function.notMem_support.mp hnot,
          zero_pow two_ne_zero, mul_zero]
    have hvol_pos : 0 < ∑' y : intrinsicBall ρ x R, (ω y) ^ 2 := by
      rw [hvol_eq R hfin_R]
      refine Finset.sum_pos (fun y _ ↦ pow_pos (hω y) 2) ?_
      exact ⟨x, hfin_R.mem_toFinset.mpr (self_mem_intrinsicBall hρ.isPseudoMetric x hR_pos.le)⟩
    have hφ_ne : finsuppToWeightedL2 ω hω φ ≠ 0 := by
      intro h0
      have : ‖finsuppToWeightedL2 ω hω φ‖ ^ 2 = 0 := by simp [h0]
      linarith
    have hdir_le : (1 / 2 : ℝ) * ∑' y : V, ∑ z ∈ G.neighborFinset y, c y z * (φ y - φ z) ^ 2 ≤
        (1 / (2 * R ^ 2)) * ∑' y : intrinsicBall ρ x (2 * R + S), (ω y) ^ 2 := by
      rw [hvol_eq (2 * R + S) hfin_2RS, tsum_eq_sum (s := hfin_2RS.toFinset)]
      · have hsum_le : ∑ y ∈ hfin_2RS.toFinset,
            ∑ z ∈ G.neighborFinset y, c y z * (φ y - φ z) ^ 2 ≤
            (1 / R ^ 2) * ∑ y ∈ hfin_2RS.toFinset, (ω y) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun y _ ↦ ?_
          have hgrad := G.weightedGradSq_intrinsicCutoff_le hρ (intrinsicBall ρ x R) hR_pos
            (pow_pos (hω y) 2) (fun z hz ↦ hc_nonneg y z hz)
          rw [weightedGradSq_def] at hgrad
          have hmul := mul_le_mul_of_nonneg_left hgrad (sq_nonneg (ω y))
          have hL : (ω y) ^ 2 * ((1 / (ω y) ^ 2) *
              ∑ z ∈ G.neighborFinset y, c y z * (g y - g z) ^ 2) =
              ∑ z ∈ G.neighborFinset y, c y z * (φ y - φ z) ^ 2 := by
            rw [← mul_assoc, mul_one_div_cancel (pow_ne_zero 2 (hω y).ne'), one_mul]; rfl
          rw [hL] at hmul
          linarith
        have h1 := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have h2 : (1 / 2 : ℝ) * ((1 / R ^ 2) * ∑ y ∈ hfin_2RS.toFinset, (ω y) ^ 2) =
            (1 / (2 * R ^ 2)) * ∑ y ∈ hfin_2RS.toFinset, (ω y) ^ 2 := by ring
        linarith
      · intro y hy
        rw [Set.Finite.mem_toFinset, mem_intrinsicBall_iff, not_le] at hy
        refine Finset.sum_eq_zero fun z hz ↦ ?_
        have hadj : G.Adj y z := (G.mem_neighborFinset y z).mp hz
        have hy_out : y ∉ Function.support g := fun h ↦ by
          have hle : ρ x y ≤ 2 * R := mem_intrinsicBall_iff.mp (hsupp_sub h)
          linarith
        have hz_out : z ∉ Function.support g := fun h ↦ by
          have hle : ρ x z ≤ 2 * R := mem_intrinsicBall_iff.mp (hsupp_sub h)
          have htri := hρ.isPseudoMetric.triangle x z y
          rw [hρ.isPseudoMetric.symm z y] at htri
          linarith [hjump.le_of_adj hadj]
        rw [hφ_apply, hφ_apply, Function.notMem_support.mp hy_out,
          Function.notMem_support.mp hz_out, sub_self, zero_pow two_ne_zero, mul_zero]
    have hvol_doub : ∑' y : intrinsicBall ρ x (2 * R + S), (ω y) ^ 2 ≤
        C_D * (3 : ℝ) ^ d * ∑' y : intrinsicBall ρ x R, (ω y) ^ 2 := by
      have hd1 := hdoub R (2 * R + S) hR_ge_R₁ (by linarith)
      have hrat : (2 * R + S) / R ≤ 3 := by
        rw [div_le_iff₀ hR_pos]; linarith
      have hrpow : ((2 * R + S) / R) ^ d ≤ (3 : ℝ) ^ d :=
        Real.rpow_le_rpow (by positivity) hrat hd.le
      exact hd1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrpow hCD.le) hvol_pos.le)
    have hray := G.spectralBottom_le_dirichlet_div_norm_sq hω hc hc_nonneg φ hφ_ne
    have hnorm_pos : 0 < ‖finsuppToWeightedL2 ω hω φ‖ ^ 2 := hvol_pos.trans_le hnorm_ge
    calc G.spectralBottom hω hc hc_nonneg
        ≤ ((1 / 2 : ℝ) * ∑' y : V, ∑ z ∈ G.neighborFinset y, c y z * (φ y - φ z) ^ 2) /
            ‖finsuppToWeightedL2 ω hω φ‖ ^ 2 := hray
      _ ≤ ((1 / (2 * R ^ 2)) * ∑' y : intrinsicBall ρ x (2 * R + S), (ω y) ^ 2) /
            (∑' y : intrinsicBall ρ x R, (ω y) ^ 2) :=
          div_le_div₀ (by positivity) hdir_le hvol_pos hnorm_ge
      _ ≤ ((1 / (2 * R ^ 2)) *
            (C_D * (3 : ℝ) ^ d * ∑' y : intrinsicBall ρ x R, (ω y) ^ 2)) /
            (∑' y : intrinsicBall ρ x R, (ω y) ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvol_doub (by positivity))
            hvol_pos.le
      _ = C_D * (3 : ℝ) ^ d / (2 * R ^ 2) := by
          field_simp [hvol_pos.ne', hR_pos.ne']
  by_contra hne
  have hpos : 0 < G.spectralBottom hω hc hc_nonneg := lt_of_le_of_ne hnonneg (Ne.symm hne)
  let R := max (max R₁ S) (Real.sqrt (C_D * (3 : ℝ) ^ d / G.spectralBottom hω hc hc_nonneg) + 1)
  have hR_ge : max R₁ S ≤ R := le_max_left _ _
  have hR_gt : Real.sqrt (C_D * (3 : ℝ) ^ d / G.spectralBottom hω hc hc_nonneg) < R :=
    lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hR_pos : 0 < R := lt_of_lt_of_le (lt_of_lt_of_le hR₁ (le_max_left _ _)) hR_ge
  have hsq : C_D * (3 : ℝ) ^ d / G.spectralBottom hω hc hc_nonneg < R ^ 2 := by
    have h1 := pow_lt_pow_left₀ hR_gt (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hlt : C_D * (3 : ℝ) ^ d / (2 * R ^ 2) < G.spectralBottom hω hc hc_nonneg := by
    rw [div_lt_iff₀ (by positivity)]
    have h2 : C_D * (3 : ℝ) ^ d < R ^ 2 * G.spectralBottom hω hc hc_nonneg :=
      (div_lt_iff₀ hpos).mp hsq
    nlinarith
  linarith [hbound R hR_ge]

end VolumeDoubling

/-! ### 3. Concrete Witness on the Natural Ray Graph -/

section NatRayWitness

private lemma natRayGraph_degree_pos (n : ℕ) : 0 < (natRayGraph.degree n : ℝ) := by
  have h1 : 0 < natRayGraph.degree n := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
    exact ⟨n + 1, (natRayGraph.mem_neighborFinset n (n + 1)).mpr (Or.inl rfl)⟩
  exact_mod_cast h1

private lemma natRayGraph_degree_le_two (n : ℕ) : (natRayGraph.degree n : ℝ) ≤ 2 := by
  have hle : natRayGraph.degree n ≤ 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : natRayGraph.neighborFinset n ⊆ {n + 1, n - 1} := by
      intro k hk
      rw [natRayGraph.mem_neighborFinset, natRayGraph_adj] at hk
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  exact_mod_cast hle

/-- Every vertex of `SimpleGraph.natRayGraph` has strictly positive square-root degree. -/
lemma natRayGraph_sqrt_degree_pos (n : ℕ) :
    0 < Real.sqrt (natRayGraph.degree n : ℝ) :=
  Real.sqrt_pos.mpr (natRayGraph_degree_pos n)

/-- Positive infinite-graph witness: the Friedrichs Laplacian on `SimpleGraph.natRayGraph` with
unit edge conductances and normalizing degree measure $m(n) = \deg(n)$ has spectral bottom `0`. -/
theorem spectralBottom_natRayGraph_eq_zero :
    natRayGraph.spectralBottom (ω := fun n ↦ Real.sqrt (natRayGraph.degree n : ℝ))
      natRayGraph_sqrt_degree_pos (c := fun _ _ ↦ 1) (fun _ _ ↦ rfl)
      (fun _ _ _ ↦ zero_le_one) = 0 := by
  classical
  let ρ : ℕ → ℕ → ℝ := fun u v ↦ (natRayGraph.dist u v : ℝ)
  have hρ_sq : (fun n : ℕ ↦ (Real.sqrt (natRayGraph.degree n : ℝ)) ^ 2) =
      fun n : ℕ ↦ (natRayGraph.degree n : ℝ) :=
    funext fun n ↦ Real.sq_sqrt (natRayGraph_degree_pos n).le
  have hρ : natRayGraph.IsIntrinsicPseudoMetric
      (fun n ↦ (Real.sqrt (natRayGraph.degree n : ℝ)) ^ 2) (fun _ _ ↦ 1) ρ := by
    rw [hρ_sq]; exact isIntrinsicPseudoMetric_natRayGraph_combDist
  refine natRayGraph.spectralBottom_eq_zero_of_volDoubling
    (ω := fun n ↦ Real.sqrt (natRayGraph.degree n : ℝ)) natRayGraph_sqrt_degree_pos
    (c := fun _ _ ↦ 1) (fun _ _ ↦ rfl) (fun _ _ _ ↦ zero_le_one)
    hρ one_pos (hasJumpSizeLe_combDist natRayGraph) 0
    (fun R _ ↦ finite_intrinsicBall_natRayGraph_combDist 0 R)
    (d := 1) (R₁ := 1) (C_D := 4) one_pos one_pos (by norm_num) ?_
  intro r₁ r₂ hr₁ hr₁₂
  have hball (r : ℝ) (hr : 0 ≤ r) :
      intrinsicBall ρ 0 r = (Finset.range (Nat.floor r + 1) : Set ℕ) := by
    ext k
    simp only [mem_intrinsicBall_iff, ρ, natRayGraph_dist_eq_abs_sub, Nat.cast_zero, zero_sub,
      abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k), Finset.mem_coe, Finset.mem_range,
      Nat.lt_succ_iff, Nat.le_floor_iff hr]
  have hvol_eq (r : ℝ) (hr : 0 ≤ r) :
      ∑' y : intrinsicBall ρ 0 r, (Real.sqrt (natRayGraph.degree (y : ℕ) : ℝ)) ^ 2 =
        ∑ k ∈ Finset.range (Nat.floor r + 1), (natRayGraph.degree k : ℝ) := by
    have hfin := finite_intrinsicBall_natRayGraph_combDist 0 r
    let _ : Fintype (intrinsicBall ρ 0 r) := hfin.fintype
    rw [tsum_eq_sum (s := Finset.univ)]
    · refine Finset.sum_bij (fun (y : intrinsicBall ρ 0 r) _ ↦ (y : ℕ))
        (fun y _ ↦ Finset.mem_coe.mp (hball r hr ▸ y.2))
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun k hk ↦ ⟨⟨k, by rw [hball r hr]; exact Finset.mem_coe.mpr hk⟩, Finset.mem_univ _, rfl⟩)
        (fun y _ ↦ Real.sq_sqrt (natRayGraph_degree_pos (y : ℕ)).le)
    · intro y hy; exact (hy (Finset.mem_univ y)).elim
  rw [hvol_eq r₂ (by linarith), hvol_eq r₁ (by linarith), Real.rpow_one]
  have hupper : ∑ k ∈ Finset.range (Nat.floor r₂ + 1), (natRayGraph.degree k : ℝ) ≤
      2 * ((Nat.floor r₂ : ℝ) + 1) := by
    calc ∑ k ∈ Finset.range (Nat.floor r₂ + 1), (natRayGraph.degree k : ℝ)
        ≤ ∑ _k ∈ Finset.range (Nat.floor r₂ + 1), (2 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ natRayGraph_degree_le_two k
      _ = 2 * ((Nat.floor r₂ : ℝ) + 1) := by simp [mul_comm]
  have hlower : (Nat.floor r₁ : ℝ) + 1 ≤
      ∑ k ∈ Finset.range (Nat.floor r₁ + 1), (natRayGraph.degree k : ℝ) := by
    calc (Nat.floor r₁ : ℝ) + 1
        = ∑ _k ∈ Finset.range (Nat.floor r₁ + 1), (1 : ℝ) := by simp
      _ ≤ ∑ k ∈ Finset.range (Nat.floor r₁ + 1), (natRayGraph.degree k : ℝ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have h1 : 1 ≤ natRayGraph.degree k := by
            have := natRayGraph_degree_pos k
            have hnat : 0 < natRayGraph.degree k := by exact_mod_cast this
            omega
          exact_mod_cast h1
  have hfl₂ : (Nat.floor r₂ : ℝ) + 1 ≤ 2 * r₂ := by
    linarith [Nat.floor_le (show 0 ≤ r₂ by linarith)]
  have hfl₁ : r₁ ≤ (Nat.floor r₁ : ℝ) + 1 := (Nat.lt_floor_add_one r₁).le
  have hr₁_pos : 0 < r₁ := by linarith
  have hr₂_pos : 0 < r₂ := by linarith
  calc ∑ k ∈ Finset.range (Nat.floor r₂ + 1), (natRayGraph.degree k : ℝ)
      ≤ 2 * ((Nat.floor r₂ : ℝ) + 1) := hupper
    _ ≤ 2 * (2 * r₂) := by linarith
    _ = 4 * (r₂ / r₁) * r₁ := by field_simp [hr₁_pos.ne']; ring
    _ ≤ 4 * (r₂ / r₁) * ((Nat.floor r₁ : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hfl₁ (by positivity)
    _ ≤ 4 * (r₂ / r₁) * ∑ k ∈ Finset.range (Nat.floor r₁ + 1), (natRayGraph.degree k : ℝ) :=
        mul_le_mul_of_nonneg_left hlower (by positivity)

end NatRayWitness

end SimpleGraph
