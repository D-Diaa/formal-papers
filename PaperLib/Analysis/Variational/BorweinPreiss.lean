module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.UniformSpace.Cauchy

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Borwein--Preiss Smooth Variational Principle

This module establishes the quadratic Borwein--Preiss variational principle in complete metric
spaces (J. M. Borwein and D. Preiss, *Trans. Amer. Math. Soc.* **303** (1987), 517--527;
A. Kruger, S. Plubtieng, and T. Seangwattana, *J. Math. Anal. Appl.* **435** (2016),
1183--1193) under standard Lean axioms.

Given a lower semicontinuous bounded-below function $\varphi : X \to \mathbb{R}$ on a complete
subset $C$ of a metric space $X$, tolerances $\varepsilon, \lambda > 0$, geometric weight ratio
$\mu \in (0, 1)$, and an approximate minimizer $x_0 \in C$ with
$\varphi(x_0) \le \inf_{C} \varphi + \varepsilon$, the theorem constructs a limit point
$x_\star \in C$ and a convergent sequence of centers $(v_k)_{k \in \mathbb{N}}$ in $C$ with
$v_0 = x_0$, $v_k \to x_\star$, and $\mathrm{dist}(x_\star, v_k) \le \lambda$ for all $k$,
such that $x_\star$ minimizes the smooth quadratic series perturbation
$$x \longmapsto \varphi(x) + \frac{\varepsilon}{\lambda^2} \sum_{k=0}^\infty (1 - \mu)\mu^k
  \,\mathrm{dist}(x, v_k)^2$$
over $C$ and satisfies the quantitative descent bound at $x_0$. When the strict inequality
$\varphi(x_0) < \inf_{C} \varphi + \varepsilon$ holds, $x_\star$ is the unique (strict)
minimizer of the perturbed functional on $C$.

## Main declarations

- `Variational.borweinPreiss_on_isComplete`: quadratic Borwein--Preiss variational principle on
  a complete subset of a metric space.
- `Variational.borweinPreiss_strict_on_isComplete`: strict-uniqueness Borwein--Preiss principle
  under the strict approximate-minimizer hypothesis $\varphi(x_0) < \inf_C \varphi + \varepsilon$.
- `Variational.borweinPreiss_on_isClosed`, `Variational.borweinPreiss_strict_on_isClosed`:
  specializations to closed subsets of a complete metric space.
- `Variational.borweinPreiss`, `Variational.borweinPreiss_strict`: whole-space Borwein--Preiss
  variational principles on a complete metric space.
- `Variational.borweinPreiss_on_isClosed_any_start`: arbitrary-coefficient form with penalty
  weight $c > 0$ and $\varphi(x_0) \le \inf_C \varphi + c \lambda^2$.
- `Variational.borweinPreiss_of_bddBelow_exists`: existence form on a nonempty complete subset
  selecting an approximate starting point automatically with strict minimization.
- `Variational.not_borweinPreiss_on_Ioo`: counterexample on the incomplete interval $(0, 1)$
  showing that completeness cannot be omitted.
-/

public section

universe u

namespace Variational

open Filter Set Topology

section InternalEngine

private def bpFun {X : Type u} [MetricSpace X] (ψ : X → ℝ) (c α μ : ℝ) (w : ℕ → X)
    (n : ℕ) (x : X) : ℝ :=
  ψ x + c * ∑ k ∈ Finset.range (n + 1), (α * μ ^ k) * dist x (w k) ^ 2

private lemma bpFun_zero {X : Type u} [MetricSpace X] (ψ : X → ℝ) (c α μ : ℝ) (w : ℕ → X)
    (x : X) : bpFun ψ c α μ w 0 x = ψ x + c * (α * dist x (w 0) ^ 2) := by
  simp [bpFun]

private lemma bpFun_succ {X : Type u} [MetricSpace X] (ψ : X → ℝ) (c α μ : ℝ) (w : ℕ → X)
    (n : ℕ) (x : X) :
    bpFun ψ c α μ w (n + 1) x =
      bpFun ψ c α μ w n x + c * ((α * μ ^ (n + 1)) * dist x (w (n + 1)) ^ 2) := by
  simp only [bpFun, Finset.sum_range_succ, mul_add]
  ring

private lemma bpFun_congr {X : Type u} [MetricSpace X] (ψ : X → ℝ) (c α μ : ℝ) {w₁ w₂ : ℕ → X}
    {n : ℕ} (h : ∀ k ≤ n, w₁ k = w₂ k) (x : X) :
    bpFun ψ c α μ w₁ n x = bpFun ψ c α μ w₂ n x := by
  unfold bpFun
  congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

private lemma bpFun_ge_base {X : Type u} [MetricSpace X] {ψ : X → ℝ} {c α μ : ℝ}
    (hc : 0 ≤ c) (hα : 0 ≤ α) (hμ : 0 ≤ μ) (w : ℕ → X) (n : ℕ) (x : X) :
    ψ x ≤ bpFun ψ c α μ w n x := by
  have hsum : 0 ≤ ∑ k ∈ Finset.range (n + 1), (α * μ ^ k) * dist x (w k) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ by positivity
  unfold bpFun
  nlinarith

private lemma bpFun_mono_step {X : Type u} [MetricSpace X] {ψ : X → ℝ} {c α μ : ℝ}
    (hc : 0 ≤ c) (hα : 0 ≤ α) (hμ : 0 ≤ μ) (w : ℕ → X) (n : ℕ) (x : X) :
    bpFun ψ c α μ w n x ≤ bpFun ψ c α μ w (n + 1) x := by
  rw [bpFun_succ]
  have hterm : 0 ≤ c * ((α * μ ^ (n + 1)) * dist x (w (n + 1)) ^ 2) := by positivity
  linarith

private lemma bpFun_lsc {X : Type u} [MetricSpace X] {C : Set X} {ψ : X → ℝ}
    (hψ : LowerSemicontinuousOn ψ C) (c α μ : ℝ) (w : ℕ → X) (n : ℕ) :
    LowerSemicontinuousOn (bpFun ψ c α μ w n) C := by
  have hcont : Continuous (fun x : X ↦
      c * ∑ k ∈ Finset.range (n + 1), (α * μ ^ k) * dist x (w k) ^ 2) :=
    continuous_const.mul <| continuous_finsetSum _ fun k _ ↦
      continuous_const.mul ((continuous_id.dist continuous_const).pow 2)
  exact hψ.add (hcont.lowerSemicontinuous.lowerSemicontinuousOn C)

private lemma le_of_lsc_tendsto {X : Type u} [MetricSpace X] {C : Set X} {g : X → ℝ}
    (hg : LowerSemicontinuousOn g C) {w : ℕ → X} {x_star : X} (hx : x_star ∈ C)
    (hw : ∀ k, w k ∈ C) (htend : Tendsto w atTop (𝓝 x_star)) {b : ℝ}
    (hle : ∀ᶠ k in atTop, g (w k) ≤ b) : g x_star ≤ b := by
  by_contra hlt
  push Not at hlt
  have hmem : ∀ᶠ x in 𝓝[C] x_star, b < g x := hg x_star hx b hlt
  have htend_within : Tendsto w atTop (𝓝[C] x_star) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend (Eventually.of_forall hw)
  obtain ⟨k, hk1, hk2⟩ := (hle.and (htend_within.eventually hmem)).exists
  linarith

private lemma exists_le_sInf_add_mul_gap {X : Type u} {C : Set X} {g : X → ℝ}
    (hbdd : BddBelow (g '' C)) {r : ℝ} (hr : 0 < r) {x : X} (hx : x ∈ C) :
    ∃ y ∈ C, g y ≤ sInf (g '' C) + r * (g x - sInf (g '' C)) := by
  have hγ : sInf (g '' C) ≤ g x := csInf_le hbdd ⟨x, hx, rfl⟩
  rcases eq_or_lt_of_le hγ with heq | hlt
  · exact ⟨x, hx, by rw [← heq]; ring_nf; exact le_rfl⟩
  · have hstep : sInf (g '' C) < sInf (g '' C) + r * (g x - sInf (g '' C)) := by
      have : 0 < r * (g x - sInf (g '' C)) := mul_pos hr (sub_pos.mpr hlt)
      linarith
    obtain ⟨_, ⟨y, hy, rfl⟩, hylt⟩ := exists_lt_of_csInf_lt ⟨g x, mem_image_of_mem g hx⟩ hstep
    exact ⟨y, hy, hylt.le⟩

private lemma bddBelow_bpFun_image {X : Type u} [MetricSpace X] {C : Set X} {ψ : X → ℝ}
    (hbdd : BddBelow (ψ '' C)) {c α μ : ℝ} (hc : 0 ≤ c) (hα : 0 ≤ α) (hμ : 0 ≤ μ)
    (w : ℕ → X) (n : ℕ) : BddBelow (bpFun ψ c α μ w n '' C) := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact le_trans (hM ⟨x, hx, rfl⟩) (bpFun_ge_base hc hα hμ w n x)

private lemma tsum_geom_weights {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) :
    ∑' k : ℕ, (1 - μ) * μ ^ k = 1 := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one hμ0 hμ1]
  exact mul_inv_cancel₀ (sub_ne_zero.mpr hμ1.ne')

private lemma exists_pow_mul_lt {μ η : ℝ} (ε : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hη : 0 < η) : ∃ m : ℕ, 1 ≤ m ∧ μ ^ m * ε < η := by
  have htend : Tendsto (fun m : ℕ ↦ μ ^ m * ε) atTop (𝓝 (0 * ε)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hμ0 hμ1).mul_const ε
  rw [zero_mul] at htend
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 η hη)
  exact ⟨max 1 N, le_max_left _ _, hN (max 1 N) (le_max_right _ _)⟩

private lemma bpFun_build_seq {X : Type u} [MetricSpace X] {C : Set X} {ψ : X → ℝ}
    (hbdd : BddBelow (ψ '' C)) {c α μ : ℝ} (hc : 0 < c) (hα : 0 < α) (hμ0 : 0 < μ)
    {w₀ : X} (hw₀ : w₀ ∈ C) :
    ∃ w : ℕ → X,
      w 0 = w₀ ∧
      (∀ n, w n ∈ C) ∧
      ∀ n, bpFun ψ c α μ w n (w (n + 1)) ≤
        sInf (bpFun ψ c α μ w n '' C) +
          (μ / 2) * (bpFun ψ c α μ w n (w n) - sInf (bpFun ψ c α μ w n '' C)) := by
  classical
  let chooseNext : (ℕ → X) → ℕ → X := fun f n ↦
    if h : ∃ y ∈ C, bpFun ψ c α μ f n y ≤
        sInf (bpFun ψ c α μ f n '' C) +
          (μ / 2) * (bpFun ψ c α μ f n (f n) - sInf (bpFun ψ c α μ f n '' C)) then
      Classical.choose h
    else f n
  let seq : ℕ → (ℕ → X) :=
    Nat.rec (fun _ ↦ w₀) (fun n f ↦ Function.update f (n + 1) (chooseNext f n))
  let w : ℕ → X := fun k ↦ seq k k
  have hseq_eq : ∀ {k n : ℕ}, k ≤ n → seq n k = w k := by
    intro k n hkn
    induction hkn with
    | refl => rfl
    | @step m hkm ih =>
      change Function.update (seq m) (m + 1) (chooseNext (seq m) m) k = w k
      rw [Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le hkm))]
      exact ih
  have hbp_seq : ∀ n x, bpFun ψ c α μ (seq n) n x = bpFun ψ c α μ w n x :=
    fun n x ↦ bpFun_congr ψ c α μ (fun k hkn ↦ hseq_eq hkn) x
  have hbp_seq_img : ∀ n, bpFun ψ c α μ (seq n) n '' C = bpFun ψ c α μ w n '' C := by
    intro n; ext y; simp only [mem_image, hbp_seq n]
  have hstep_from_mem : ∀ n, w n ∈ C →
      w (n + 1) ∈ C ∧
      bpFun ψ c α μ w n (w (n + 1)) ≤
        sInf (bpFun ψ c α μ w n '' C) +
          (μ / 2) * (bpFun ψ c α μ w n (w n) - sInf (bpFun ψ c α μ w n '' C)) := by
    intro n hwn
    have hbdd_n : BddBelow (bpFun ψ c α μ (seq n) n '' C) :=
      bddBelow_bpFun_image hbdd hc.le hα.le hμ0.le (seq n) n
    have hsn : seq n n ∈ C := by simpa only [w] using hwn
    have hex : ∃ y ∈ C, bpFun ψ c α μ (seq n) n y ≤
        sInf (bpFun ψ c α μ (seq n) n '' C) +
          (μ / 2) * (bpFun ψ c α μ (seq n) n (seq n n) -
            sInf (bpFun ψ c α μ (seq n) n '' C)) :=
      exists_le_sInf_add_mul_gap hbdd_n (half_pos hμ0) hsn
    have hwn1 : w (n + 1) = Classical.choose hex := by
      change Function.update (seq n) (n + 1) (chooseNext (seq n) n) (n + 1) = _
      rw [Function.update_self]
      exact dite_eq_left hex
    obtain ⟨hyC, hyle⟩ := Classical.choose_spec hex
    rw [← hwn1, hbp_seq n, hbp_seq n, hbp_seq_img n] at hyle
    exact ⟨hwn1 ▸ hyC, hyle⟩
  have hmem : ∀ n, w n ∈ C := by
    intro n
    induction n with
    | zero => exact hw₀
    | succ n ih => exact (hstep_from_mem n ih).1
  exact ⟨w, rfl, hmem, fun n ↦ (hstep_from_mem n (hmem n)).2⟩

private lemma bpFun_tail_le {X : Type u} [MetricSpace X] {ψ : X → ℝ} {c α μ lam : ℝ}
    (hc : 0 < c) (hα : 0 < α) (hμ0 : 0 < μ) (hμ1 : μ < 1) {w : ℕ → X} {x_star : X}
    (hsum : Summable (fun k ↦ (α * μ ^ k) * dist x_star (w k) ^ 2))
    (hx_dist_sq : ∀ k, dist x_star (w k) ^ 2 ≤ lam ^ 2 * (1 / 2 : ℝ) ^ k) (n : ℕ) :
    (ψ x_star + c * ∑' k, (α * μ ^ k) * dist x_star (w k) ^ 2) - bpFun ψ c α μ w n x_star ≤
      c * (α * lam ^ 2 * (1 - μ / 2)⁻¹ * (μ / 2) ^ (n + 1)) := by
  have hr0 : 0 < μ / 2 := half_pos hμ0
  have hr1 : μ / 2 < 1 := by linarith
  have hsplit := hsum.sum_add_tsum_nat_add (n + 1)
  have hdiff : (ψ x_star + c * ∑' k, (α * μ ^ k) * dist x_star (w k) ^ 2) -
      bpFun ψ c α μ w n x_star =
      c * ∑' j, (α * μ ^ (j + (n + 1))) * dist x_star (w (j + (n + 1))) ^ 2 := by
    change (ψ x_star + c * ∑' k, (α * μ ^ k) * dist x_star (w k) ^ 2) -
      (ψ x_star + c * ∑ k ∈ Finset.range (n + 1), (α * μ ^ k) * dist x_star (w k) ^ 2) = _
    rw [← hsplit]; ring
  rw [hdiff]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  have hdom : Summable (fun j : ℕ ↦ (α * lam ^ 2 * (μ / 2) ^ (n + 1)) * (μ / 2) ^ j) :=
    (summable_geometric_of_lt_one hr0.le hr1).mul_left _
  have hsum_shift : Summable (fun j : ℕ ↦
      (α * μ ^ (j + (n + 1))) * dist x_star (w (j + (n + 1))) ^ 2) :=
    (summable_nat_add_iff (n + 1)).mpr hsum
  have hhalf : μ * (1 / 2 : ℝ) = μ / 2 := by ring
  have hterm : ∀ j, (α * μ ^ (j + (n + 1))) * dist x_star (w (j + (n + 1))) ^ 2 ≤
      (α * lam ^ 2 * (μ / 2) ^ (n + 1)) * (μ / 2) ^ j := by
    intro j
    have hpow : μ ^ (j + (n + 1)) * (1 / 2 : ℝ) ^ (j + (n + 1)) =
        (μ / 2) ^ (n + 1) * (μ / 2) ^ j := by
      rw [← mul_pow, hhalf, add_comm, pow_add]
    calc (α * μ ^ (j + (n + 1))) * dist x_star (w (j + (n + 1))) ^ 2
        ≤ (α * μ ^ (j + (n + 1))) * (lam ^ 2 * (1 / 2 : ℝ) ^ (j + (n + 1))) :=
          mul_le_mul_of_nonneg_left (hx_dist_sq _) (by positivity)
      _ = α * lam ^ 2 * (μ ^ (j + (n + 1)) * (1 / 2 : ℝ) ^ (j + (n + 1))) := by ring
      _ = (α * lam ^ 2 * (μ / 2) ^ (n + 1)) * (μ / 2) ^ j := by rw [hpow]; ring
  calc ∑' j, (α * μ ^ (j + (n + 1))) * dist x_star (w (j + (n + 1))) ^ 2
      ≤ ∑' j, (α * lam ^ 2 * (μ / 2) ^ (n + 1)) * (μ / 2) ^ j :=
        hsum_shift.tsum_le_tsum hterm hdom
    _ = (α * lam ^ 2 * (μ / 2) ^ (n + 1)) * (1 - μ / 2)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1]
    _ = α * lam ^ 2 * (1 - μ / 2)⁻¹ * (μ / 2) ^ (n + 1) := by ring

private lemma borweinPreiss_iter_strict {X : Type u} [MetricSpace X] {C : Set X} {ψ : X → ℝ}
    {c α μ lam ε₀ : ℝ} (hc : 0 < c) (hα : 0 < α) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    {w : ℕ → X} {x_star : X} (htend : Tendsto w atTop (𝓝 x_star))
    (hsum : ∀ x : X, Summable (fun k ↦ (α * μ ^ k) * dist x (w k) ^ 2))
    (hx_sub : ∀ n, bpFun ψ c α μ w n x_star ≤ bpFun ψ c α μ w n (w n))
    (hx_dist_sq : ∀ k, dist x_star (w k) ^ 2 ≤ lam ^ 2 * (1 / 2 : ℝ) ^ k)
    (hgap : ∀ n, bpFun ψ c α μ w n (w n) - sInf (bpFun ψ c α μ w n '' C) ≤ ε₀ * (μ / 2) ^ n)
    (hγ_le : ∀ n, ∀ x ∈ C, sInf (bpFun ψ c α μ w n '' C) ≤ bpFun ψ c α μ w n x) :
    ∀ x ∈ C, x ≠ x_star →
      ψ x_star + c * (∑' k, (α * μ ^ k) * dist x_star (w k) ^ 2) <
        ψ x + c * (∑' k, (α * μ ^ k) * dist x (w k) ^ 2) := by
  intro x hx hxne
  by_contra hle
  push Not at hle
  have hd : 0 < dist x x_star := dist_pos.mpr hxne
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (dist x x_star / 2) (half_pos hd)
  let K : ℝ := c * (α * lam ^ 2 * (1 - μ / 2)⁻¹) + ε₀ * (2 / μ)
  have hev : ∀ᶠ n in atTop, c * α * (dist x x_star / 2) ^ 2 ≤ K * (1 / 2 : ℝ) ^ (n + 1) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hdist_big : dist x x_star / 2 ≤ dist x (w (n + 1)) := by
      have hlt := hN (n + 1) (Nat.le_succ_of_le hn)
      have htri := dist_triangle x (w (n + 1)) x_star
      linarith
    have hsq_big : (dist x x_star / 2) ^ 2 ≤ dist x (w (n + 1)) ^ 2 :=
      pow_le_pow_left₀ (half_pos hd).le hdist_big 2
    have hgx_le : bpFun ψ c α μ w (n + 1) x ≤
        ψ x + c * ∑' k, (α * μ ^ k) * dist x (w k) ^ 2 := by
      change ψ x + c * ∑ k ∈ Finset.range (n + 2), (α * μ ^ k) * dist x (w k) ^ 2 ≤ _
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left
          ((hsum x).sum_le_tsum (Finset.range (n + 2)) fun k _ ↦ by positivity) hc.le)
    have hlow : c * α * (dist x x_star / 2) ^ 2 * μ ^ (n + 1) ≤
        (ψ x_star + c * ∑' k, (α * μ ^ k) * dist x_star (w k) ^ 2) - bpFun ψ c α μ w n x := by
      have hsucc := bpFun_succ ψ c α μ w n x
      have hmul : c * ((α * μ ^ (n + 1)) * (dist x x_star / 2) ^ 2) ≤
          c * ((α * μ ^ (n + 1)) * dist x (w (n + 1)) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_big (by positivity)) hc.le
      linarith
    have hmid : bpFun ψ c α μ w n x_star - bpFun ψ c α μ w n x ≤ ε₀ * (μ / 2) ^ n := by
      linarith [hx_sub n, hgap n, hγ_le n x hx]
    have htail := bpFun_tail_le (ψ := ψ) hc hα hμ0 hμ1 (hsum x_star) hx_dist_sq n
    have hpow1 : (μ / 2) ^ (n + 1) = (1 / 2 : ℝ) ^ (n + 1) * μ ^ (n + 1) := by
      rw [← mul_pow]; congr 1; ring
    have hpow2 : (μ / 2) ^ n = (2 / μ) * (1 / 2 : ℝ) ^ (n + 1) * μ ^ (n + 1) := by
      rw [pow_succ, pow_succ]
      have hμne : μ ≠ 0 := hμ0.ne'
      have hpow0 : (μ / 2) ^ n = (1 / 2 : ℝ) ^ n * μ ^ n := by
        rw [← mul_pow]; congr 1; ring
      rw [hpow0]
      field_simp [hμne]
    have hcomb : c * α * (dist x x_star / 2) ^ 2 * μ ^ (n + 1) ≤
        K * (1 / 2 : ℝ) ^ (n + 1) * μ ^ (n + 1) := by
      have htot : c * α * (dist x x_star / 2) ^ 2 * μ ^ (n + 1) ≤
          c * (α * lam ^ 2 * (1 - μ / 2)⁻¹ * (μ / 2) ^ (n + 1)) + ε₀ * (μ / 2) ^ n := by
        linarith [hlow, htail, hmid]
      calc c * α * (dist x x_star / 2) ^ 2 * μ ^ (n + 1)
          ≤ c * (α * lam ^ 2 * (1 - μ / 2)⁻¹ * (μ / 2) ^ (n + 1)) + ε₀ * (μ / 2) ^ n := htot
        _ = K * (1 / 2 : ℝ) ^ (n + 1) * μ ^ (n + 1) := by
          simp only [K, hpow1, hpow2]; ring
    exact le_of_mul_le_mul_right hcomb (pow_pos hμ0 (n + 1))
  have hzero : Tendsto (fun n : ℕ ↦ K * (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 (K * 0)) :=
    tendsto_const_nhds.mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1))
  rw [mul_zero] at hzero
  have hle0 : c * α * (dist x x_star / 2) ^ 2 ≤ 0 := ge_of_tendsto hzero hev
  have hpos : 0 < c * α * (dist x x_star / 2) ^ 2 := by positivity
  linarith

private theorem borweinPreiss_iter {X : Type u} [MetricSpace X] {C : Set X}
    (hC : IsComplete C) {ψ : X → ℝ} (hψ : LowerSemicontinuousOn ψ C)
    (hbdd : BddBelow (ψ '' C)) {c α μ lam ε₀ : ℝ}
    (hc : 0 < c) (hα : 0 < α) (hμ0 : 0 < μ) (hμ1 : μ < 1) (hlam : 0 < lam)
    (hε₀_le : ε₀ ≤ c * α * lam ^ 2)
    {w₀ : X} (hw₀ : w₀ ∈ C) (hw₀_min : ψ w₀ ≤ sInf (ψ '' C) + ε₀) :
    ∃ x_star ∈ C, ∃ w : ℕ → X,
      (∀ k, w k ∈ C) ∧
      w 0 = w₀ ∧
      Tendsto w atTop (𝓝 x_star) ∧
      (∀ x : X, Summable (fun k ↦ (α * μ ^ k) * dist x (w k) ^ 2)) ∧
      (∀ k, dist x_star (w k) ^ 2 ≤ lam ^ 2 * (1 / 2 : ℝ) ^ k) ∧
      ψ x_star + c * (∑' k, (α * μ ^ k) * dist x_star (w k) ^ 2) ≤ ψ w₀ ∧
      ∀ x ∈ C, x ≠ x_star →
        ψ x_star + c * (∑' k, (α * μ ^ k) * dist x_star (w k) ^ 2) <
          ψ x + c * (∑' k, (α * μ ^ k) * dist x (w k) ^ 2) := by
  obtain ⟨w, hw0, hwC, hw_step⟩ := bpFun_build_seq hbdd hc hα hμ0 hw₀
  have hr0 : 0 < μ / 2 := half_pos hμ0
  have hr1 : μ / 2 < 1 := by linarith
  let g : ℕ → X → ℝ := bpFun ψ c α μ w
  let γ : ℕ → ℝ := fun n ↦ sInf (g n '' C)
  have hbdd_g : ∀ n, BddBelow (g n '' C) :=
    fun n ↦ bddBelow_bpFun_image hbdd hc.le hα.le hμ0.le w n
  have hγ_le : ∀ n, ∀ x ∈ C, γ n ≤ g n x :=
    fun n x hx ↦ csInf_le (hbdd_g n) ⟨x, hx, rfl⟩
  have hγ_zero : sInf (ψ '' C) ≤ γ 0 := by
    refine le_csInf ⟨g 0 w₀, w₀, hw₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact le_trans (csInf_le hbdd ⟨x, hx, rfl⟩) (bpFun_ge_base hc.le hα.le hμ0.le w 0 x)
  have hγ_mono : ∀ n, γ n ≤ γ (n + 1) := by
    intro n
    refine le_csInf ⟨g (n + 1) w₀, w₀, hw₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact le_trans (hγ_le n x hx) (bpFun_mono_step hc.le hα.le hμ0.le w n x)
  have hg_self_succ : ∀ n, g (n + 1) (w (n + 1)) = g n (w (n + 1)) := by
    intro n
    change bpFun ψ c α μ w (n + 1) (w (n + 1)) = bpFun ψ c α μ w n (w (n + 1))
    rw [bpFun_succ, dist_self]
    ring
  have hg_self_zero : g 0 (w 0) = ψ w₀ := by
    change bpFun ψ c α μ w 0 (w 0) = ψ w₀
    rw [bpFun_zero, dist_self, hw0]
    ring
  have hgap : ∀ n, g n (w n) - γ n ≤ ε₀ * (μ / 2) ^ n := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, mul_one, hg_self_zero]
      linarith [hγ_zero, hw₀_min]
    | succ n ih =>
      have h1 : g (n + 1) (w (n + 1)) - γ (n + 1) ≤ g n (w (n + 1)) - γ n := by
        rw [hg_self_succ]; linarith [hγ_mono n]
      have h2 : g n (w (n + 1)) - γ n ≤ (μ / 2) * (g n (w n) - γ n) := by
        linarith [hw_step n]
      calc g (n + 1) (w (n + 1)) - γ (n + 1)
          ≤ (μ / 2) * (g n (w n) - γ n) := le_trans h1 h2
        _ ≤ (μ / 2) * (ε₀ * (μ / 2) ^ n) := mul_le_mul_of_nonneg_left ih hr0.le
        _ = ε₀ * (μ / 2) ^ (n + 1) := by ring
  have hg_self_anti : Antitone (fun n ↦ g n (w n)) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    rw [hg_self_succ]
    have hγn : γ n ≤ g n (w n) := hγ_le n (w n) (hwC n)
    have hstep : g n (w (n + 1)) ≤ γ n + (μ / 2) * (g n (w n) - γ n) := hw_step n
    nlinarith
  have hg_mono_idx : ∀ {m n : ℕ}, m ≤ n → ∀ x, g m x ≤ g n x := by
    intro m n hmn x
    induction hmn with
    | refl => exact le_rfl
    | @step k _ ih => exact le_trans ih (bpFun_mono_step hc.le hα.le hμ0.le w k x)
  have hsublevel_dist : ∀ n, ∀ x ∈ C, g n x ≤ g n (w n) →
      dist x (w n) ^ 2 ≤ lam ^ 2 * (1 / 2 : ℝ) ^ n := by
    intro n x hx hle
    cases n with
    | zero =>
      have h1 : c * (α * dist x (w 0) ^ 2) = g 0 x - ψ x := by
        change c * (α * dist x (w 0) ^ 2) = bpFun ψ c α μ w 0 x - ψ x
        rw [bpFun_zero]; ring
      have h2 : sInf (ψ '' C) ≤ ψ x := csInf_le hbdd ⟨x, hx, rfl⟩
      have h3 : c * α * dist x (w 0) ^ 2 ≤ c * α * lam ^ 2 := by
        linarith [h1, h2, hle, hg_self_zero, hw₀_min, hε₀_le]
      rw [pow_zero, mul_one]
      exact le_of_mul_le_mul_left h3 (mul_pos hc hα)
    | succ k =>
      have h1 : c * ((α * μ ^ (k + 1)) * dist x (w (k + 1)) ^ 2) = g (k + 1) x - g k x := by
        change c * ((α * μ ^ (k + 1)) * dist x (w (k + 1)) ^ 2) =
          bpFun ψ c α μ w (k + 1) x - bpFun ψ c α μ w k x
        rw [bpFun_succ]; ring
      have h2 : γ k ≤ g k x := hγ_le k x hx
      have h3 : g (k + 1) (w (k + 1)) - γ k ≤ ε₀ * (μ / 2) ^ (k + 1) := by
        rw [hg_self_succ]
        have hs : g k (w (k + 1)) - γ k ≤ (μ / 2) * (g k (w k) - γ k) := by
          linarith [hw_step k]
        calc g k (w (k + 1)) - γ k
            ≤ (μ / 2) * (g k (w k) - γ k) := hs
          _ ≤ (μ / 2) * (ε₀ * (μ / 2) ^ k) := mul_le_mul_of_nonneg_left (hgap k) hr0.le
          _ = ε₀ * (μ / 2) ^ (k + 1) := by ring
      have h4 : c * (α * μ ^ (k + 1)) * dist x (w (k + 1)) ^ 2 ≤
          c * (α * μ ^ (k + 1)) * (lam ^ 2 * (1 / 2 : ℝ) ^ (k + 1)) := by
        have hpow : (μ / 2) ^ (k + 1) = μ ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1) := by
          rw [← mul_pow]; congr 1; ring
        have h5 : ε₀ * (μ / 2) ^ (k + 1) ≤ (c * α * lam ^ 2) * (μ / 2) ^ (k + 1) :=
          mul_le_mul_of_nonneg_right hε₀_le (pow_nonneg hr0.le _)
        calc c * (α * μ ^ (k + 1)) * dist x (w (k + 1)) ^ 2
            = g (k + 1) x - g k x := by linarith
          _ ≤ g (k + 1) (w (k + 1)) - γ k := by linarith
          _ ≤ ε₀ * (μ / 2) ^ (k + 1) := h3
          _ ≤ (c * α * lam ^ 2) * (μ / 2) ^ (k + 1) := h5
          _ = c * (α * μ ^ (k + 1)) * (lam ^ 2 * (1 / 2 : ℝ) ^ (k + 1)) := by
            rw [hpow]; ring
      exact le_of_mul_le_mul_left h4 (by positivity)
  have hw_dist_le : ∀ {m n : ℕ}, m ≤ n → dist (w n) (w m) ^ 2 ≤ lam ^ 2 * (1 / 2 : ℝ) ^ m := by
    intro m n hmn
    refine hsublevel_dist m (w n) (hwC n) ?_
    exact le_trans (hg_mono_idx hmn (w n)) (hg_self_anti hmn)
  have hw_cauchy : CauchySeq w := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    have htend : Tendsto (fun N : ℕ ↦ lam ^ 2 * (1 / 2 : ℝ) ^ N) atTop (𝓝 (lam ^ 2 * 0)) :=
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    rw [mul_zero] at htend
    obtain ⟨N, hN⟩ :=
      eventually_atTop.mp ((tendsto_order.mp htend).2 ((η / 2) ^ 2) (by positivity))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmN : dist (w m) (w N) < η / 2 := by
      have hsq : dist (w m) (w N) ^ 2 < (η / 2) ^ 2 :=
        lt_of_le_of_lt (hw_dist_le hm) (hN N le_rfl)
      nlinarith [dist_nonneg (x := w m) (y := w N)]
    have hnN : dist (w n) (w N) < η / 2 := by
      have hsq : dist (w n) (w N) ^ 2 < (η / 2) ^ 2 :=
        lt_of_le_of_lt (hw_dist_le hn) (hN N le_rfl)
      nlinarith [dist_nonneg (x := w n) (y := w N)]
    have htri : dist (w m) (w n) ≤ dist (w m) (w N) + dist (w n) (w N) := by
      rw [dist_comm (w n) (w N)]; exact dist_triangle _ _ _
    linarith
  obtain ⟨x_star, hx_star, htend⟩ := cauchySeq_tendsto_of_isComplete hC hwC hw_cauchy
  have hx_sub : ∀ n, g n x_star ≤ g n (w n) := by
    intro n
    refine le_of_lsc_tendsto (bpFun_lsc hψ c α μ w n) hx_star hwC htend ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    exact le_trans (hg_mono_idx hk (w k)) (hg_self_anti hk)
  have hx_dist_sq : ∀ k, dist x_star (w k) ^ 2 ≤ lam ^ 2 * (1 / 2 : ℝ) ^ k :=
    fun k ↦ hsublevel_dist k x_star hx_star (hx_sub k)
  have hsum : ∀ x : X, Summable (fun k ↦ (α * μ ^ k) * dist x (w k) ^ 2) := by
    intro x
    have hbound : ∀ k, dist (w k) (w 0) ≤ lam := by
      intro k
      have hsq : dist (w k) (w 0) ^ 2 ≤ lam ^ 2 := by
        simpa only [pow_zero, mul_one] using hw_dist_le (Nat.zero_le k)
      nlinarith [dist_nonneg (x := w k) (y := w 0)]
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one hμ0.le hμ1).mul_left (α * (dist x (w 0) + lam) ^ 2))
    have htri : dist x (w k) ≤ dist x (w 0) + lam :=
      le_trans (dist_triangle x (w 0) (w k))
        (by rw [dist_comm (w 0) (w k)]; linarith [hbound k])
    have hsq : dist x (w k) ^ 2 ≤ (dist x (w 0) + lam) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg htri 2
    have : α * μ ^ k * dist x (w k) ^ 2 ≤ α * μ ^ k * (dist x (w 0) + lam) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith
  have hdesc : ψ x_star + c * (∑' k, (α * μ ^ k) * dist x_star (w k) ^ 2) ≤ ψ w₀ := by
    have hts : Tendsto (fun n ↦ g n x_star) atTop
        (𝓝 (ψ x_star + c * (∑' k, (α * μ ^ k) * dist x_star (w k) ^ 2))) := by
      have h1 := (hsum x_star).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      exact tendsto_const_nhds.add (tendsto_const_nhds.mul h1)
    refine le_of_tendsto hts (Eventually.of_forall fun n ↦ ?_)
    exact le_trans (hx_sub n) (le_trans (hg_self_anti (Nat.zero_le n)) hg_self_zero.le)
  have hstrict :=
    borweinPreiss_iter_strict hc hα hμ0 hμ1 htend hsum hx_sub hx_dist_sq hgap hγ_le
  exact ⟨x_star, hx_star, w, hwC, hw0, htend, hsum, hx_dist_sq, hdesc, hstrict⟩

private theorem borweinPreiss_of_shift {X : Type u} [MetricSpace X] {C : Set X}
    (hC : IsComplete C) {φ : X → ℝ} (hφ : LowerSemicontinuousOn φ C)
    (hbdd : BddBelow (φ '' C)) {ε lam μ ε₀ : ℝ}
    (hε : 0 < ε) (hlam : 0 < lam) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    {x₀ : X} (hx₀ : x₀ ∈ C) {m : ℕ} (hm : 1 ≤ m) (hε₀ : 0 < ε₀)
    (hε₀_le : ε₀ ≤ ε * (1 - μ) * μ ^ m)
    (hdesc_sub : sInf ((fun x ↦ φ x + (ε / lam ^ 2) * (1 - μ ^ m) * dist x x₀ ^ 2) '' C) + ε₀ ≤
      φ x₀)
    (hdist_sub : ∀ x ∈ C,
      φ x + (ε / lam ^ 2) * (1 - μ ^ m) * dist x x₀ ^ 2 ≤
        sInf ((fun x ↦ φ x + (ε / lam ^ 2) * (1 - μ ^ m) * dist x x₀ ^ 2) '' C) + ε₀ →
      dist x x₀ ≤ lam) :
    ∃ x_star ∈ C, ∃ v : ℕ → X,
      (∀ k, v k ∈ C) ∧
      v 0 = x₀ ∧
      Tendsto v atTop (𝓝 x_star) ∧
      (∀ x : X, Summable (fun k ↦ (1 - μ) * μ ^ k * dist x (v k) ^ 2)) ∧
      dist x_star x₀ ≤ lam ∧
      (∀ k, dist x_star (v k) ≤ lam) ∧
      φ x_star + (ε / lam ^ 2) * (∑' k, (1 - μ) * μ ^ k * dist x_star (v k) ^ 2) ≤ φ x₀ ∧
      ∀ x ∈ C, x ≠ x_star →
        φ x_star + (ε / lam ^ 2) * (∑' k, (1 - μ) * μ ^ k * dist x_star (v k) ^ 2) <
          φ x + (ε / lam ^ 2) * (∑' k, (1 - μ) * μ ^ k * dist x (v k) ^ 2) := by
  let c : ℝ := ε / lam ^ 2
  have hc : 0 < c := div_pos hε (sq_pos_of_pos hlam)
  let α : ℝ := (1 - μ) * μ ^ m
  have hα : 0 < α := mul_pos (sub_pos.mpr hμ1) (pow_pos hμ0 m)
  let ψ : X → ℝ := fun x ↦ φ x + c * (1 - μ ^ m) * dist x x₀ ^ 2
  have h1μm : 0 ≤ 1 - μ ^ m := sub_nonneg.mpr (pow_le_one₀ hμ0.le hμ1.le)
  have hψ_lsc : LowerSemicontinuousOn ψ C := by
    have hcont : Continuous (fun x : X ↦ c * (1 - μ ^ m) * dist x x₀ ^ 2) :=
      continuous_const.mul ((continuous_id.dist continuous_const).pow 2)
    exact hφ.add (hcont.lowerSemicontinuous.lowerSemicontinuousOn C)
  have hψ_bdd : BddBelow (ψ '' C) := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hge : φ x ≤ ψ x := by
      have : 0 ≤ c * (1 - μ ^ m) * dist x x₀ ^ 2 := by positivity
      dsimp only [ψ]; linarith
    exact le_trans (hM ⟨x, hx, rfl⟩) hge
  have hε₀_cap : ε₀ ≤ c * α * lam ^ 2 := by
    have hca : c * α * lam ^ 2 = ε * (1 - μ) * μ ^ m := by
      simp only [c, α]
      field_simp [hlam.ne']
    linarith
  obtain ⟨_, ⟨w₀, hw₀, rfl⟩, hw₀_lt⟩ :=
    exists_lt_of_csInf_lt ⟨ψ x₀, mem_image_of_mem ψ hx₀⟩ (lt_add_of_pos_right (sInf (ψ '' C)) hε₀)
  obtain ⟨x_star, hx_star, w, hwC, _, hw_tend, hw_sum, hw_dist_sq, hψ_desc, hψ_strict⟩ :=
    borweinPreiss_iter hC hψ_lsc hψ_bdd hc hα hμ0 hμ1 hlam hε₀_cap hw₀ hw₀_lt.le
  let v : ℕ → X := fun k ↦ if k < m then x₀ else w (k - m)
  have hvC : ∀ k, v k ∈ C := by
    intro k; dsimp only [v]; split_ifs
    · exact hx₀
    · exact hwC (k - m)
  have hv0 : v 0 = x₀ := by
    dsimp only [v]; exact ite_eq_left (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hv_shift : ∀ j, v (j + m) = w j := by
    intro j; dsimp only [v]
    rw [ite_eq_right (by omega), Nat.add_sub_cancel]
  have hv_tend : Tendsto v atTop (𝓝 x_star) := by
    rw [← tendsto_add_atTop_iff_nat m]
    simpa only [hv_shift] using hw_tend
  have hterm_shift : ∀ x j,
      (1 - μ) * μ ^ (j + m) * dist x (v (j + m)) ^ 2 = (α * μ ^ j) * dist x (w j) ^ 2 := by
    intro x j
    rw [hv_shift, pow_add]
    simp only [α]; ring
  have hv_sum : ∀ x : X, Summable (fun k ↦ (1 - μ) * μ ^ k * dist x (v k) ^ 2) := by
    intro x
    rw [← summable_nat_add_iff m]
    simpa only [hterm_shift x] using hw_sum x
  have hv_eq : ∀ x : X,
      φ x + c * (∑' k, (1 - μ) * μ ^ k * dist x (v k) ^ 2) =
        ψ x + c * (∑' j, (α * μ ^ j) * dist x (w j) ^ 2) := by
    intro x
    have hsplit := (hv_sum x).sum_add_tsum_nat_add m
    have hfin : ∑ k ∈ Finset.range m, (1 - μ) * μ ^ k * dist x (v k) ^ 2 =
        (1 - μ ^ m) * dist x x₀ ^ 2 := by
      have hcongr : ∑ k ∈ Finset.range m, (1 - μ) * μ ^ k * dist x (v k) ^ 2 =
          ((∑ k ∈ Finset.range m, μ ^ k) * (1 - μ)) * dist x x₀ ^ 2 := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : k < m := Finset.mem_range.mp hk
        dsimp only [v]
        rw [ite_eq_left hlt]
        ring
      rw [hcongr, geom_sum_mul_neg]
    rw [← hsplit, hfin]
    have htail : ∑' j, (1 - μ) * μ ^ (j + m) * dist x (v (j + m)) ^ 2 =
        ∑' j, (α * μ ^ j) * dist x (w j) ^ 2 := by
      congr 1; ext j; exact hterm_shift x j
    rw [htail]
    dsimp only [ψ]
    ring
  have hx_dist0 : dist x_star x₀ ≤ lam := by
    refine hdist_sub x_star hx_star ?_
    have hnn : 0 ≤ c * ∑' j, (α * μ ^ j) * dist x_star (w j) ^ 2 :=
      mul_nonneg hc.le (tsum_nonneg fun j ↦ by positivity)
    linarith
  have hx_distk : ∀ k, dist x_star (v k) ≤ lam := by
    intro k
    dsimp only [v]
    split_ifs
    · exact hx_dist0
    · have hsq : dist x_star (w (k - m)) ^ 2 ≤ lam ^ 2 :=
        le_trans (hw_dist_sq (k - m))
          (mul_le_of_le_one_right (sq_nonneg lam) (pow_le_one₀ (by norm_num) (by norm_num)))
      nlinarith [dist_nonneg (x := x_star) (y := w (k - m))]
  refine ⟨x_star, hx_star, v, hvC, hv0, hv_tend, hv_sum, hx_dist0, hx_distk, ?_, ?_⟩
  · rw [hv_eq x_star]; linarith
  · intro x hx hxne
    rw [hv_eq x_star, hv_eq x]
    exact hψ_strict x hx hxne

end InternalEngine

section MainTheorems

/-- **Borwein--Preiss smooth variational principle on a complete subset.** Let `C` be a complete
subset of a metric space `X`, and let `φ : X → ℝ` be lower semicontinuous and bounded below on `C`.
Given `ε > 0`, `lam > 0`, `μ ∈ (0, 1)`, and `x₀ ∈ C` with `φ x₀ ≤ sInf (φ '' C) + ε`, there exist
`x_star ∈ C` and a sequence `v : ℕ → X` in `C` with `v 0 = x₀`, `v → x_star`, and
`dist x_star (v k) ≤ lam` for all `k` such that the geometrically weighted quadratic penalty
`x ↦ φ x + (ε / lam ^ 2) * ∑' k, (1 - μ) * μ ^ k * dist x (v k) ^ 2` is summable at every point
of `X`, achieves descent at `x_star` relative to `φ x₀`, and is minimized over `C` at `x_star`. -/
theorem borweinPreiss_on_isComplete {X : Type u} [MetricSpace X] {C : Set X}
    (hC : IsComplete C) {φ : X → ℝ} (hφ : LowerSemicontinuousOn φ C)
    (hbdd : BddBelow (φ '' C)) {ε lam μ : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) {x₀ : X} (hx₀ : x₀ ∈ C)
    (hmin : φ x₀ ≤ sInf (φ '' C) + ε) :
    ∃ x_star ∈ C, ∃ v : ℕ → X,
      (∀ k, v k ∈ C) ∧
      v 0 = x₀ ∧
      Tendsto v atTop (𝓝 x_star) ∧
      (∀ x : X, Summable (fun k ↦ (1 - μ) * μ ^ k * dist x (v k) ^ 2)) ∧
      dist x_star x₀ ≤ lam ∧
      (∀ k, dist x_star (v k) ≤ lam) ∧
      φ x_star + (ε / lam ^ 2) * (∑' k, (1 - μ) * μ ^ k * dist x_star (v k) ^ 2) ≤ φ x₀ ∧
      ∀ x ∈ C,
        φ x_star + (ε / lam ^ 2) * (∑' k, (1 - μ) * μ ^ k * dist x_star (v k) ^ 2) ≤
          φ x + (ε / lam ^ 2) * (∑' k, (1 - μ) * μ ^ k * dist x (v k) ^ 2) := by
  by_cases hstat : ∀ x ∈ C, φ x₀ ≤ φ x + (ε / lam ^ 2) * dist x x₀ ^ 2
  · refine ⟨x₀, hx₀, fun _ ↦ x₀, fun _ ↦ hx₀, rfl, tendsto_const_nhds, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      have hgeom : Summable (fun k : ℕ ↦ (1 - μ) * μ ^ k) :=
        (summable_geometric_of_lt_one hμ0.le hμ1).mul_left (1 - μ)
      exact hgeom.mul_right (dist x x₀ ^ 2)
    · simpa only [dist_self] using hlam.le
    · intro _; simpa only [dist_self] using hlam.le
    · simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        tsum_zero, add_zero, le_rfl]
    · intro x hx
      simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        tsum_zero, add_zero]
      rw [tsum_mul_right, tsum_geom_weights hμ0.le hμ1, one_mul]
      exact hstat x hx
  · push Not at hstat
    obtain ⟨y₀, hy₀, hy₀_lt⟩ := hstat
    let η : ℝ := φ x₀ - (φ y₀ + (ε / lam ^ 2) * dist y₀ x₀ ^ 2)
    have hη : 0 < η := sub_pos.mpr hy₀_lt
    obtain ⟨m, hm, hμm⟩ := exists_pow_mul_lt ε hμ0.le hμ1 (half_pos hη)
    let ε₀ : ℝ := min (η / 2) (ε * (1 - μ) * μ ^ m)
    have hε₀ : 0 < ε₀ := lt_min (half_pos hη) (by positivity)
    let ψ : X → ℝ := fun x ↦ φ x + (ε / lam ^ 2) * (1 - μ ^ m) * dist x x₀ ^ 2
    have hψ_bdd : BddBelow (ψ '' C) := by
      obtain ⟨M, hM⟩ := hbdd
      refine ⟨M, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have h1 : 0 ≤ (ε / lam ^ 2) * (1 - μ ^ m) * dist x x₀ ^ 2 :=
        mul_nonneg (mul_nonneg (div_nonneg hε.le (sq_nonneg lam))
          (sub_nonneg.mpr (pow_le_one₀ hμ0.le hμ1.le))) (sq_nonneg _)
      exact le_trans (hM ⟨x, hx, rfl⟩) (by dsimp only [ψ]; linarith)
    have hψ_inf_le : sInf (ψ '' C) ≤ φ x₀ - η := by
      have hle1 : sInf (ψ '' C) ≤ ψ y₀ := csInf_le hψ_bdd ⟨y₀, hy₀, rfl⟩
      have hle2 : ψ y₀ ≤ φ y₀ + (ε / lam ^ 2) * dist y₀ x₀ ^ 2 := by
        have hnn : 0 ≤ (ε / lam ^ 2) * μ ^ m * dist y₀ x₀ ^ 2 := by positivity
        dsimp only [ψ]; linarith
      dsimp only [η]; linarith
    have hdesc_sub : sInf (ψ '' C) + ε₀ ≤ φ x₀ := by
      have : ε₀ ≤ η / 2 := min_le_left _ _
      linarith
    have hdist_sub : ∀ x ∈ C, ψ x ≤ sInf (ψ '' C) + ε₀ → dist x x₀ ≤ lam := by
      intro x hx hle
      have hφx : sInf (φ '' C) ≤ φ x := csInf_le hbdd ⟨x, hx, rfl⟩
      have hε₀_le1 : ε₀ ≤ η / 2 := min_le_left _ _
      have h1μm_pos : 0 < 1 - μ ^ m :=
        sub_pos.mpr (pow_lt_one₀ hμ0.le hμ1 (Nat.pos_of_ne_zero (by omega)).ne')
      have hbound : (ε / lam ^ 2) * (1 - μ ^ m) * dist x x₀ ^ 2 ≤
          (ε / lam ^ 2) * (1 - μ ^ m) * lam ^ 2 := by
        have hcancel : (ε / lam ^ 2) * (1 - μ ^ m) * lam ^ 2 = (1 - μ ^ m) * ε := by
          field_simp [hlam.ne']
        rw [hcancel]
        dsimp only [ψ] at hle
        linarith
      have hsq : dist x x₀ ^ 2 ≤ lam ^ 2 :=
        le_of_mul_le_mul_left hbound (mul_pos (div_pos hε (sq_pos_of_pos hlam)) h1μm_pos)
      nlinarith [dist_nonneg (x := x) (y := x₀)]
    obtain ⟨x_star, hx_star, v, hvC, hv0, hv_tend, hv_sum, hd0, hdk, hdesc, hstrict⟩ :=
      borweinPreiss_of_shift hC hφ hbdd hε hlam hμ0 hμ1 hx₀ hm hε₀ (min_le_right _ _)
        hdesc_sub hdist_sub
    refine ⟨x_star, hx_star, v, hvC, hv0, hv_tend, hv_sum, hd0, hdk, hdesc, fun x hx ↦ ?_⟩
    by_cases hxeq : x = x_star
    · rw [hxeq]
    · exact (hstrict x hx hxeq).le

/-- **Strict-uniqueness Borwein--Preiss variational principle on a complete subset.** Under the
strict approximate-minimizer assumption `φ x₀ < sInf (φ '' C) + ε`, the point `x_star ∈ C` is the
strict (hence unique) minimizer over `C` of the geometrically weighted quadratic perturbation
`x ↦ φ x + (ε / lam ^ 2) * ∑' k, (1 - μ) * μ ^ k * dist x (v k) ^ 2`. -/
theorem borweinPreiss_strict_on_isComplete {X : Type u} [MetricSpace X] {C : Set X}
    (hC : IsComplete C) {φ : X → ℝ} (hφ : LowerSemicontinuousOn φ C)
    (hbdd : BddBelow (φ '' C)) {ε lam μ : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) {x₀ : X} (hx₀ : x₀ ∈ C)
    (hmin : φ x₀ < sInf (φ '' C) + ε) :
    ∃ x_star ∈ C, ∃ v : ℕ → X,
      (∀ k, v k ∈ C) ∧
      v 0 = x₀ ∧
      Tendsto v atTop (𝓝 x_star) ∧
      (∀ x : X, Summable (fun k ↦ (1 - μ) * μ ^ k * dist x (v k) ^ 2)) ∧
      dist x_star x₀ ≤ lam ∧
      (∀ k, dist x_star (v k) ≤ lam) ∧
      φ x_star + (ε / lam ^ 2) * (∑' k, (1 - μ) * μ ^ k * dist x_star (v k) ^ 2) ≤ φ x₀ ∧
      ∀ x ∈ C, x ≠ x_star →
        φ x_star + (ε / lam ^ 2) * (∑' k, (1 - μ) * μ ^ k * dist x_star (v k) ^ 2) <
          φ x + (ε / lam ^ 2) * (∑' k, (1 - μ) * μ ^ k * dist x (v k) ^ 2) := by
  by_cases hstat : ∀ x ∈ C, x ≠ x₀ → φ x₀ < φ x + (ε / lam ^ 2) * dist x x₀ ^ 2
  · refine ⟨x₀, hx₀, fun _ ↦ x₀, fun _ ↦ hx₀, rfl, tendsto_const_nhds, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      have hgeom : Summable (fun k : ℕ ↦ (1 - μ) * μ ^ k) :=
        (summable_geometric_of_lt_one hμ0.le hμ1).mul_left (1 - μ)
      exact hgeom.mul_right (dist x x₀ ^ 2)
    · simpa only [dist_self] using hlam.le
    · intro _; simpa only [dist_self] using hlam.le
    · simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        tsum_zero, add_zero, le_rfl]
    · intro x hx hxne
      simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        tsum_zero, add_zero]
      rw [tsum_mul_right, tsum_geom_weights hμ0.le hμ1, one_mul]
      exact hstat x hx hxne
  · push Not at hstat
    obtain ⟨y₀, hy₀, hy₀_ne, hy₀_le⟩ := hstat
    let Δ : ℝ := sInf (φ '' C) + ε - φ x₀
    have hΔ : 0 < Δ := sub_pos.mpr hmin
    obtain ⟨m, hm, hμm⟩ := exists_pow_mul_lt ε hμ0.le hμ1 hΔ
    let η : ℝ := (ε / lam ^ 2) * μ ^ m * dist y₀ x₀ ^ 2
    have hη : 0 < η := by
      have hd : 0 < dist y₀ x₀ := dist_pos.mpr hy₀_ne
      positivity
    let ε₀ : ℝ := min (η / 2) (ε * (1 - μ) * μ ^ m)
    have hε₀ : 0 < ε₀ := lt_min (half_pos hη) (by positivity)
    let ψ : X → ℝ := fun x ↦ φ x + (ε / lam ^ 2) * (1 - μ ^ m) * dist x x₀ ^ 2
    have hψ_bdd : BddBelow (ψ '' C) := by
      obtain ⟨M, hM⟩ := hbdd
      refine ⟨M, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have h1 : 0 ≤ (ε / lam ^ 2) * (1 - μ ^ m) * dist x x₀ ^ 2 :=
        mul_nonneg (mul_nonneg (div_nonneg hε.le (sq_nonneg lam))
          (sub_nonneg.mpr (pow_le_one₀ hμ0.le hμ1.le))) (sq_nonneg _)
      exact le_trans (hM ⟨x, hx, rfl⟩) (by dsimp only [ψ]; linarith)
    have hψ_inf_le : sInf (ψ '' C) ≤ φ x₀ - η := by
      have hle1 : sInf (ψ '' C) ≤ ψ y₀ := csInf_le hψ_bdd ⟨y₀, hy₀, rfl⟩
      have hle2 : ψ y₀ = (φ y₀ + (ε / lam ^ 2) * dist y₀ x₀ ^ 2) - η := by
        dsimp only [ψ, η]; ring
      linarith
    have hdesc_sub : sInf (ψ '' C) + ε₀ ≤ φ x₀ := by
      have : ε₀ ≤ η / 2 := min_le_left _ _
      linarith
    have hdist_sub : ∀ x ∈ C, ψ x ≤ sInf (ψ '' C) + ε₀ → dist x x₀ ≤ lam := by
      intro x hx hle
      have hφx : sInf (φ '' C) ≤ φ x := csInf_le hbdd ⟨x, hx, rfl⟩
      have h1μm_pos : 0 < 1 - μ ^ m :=
        sub_pos.mpr (pow_lt_one₀ hμ0.le hμ1 (Nat.pos_of_ne_zero (by omega)).ne')
      have hbound : (ε / lam ^ 2) * (1 - μ ^ m) * dist x x₀ ^ 2 ≤
          (ε / lam ^ 2) * (1 - μ ^ m) * lam ^ 2 := by
        have hcancel : (ε / lam ^ 2) * (1 - μ ^ m) * lam ^ 2 = (1 - μ ^ m) * ε := by
          field_simp [hlam.ne']
        rw [hcancel]
        dsimp only [ψ, Δ] at hle hμm
        linarith
      have hsq : dist x x₀ ^ 2 ≤ lam ^ 2 :=
        le_of_mul_le_mul_left hbound (mul_pos (div_pos hε (sq_pos_of_pos hlam)) h1μm_pos)
      nlinarith [dist_nonneg (x := x) (y := x₀)]
    exact borweinPreiss_of_shift hC hφ hbdd hε hlam hμ0 hμ1 hx₀ hm hε₀ (min_le_right _ _)
      hdesc_sub hdist_sub

/-- **Borwein--Preiss variational principle on a closed subset of a complete metric space.** -/
theorem borweinPreiss_on_isClosed {X : Type u} [MetricSpace X] [CompleteSpace X] {C : Set X}
    (hC : IsClosed C) {φ : X → ℝ} (hφ : LowerSemicontinuousOn φ C)
    (hbdd : BddBelow (φ '' C)) {ε lam μ : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) {x₀ : X} (hx₀ : x₀ ∈ C)
    (hmin : φ x₀ ≤ sInf (φ '' C) + ε) :
    ∃ x_star ∈ C, ∃ v : ℕ → X,
      (∀ k, v k ∈ C) ∧
      v 0 = x₀ ∧
      Tendsto v atTop (𝓝 x_star) ∧
      (∀ x : X, Summable (fun k ↦ (1 - μ) * μ ^ k * dist x (v k) ^ 2)) ∧
      dist x_star x₀ ≤ lam ∧
      (∀ k, dist x_star (v k) ≤ lam) ∧
      φ x_star + (ε / lam ^ 2) * (∑' k, (1 - μ) * μ ^ k * dist x_star (v k) ^ 2) ≤ φ x₀ ∧
      ∀ x ∈ C,
        φ x_star + (ε / lam ^ 2) * (∑' k, (1 - μ) * μ ^ k * dist x_star (v k) ^ 2) ≤
          φ x + (ε / lam ^ 2) * (∑' k, (1 - μ) * μ ^ k * dist x (v k) ^ 2) :=
  borweinPreiss_on_isComplete hC.isComplete hφ hbdd hε hlam hμ0 hμ1 hx₀ hmin

/-- **Strict-uniqueness Borwein--Preiss variational principle on a closed subset of a complete
metric space.** -/
theorem borweinPreiss_strict_on_isClosed {X : Type u} [MetricSpace X] [CompleteSpace X]
    {C : Set X} (hC : IsClosed C) {φ : X → ℝ} (hφ : LowerSemicontinuousOn φ C)
    (hbdd : BddBelow (φ '' C)) {ε lam μ : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) {x₀ : X} (hx₀ : x₀ ∈ C)
    (hmin : φ x₀ < sInf (φ '' C) + ε) :
    ∃ x_star ∈ C, ∃ v : ℕ → X,
      (∀ k, v k ∈ C) ∧
      v 0 = x₀ ∧
      Tendsto v atTop (𝓝 x_star) ∧
      (∀ x : X, Summable (fun k ↦ (1 - μ) * μ ^ k * dist x (v k) ^ 2)) ∧
      dist x_star x₀ ≤ lam ∧
      (∀ k, dist x_star (v k) ≤ lam) ∧
      φ x_star + (ε / lam ^ 2) * (∑' k, (1 - μ) * μ ^ k * dist x_star (v k) ^ 2) ≤ φ x₀ ∧
      ∀ x ∈ C, x ≠ x_star →
        φ x_star + (ε / lam ^ 2) * (∑' k, (1 - μ) * μ ^ k * dist x_star (v k) ^ 2) <
          φ x + (ε / lam ^ 2) * (∑' k, (1 - μ) * μ ^ k * dist x (v k) ^ 2) :=
  borweinPreiss_strict_on_isComplete hC.isComplete hφ hbdd hε hlam hμ0 hμ1 hx₀ hmin

/-- **Whole-space Borwein--Preiss smooth variational principle.** On a complete metric space `X`,
any global `ε`-minimizer `x₀` of a lower semicontinuous bounded-below function `φ : X → ℝ` admits
a point `x_star` and a convergent sequence `v → x_star` with `v 0 = x₀` and
`dist x_star (v k) ≤ lam` globally minimizing
`x ↦ φ x + (ε / lam ^ 2) * ∑' k, (1 - μ) * μ ^ k * dist x (v k) ^ 2`. -/
theorem borweinPreiss {X : Type u} [MetricSpace X] [CompleteSpace X] {φ : X → ℝ}
    (hφ : LowerSemicontinuous φ) (hbdd : BddBelow (range φ)) {ε lam μ : ℝ}
    (hε : 0 < ε) (hlam : 0 < lam) (hμ0 : 0 < μ) (hμ1 : μ < 1) {x₀ : X}
    (hmin : φ x₀ ≤ (⨅ z, φ z) + ε) :
    ∃ x_star : X, ∃ v : ℕ → X,
      v 0 = x₀ ∧
      Tendsto v atTop (𝓝 x_star) ∧
      (∀ x : X, Summable (fun k ↦ (1 - μ) * μ ^ k * dist x (v k) ^ 2)) ∧
      dist x_star x₀ ≤ lam ∧
      (∀ k, dist x_star (v k) ≤ lam) ∧
      φ x_star + (ε / lam ^ 2) * (∑' k, (1 - μ) * μ ^ k * dist x_star (v k) ^ 2) ≤ φ x₀ ∧
      ∀ x : X,
        φ x_star + (ε / lam ^ 2) * (∑' k, (1 - μ) * μ ^ k * dist x_star (v k) ^ 2) ≤
          φ x + (ε / lam ^ 2) * (∑' k, (1 - μ) * μ ^ k * dist x (v k) ^ 2) := by
  obtain ⟨x_star, -, v, -, hv0, hvt, hsum, hd0, hdk, hdesc, hglob⟩ :=
    borweinPreiss_on_isClosed isClosed_univ (lowerSemicontinuousOn_univ_iff.mpr hφ)
      (by simpa only [image_univ] using hbdd) hε hlam hμ0 hμ1 (mem_univ x₀)
      (by simpa only [image_univ, iInf] using hmin)
  exact ⟨x_star, v, hv0, hvt, hsum, hd0, hdk, hdesc, fun x ↦ hglob x (mem_univ x)⟩

/-- **Strict-uniqueness whole-space Borwein--Preiss variational principle.** Under the strict
assumption `φ x₀ < (⨅ z, φ z) + ε`, `x_star` is the unique global minimizer of the perturbed
functional on `X`. -/
theorem borweinPreiss_strict {X : Type u} [MetricSpace X] [CompleteSpace X] {φ : X → ℝ}
    (hφ : LowerSemicontinuous φ) (hbdd : BddBelow (range φ)) {ε lam μ : ℝ}
    (hε : 0 < ε) (hlam : 0 < lam) (hμ0 : 0 < μ) (hμ1 : μ < 1) {x₀ : X}
    (hmin : φ x₀ < (⨅ z, φ z) + ε) :
    ∃ x_star : X, ∃ v : ℕ → X,
      v 0 = x₀ ∧
      Tendsto v atTop (𝓝 x_star) ∧
      (∀ x : X, Summable (fun k ↦ (1 - μ) * μ ^ k * dist x (v k) ^ 2)) ∧
      dist x_star x₀ ≤ lam ∧
      (∀ k, dist x_star (v k) ≤ lam) ∧
      φ x_star + (ε / lam ^ 2) * (∑' k, (1 - μ) * μ ^ k * dist x_star (v k) ^ 2) ≤ φ x₀ ∧
      ∀ x : X, x ≠ x_star →
        φ x_star + (ε / lam ^ 2) * (∑' k, (1 - μ) * μ ^ k * dist x_star (v k) ^ 2) <
          φ x + (ε / lam ^ 2) * (∑' k, (1 - μ) * μ ^ k * dist x (v k) ^ 2) := by
  obtain ⟨x_star, -, v, -, hv0, hvt, hsum, hd0, hdk, hdesc, hglob⟩ :=
    borweinPreiss_strict_on_isClosed isClosed_univ (lowerSemicontinuousOn_univ_iff.mpr hφ)
      (by simpa only [image_univ] using hbdd) hε hlam hμ0 hμ1 (mem_univ x₀)
      (by simpa only [image_univ, iInf] using hmin)
  exact ⟨x_star, v, hv0, hvt, hsum, hd0, hdk, hdesc, fun x hne ↦ hglob x (mem_univ x) hne⟩

/-- **Arbitrary-coefficient Borwein--Preiss variational principle on a closed subset.** Given any
penalty coefficient `c > 0`, radius `lam > 0`, ratio `μ ∈ (0, 1)`, and `x₀ ∈ C` satisfying
`φ x₀ ≤ sInf (φ '' C) + c * lam ^ 2`, produces `x_star ∈ C` and `v → x_star` minimizing
`x ↦ φ x + c * ∑' k, (1 - μ) * μ ^ k * dist x (v k) ^ 2` over `C`. -/
theorem borweinPreiss_on_isClosed_any_start {X : Type u} [MetricSpace X] [CompleteSpace X]
    {C : Set X} (hC : IsClosed C) {φ : X → ℝ} (hφ : LowerSemicontinuousOn φ C)
    (hbdd : BddBelow (φ '' C)) {c lam μ : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) {x₀ : X} (hx₀ : x₀ ∈ C)
    (hmin : φ x₀ ≤ sInf (φ '' C) + c * lam ^ 2) :
    ∃ x_star ∈ C, ∃ v : ℕ → X,
      (∀ k, v k ∈ C) ∧
      v 0 = x₀ ∧
      Tendsto v atTop (𝓝 x_star) ∧
      (∀ x : X, Summable (fun k ↦ (1 - μ) * μ ^ k * dist x (v k) ^ 2)) ∧
      dist x_star x₀ ≤ lam ∧
      (∀ k, dist x_star (v k) ≤ lam) ∧
      φ x_star + c * (∑' k, (1 - μ) * μ ^ k * dist x_star (v k) ^ 2) ≤ φ x₀ ∧
      ∀ x ∈ C,
        φ x_star + c * (∑' k, (1 - μ) * μ ^ k * dist x_star (v k) ^ 2) ≤
          φ x + c * (∑' k, (1 - μ) * μ ^ k * dist x (v k) ^ 2) := by
  have hε : 0 < c * lam ^ 2 := mul_pos hc (sq_pos_of_pos hlam)
  have hdiv : c * lam ^ 2 / lam ^ 2 = c := mul_div_cancel_right₀ c (sq_pos_of_pos hlam).ne'
  simpa only [hdiv] using
    borweinPreiss_on_isClosed hC hφ hbdd hε hlam hμ0 hμ1 hx₀ hmin

/-- **Existence form of the Borwein--Preiss variational principle on a nonempty complete subset.**
Automatically selects a strict `ε`-minimizer `x₀ ∈ C` and produces `x_star ∈ C` and `v → x_star`
with `φ x_star + (ε / lam ^ 2) * ∑' k, (1 - μ) * μ ^ k * dist x_star (v k) ^ 2 < sInf (φ '' C) + ε`
and strict minimization over `C`. -/
theorem borweinPreiss_of_bddBelow_exists {X : Type u} [MetricSpace X] {C : Set X}
    (hC : IsComplete C) (hCne : C.Nonempty) {φ : X → ℝ} (hφ : LowerSemicontinuousOn φ C)
    (hbdd : BddBelow (φ '' C)) {ε lam μ : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ∃ x_star ∈ C, ∃ v : ℕ → X,
      (∀ k, v k ∈ C) ∧
      Tendsto v atTop (𝓝 x_star) ∧
      (∀ x : X, Summable (fun k ↦ (1 - μ) * μ ^ k * dist x (v k) ^ 2)) ∧
      (∀ k, dist x_star (v k) ≤ lam) ∧
      φ x_star + (ε / lam ^ 2) * (∑' k, (1 - μ) * μ ^ k * dist x_star (v k) ^ 2) <
        sInf (φ '' C) + ε ∧
      ∀ x ∈ C, x ≠ x_star →
        φ x_star + (ε / lam ^ 2) * (∑' k, (1 - μ) * μ ^ k * dist x_star (v k) ^ 2) <
          φ x + (ε / lam ^ 2) * (∑' k, (1 - μ) * μ ^ k * dist x (v k) ^ 2) := by
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀_lt⟩ :=
    exists_lt_of_csInf_lt (hCne.image φ) (lt_add_of_pos_right (sInf (φ '' C)) hε)
  obtain ⟨x_star, hx_star, v, hvC, _, hvt, hsum, _, hdk, hdesc, hstrict⟩ :=
    borweinPreiss_strict_on_isComplete hC hφ hbdd hε hlam hμ0 hμ1 hx₀ hx₀_lt
  exact ⟨x_star, hx_star, v, hvC, hvt, hsum, hdk, lt_of_le_of_lt hdesc hx₀_lt, hstrict⟩

end MainTheorems

section Counterexample

/-- **Counterexample showing completeness cannot be dropped.** On the incomplete open interval
`Set.Ioo (0 : ℝ) 1`, the identity function satisfies all non-completeness hypotheses of
`Variational.borweinPreiss_on_isComplete` with `ε = 1 / 4`, `lam = 1`, `μ = 1 / 2`, and
`x₀ = 1 / 4`, yet no `x_star ∈ Set.Ioo (0 : ℝ) 1` and sequence `v` in `Set.Ioo (0 : ℝ) 1` can
minimize the quadratic Borwein--Preiss perturbation over `Set.Ioo (0 : ℝ) 1`. -/
theorem not_borweinPreiss_on_Ioo :
    ¬ ∃ x_star ∈ Ioo (0 : ℝ) 1, ∃ v : ℕ → ℝ,
      (∀ k, v k ∈ Ioo (0 : ℝ) 1) ∧
      (∀ x : ℝ, Summable (fun k ↦ (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ k * dist x (v k) ^ 2)) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1,
        x_star + ((1 / 4 : ℝ) / (1 : ℝ) ^ 2) *
            (∑' k, (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ k * dist x_star (v k) ^ 2) ≤
          x + ((1 / 4 : ℝ) / (1 : ℝ) ^ 2) *
            (∑' k, (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ k * dist x (v k) ^ 2) := by
  rintro ⟨x_star, hx, v, hv, hsum, hmin⟩
  have hx2 : x_star / 2 ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hx.1, by linarith [hx.2]⟩
  have hle := hmin (x_star / 2) hx2
  let δ : ℕ → ℝ := fun k ↦ (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ k
  have hδ_sum : Summable δ := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hδ_one : ∑' k, δ k = 1 := tsum_geom_weights (by norm_num) (by norm_num)
  have hterm : ∀ k, (-x_star) * δ k ≤
      δ k * dist x_star (v k) ^ 2 - δ k * dist (x_star / 2) (v k) ^ 2 := by
    intro k
    have hδnn : 0 ≤ δ k := by dsimp only [δ]; positivity
    have h1 : dist x_star (v k) ^ 2 = (x_star - v k) ^ 2 := by
      rw [Real.dist_eq, sq_abs]
    have h2 : dist (x_star / 2) (v k) ^ 2 = (x_star / 2 - v k) ^ 2 := by
      rw [Real.dist_eq, sq_abs]
    rw [h1, h2]
    have hdiff : -x_star ≤ (x_star - v k) ^ 2 - (x_star / 2 - v k) ^ 2 := by
      have hv1 : v k < 1 := (hv k).2
      nlinarith [hx.1]
    nlinarith
  have htsum_le : -x_star ≤
      (∑' k, δ k * dist x_star (v k) ^ 2) - (∑' k, δ k * dist (x_star / 2) (v k) ^ 2) := by
    rw [← (hsum x_star).tsum_sub (hsum (x_star / 2))]
    calc -x_star = ∑' k, (-x_star) * δ k := by rw [tsum_mul_left, hδ_one, mul_one]
      _ ≤ ∑' k, (δ k * dist x_star (v k) ^ 2 - δ k * dist (x_star / 2) (v k) ^ 2) :=
        (hδ_sum.mul_left _).tsum_le_tsum hterm ((hsum x_star).sub (hsum (x_star / 2)))
  have hle' : x_star + (1 / 4 : ℝ) * (∑' k, δ k * dist x_star (v k) ^ 2) ≤
      x_star / 2 + (1 / 4 : ℝ) * (∑' k, δ k * dist (x_star / 2) (v k) ^ 2) := by
    simpa only [one_pow, div_one] using hle
  linarith [hx.1]

end Counterexample

end Variational
