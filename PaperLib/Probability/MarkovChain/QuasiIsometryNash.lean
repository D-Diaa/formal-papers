/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.AsymptoticRigidity.TrofimovGrowth
public import PaperLib.Probability.MarkovChain.BlockChernoff
public import PaperLib.Probability.MarkovChain.DiscreteNash

import PaperLib.Topology.GeodesicQuasiIsometry

/-!
# Rough-Isometry Stability of Discrete Nash Inequalities and Heat-Kernel Decay

Under standard Lean axioms, graph heat-kernel and Nash inequality infrastructure connecting
`SimpleGraph.srwKernel`,
`ProbabilityTheory.Kernel.weightedDirichletEnergy`, `SimpleGraph.IsQuasiIsometry`, and Trofimov's
polynomial volume-growth classification:

1. **Degree weight and SRW Dirichlet energy**: `SimpleGraph.degWeight` equips any locally finite
   simple graph $G$ with vertex conductance $\pi(x) = \deg_G(x)$, giving detailed balance
   $\pi(x)\,p(x, y) = \mathbf{1}_{x \sim y}$, finite-sum Dirichlet energy formulas, and modulus
   contraction $\mathcal{E}_{\kappa, \pi}(|f|) \le \mathcal{E}_{\kappa, \pi}(f)$.
2. **Kanai ball-averaging pullback and rough-isometry stability**: ball averaging transfers
   weighted $\ell^1$, $\ell^2$, and Dirichlet energy across quasi-isometries between
   bounded-degree graphs, yielding stability of logarithmic Nash inequalities, polynomial Nash
   inequalities, and logarithmic on-diagonal decay $p_n(x, x) \le C / (n\,(\log(n + 1))^\gamma)$.
3. **Tent-function obstruction in low growth ($0 < D \le 2$)**: radial tent functions rule out
   logarithmic Nash inequalities ($\gamma > 0$) and logarithmic diagonal bounds on bounded-degree
   graphs with $c_1 r^D \le |B_G(r, x_0)| \le c_2 r^D$ (`0 < D ≤ 2`).
4. **Cubic Cayley Nash and vertex-transitive incompatibility**: Cayley graphs with
   $\gamma_{G, S}(r) \ge b_1 r^3$ satisfy the $D = 3$ polynomial Nash inequality; combined with
   Trofimov's theorem, this rules out two-sided diagonal bounds
   $p_n(x, x) + p_{n+1}(x, x) \asymp 1 / (n\,(\log(n + 1))^{2 + \delta})$ on infinite connected
   locally finite vertex-transitive graphs of polynomial growth.

## Main declarations

- `ProbabilityTheory.Kernel.weightedL1Norm_abs`,
  `ProbabilityTheory.Kernel.weightedL2NormSq_abs`,
  `ProbabilityTheory.Kernel.weightedDirichletEnergy_abs_le`.
- `SimpleGraph.degWeight`, `SimpleGraph.degWeight_def`, `SimpleGraph.degWeight_nonneg`,
  `SimpleGraph.degWeight_pos`, `SimpleGraph.one_le_degWeight`,
  `SimpleGraph.degWeight_le_of_hasBoundedDegree`,
  `SimpleGraph.degWeight_mul_transProb_srwKernel`,
  `SimpleGraph.degWeight_mul_transProb_srwKernel_reversible`,
  `SimpleGraph.tsum_degWeight_mul_transProb_srwKernel_sq`,
  `SimpleGraph.weightedDirichletEnergy_srwKernel_eq_half_sum`,
  `SimpleGraph.half_sum_neighbor_sq_le_weightedDirichletEnergy_srwKernel`.
- `SimpleGraph.exists_kanai_pullback_comparison`, `SimpleGraph.logNash_of_isQuasiIsometry`,
  `SimpleGraph.polyNash_of_isQuasiIsometry`, `SimpleGraph.srwKernel_logDiag_of_isQuasiIsometry`.
- `SimpleGraph.not_logNash_of_ball_growth_le_sq`,
  `SimpleGraph.not_srwKernel_logDiag_of_ball_growth_le_sq`.
- `SimpleGraph.polyNash_three_mulCayley`,
  `SimpleGraph.not_twoSided_logDiag_of_vertexTransitive_polynomialGrowth`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Filter Finset
open scoped ENNReal Topology ProbabilityTheory

/-! ### 1. Modulus contraction for weighted norms and Dirichlet energy -/

namespace ProbabilityTheory.Kernel

section AbsContraction

variable {α : Type*}

/-- Replacing $f$ by $|f|$ leaves the weighted $\ell^1(\pi)$-norm unchanged. -/
@[simp, grind =]
theorem weightedL1Norm_abs (π : α → ℝ) (f : α →₀ ℝ) :
    weightedL1Norm π (f.mapRange abs abs_zero) = weightedL1Norm π f := by
  have hsupp : (f.mapRange abs abs_zero).support = f.support := by ext x; simp
  rw [weightedL1Norm_def, weightedL1Norm_def, hsupp]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Replacing $f$ by $|f|$ leaves the weighted squared $\ell^2(\pi)$-norm unchanged. -/
@[simp, grind =]
theorem weightedL2NormSq_abs (π : α → ℝ) (f : α →₀ ℝ) :
    weightedL2NormSq π (f.mapRange abs abs_zero) = weightedL2NormSq π f := by
  have hsupp : (f.mapRange abs abs_zero).support = f.support := by ext x; simp
  rw [weightedL2NormSq_def, weightedL2NormSq_def, hsupp]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Replacing $f$ by $|f|$ does not increase the weighted Dirichlet energy. -/
theorem weightedDirichletEnergy_abs_le [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] {κ : Kernel α α} [IsMarkovKernel κ] {π : α → ℝ}
    (hπ : ∀ x, 0 ≤ π x)
    (hrev : ∀ x y, π x * κ.transProb x y = π y * κ.transProb y x) (f : α →₀ ℝ) :
    κ.weightedDirichletEnergy π (f.mapRange abs abs_zero) ≤ κ.weightedDirichletEnergy π f := by
  rw [weightedDirichletEnergy_eq_half_tsum hrev, weightedDirichletEnergy_eq_half_tsum hrev]
  refine mul_le_mul_of_nonneg_left ((summable_dirichlet_outer hrev _).tsum_le_tsum (fun x ↦
    (summable_dirichlet_inner π _ x).tsum_le_tsum (fun y ↦ mul_le_mul_of_nonneg_left (by
      simp only [Finsupp.mapRange_apply]
      rw [← sq_abs (|f x| - |f y|), ← sq_abs (f x - f y)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub (f x) (f y)) 2)
      (mul_nonneg (hπ x) (transProb_nonneg κ x y))) (summable_dirichlet_inner π f x))
    (summable_dirichlet_outer hrev f)) (by norm_num)

end AbsContraction

end ProbabilityTheory.Kernel

/-! ### 2. Degree weight and finite-sum Dirichlet energy for simple random walks -/

namespace SimpleGraph

section DegWeight

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- Real-valued vertex degree weight $\pi_G(x) = \deg_G(x)$ on a locally finite simple graph. -/
def degWeight (x : V) : ℝ := (G.degree x : ℝ)

/-- Definitional unfolding of `SimpleGraph.degWeight`. -/
theorem degWeight_def (x : V) : G.degWeight x = (G.degree x : ℝ) := rfl

/-- Nonnegativity of `SimpleGraph.degWeight`. -/
theorem degWeight_nonneg (x : V) : 0 ≤ G.degWeight x := Nat.cast_nonneg _

/-- Positivity of `SimpleGraph.degWeight` when every vertex has positive degree. -/
theorem degWeight_pos {hdeg : ∀ v, 0 < G.degree v} (x : V) : 0 < G.degWeight x :=
  Nat.cast_pos.mpr (hdeg x)

/-- Lower bound `1 ≤ G.degWeight x` when every vertex has positive degree. -/
theorem one_le_degWeight {hdeg : ∀ v, 0 < G.degree v} (x : V) : 1 ≤ G.degWeight x := by
  rw [degWeight_def]; exact_mod_cast hdeg x

/-- Upper bound `G.degWeight x ≤ Δ` under `G.HasBoundedDegree Δ`. -/
theorem degWeight_le_of_hasBoundedDegree {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (x : V) :
    G.degWeight x ≤ (Δ : ℝ) := by
  rw [degWeight_def]
  have h := (hasBoundedDegree_iff_finite_ncard_le.mp hΔ x).2
  rw [← G.coe_neighborFinset x, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree] at h
  exact_mod_cast h

section SRWDirichlet

variable [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V]

/-- Edge conductance of the simple random walk: $\deg_G(x)\,p(x, y) = \mathbf{1}_{x \sim y}$. -/
theorem degWeight_mul_transProb_srwKernel (hdeg : ∀ v, 0 < G.degree v) (x y : V)
    [Decidable (G.Adj x y)] :
    G.degWeight x * (G.srwKernel hdeg).transProb x y = if G.Adj x y then 1 else 0 := by
  rw [degWeight_def, transProb_def, srwKernel_apply_singleton]
  by_cases hxy : G.Adj x y
  · rw [srwPMF_apply_of_adj G hdeg hxy, ite_eq_left hxy, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hdeg x).ne')
  · rw [srwPMF_apply_of_not_adj G hdeg hxy, ite_eq_right hxy, ENNReal.toReal_zero, mul_zero]

/-- Detailed balance of `SimpleGraph.srwKernel` with respect to `SimpleGraph.degWeight`. -/
theorem degWeight_mul_transProb_srwKernel_reversible (hdeg : ∀ v, 0 < G.degree v) (x y : V) :
    G.degWeight x * (G.srwKernel hdeg).transProb x y =
      G.degWeight y * (G.srwKernel hdeg).transProb y x := by
  classical
  rw [degWeight_mul_transProb_srwKernel, degWeight_mul_transProb_srwKernel]
  by_cases hxy : G.Adj x y
  · rw [ite_eq_left hxy, ite_eq_left hxy.symm]
  · rw [ite_eq_right hxy, ite_eq_right fun hyx ↦ hxy hyx.symm]

/-- Inner neighbor-sum evaluation of the SRW Dirichlet energy density at vertex `x`. -/
theorem tsum_degWeight_mul_transProb_srwKernel_sq (hdeg : ∀ v, 0 < G.degree v)
    (f : V →₀ ℝ) (x : V) :
    ∑' y, G.degWeight x * (G.srwKernel hdeg).transProb x y * (f x - f y) ^ 2 =
      ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 := by
  classical
  rw [tsum_eq_sum (s := G.neighborFinset x) fun y hy ↦ by
    rw [degWeight_mul_transProb_srwKernel, ite_eq_right (by simpa [G.mem_neighborFinset] using hy),
      zero_mul]]
  exact Finset.sum_congr rfl fun y hy ↦ by
    rw [degWeight_mul_transProb_srwKernel, ite_eq_left ((G.mem_neighborFinset x y).mp hy), one_mul]

/-- Finite-sum formula for the SRW Dirichlet energy on any `s` containing `f.support` and its
graph neighborhood. -/
theorem weightedDirichletEnergy_srwKernel_eq_half_sum (hdeg : ∀ v, 0 < G.degree v)
    {f : V →₀ ℝ} {s : Finset V}
    (hs : f.support ⊆ s) (hnb : ∀ x ∈ f.support, ∀ y, G.Adj x y → y ∈ s) :
    (G.srwKernel hdeg).weightedDirichletEnergy G.degWeight f =
      (1 / 2) * ∑ x ∈ s, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 := by
  rw [weightedDirichletEnergy_eq_half_tsum (G.degWeight_mul_transProb_srwKernel_reversible hdeg)]
  congr 1; simp_rw [G.tsum_degWeight_mul_transProb_srwKernel_sq hdeg f]
  refine tsum_eq_sum fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ ?_
  have hfx : f x = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hx (hs h)
  have hfy : f y = 0 := Finsupp.notMem_support_iff.mp fun h ↦
    hx (hnb y h x ((G.mem_neighborFinset x y).mp hy).symm)
  simp [hfx, hfy]

/-- Lower bound on the SRW Dirichlet energy by restriction to any finite vertex set `s`. -/
theorem half_sum_neighbor_sq_le_weightedDirichletEnergy_srwKernel (hdeg : ∀ v, 0 < G.degree v)
    (f : V →₀ ℝ) (s : Finset V) :
    (1 / 2) * ∑ x ∈ s, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 ≤
      (G.srwKernel hdeg).weightedDirichletEnergy G.degWeight f := by
  classical
  let s' : Finset V := s ∪ f.support ∪ f.support.biUnion (fun x ↦ G.neighborFinset x)
  rw [G.weightedDirichletEnergy_srwKernel_eq_half_sum hdeg (s := s')
    (Finset.subset_union_right.trans Finset.subset_union_left)
    (fun x hx y hxy ↦ Finset.subset_union_right
      (Finset.mem_biUnion.mpr ⟨x, hx, (G.mem_neighborFinset x y).mpr hxy⟩))]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_union_left.trans Finset.subset_union_left)
    (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (by norm_num)

end SRWDirichlet

end DegWeight

/-! ### 3. Part 1: Kanai ball-averaging pullback and rough-isometry stability -/

section RoughIsometryStability

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) f

private lemma sum_biUnion_swap {α β : Type*} [DecidableEq β]
    (s : Finset α) (F : α → Finset β) (w : α → β → ℝ) :
    ∑ a ∈ s, ∑ b ∈ F a, w a b =
      ∑ b ∈ s.biUnion F, ∑ a ∈ s.filter (fun a ↦ b ∈ F a), w a b := by
  have h1 : ∀ a ∈ s, ∑ b ∈ F a, w a b =
      ∑ b ∈ s.biUnion F, if b ∈ F a then w a b else 0 := fun a ha ↦ by
    rw [← Finset.sum_filter]; congr 1; ext b
    simp only [Finset.mem_filter, iff_and_self]; exact fun hb ↦ Finset.mem_biUnion.mpr ⟨a, ha, hb⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_filter]

private lemma sum_biUnion_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (F : α → Finset β) (h : β → ℝ) (hh : ∀ b, 0 ≤ h b)
    {M : ℕ} (hM : ∀ b, (s.filter (fun a ↦ b ∈ F a)).card ≤ M) :
    ∑ a ∈ s, ∑ b ∈ F a, h b ≤ (M : ℝ) * ∑ b ∈ s.biUnion F, h b := by
  rw [sum_biUnion_swap, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM b) (hh b)

private lemma unweighted_l1_l2_degWeight {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ)
    {f : V →₀ ℝ} (hf : ∀ v, 0 ≤ f v) {s : Finset V} (hs : f.support ⊆ s) :
    (∑ v ∈ s, f v ≤ weightedL1Norm G.degWeight f ∧
      weightedL1Norm G.degWeight f ≤ ((Δ : ℝ) + 1) * ∑ v ∈ s, f v) ∧
    (∑ v ∈ s, (f v) ^ 2 ≤ weightedL2NormSq G.degWeight f ∧
      weightedL2NormSq G.degWeight f ≤ ((Δ : ℝ) + 1) * ∑ v ∈ s, (f v) ^ 2) := by
  have hlo := G.one_le_degWeight (hdeg := hdeg)
  have hhi : ∀ v, G.degWeight v ≤ (Δ : ℝ) + 1 := fun v ↦
    (G.degWeight_le_of_hasBoundedDegree hΔ v).trans (by linarith)
  rw [weightedL1Norm_eq_sum_of_subset G.degWeight hs,
    weightedL2NormSq_eq_sum_of_subset G.degWeight hs, Finset.mul_sum, Finset.mul_sum]
  refine ⟨⟨Finset.sum_le_sum fun v _ ↦ ?_, Finset.sum_le_sum fun v _ ↦ ?_⟩,
    ⟨Finset.sum_le_sum fun v _ ↦ le_mul_of_one_le_left (sq_nonneg _) (hlo v),
     Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (hhi v) (sq_nonneg _)⟩⟩
  · rw [abs_of_nonneg (hf v)]; exact le_mul_of_one_le_left (hf v) (hlo v)
  · rw [abs_of_nonneg (hf v)]; exact mul_le_mul_of_nonneg_right (hhi v) (hf v)

private lemma exists_log_linear_lower {α : ℝ} (hα : 0 < α) :
    ∃ κ > 0, ∀ y : ℝ, 2 ≤ y → κ * Real.log y ≤ Real.log (2 + α * y) := by
  let M : ℝ := max 2 (2 / α)
  have hlogM : 0 < Real.log M := Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨min (1 / 2) (Real.log 2 / (2 * Real.log M)), lt_min (by norm_num) (by positivity),
    fun y hy ↦ ?_⟩
  by_cases hle : y ≤ M ^ 2
  · have hly : Real.log y ≤ 2 * Real.log M :=
      (Real.log_le_log (by linarith) hle).trans (by rw [Real.log_pow, Nat.cast_ofNat])
    exact (mul_le_mul (min_le_right _ _) hly (Real.log_nonneg (by linarith)) (by positivity)).trans
      (by rw [div_mul_cancel₀ _ (by positivity)]
          exact Real.log_le_log (by norm_num) (by nlinarith))
  · push Not at hle
    have hsqrt : 2 / α < Real.sqrt y := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / α)]
      exact Real.sqrt_lt_sqrt (by positivity)
        (lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) (le_max_right 2 (2 / α)) 2) hle)
    have harg : Real.sqrt y ≤ 2 + α * y := by
      have h1 := mul_lt_mul_of_pos_left hsqrt hα; rw [mul_div_cancel₀ _ hα.ne'] at h1
      have h2 := mul_lt_mul_of_pos_right h1 (Real.sqrt_pos.mpr (by linarith : 0 < y))
      rw [mul_assoc, Real.mul_self_sqrt (by linarith)] at h2
      linarith [Real.sqrt_pos.mpr (by linarith : 0 < y)]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.log_nonneg (by linarith))).trans
      (by rw [show (1 / 2) * Real.log y = Real.log (Real.sqrt y) by
            rw [Real.log_sqrt (by linarith)]; ring]
          exact Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) harg)

private lemma sq_sub_le_walk_ball_sum {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {Δ D : ℕ} (hΔ : G.HasBoundedDegree Δ) {y₁ y₂ : V} (hd : G.edist y₁ y₂ ≤ (D : ℕ))
    (g : V → ℝ) :
    (g y₁ - g y₂) ^ 2 ≤
      (D : ℝ) ^ 2 * ∑ u ∈ (hΔ.finite_vertexMetricBall D y₁).toFinset,
        ∑ v ∈ G.neighborFinset u, (g u - g v) ^ 2 := by
  classical
  obtain ⟨w, hw⟩ := (G.edist_ne_top_iff_reachable.mp
    (ne_top_of_le_ne_top (ENat.natCast_ne_top D) hd)).exists_walk_length_eq_edist
  have hlen : w.length ≤ D := Nat.cast_le.mp (hw ▸ hd)
  let B : Finset V := (hΔ.finite_vertexMetricBall D y₁).toFinset
  let E : ℝ := ∑ u ∈ B, ∑ v ∈ G.neighborFinset u, (g u - g v) ^ 2
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs : (g y₁ - g y₂) ^ 2 ≤ (w.length : ℝ) *
      ∑ i ∈ Finset.range w.length, (g (w.getVert i) - g (w.getVert (i + 1))) ^ 2 := by
    have htele : g y₁ - g y₂ =
        ∑ i ∈ Finset.range w.length, (g (w.getVert i) - g (w.getVert (i + 1))) := by
      simpa [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length] using
        (Finset.sum_range_sub' (fun i ↦ g (w.getVert i)) w.length).symm
    rw [htele]; simpa [Finset.card_range] using
      sq_sum_le_card_mul_sum_sq (Finset.range w.length)
        (fun i ↦ g (w.getVert i) - g (w.getVert (i + 1)))
  have hterm : ∀ i ∈ Finset.range w.length,
      (g (w.getVert i) - g (w.getVert (i + 1))) ^ 2 ≤ E := fun i hi ↦ by
    have hi_lt := Finset.mem_range.mp hi
    have hmem : w.getVert i ∈ B := by
      rw [(hΔ.finite_vertexMetricBall D y₁).mem_toFinset, mem_vertexMetricBall, edist_comm]
      have hle_i : G.edist y₁ (w.getVert i) ≤ (i : ℕ) := (w.take i).edist_le.trans (by simp)
      exact hle_i.trans (Nat.cast_le.mpr (by omega))
    exact (Finset.single_le_sum (f := fun v ↦ (g (w.getVert i) - g v) ^ 2)
      (fun _ _ ↦ sq_nonneg _) ((G.mem_neighborFinset _ _).mpr (w.adj_getVert_succ hi_lt))).trans
      (Finset.single_le_sum (f := fun u ↦ ∑ v ∈ G.neighborFinset u, (g u - g v) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hmem)
  have hsum_le : ∑ i ∈ Finset.range w.length, (g (w.getVert i) - g (w.getVert (i + 1))) ^ 2 ≤
      (w.length : ℝ) * E := (Finset.sum_le_sum hterm).trans (by simp [Finset.card_range])
  have hlenR : (w.length : ℝ) ≤ (D : ℝ) := by exact_mod_cast hlen
  exact ((hcs.trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))).trans_eq
    (by ring)).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hlenR 2) hE_nn)

private lemma kanai_l1_l2_unweighted {V₁ V₂ : Type*} [DecidableEq V₁]
    {B : V₁ → Finset V₂} {S : V₂ → Finset V₁} {K M : ℕ}
    (hmem : ∀ x y, x ∈ S y ↔ y ∈ B x)
    (hB_pos : ∀ x, 1 ≤ (B x).card) (hB_le : ∀ x, (B x).card ≤ K)
    (hS_pos : ∀ y, 1 ≤ (S y).card) (hS_le : ∀ y, (S y).card ≤ M)
    {g : V₂ →₀ ℝ} (hg_nn : ∀ y, 0 ≤ g y)
    {gbar : V₁ →₀ ℝ} (hgbar : ∀ x, gbar x = (1 / ((B x).card : ℝ)) * ∑ y ∈ B x, g y) :
    let supp := g.support.biUnion S
    ((1 / (K : ℝ)) * ∑ y ∈ g.support, g y ≤ ∑ x ∈ supp, gbar x ∧
      ∑ x ∈ supp, gbar x ≤ (M : ℝ) * ∑ y ∈ g.support, g y) ∧
    (∑ y ∈ g.support, (g y) ^ 2 ≤ (K : ℝ) ^ 3 * ∑ x ∈ supp, (gbar x) ^ 2 ∧
      ∑ x ∈ supp, (gbar x) ^ 2 ≤ (M : ℝ) * ∑ y ∈ g.support, (g y) ^ 2) := by
  classical
  intro supp
  have hgsub : g.support ⊆ supp.biUnion B := fun y hy ↦ by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (hS_pos y)
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_biUnion.mpr ⟨y, hy, hx⟩, (hmem x y).mp hx⟩
  have hswap_l1 : ∑ x ∈ supp, gbar x =
      ∑ y ∈ g.support, g y * ∑ x ∈ S y, (1 / ((B x).card : ℝ)) := by
    have h1 : ∑ x ∈ supp, gbar x = ∑ x ∈ supp, ∑ y ∈ B x, (1 / ((B x).card : ℝ)) * g y :=
      Finset.sum_congr rfl fun x _ ↦ by rw [hgbar x, Finset.mul_sum]
    rw [h1, sum_biUnion_swap,
      ← Finset.sum_subset hgsub fun y _ hy ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [Finsupp.notMem_support_iff.mp hy]]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hfilt : supp.filter (fun x ↦ y ∈ B x) = S y := by
      ext x; simp only [Finset.mem_filter, ← hmem x y, and_iff_right_iff_imp]
      exact fun hx ↦ Finset.mem_biUnion.mpr ⟨y, hy, hx⟩
    rw [hfilt, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hswap_l1, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [mul_comm (1 / (K : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (hg_nn y)
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (hS_pos y)
    exact (one_div_le_one_div_of_le (Nat.cast_pos.mpr (hB_pos x₀))
      (by exact_mod_cast hB_le x₀)).trans
      (Finset.single_le_sum (f := fun x ↦ 1 / ((B x).card : ℝ)) (fun _ _ ↦ by positivity) hx₀)
  · rw [hswap_l1, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [mul_comm (M : ℝ)]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun x _ ↦
      (div_le_one (Nat.cast_pos.mpr (hB_pos x))).mpr (by exact_mod_cast hB_pos x)).trans
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hS_le y)) (hg_nn y)
  · have hpt : ∀ y ∈ g.support, (g y) ^ 2 ≤ ∑ x ∈ S y, (K : ℝ) ^ 2 * (gbar x) ^ 2 := fun y _ ↦ by
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (hS_pos y)
      have hgy : g y ≤ (K : ℝ) * gbar x₀ := by
        rw [hgbar x₀]
        have h1 : g y ≤ ∑ z ∈ B x₀, g z :=
          Finset.single_le_sum (fun z _ ↦ hg_nn z) ((hmem x₀ y).mp hx₀)
        have h2 : (1 : ℝ) ≤ (K : ℝ) / ((B x₀).card : ℝ) :=
          (one_le_div (Nat.cast_pos.mpr (hB_pos x₀))).mpr (by exact_mod_cast hB_le x₀)
        exact ((by linarith : g y ≤ 1 * ∑ z ∈ B x₀, g z).trans
          (mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun z _ ↦ hg_nn z))).trans_eq (by ring)
      exact ((pow_le_pow_left₀ (hg_nn y) hgy 2).trans_eq (mul_pow ..)).trans
        (Finset.single_le_sum (f := fun x ↦ (K : ℝ) ^ 2 * (gbar x) ^ 2)
          (fun _ _ ↦ by positivity) hx₀)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [sum_biUnion_swap, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((g.support.filter (fun y ↦ x ∈ S y)).card : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast (Finset.card_le_card fun y hy ↦
        (hmem x y).mp (Finset.mem_filter.mp hy).2).trans (hB_le x)
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
  · have hpt : ∀ x ∈ supp, (gbar x) ^ 2 ≤ ∑ y ∈ B x, (g y) ^ 2 := fun x _ ↦ by
      rw [hgbar x, mul_pow, one_div, inv_pow,
        inv_mul_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr (hB_pos x)))]
      have h1 : (1 : ℝ) ≤ ((B x).card : ℝ) := by exact_mod_cast hB_pos x
      exact (sq_sum_le_card_mul_sum_sq (B x) g).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    refine (Finset.sum_le_sum hpt).trans ((sum_biUnion_le supp B (fun y ↦ (g y) ^ 2)
      (fun _ ↦ sq_nonneg _) fun y ↦ (Finset.card_le_card fun x hx ↦
        (hmem x y).mpr (Finset.mem_filter.mp hx).2).trans (hS_le y)).trans_eq ?_)
    congr 1
    exact (Finset.sum_subset hgsub fun y _ hy ↦ by simp [Finsupp.notMem_support_iff.mp hy]).symm

private lemma kanai_dirichlet_bound {V₁ V₂ : Type*} [DecidableEq V₁]
    [MeasurableSpace V₁] [Countable V₁] [MeasurableSingletonClass V₁]
    [MeasurableSpace V₂] [Countable V₂] [MeasurableSingletonClass V₂]
    {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {G₂ : SimpleGraph V₂} [G₂.LocallyFinite]
    (hdeg₁ : ∀ v, 0 < G₁.degree v) (hdeg₂ : ∀ v, 0 < G₂.degree v)
    {Δ₁ Δ₂ K M D : ℕ} (hΔ₁ : G₁.HasBoundedDegree Δ₁) (hΔ₂ : G₂.HasBoundedDegree Δ₂)
    {B : V₁ → Finset V₂} {S : V₂ → Finset V₁}
    (hmem : ∀ x y, x ∈ S y ↔ y ∈ B x)
    (hB_pos : ∀ x, 1 ≤ (B x).card) (hB_le : ∀ x, (B x).card ≤ K) (hS_le : ∀ y, (S y).card ≤ M)
    (hd_adj : ∀ x₁ x₂, G₁.Adj x₁ x₂ → ∀ y₁ ∈ B x₁, ∀ y₂ ∈ B x₂, G₂.edist y₁ y₂ ≤ (D : ℕ))
    {g : V₂ →₀ ℝ} {gbar : V₁ →₀ ℝ} (hsupp : gbar.support ⊆ g.support.biUnion S)
    (hgbar : ∀ x, gbar x = (1 / ((B x).card : ℝ)) * ∑ y ∈ B x, g y) :
    (G₁.srwKernel hdeg₁).weightedDirichletEnergy G₁.degWeight gbar ≤
      ((D + 1 : ℝ) ^ 2 * (K : ℝ) * (Δ₁ + 1 : ℝ) * (M : ℝ) * (((Δ₂ + 1) ^ D : ℕ) : ℝ)) *
        (G₂.srwKernel hdeg₂).weightedDirichletEnergy G₂.degWeight g := by
  classical
  let supp := g.support.biUnion S
  let s₁ : Finset V₁ := supp ∪ supp.biUnion (fun x ↦ G₁.neighborFinset x)
  let B_D : V₂ → Finset V₂ := fun z ↦ (hΔ₂.finite_vertexMetricBall D z).toFinset
  let Y₁ : Finset V₂ := s₁.biUnion B
  let U₂ : Finset V₂ := Y₁.biUnion B_D
  let edgeE : V₂ → ℝ := fun u ↦ ∑ v ∈ G₂.neighborFinset u, (g u - g v) ^ 2
  have hedge_nn : ∀ u, 0 ≤ edgeE u := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hE₁ : (G₁.srwKernel hdeg₁).weightedDirichletEnergy G₁.degWeight gbar =
      (1 / 2) * ∑ x₁ ∈ s₁, ∑ x₂ ∈ G₁.neighborFinset x₁, (gbar x₁ - gbar x₂) ^ 2 :=
    G₁.weightedDirichletEnergy_srwKernel_eq_half_sum hdeg₁ (hsupp.trans Finset.subset_union_left)
      fun x hx y hxy ↦ Finset.subset_union_right
        (Finset.mem_biUnion.mpr ⟨x, hsupp hx, (G₁.mem_neighborFinset x y).mpr hxy⟩)
  have hpair : ∀ x₁ ∈ s₁, ∀ x₂ ∈ G₁.neighborFinset x₁,
      (gbar x₁ - gbar x₂) ^ 2 ≤ (K : ℝ) * (D : ℝ) ^ 2 * ∑ y₁ ∈ B x₁, ∑ u ∈ B_D y₁, edgeE u :=
    fun x₁ _ x₂ hx₂ ↦ by
      have hc₁ : (0 : ℝ) < ((B x₁).card : ℝ) := Nat.cast_pos.mpr (hB_pos x₁)
      have hc₂ : (0 : ℝ) < ((B x₂).card : ℝ) := Nat.cast_pos.mpr (hB_pos x₂)
      have hcs : (gbar x₁ - gbar x₂) ^ 2 ≤ ∑ y₁ ∈ B x₁, ∑ y₂ ∈ B x₂, (g y₁ - g y₂) ^ 2 := by
        have hdiff : gbar x₁ - gbar x₂ = (1 / (((B x₁).card : ℝ) * ((B x₂).card : ℝ))) *
            ∑ p ∈ B x₁ ×ˢ B x₂, (g p.1 - g p.2) := by
          rw [hgbar x₁, hgbar x₂, Finset.sum_product,
            Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_sub_distrib (f := fun _ ↦ g y₁) (g := g),
            Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            show (∑ y₁ ∈ B x₁, ∑ _y₂ ∈ B x₂, g y₁) = ((B x₂).card : ℝ) * ∑ y₁ ∈ B x₁, g y₁ by
              simp [Finset.sum_const, Finset.mul_sum]]
          field_simp [hc₁.ne', hc₂.ne']
        rw [← Finset.sum_product (B x₁) (B x₂) (fun p ↦ (g p.1 - g p.2) ^ 2),
          hdiff, mul_pow, one_div, inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos (mul_pos hc₁ hc₂))]
        have hsq := sq_sum_le_card_mul_sum_sq (B x₁ ×ˢ B x₂) (fun p ↦ g p.1 - g p.2)
        rw [Finset.card_product, Nat.cast_mul] at hsq
        have h1 : (1 : ℝ) ≤ ((B x₁).card : ℝ) * ((B x₂).card : ℝ) :=
          one_le_mul_of_one_le_of_one_le (by exact_mod_cast hB_pos x₁) (by exact_mod_cast hB_pos x₂)
        exact hsq.trans (mul_le_mul_of_nonneg_right (by nlinarith)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      refine hcs.trans ((Finset.sum_le_sum fun y₁ hy₁ ↦ Finset.sum_le_sum fun y₂ hy₂ ↦
        sq_sub_le_walk_ball_sum hΔ₂
          (hd_adj x₁ x₂ ((G₁.mem_neighborFinset x₁ x₂).mp hx₂) y₁ hy₁ y₂ hy₂) g).trans ?_)
      simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hB_le x₂ : ((B x₂).card : ℝ) ≤ K)
        (mul_nonneg (sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun u _ ↦ hedge_nn u))).trans_eq (by ring)
  have h1 : ∑ x₁ ∈ s₁, ∑ x₂ ∈ G₁.neighborFinset x₁, (gbar x₁ - gbar x₂) ^ 2 ≤
      (Δ₁ + 1 : ℝ) * ((K : ℝ) * (D : ℝ) ^ 2) * ∑ x₁ ∈ s₁, ∑ y₁ ∈ B x₁, ∑ u ∈ B_D y₁, edgeE u := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x₁ hx₁ ↦ (Finset.sum_le_sum (hpair x₁ hx₁)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, G₁.card_neighborFinset_eq_degree]
    exact (mul_le_mul_of_nonneg_right
      ((G₁.degWeight_le_of_hasBoundedDegree hΔ₁ x₁).trans (by linarith : (Δ₁ : ℝ) ≤ Δ₁ + 1))
      (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun u _ ↦ hedge_nn u))).trans_eq (by ring)
  have h2 : ∑ x₁ ∈ s₁, ∑ y₁ ∈ B x₁, ∑ u ∈ B_D y₁, edgeE u ≤
      (M : ℝ) * ∑ y₁ ∈ Y₁, ∑ u ∈ B_D y₁, edgeE u :=
    sum_biUnion_le s₁ B (fun y₁ ↦ ∑ u ∈ B_D y₁, edgeE u)
      (fun _ ↦ Finset.sum_nonneg fun u _ ↦ hedge_nn u)
      fun y₁ ↦ (Finset.card_le_card fun x₁ hx₁ ↦
        (hmem x₁ y₁).mpr (Finset.mem_filter.mp hx₁).2).trans (hS_le y₁)
  have h3 : ∑ y₁ ∈ Y₁, ∑ u ∈ B_D y₁, edgeE u ≤ (((Δ₂ + 1) ^ D : ℕ) : ℝ) * ∑ u ∈ U₂, edgeE u :=
    sum_biUnion_le Y₁ B_D edgeE hedge_nn fun u ↦ by
      have hsub : Y₁.filter (fun y₁ ↦ u ∈ B_D y₁) ⊆ B_D u := fun y₁ hy₁ ↦ by
        have hm := (hΔ₂.finite_vertexMetricBall D y₁).mem_toFinset.mp (Finset.mem_filter.mp hy₁).2
        rw [(hΔ₂.finite_vertexMetricBall D u).mem_toFinset, mem_vertexMetricBall]
        exact edist_comm.trans_le hm
      have hle := hΔ₂.ncard_vertexMetricBall_le_pow D u
      rw [← Set.Finite.coe_toFinset (hΔ₂.finite_vertexMetricBall D u), Set.ncard_coe_finset] at hle
      exact (Finset.card_le_card hsub).trans hle
  have hchain : ∑ x₁ ∈ s₁, ∑ x₂ ∈ G₁.neighborFinset x₁, (gbar x₁ - gbar x₂) ^ 2 ≤
      ((D + 1 : ℝ) ^ 2 * (K : ℝ) * (Δ₁ + 1 : ℝ) * (M : ℝ) * (((Δ₂ + 1) ^ D : ℕ) : ℝ)) *
        ∑ u ∈ U₂, edgeE u := by
    have hD_le : (D : ℝ) ^ 2 ≤ (D + 1 : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) D]
    have hconst : (Δ₁ + 1 : ℝ) * ((K : ℝ) * (D : ℝ) ^ 2) * ((M : ℝ) * (((Δ₂ + 1) ^ D : ℕ) : ℝ)) ≤
        (D + 1 : ℝ) ^ 2 * (K : ℝ) * (Δ₁ + 1 : ℝ) * (M : ℝ) * (((Δ₂ + 1) ^ D : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_right hD_le
        (show 0 ≤ (K : ℝ) * (Δ₁ + 1 : ℝ) * (M : ℝ) * (((Δ₂ + 1) ^ D : ℕ) : ℝ) by positivity)
      linarith
    exact ((h1.trans (mul_le_mul_of_nonneg_left
      (h2.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg M))) (by positivity))).trans_eq
      (by ring)).trans (mul_le_mul_of_nonneg_right hconst (Finset.sum_nonneg fun u _ ↦ hedge_nn u))
  rw [hE₁]
  exact ((mul_le_mul_of_nonneg_left hchain (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq
    (by ring)).trans (mul_le_mul_of_nonneg_left
      (G₂.half_sum_neighbor_sq_le_weightedDirichletEnergy_srwKernel hdeg₂ g U₂) (by positivity))

/-- Kanai ball-averaging pullback comparison: a quasi-isometry $\gamma : V_1 \to V_2$ between
bounded-degree graphs with positive degrees pulls back every nonnegative $g : V_2 \to_0 \mathbb{R}$
to a finitely supported $\bar{g} : V_1 \to_0 \mathbb{R}$ with uniform $\ell^1$, $\ell^2$, and
Dirichlet energy comparisons. -/
theorem exists_kanai_pullback_comparison {V₁ V₂ : Type*}
    [MeasurableSpace V₁] [Countable V₁] [MeasurableSingletonClass V₁]
    [MeasurableSpace V₂] [Countable V₂] [MeasurableSingletonClass V₂]
    {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {G₂ : SimpleGraph V₂} [G₂.LocallyFinite]
    (hdeg₁ : ∀ v, 0 < G₁.degree v) (hdeg₂ : ∀ v, 0 < G₂.degree v)
    {Δ₁ Δ₂ : ℕ} (hΔ₁ : G₁.HasBoundedDegree Δ₁) (hΔ₂ : G₂.HasBoundedDegree Δ₂)
    {γ : V₁ → V₂} (hγ : G₁.IsQuasiIsometry G₂ γ) :
    ∃ c₁ C₁ c₂ C₂ C_E : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ 0 < c₂ ∧ 0 < C₂ ∧ 0 < C_E ∧
      ∀ g : V₂ →₀ ℝ, (∀ y, 0 ≤ g y) →
        ∃ gbar : V₁ →₀ ℝ,
          c₁ * weightedL1Norm G₂.degWeight g ≤ weightedL1Norm G₁.degWeight gbar ∧
          weightedL1Norm G₁.degWeight gbar ≤ C₁ * weightedL1Norm G₂.degWeight g ∧
          c₂ * weightedL2NormSq G₂.degWeight g ≤ weightedL2NormSq G₁.degWeight gbar ∧
          weightedL2NormSq G₁.degWeight gbar ≤ C₂ * weightedL2NormSq G₂.degWeight g ∧
          (G₁.srwKernel hdeg₁).weightedDirichletEnergy G₁.degWeight gbar ≤
            C_E * (G₂.srwKernel hdeg₂).weightedDirichletEnergy G₂.degWeight g := by
  classical
  obtain ⟨L, C, R, _, hlow, hup, hdense⟩ :=
    (G₁.isQuasiIsometry_iff_exists_isNatQuasiIsometryWith G₂).mp hγ
  let K₂ : ℕ := (Δ₂ + 1) ^ R
  let M_ov : ℕ := (Δ₁ + 1) ^ (2 * L * R + C)
  let D : ℕ := 2 * R + L + C
  have hK₂_pos : (0 : ℝ) < (K₂ : ℝ) := by positivity
  have hΔ₂_pos : (0 : ℝ) < (Δ₂ + 1 : ℝ) := by positivity
  let B : V₁ → Finset V₂ := fun x ↦ (hΔ₂.finite_vertexMetricBall R (γ x)).toFinset
  have hB_pos : ∀ x, 1 ≤ (B x).card := fun x ↦ by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact hΔ₂.one_le_ncard_vertexMetricBall R _
  have hB_le : ∀ x, (B x).card ≤ K₂ := fun x ↦ by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact hΔ₂.ncard_vertexMetricBall_le_pow R _
  have hS_fin : ∀ y : V₂, ({x : V₁ | y ∈ B x}).Finite ∧ ({x : V₁ | y ∈ B x}).ncard ≤ M_ov := by
    intro y; obtain ⟨x₀, hx₀⟩ := hdense y
    have hsub : {x : V₁ | y ∈ B x} ⊆ G₁.vertexMetricBall (2 * L * R + C) x₀ := fun x hx ↦ by
      rw [mem_vertexMetricBall]
      have hxd : G₂.edist y (γ x) ≤ R := (hΔ₂.finite_vertexMetricBall R (γ x)).mem_toFinset.mp hx
      have htri : G₂.edist (γ x) (γ x₀) ≤ (2 * R : ℕ) :=
        (G₂.edist_triangle.trans (add_le_add (edist_comm.trans_le hxd) hx₀)).trans_eq
          (by push_cast; ring)
      exact ((hlow x x₀).trans (add_le_add (mul_le_mul_right htri _) le_rfl)).trans_eq
        (by push_cast; ring)
    exact ⟨(hΔ₁.finite_vertexMetricBall _ x₀).subset hsub,
      (Set.ncard_le_ncard hsub (hΔ₁.finite_vertexMetricBall _ x₀)).trans
        (hΔ₁.ncard_vertexMetricBall_le_pow _ x₀)⟩
  let S : V₂ → Finset V₁ := fun y ↦ (hS_fin y).1.toFinset
  have hmem : ∀ x y, x ∈ S y ↔ y ∈ B x := fun x y ↦ by simp [S]
  have hS_pos : ∀ y, 1 ≤ (S y).card := fun y ↦ by
    obtain ⟨x, hx⟩ := hdense y
    exact Finset.card_pos.mpr
      ⟨x, (hmem x y).mpr ((hΔ₂.finite_vertexMetricBall R (γ x)).mem_toFinset.mpr hx)⟩
  have hS_le : ∀ y, (S y).card ≤ M_ov := fun y ↦ by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact (hS_fin y).2
  have hd_adj : ∀ x₁ x₂, G₁.Adj x₁ x₂ → ∀ y₁ ∈ B x₁, ∀ y₂ ∈ B x₂, G₂.edist y₁ y₂ ≤ (D : ℕ) :=
    fun x₁ x₂ hadj y₁ hy₁ y₂ hy₂ ↦ by
      have hd₁ : G₂.edist y₁ (γ x₁) ≤ R := (hΔ₂.finite_vertexMetricBall R _).mem_toFinset.mp hy₁
      have hd₂ : G₂.edist y₂ (γ x₂) ≤ R := (hΔ₂.finite_vertexMetricBall R _).mem_toFinset.mp hy₂
      have hd12 : G₂.edist (γ x₁) (γ x₂) ≤ (L + C : ℕ) :=
        ((hup x₁ x₂).trans_eq (by rw [G₁.edist_eq_one_iff_adj.mpr hadj])).trans_eq
          (by push_cast; ring)
      exact (G₂.edist_triangle.trans (add_le_add le_rfl G₂.edist_triangle)).trans
        ((add_le_add hd₁ (add_le_add hd12 (edist_comm.trans_le hd₂))).trans_eq
          (by dsimp [D]; push_cast; ring))
  refine ⟨1 / ((K₂ : ℝ) * (Δ₂ + 1 : ℝ)), (Δ₁ + 1 : ℝ) * (M_ov : ℝ),
    1 / ((K₂ : ℝ) ^ 3 * (Δ₂ + 1 : ℝ)), (Δ₁ + 1 : ℝ) * (M_ov : ℝ),
    (D + 1 : ℝ) ^ 2 * (K₂ : ℝ) * (Δ₁ + 1 : ℝ) * (M_ov : ℝ) * (((Δ₂ + 1) ^ D : ℕ) : ℝ),
    by positivity, by positivity, by positivity, by positivity, by positivity, fun g hg_nn ↦ ?_⟩
  let fbar : V₁ → ℝ := fun x ↦ (1 / ((B x).card : ℝ)) * ∑ y ∈ B x, g y
  let supp : Finset V₁ := g.support.biUnion S
  have hfbar_zero : ∀ x ∉ supp, fbar x = 0 := fun x hx ↦ by
    have h0 : ∑ y ∈ B x, g y = 0 := Finset.sum_eq_zero fun y hy ↦ by
      by_contra hgy
      exact hx (Finset.mem_biUnion.mpr ⟨y, Finsupp.mem_support_iff.mpr hgy, (hmem x y).mpr hy⟩)
    simp [fbar, h0]
  let gbar : V₁ →₀ ℝ := Finsupp.ofSupportFinite fbar
    (supp.finite_toSet.subset fun x hx ↦ by by_contra hnx; exact hx (hfbar_zero x hnx))
  have hsupp : gbar.support ⊆ supp := fun x hx ↦ by
    by_contra hnx; exact Finsupp.mem_support_iff.mp hx (hfbar_zero x hnx)
  obtain ⟨⟨hL1_lo_u, hL1_hi_u⟩, ⟨hL2_lo_u, hL2_hi_u⟩⟩ :=
    kanai_l1_l2_unweighted hmem hB_pos hB_le hS_pos hS_le hg_nn (gbar := gbar) (fun _ ↦ rfl)
  obtain ⟨⟨hL1_bar_lo, hL1_bar_hi⟩, ⟨hL2_bar_lo, hL2_bar_hi⟩⟩ :=
    unweighted_l1_l2_degWeight hdeg₁ hΔ₁
      (fun x ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ ↦ hg_nn y)) hsupp
  obtain ⟨⟨hL1_g_lo, hL1_g_hi⟩, ⟨hL2_g_lo, hL2_g_hi⟩⟩ :=
    unweighted_l1_l2_degWeight hdeg₂ hΔ₂ hg_nn Subset.rfl
  refine ⟨gbar, ?_, ?_, ?_, ?_, kanai_dirichlet_bound hdeg₁ hdeg₂ hΔ₁ hΔ₂ hmem hB_pos hB_le hS_le
    hd_adj (gbar := gbar) hsupp (fun _ ↦ rfl)⟩
  · exact ((mul_le_mul_of_nonneg_left hL1_g_hi (by positivity)).trans_eq
      (by field_simp [hK₂_pos.ne', hΔ₂_pos.ne'])).trans (hL1_lo_u.trans hL1_bar_lo)
  · exact hL1_bar_hi.trans ((mul_le_mul_of_nonneg_left hL1_hi_u (by positivity)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hL1_g_lo (by positivity)))
  · have h1 : 1 / ((K₂ : ℝ) ^ 3 * (Δ₂ + 1 : ℝ)) * weightedL2NormSq G₂.degWeight g ≤
        1 / (K₂ : ℝ) ^ 3 * ∑ y ∈ g.support, (g y) ^ 2 :=
      (mul_le_mul_of_nonneg_left hL2_g_hi (by positivity)).trans_eq
        (by field_simp [hK₂_pos.ne', hΔ₂_pos.ne'])
    have h2 : 1 / (K₂ : ℝ) ^ 3 * ∑ y ∈ g.support, (g y) ^ 2 ≤ ∑ x ∈ supp, (gbar x) ^ 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (pow_pos hK₂_pos 3)]
      exact hL2_lo_u.trans_eq (mul_comm _ _)
    exact h1.trans (h2.trans hL2_bar_lo)
  · exact hL2_bar_hi.trans ((mul_le_mul_of_nonneg_left hL2_hi_u (by positivity)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hL2_g_lo (by positivity)))

/-- **Rough-isometry stability of logarithmic discrete Nash inequalities**: if $G_1$ satisfies a
logarithmic Nash inequality (exponent $\gamma \ge 0$, threshold $M_1 \ge 1$) and
$\varphi : V_1 \to V_2$ is a quasi-isometry between bounded-degree graphs with positive degrees,
then $G_2$ satisfies the logarithmic Nash inequality with the same exponent $\gamma$ (for any
threshold $M_2 > 0$). -/
theorem logNash_of_isQuasiIsometry {V₁ V₂ : Type*}
    [MeasurableSpace V₁] [Countable V₁] [MeasurableSingletonClass V₁]
    [MeasurableSpace V₂] [Countable V₂] [MeasurableSingletonClass V₂]
    {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {G₂ : SimpleGraph V₂} [G₂.LocallyFinite]
    (hdeg₁ : ∀ v, 0 < G₁.degree v) (hdeg₂ : ∀ v, 0 < G₂.degree v)
    {Δ₁ Δ₂ : ℕ} (hΔ₁ : G₁.HasBoundedDegree Δ₁) (hΔ₂ : G₂.HasBoundedDegree Δ₂)
    {φ : V₁ → V₂} (hφ : G₁.IsQuasiIsometry G₂ φ)
    {c γ M₁ M₂ : ℝ} (hc : 0 < c) (hγ : 0 ≤ γ) (hM₁ : 1 ≤ M₁) (hM₂ : 0 < M₂)
    (hnash₁ : ∀ f : V₁ →₀ ℝ, f ≠ 0 →
      weightedL2NormSq G₁.degWeight f ≤ M₁ * (weightedL1Norm G₁.degWeight f) ^ 2 →
      c * ((weightedL2NormSq G₁.degWeight f) ^ 2 / (weightedL1Norm G₁.degWeight f) ^ 2) *
          (Real.log (2 + M₁ * (weightedL1Norm G₁.degWeight f) ^ 2 /
            weightedL2NormSq G₁.degWeight f)) ^ γ ≤
        (G₁.srwKernel hdeg₁).weightedDirichletEnergy G₁.degWeight f) :
    ∃ c' > 0, ∀ f : V₂ →₀ ℝ, f ≠ 0 →
      weightedL2NormSq G₂.degWeight f ≤ M₂ * (weightedL1Norm G₂.degWeight f) ^ 2 →
      c' * ((weightedL2NormSq G₂.degWeight f) ^ 2 / (weightedL1Norm G₂.degWeight f) ^ 2) *
          (Real.log (2 + M₂ * (weightedL1Norm G₂.degWeight f) ^ 2 /
            weightedL2NormSq G₂.degWeight f)) ^ γ ≤
        (G₂.srwKernel hdeg₂).weightedDirichletEnergy G₂.degWeight f := by
  obtain ⟨c₁, C₁, c₂, C₂, C_E, hc₁, hC₁, hc₂, hC₂, hCE, hpull⟩ :=
    exists_kanai_pullback_comparison hdeg₁ hdeg₂ hΔ₁ hΔ₂ hφ
  have hM₁_pos : 0 < M₁ := by linarith
  let α : ℝ := M₁ * c₁ ^ 2 / (3 * C₂ * M₂)
  obtain ⟨κ, hκ, hlog_cmp⟩ := exists_log_linear_lower (α := α) (by positivity)
  refine ⟨c * (c₂ ^ 2 / C₁ ^ 2) * κ ^ γ / C_E, by positivity, fun f hf hle₂ ↦ ?_⟩
  let g : V₂ →₀ ℝ := f.mapRange abs abs_zero
  obtain ⟨gbar, hL1_lo, hL1_hi, hL2_lo, hL2_hi, hE_le⟩ := hpull g (fun y ↦ abs_nonneg (f y))
  rw [weightedL1Norm_abs] at hL1_lo hL1_hi; rw [weightedL2NormSq_abs] at hL2_lo hL2_hi
  set L1f := weightedL1Norm G₂.degWeight f; set L2f := weightedL2NormSq G₂.degWeight f
  set L1b := weightedL1Norm G₁.degWeight gbar; set L2b := weightedL2NormSq G₁.degWeight gbar
  have hL1f : 0 < L1f := weightedL1Norm_pos (G₂.degWeight_pos (hdeg := hdeg₂)) hf
  have hL2f : 0 < L2f := weightedL2NormSq_pos (G₂.degWeight_pos (hdeg := hdeg₂)) hf
  have hgbar_ne : gbar ≠ 0 := fun h0 ↦ by
    have : L2b = 0 := by simp [L2b, h0]
    linarith [mul_pos hc₂ hL2f]
  have hL1b : 0 < L1b := weightedL1Norm_pos (G₁.degWeight_pos (hdeg := hdeg₁)) hgbar_ne
  have hL2b : 0 < L2b := weightedL2NormSq_pos (G₁.degWeight_pos (hdeg := hdeg₁)) hgbar_ne
  have hle₁ : L2b ≤ M₁ * L1b ^ 2 := by
    have h1 := weightedL2NormSq_le_mul_sq_weightedL1Norm zero_lt_one
      (G₁.one_le_degWeight (hdeg := hdeg₁)) gbar
    rw [div_one] at h1; exact h1.trans (mul_le_mul_of_nonneg_right hM₁ (sq_nonneg _))
  have hratio : (c₂ ^ 2 / C₁ ^ 2) * (L2f ^ 2 / L1f ^ 2) ≤ L2b ^ 2 / L1b ^ 2 := by
    rw [show (c₂ ^ 2 / C₁ ^ 2) * (L2f ^ 2 / L1f ^ 2) = (c₂ * L2f) ^ 2 / (C₁ * L1f) ^ 2 by ring]
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hL2_lo 2)
      (sq_pos_of_pos hL1b) (pow_le_pow_left₀ hL1b.le hL1_hi 2)
  let y : ℝ := 2 + M₂ * L1f ^ 2 / L2f
  have hy3 : 3 ≤ y := by dsimp [y]; linarith [(one_le_div hL2f).mpr hle₂]
  have harg : 2 + α * y ≤ 2 + M₁ * L1b ^ 2 / L2b := by
    have hdiv : (c₁ ^ 2 / C₂) * (L1f ^ 2 / L2f) ≤ L1b ^ 2 / L2b := by
      rw [show (c₁ ^ 2 / C₂) * (L1f ^ 2 / L2f) = (c₁ * L1f) ^ 2 / (C₂ * L2f) by ring]
      exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hL1_lo 2) hL2b hL2_hi
    have hy_le : y ≤ 3 * M₂ * L1f ^ 2 / L2f := by
      have h1 := (one_le_div hL2f).mpr hle₂
      have h2 : 3 * M₂ * L1f ^ 2 / L2f = 3 * (M₂ * L1f ^ 2 / L2f) := by ring
      dsimp [y]; linarith
    have hαy : α * y ≤ M₁ * ((c₁ ^ 2 / C₂) * (L1f ^ 2 / L2f)) :=
      (mul_le_mul_of_nonneg_left hy_le (by positivity)).trans_eq
        (by dsimp [α]; field_simp [hC₂.ne', hM₂.ne', hL2f.ne'])
    have hmul : M₁ * ((c₁ ^ 2 / C₂) * (L1f ^ 2 / L2f)) ≤ M₁ * L1b ^ 2 / L2b :=
      (mul_le_mul_of_nonneg_left hdiv hM₁_pos.le).trans_eq (mul_div_assoc ..).symm
    linarith
  have hlog_y_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hlog_pow : κ ^ γ * (Real.log y) ^ γ ≤ (Real.log (2 + M₁ * L1b ^ 2 / L2b)) ^ γ := by
    rw [← Real.mul_rpow hκ.le hlog_y_pos.le]
    exact Real.rpow_le_rpow (by positivity)
      ((hlog_cmp y (by linarith)).trans (Real.log_le_log (by positivity) harg)) hγ
  calc c * (c₂ ^ 2 / C₁ ^ 2) * κ ^ γ / C_E * (L2f ^ 2 / L1f ^ 2) * (Real.log y) ^ γ
      = (1 / C_E) * (c * ((c₂ ^ 2 / C₁ ^ 2) * (L2f ^ 2 / L1f ^ 2)) *
          (κ ^ γ * (Real.log y) ^ γ)) := by ring
    _ ≤ (1 / C_E) * (G₁.srwKernel hdeg₁).weightedDirichletEnergy G₁.degWeight gbar :=
        mul_le_mul_of_nonneg_left ((mul_le_mul (mul_le_mul_of_nonneg_left hratio hc.le)
          hlog_pow (by positivity) (by positivity)).trans (hnash₁ gbar hgbar_ne hle₁))
          (by positivity)
    _ ≤ (1 / C_E) * (C_E * (G₂.srwKernel hdeg₂).weightedDirichletEnergy G₂.degWeight g) :=
        mul_le_mul_of_nonneg_left hE_le (by positivity)
    _ = (G₂.srwKernel hdeg₂).weightedDirichletEnergy G₂.degWeight g := by field_simp [hCE.ne']
    _ ≤ (G₂.srwKernel hdeg₂).weightedDirichletEnergy G₂.degWeight f :=
        weightedDirichletEnergy_abs_le G₂.degWeight_nonneg
          (G₂.degWeight_mul_transProb_srwKernel_reversible hdeg₂) f

/-- **Rough-isometry stability of polynomial discrete Nash inequalities**: if $G_1$ satisfies a
$D$-dimensional polynomial Nash inequality ($D > 0$) and $\varphi : V_1 \to V_2$ is a
quasi-isometry between bounded-degree graphs with positive degrees, then $G_2$ satisfies the
$D$-dimensional polynomial Nash inequality. -/
theorem polyNash_of_isQuasiIsometry {V₁ V₂ : Type*}
    [MeasurableSpace V₁] [Countable V₁] [MeasurableSingletonClass V₁]
    [MeasurableSpace V₂] [Countable V₂] [MeasurableSingletonClass V₂]
    {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {G₂ : SimpleGraph V₂} [G₂.LocallyFinite]
    (hdeg₁ : ∀ v, 0 < G₁.degree v) (hdeg₂ : ∀ v, 0 < G₂.degree v)
    {Δ₁ Δ₂ : ℕ} (hΔ₁ : G₁.HasBoundedDegree Δ₁) (hΔ₂ : G₂.HasBoundedDegree Δ₂)
    {φ : V₁ → V₂} (hφ : G₁.IsQuasiIsometry G₂ φ)
    {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hnash₁ : ∀ f : V₁ →₀ ℝ, f ≠ 0 →
      c * (weightedL2NormSq G₁.degWeight f) ^ (1 + 2 / D) /
          (weightedL1Norm G₁.degWeight f) ^ (4 / D) ≤
        (G₁.srwKernel hdeg₁).weightedDirichletEnergy G₁.degWeight f) :
    ∃ c' > 0, ∀ f : V₂ →₀ ℝ, f ≠ 0 →
      c' * (weightedL2NormSq G₂.degWeight f) ^ (1 + 2 / D) /
          (weightedL1Norm G₂.degWeight f) ^ (4 / D) ≤
        (G₂.srwKernel hdeg₂).weightedDirichletEnergy G₂.degWeight f := by
  obtain ⟨_, C₁, c₂, _, C_E, _, hC₁, hc₂, _, hCE, hpull⟩ :=
    exists_kanai_pullback_comparison hdeg₁ hdeg₂ hΔ₁ hΔ₂ hφ
  refine ⟨c * c₂ ^ (1 + 2 / D) / (C_E * C₁ ^ (4 / D)), by positivity, fun f hf ↦ ?_⟩
  let g : V₂ →₀ ℝ := f.mapRange abs abs_zero
  obtain ⟨gbar, _, hL1_hi, hL2_lo, _, hE_le⟩ := hpull g (fun y ↦ abs_nonneg (f y))
  rw [weightedL1Norm_abs] at hL1_hi; rw [weightedL2NormSq_abs] at hL2_lo
  set L1f := weightedL1Norm G₂.degWeight f; set L2f := weightedL2NormSq G₂.degWeight f
  set L1b := weightedL1Norm G₁.degWeight gbar; set L2b := weightedL2NormSq G₁.degWeight gbar
  have hL1f : 0 < L1f := weightedL1Norm_pos (G₂.degWeight_pos (hdeg := hdeg₂)) hf
  have hL2f : 0 < L2f := weightedL2NormSq_pos (G₂.degWeight_pos (hdeg := hdeg₂)) hf
  have hgbar_ne : gbar ≠ 0 := fun h0 ↦ by
    have : L2b = 0 := by simp [L2b, h0]
    linarith [mul_pos hc₂ hL2f]
  have hL1b : 0 < L1b := weightedL1Norm_pos (G₁.degWeight_pos (hdeg := hdeg₁)) hgbar_ne
  have hdiv : (c₂ ^ (1 + 2 / D) / C₁ ^ (4 / D)) * (L2f ^ (1 + 2 / D) / L1f ^ (4 / D)) ≤
      L2b ^ (1 + 2 / D) / L1b ^ (4 / D) := by
    rw [show (c₂ ^ (1 + 2 / D) / C₁ ^ (4 / D)) * (L2f ^ (1 + 2 / D) / L1f ^ (4 / D)) =
      (c₂ * L2f) ^ (1 + 2 / D) / (C₁ * L1f) ^ (4 / D) by
      rw [Real.mul_rpow hc₂.le hL2f.le, Real.mul_rpow hC₁.le hL1f.le]; ring]
    exact div_le_div₀ (Real.rpow_nonneg (weightedL2NormSq_nonneg G₁.degWeight_nonneg gbar) _)
      (Real.rpow_le_rpow (by positivity) hL2_lo (by positivity))
      (Real.rpow_pos_of_pos hL1b _) (Real.rpow_le_rpow hL1b.le hL1_hi (by positivity))
  have h1 := hnash₁ gbar hgbar_ne; rw [mul_div_assoc] at h1
  calc c * c₂ ^ (1 + 2 / D) / (C_E * C₁ ^ (4 / D)) * L2f ^ (1 + 2 / D) / L1f ^ (4 / D)
      = (1 / C_E) * (c * ((c₂ ^ (1 + 2 / D) / C₁ ^ (4 / D)) *
          (L2f ^ (1 + 2 / D) / L1f ^ (4 / D)))) := by ring
    _ ≤ (1 / C_E) * (G₁.srwKernel hdeg₁).weightedDirichletEnergy G₁.degWeight gbar :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hdiv hc.le).trans h1) (by positivity)
    _ ≤ (1 / C_E) * (C_E * (G₂.srwKernel hdeg₂).weightedDirichletEnergy G₂.degWeight g) :=
        mul_le_mul_of_nonneg_left hE_le (by positivity)
    _ = (G₂.srwKernel hdeg₂).weightedDirichletEnergy G₂.degWeight g := by field_simp [hCE.ne']
    _ ≤ (G₂.srwKernel hdeg₂).weightedDirichletEnergy G₂.degWeight f :=
        weightedDirichletEnergy_abs_le G₂.degWeight_nonneg
          (G₂.degWeight_mul_transProb_srwKernel_reversible hdeg₂) f

/-- **Rough-isometry stability of logarithmic diagonal heat-kernel decay**: for bounded-degree
graphs with positive degrees linked by a quasi-isometry $\varphi : V_1 \to V_2$, uniform decay
$p_n^{(G_1)}(x, x) \le C_0 / (n\,(\log(n + 1))^\gamma)$ ($\gamma \ge 0$) transfers to $G_2$. -/
theorem srwKernel_logDiag_of_isQuasiIsometry {V₁ V₂ : Type*}
    [MeasurableSpace V₁] [Countable V₁] [MeasurableSingletonClass V₁]
    [MeasurableSpace V₂] [Countable V₂] [MeasurableSingletonClass V₂]
    {G₁ : SimpleGraph V₁} [G₁.LocallyFinite] {G₂ : SimpleGraph V₂} [G₂.LocallyFinite]
    (hdeg₁ : ∀ v, 0 < G₁.degree v) (hdeg₂ : ∀ v, 0 < G₂.degree v)
    {Δ₁ Δ₂ : ℕ} (hΔ₁ : G₁.HasBoundedDegree Δ₁) (hΔ₂ : G₂.HasBoundedDegree Δ₂)
    {φ : V₁ → V₂} (hφ : G₁.IsQuasiIsometry G₂ φ)
    {C₀ γ : ℝ} (hC₀ : 0 < C₀) (hγ : 0 ≤ γ)
    (hdiag₁ : ∀ x : V₁, ∀ n : ℕ, 1 ≤ n →
      (G₁.srwKernel hdeg₁).transProbPow n x x ≤ C₀ / ((n : ℝ) * (Real.log ((n : ℝ) + 1)) ^ γ)) :
    ∃ C₀' > 0, ∀ y : V₂, ∀ n : ℕ, 1 ≤ n →
      (G₂.srwKernel hdeg₂).transProbPow n y y ≤ C₀' / ((n : ℝ) * (Real.log ((n : ℝ) + 1)) ^ γ) := by
  obtain ⟨c₁, hc₁, hnash₁⟩ := logNash_of_transProbPow_diag_le
    (G₁.degWeight_pos (hdeg := hdeg₁)) (G₁.degWeight_mul_transProb_srwKernel_reversible hdeg₁)
    hC₀ hγ zero_lt_one fun x n hn ↦
      (div_le_self (transProbPow_nonneg ..) (G₁.one_le_degWeight (hdeg := hdeg₁) x)).trans
        (hdiag₁ x n hn)
  obtain ⟨c₂, hc₂, hnash₂⟩ := logNash_of_isQuasiIsometry hdeg₁ hdeg₂ hΔ₁ hΔ₂ hφ
    hc₁ hγ le_rfl zero_lt_one hnash₁
  obtain ⟨C₂, hC₂, hdiag₂⟩ := transProbPow_diag_le_of_logNash hc₂ hγ zero_lt_one
    (fun y ↦ by simpa using G₂.one_le_degWeight (hdeg := hdeg₂) y)
    (G₂.degWeight_mul_transProb_srwKernel_reversible hdeg₂) hnash₂
  refine ⟨((Δ₂ : ℝ) + 1) * C₂, by positivity, fun y n hn ↦ ?_⟩
  have hdy : G₂.degWeight y ≤ (Δ₂ : ℝ) + 1 :=
    (G₂.degWeight_le_of_hasBoundedDegree hΔ₂ y).trans (by linarith)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog : 0 ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_nonneg (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn])
  exact (((div_le_iff₀ (G₂.degWeight_pos (hdeg := hdeg₂) y)).mp (hdiag₂ y n hn)).trans
    (mul_le_mul_of_nonneg_left hdy (by positivity))).trans_eq (by ring)

end RoughIsometryStability

/-! ### 4. Part 2: Radial tent-function obstruction for low volume growth ($0 < D \le 2$) -/

section TentObstruction

private lemma radial_tent_estimates {V : Type*}
    [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V]
    {G : SimpleGraph V} [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v)
    {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (x₀ : V) (k : ℕ) (hk : 1 ≤ k) :
    let R := 2 * k
    ∃ f : V →₀ ℝ, f ≠ 0 ∧
      (1 / 2 : ℝ) * ((G.vertexMetricBall k x₀).ncard : ℝ) ≤ weightedL1Norm G.degWeight f ∧
      weightedL1Norm G.degWeight f ≤ ((Δ : ℝ) + 1) * ((G.vertexMetricBall R x₀).ncard : ℝ) ∧
      (1 / 4 : ℝ) * ((G.vertexMetricBall k x₀).ncard : ℝ) ≤ weightedL2NormSq G.degWeight f ∧
      weightedL2NormSq G.degWeight f ≤ ((Δ : ℝ) + 1) * ((G.vertexMetricBall R x₀).ncard : ℝ) ∧
      (G.srwKernel hdeg).weightedDirichletEnergy G.degWeight f ≤
        ((Δ : ℝ) + 1) / (2 * (R : ℝ) ^ 2) * ((G.vertexMetricBall R x₀).ncard : ℝ) := by
  classical
  intro R
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  let B_R : Finset V := (hΔ.finite_vertexMetricBall R x₀).toFinset
  let B_k : Finset V := (hΔ.finite_vertexMetricBall k x₀).toFinset
  have hBk_sub : B_k ⊆ B_R := fun y hy ↦ by
    rw [(hΔ.finite_vertexMetricBall R x₀).mem_toFinset, mem_vertexMetricBall]
    exact ((hΔ.finite_vertexMetricBall k x₀).mem_toFinset.mp hy).trans (Nat.cast_le.mpr (by omega))
  let d : V → ℕ := fun y ↦ (min (G.edist y x₀) (R : ℕ∞)).toNat
  have hd_cast : ∀ y, (d y : ℕ∞) = min (G.edist y x₀) (R : ℕ∞) := fun y ↦
    ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top R) (min_le_right _ _))
  have hd_le : ∀ y, d y ≤ R := fun y ↦ by
    rw [← ENat.natCast_le_natCast]; exact (hd_cast y).le.trans (min_le_right _ _)
  let val : V → ℝ := fun y ↦ 1 - (d y : ℝ) / (R : ℝ)
  have hval_Icc : ∀ y, 0 ≤ val y ∧ val y ≤ 1 := fun y ↦
    ⟨by linarith [(div_le_one hR_pos).mpr (show (d y : ℝ) ≤ R by exact_mod_cast hd_le y)],
      by linarith [div_nonneg (Nat.cast_nonneg (d y)) hR_pos.le]⟩
  have hval_zero : ∀ y ∉ B_R, val y = 0 := fun y hy ↦ by
    dsimp [B_R] at hy
    rw [(hΔ.finite_vertexMetricBall R x₀).mem_toFinset, mem_vertexMetricBall, not_le] at hy
    have hdR : d y = R := by rw [← ENat.natCast_inj, hd_cast]; exact min_eq_right hy.le
    simp [val, hdR, hR_pos.ne']
  have hval_half : ∀ y ∈ B_k, (1 / 2 : ℝ) ≤ val y := fun y hy ↦ by
    have hdk : G.edist y x₀ ≤ (k : ℕ) := (hΔ.finite_vertexMetricBall k x₀).mem_toFinset.mp hy
    have hdy_k : (d y : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast ENat.natCast_le_natCast.mp ((hd_cast y).le.trans ((min_le_left _ _).trans hdk))
    have hdiv : (d y : ℝ) / (R : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hR_pos (by norm_num : (0 : ℝ) < 2),
        show (R : ℝ) = 2 * (k : ℝ) by dsimp [R]; push_cast; ring]; linarith
    dsimp [val]; linarith
  let f : V →₀ ℝ := Finsupp.ofSupportFinite val
    (B_R.finite_toSet.subset fun y hy ↦ by by_contra hny; exact hy (hval_zero y hny))
  have hsupp : f.support ⊆ B_R := fun y hy ↦ by
    by_contra hny; exact Finsupp.mem_support_iff.mp hy (hval_zero y hny)
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have := DFunLike.congr_fun h0 x₀
    have hx0 : f x₀ = 1 := by change val x₀ = 1; simp [val, d]
    rw [hx0] at this; norm_num at this
  have hcard_k : (B_k.card : ℝ) = ((G.vertexMetricBall k x₀).ncard : ℝ) := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hcard_R : (B_R.card : ℝ) = ((G.vertexMetricBall R x₀).ncard : ℝ) := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  obtain ⟨⟨hL1_lo0, hL1_hi0⟩, ⟨hL2_lo0, hL2_hi0⟩⟩ :=
    unweighted_l1_l2_degWeight hdeg hΔ (fun y ↦ (hval_Icc y).1) hsupp
  have hL1_lo : (1 / 2 : ℝ) * (B_k.card : ℝ) ≤ weightedL1Norm G.degWeight f :=
    ((le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])).trans
      ((Finset.sum_le_sum hval_half).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hBk_sub fun y _ _ ↦ (hval_Icc y).1))).trans hL1_lo0
  have hL2_lo : (1 / 4 : ℝ) * (B_k.card : ℝ) ≤ weightedL2NormSq G.degWeight f :=
    ((le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])).trans
      ((Finset.sum_le_sum fun y hy ↦ show (1 / 4 : ℝ) ≤ (val y) ^ 2 by
          nlinarith [hval_half y hy]).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hBk_sub fun _ _ _ ↦ sq_nonneg _))).trans hL2_lo0
  have hL1_hi : weightedL1Norm G.degWeight f ≤ ((Δ : ℝ) + 1) * (B_R.card : ℝ) :=
    hL1_hi0.trans (mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum fun y _ ↦ (hval_Icc y).2).trans (by simp)) (by positivity))
  have hL2_hi : weightedL2NormSq G.degWeight f ≤ ((Δ : ℝ) + 1) * (B_R.card : ℝ) :=
    hL2_hi0.trans (mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum fun y _ ↦ show (val y) ^ 2 ≤ 1 by
        nlinarith [(hval_Icc y).1, (hval_Icc y).2]).trans (by simp)) (by positivity))
  have hlip : ∀ u v, G.Adj u v → (f u - f v) ^ 2 ≤ (1 / (R : ℝ)) ^ 2 := fun u v huv ↦ by
    have hd_step : ∀ a b, G.Adj a b → (d a : ℝ) ≤ (d b : ℝ) + 1 := fun a b hab ↦ by
      exact_mod_cast ENat.natCast_le_natCast.mp (by
        rw [hd_cast, Nat.cast_add, Nat.cast_one, hd_cast]
        rcases le_total (G.edist b x₀) (R : ℕ∞) with hb | hb
        · rw [min_eq_left hb]
          exact (min_le_left _ _).trans ((G.edist_triangle.trans
            (add_le_add (G.edist_eq_one_iff_adj.mpr hab).le le_rfl)).trans_eq (add_comm _ _))
        · rw [min_eq_right hb]; exact (min_le_right _ _).trans le_self_add)
    change (val u - val v) ^ 2 ≤ _; rw [← sq_abs (val u - val v)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [show val u - val v = ((d v : ℝ) - (d u : ℝ)) / (R : ℝ) by dsimp [val]; ring,
      abs_div, abs_of_pos hR_pos]
    exact div_le_div_of_nonneg_right
      (abs_le.mpr ⟨by linarith [hd_step u v huv], by linarith [hd_step v u huv.symm]⟩) hR_pos.le
  have hE_hi : (G.srwKernel hdeg).weightedDirichletEnergy G.degWeight f ≤
      ((Δ : ℝ) + 1) / (2 * (R : ℝ) ^ 2) * (B_R.card : ℝ) := by
    have hsupp_lt : ∀ x ∈ f.support, ∀ y, G.Adj x y → y ∈ B_R := fun x hx y hxy ↦ by
      have hne : d x ≠ R := fun hdx ↦
        Finsupp.mem_support_iff.mp hx (by change val x = 0; simp [val, hdx, hR_pos.ne'])
      have hlt : min (G.edist x x₀) (R : ℕ∞) < (R : ℕ∞) :=
        hd_cast x ▸ ENat.natCast_lt_natCast.mpr (lt_of_le_of_ne (hd_le x) hne)
      have hdx_lt : G.edist x x₀ < (R : ℕ∞) := by
        by_contra hge; rw [not_lt] at hge; rw [min_eq_right hge] at hlt; exact lt_irrefl _ hlt
      lift G.edist x x₀ to ℕ using ne_top_of_lt hdx_lt with dx hdx'
      rw [(hΔ.finite_vertexMetricBall R x₀).mem_toFinset, mem_vertexMetricBall]
      calc G.edist y x₀ ≤ G.edist y x + G.edist x x₀ := G.edist_triangle
        _ = 1 + (dx : ℕ∞) := by rw [G.edist_eq_one_iff_adj.mpr hxy.symm, ← hdx']
        _ ≤ (R : ℕ) := by
            have : dx < R := ENat.natCast_lt_natCast.mp hdx_lt
            exact_mod_cast (show 1 + dx ≤ R by omega)
    rw [G.weightedDirichletEnergy_srwKernel_eq_half_sum hdeg hsupp hsupp_lt]
    have hsum : ∑ x ∈ B_R, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 ≤
        ((Δ : ℝ) + 1) * (1 / (R : ℝ)) ^ 2 * (B_R.card : ℝ) := by
      refine (Finset.sum_le_sum fun x _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm, mul_assoc])
      refine (Finset.sum_le_sum fun y hy ↦ hlip x y ((G.mem_neighborFinset x y).mp hy)).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
      exact mul_le_mul_of_nonneg_right
        ((G.degWeight_le_of_hasBoundedDegree hΔ x).trans (by linarith)) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq (by field_simp [hR_pos.ne'])
  rw [hcard_k] at hL1_lo hL2_lo; rw [hcard_R] at hL1_hi hL2_hi hE_hi
  exact ⟨f, hf_ne, hL1_lo, hL1_hi, hL2_lo, hL2_hi, hE_hi⟩

/-- **Radial tent-function obstruction to logarithmic Nash in dimension $0 < D \le 2$**: if a
bounded-degree graph $G$ with positive degrees satisfies $c_1 r^D \le |B_G(r, x_0)| \le c_2 r^D$
($0 < D \le 2$) for all $r \ge 1$, then $G$ satisfies no logarithmic discrete Nash inequality with
exponent $\gamma > 0$. -/
theorem not_logNash_of_ball_growth_le_sq {V : Type*}
    [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V]
    {G : SimpleGraph V} [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v)
    {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (x₀ : V)
    {D c₁ c₂ : ℝ} (hD0 : 0 < D) (hD2 : D ≤ 2) (hc₁ : 0 < c₁)
    (hvol : ∀ r : ℕ, 1 ≤ r →
      c₁ * (r : ℝ) ^ D ≤ ((G.vertexMetricBall r x₀).ncard : ℝ) ∧
        ((G.vertexMetricBall r x₀).ncard : ℝ) ≤ c₂ * (r : ℝ) ^ D)
    {c γ M : ℝ} (hc : 0 < c) (hγ : 0 < γ) (hM : 0 < M) :
    ¬ (∀ f : V →₀ ℝ, f ≠ 0 →
      weightedL2NormSq G.degWeight f ≤ M * (weightedL1Norm G.degWeight f) ^ 2 →
      c * ((weightedL2NormSq G.degWeight f) ^ 2 / (weightedL1Norm G.degWeight f) ^ 2) *
          (Real.log (2 + M * (weightedL1Norm G.degWeight f) ^ 2 /
            weightedL2NormSq G.degWeight f)) ^ γ ≤
        (G.srwKernel hdeg).weightedDirichletEnergy G.degWeight f) := by
  intro hnash
  have hc₂ : 0 < c₂ := by
    have h1 := (hvol 1 le_rfl).1.trans (hvol 1 le_rfl).2
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at h1; exact hc₁.trans_le h1
  let A : ℝ := ((Δ : ℝ) + 1) * c₂
  let c_low : ℝ := (c₁ / (4 * 2 ^ D * A)) ^ 2
  let c_vol : ℝ := c₁ ^ 2 / (4 * 4 ^ D * A)
  have hA : 0 < A := by positivity
  have hclow : 0 < c_low := by positivity
  have hcvol : 0 < c_vol := by positivity
  let T : ℝ := (A / (c * c_low) + 1) ^ (1 / γ)
  have hT_pos : 0 < T := by positivity
  let K_big : ℝ := max (Real.exp T / (M * c_vol)) (1 / (M * c_vol)) + 1
  have hK_pos : 0 < K_big := by positivity
  let k : ℕ := max 1 ⌈K_big ^ (1 / D)⌉₊
  have hk1 : 1 ≤ k := le_max_left _ _
  let R : ℕ := 2 * k
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  have hRD_pos : (0 : ℝ) < (R : ℝ) ^ D := Real.rpow_pos_of_pos (by linarith) D
  have hKD : K_big ≤ (R : ℝ) ^ D := by
    have h1 : K_big ^ (1 / D) ≤ (R : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans (show k ≤ R by omega))
    have h2 := Real.rpow_le_rpow (by positivity) h1 hD0.le
    rwa [← Real.rpow_mul hK_pos.le, one_div_mul_cancel hD0.ne', Real.rpow_one] at h2
  obtain ⟨f, hf_ne, hL1_lo, hL1_hi, hL2_lo, hL2_hi, hE_hi⟩ :=
    radial_tent_estimates hdeg hΔ x₀ k hk1
  set L1 := weightedL1Norm G.degWeight f; set L2 := weightedL2NormSq G.degWeight f
  have hL1_pos : 0 < L1 := weightedL1Norm_pos (G.degWeight_pos (hdeg := hdeg)) hf_ne
  have hL2_pos : 0 < L2 := weightedL2NormSq_pos (G.degWeight_pos (hdeg := hdeg)) hf_ne
  have hR_pow_k : (R : ℝ) ^ D = 2 ^ D * (k : ℝ) ^ D := by
    rw [show (R : ℝ) = 2 * (k : ℝ) by dsimp [R]; push_cast; ring,
      Real.mul_rpow (by norm_num) (Nat.cast_nonneg k)]
  have hL1_hi' : L1 ≤ A * (R : ℝ) ^ D :=
    (hL1_hi.trans (mul_le_mul_of_nonneg_left (hvol R (by omega)).2 (by positivity))).trans_eq
      (by dsimp [A]; ring)
  have hL2_hi' : L2 ≤ A * (R : ℝ) ^ D :=
    (hL2_hi.trans (mul_le_mul_of_nonneg_left (hvol R (by omega)).2 (by positivity))).trans_eq
      (by dsimp [A]; ring)
  have hL1_lo' : (c₁ / (2 * 2 ^ D)) * (R : ℝ) ^ D ≤ L1 :=
    ((le_of_eq (by rw [hR_pow_k]; field_simp [(by positivity : (2 : ℝ) ^ D ≠ 0)])).trans
      (mul_le_mul_of_nonneg_left (hvol k hk1).1 (by norm_num))).trans hL1_lo
  have hL2_lo' : (c₁ / (4 * 2 ^ D)) * (R : ℝ) ^ D ≤ L2 :=
    ((le_of_eq (by rw [hR_pow_k]; field_simp [(by positivity : (2 : ℝ) ^ D ≠ 0)])).trans
      (mul_le_mul_of_nonneg_left (hvol k hk1).1 (by norm_num))).trans hL2_lo
  have hE_hi' : (G.srwKernel hdeg).weightedDirichletEnergy G.degWeight f ≤ A := by
    have hRD_le : (R : ℝ) ^ D ≤ (R : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hR1 hD2
    calc (G.srwKernel hdeg).weightedDirichletEnergy G.degWeight f
        ≤ ((Δ : ℝ) + 1) / (2 * (R : ℝ) ^ 2) * (c₂ * (R : ℝ) ^ 2) :=
          (hE_hi.trans (mul_le_mul_of_nonneg_left (hvol R (by omega)).2 (by positivity))).trans
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRD_le hc₂.le) (by positivity))
      _ = A / 2 := by dsimp [A]; field_simp [(by positivity : (R : ℝ) ≠ 0)]
      _ ≤ A := by linarith
  have hvol_ratio : c_vol * (R : ℝ) ^ D ≤ L1 ^ 2 / L2 := by
    have h4D : ((2 : ℝ) ^ D) ^ 2 = (4 : ℝ) ^ D := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ D), ← Real.rpow_mul (by norm_num),
        mul_comm D, Real.rpow_mul (by norm_num)]; norm_num
    have h22 : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [show c_vol * (R : ℝ) ^ D = ((c₁ / (2 * 2 ^ D)) * (R : ℝ) ^ D) ^ 2 / (A * (R : ℝ) ^ D) by
      dsimp [c_vol]; rw [mul_pow, div_pow, mul_pow, h4D, h22]
      field_simp [hA.ne', hRD_pos.ne', (by positivity : (4 : ℝ) ^ D ≠ 0)]]
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (by positivity) hL1_lo' 2) hL2_pos hL2_hi'
  have hleM : L2 ≤ M * L1 ^ 2 := by
    have h1 : 1 ≤ M * (c_vol * (R : ℝ) ^ D) := by
      have h0 := mul_le_mul_of_nonneg_left
        (((le_max_right _ _).trans (by linarith : _ ≤ K_big)).trans hKD)
        (show 0 ≤ M * c_vol by positivity)
      rw [mul_one_div_cancel (by positivity), mul_assoc] at h0; exact h0
    have h2 : 1 ≤ M * L1 ^ 2 / L2 :=
      (h1.trans (mul_le_mul_of_nonneg_left hvol_ratio hM.le)).trans_eq (mul_div_assoc ..).symm
    exact (one_le_div hL2_pos).mp h2
  have hlow_ratio : c_low ≤ L2 ^ 2 / L1 ^ 2 := by
    rw [show c_low = ((c₁ / (4 * 2 ^ D)) * (R : ℝ) ^ D) ^ 2 / (A * (R : ℝ) ^ D) ^ 2 by
      dsimp [c_low]; rw [mul_pow, mul_pow]
      field_simp [hA.ne', hRD_pos.ne', (by positivity : (2 : ℝ) ^ D ≠ 0)]]
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (by positivity) hL2_lo' 2)
      (sq_pos_of_pos hL1_pos) (pow_le_pow_left₀ hL1_pos.le hL1_hi' 2)
  have hexp_le : Real.exp T ≤ 2 + M * L1 ^ 2 / L2 := by
    have h0 := mul_le_mul_of_nonneg_left
      (((le_max_left _ _).trans (by linarith : _ ≤ K_big)).trans hKD)
      (show 0 ≤ M * c_vol by positivity)
    rw [mul_div_cancel₀ _ (by positivity), mul_assoc] at h0
    have h1 : M * (c_vol * (R : ℝ) ^ D) ≤ M * L1 ^ 2 / L2 :=
      (mul_le_mul_of_nonneg_left hvol_ratio hM.le).trans_eq (mul_div_assoc ..).symm
    linarith
  have hpow_ge : A / (c * c_low) + 1 ≤ (Real.log (2 + M * L1 ^ 2 / L2)) ^ γ := by
    have hlog_ge : T ≤ Real.log (2 + M * L1 ^ 2 / L2) := by
      rw [← Real.log_exp T]; exact Real.log_le_log (Real.exp_pos T) hexp_le
    have h1 := Real.rpow_le_rpow hT_pos.le hlog_ge hγ.le
    dsimp [T] at h1
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one] at h1
  have hcontra : A + c * c_low ≤ c * (L2 ^ 2 / L1 ^ 2) * (Real.log (2 + M * L1 ^ 2 / L2)) ^ γ :=
    (le_of_eq (by field_simp [hc.ne', hclow.ne'])).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hlow_ratio hc.le) hpow_ge (by positivity) (by positivity))
  have hcc : 0 < c * c_low := mul_pos hc hclow
  linarith [hnash f hf_ne hleM]

/-- **Low-growth obstruction to logarithmic diagonal heat-kernel decay**: under
$c_1 r^D \le |B_G(r, x_0)| \le c_2 r^D$ with $0 < D \le 2$, the simple random walk cannot satisfy
$p_n(x, x) \le C_0 / (n\,(\log(n + 1))^\gamma)$ for any $C_0 > 0, \gamma > 0$. -/
theorem not_srwKernel_logDiag_of_ball_growth_le_sq {V : Type*}
    [MeasurableSpace V] [Countable V] [MeasurableSingletonClass V]
    {G : SimpleGraph V} [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v)
    {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (x₀ : V)
    {D c₁ c₂ : ℝ} (hD0 : 0 < D) (hD2 : D ≤ 2) (hc₁ : 0 < c₁)
    (hvol : ∀ r : ℕ, 1 ≤ r →
      c₁ * (r : ℝ) ^ D ≤ ((G.vertexMetricBall r x₀).ncard : ℝ) ∧
        ((G.vertexMetricBall r x₀).ncard : ℝ) ≤ c₂ * (r : ℝ) ^ D)
    {C₀ γ : ℝ} (hC₀ : 0 < C₀) (hγ : 0 < γ) :
    ¬ (∀ x : V, ∀ n : ℕ, 1 ≤ n →
      (G.srwKernel hdeg).transProbPow n x x ≤ C₀ / ((n : ℝ) * (Real.log ((n : ℝ) + 1)) ^ γ)) := by
  intro hdiag
  obtain ⟨c, hc, hnash⟩ := logNash_of_transProbPow_diag_le
    (G.degWeight_pos (hdeg := hdeg)) (G.degWeight_mul_transProb_srwKernel_reversible hdeg)
    hC₀ hγ.le zero_lt_one fun x n hn ↦
      (div_le_self (transProbPow_nonneg ..) (G.one_le_degWeight (hdeg := hdeg) x)).trans
        (hdiag x n hn)
  exact not_logNash_of_ball_growth_le_sq hdeg hΔ x₀ hD0 hD2 hc₁ hvol hc hγ zero_lt_one hnash

end TentObstruction

/-! ### 5. Part 3: 3D Cayley Nash and vertex-transitive incompatibility -/

section CubicCayleyAndVertexTransitive

private lemma cayley_shift_sq_sum_le {Γ : Type*} [Group Γ]
    [MeasurableSpace Γ] [Countable Γ] [MeasurableSingletonClass Γ]
    {S : Set Γ} [(SimpleGraph.mulCayley S).LocallyFinite]
    (hdeg : ∀ x : Γ, 0 < (SimpleGraph.mulCayley S).degree x)
    (h : Γ →₀ ℝ) {k : ℕ} {u : Γ} (hu : u ∈ Group.cayleyBall S k) (Ω : Finset Γ) :
    ∑ x ∈ Ω, (h x - h (x * u)) ^ 2 ≤
      2 * (k : ℝ) ^ 2 *
        ((SimpleGraph.mulCayley S).srwKernel hdeg).weightedDirichletEnergy
          (SimpleGraph.mulCayley S).degWeight h := by
  classical
  have hword : ∃ w : ℕ → Γ, w 0 = 1 ∧ w k = u ∧ ∀ i < k, (w i)⁻¹ * w (i + 1) ∈ S := by
    induction k generalizing u with
    | zero =>
      obtain rfl : u = 1 := by simpa [Group.cayleyBall_zero] using hu
      exact ⟨fun _ ↦ 1, rfl, rfl, fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi)⟩
    | succ k ih =>
      rcases (Group.cayleyBall_succ S k ▸ hu) with ⟨a, ha, s, hs, rfl⟩
      obtain ⟨w, hw0, hwk, hws⟩ := ih ha
      refine ⟨fun i ↦ if i ≤ k then w i else a * s, by simp [hw0], by simp, fun i hi ↦ ?_⟩
      by_cases hik : i < k
      · simp only [ite_eq_left hik.le, ite_eq_left (show i + 1 ≤ k from hik)]; exact hws i hik
      · have heq : i = k := by omega
        subst heq; simp only [le_rfl, ↓reduceIte, Nat.not_succ_le_self, hwk]
        simpa [mul_assoc] using hs
  obtain ⟨w, hw0, hwk, hws⟩ := hword
  let G := SimpleGraph.mulCayley S
  let E : ℝ := (G.srwKernel hdeg).weightedDirichletEnergy G.degWeight h
  have hcs : ∑ x ∈ Ω, (h x - h (x * u)) ^ 2 ≤
      (k : ℝ) * ∑ i ∈ Finset.range k, ∑ x ∈ Ω, (h (x * w i) - h (x * w (i + 1))) ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have htele : h x - h (x * u) = ∑ i ∈ Finset.range k, (h (x * w i) - h (x * w (i + 1))) := by
      simpa [hw0, hwk] using (Finset.sum_range_sub' (fun i ↦ h (x * w i)) k).symm
    rw [htele]; simpa [Finset.card_range] using
      sq_sum_le_card_mul_sum_sq (Finset.range k) (fun i ↦ h (x * w i) - h (x * w (i + 1)))
  have hstep : ∀ i ∈ Finset.range k,
      ∑ x ∈ Ω, (h (x * w i) - h (x * w (i + 1))) ^ 2 ≤ 2 * E := fun i hi ↦ by
    let s : Γ := (w i)⁻¹ * w (i + 1)
    have hs_mem : s ∈ S := hws i (Finset.mem_range.mp hi)
    simp_rw [show ∀ x : Γ, x * w (i + 1) = (x * w i) * s from fun x ↦ by dsimp [s]; group]
    let Ω' : Finset Γ := Ω.image (fun x ↦ x * w i)
    rw [← Finset.sum_image (f := fun y ↦ (h y - h (y * s)) ^ 2) (g := fun x ↦ x * w i)
      fun _ _ _ _ hxy ↦ mul_left_injective (w i) hxy]
    by_cases hs1 : s = 1
    · rw [hs1]
      have hE_nn : 0 ≤ E := weightedDirichletEnergy_nonneg G.degWeight_nonneg
        (G.degWeight_mul_transProb_srwKernel_reversible hdeg) h
      simp [hE_nn]
    · have hle_nb : ∑ y ∈ Ω', (h y - h (y * s)) ^ 2 ≤
          ∑ y ∈ Ω', ∑ z ∈ G.neighborFinset y, (h y - h z) ^ 2 :=
        Finset.sum_le_sum fun y _ ↦ Finset.single_le_sum (f := fun z ↦ (h y - h z) ^ 2)
          (fun _ _ ↦ sq_nonneg _) ((G.mem_neighborFinset y (y * s)).mpr
            ((mulCayley_adj S y (y * s)).mpr
              ⟨fun heq ↦ hs1 (by simpa using heq.symm), Or.inl (by simpa using hs_mem)⟩))
      linarith [G.half_sum_neighbor_sq_le_weightedDirichletEnergy_srwKernel hdeg h Ω']
  have hsum_k : ∑ i ∈ Finset.range k, ∑ x ∈ Ω, (h (x * w i) - h (x * w (i + 1))) ^ 2 ≤
      (k : ℝ) * (2 * E) := (Finset.sum_le_sum hstep).trans (by simp [Finset.card_range])
  exact (hcs.trans (mul_le_mul_of_nonneg_left hsum_k (Nat.cast_nonneg k))).trans_eq (by ring)

private lemma cayley_ball_avg_l2_decomp {Γ : Type*} [Group Γ]
    [MeasurableSpace Γ] [Countable Γ] [MeasurableSingletonClass Γ]
    {S : Set Γ} (hS : Group.IsFiniteSymmGenSet S) [(SimpleGraph.mulCayley S).LocallyFinite]
    (hdeg : ∀ x : Γ, 0 < (SimpleGraph.mulCayley S).degree x)
    (h : Γ →₀ ℝ) (hh_nn : ∀ x, 0 ≤ h x) (r : ℕ) :
    let B : Finset Γ := (Group.finite_cayleyBall hS.finite r).toFinset
    ∑ x ∈ h.support, (h x) ^ 2 ≤
      2 * ((∑ x ∈ h.support, h x) ^ 2 / (B.card : ℝ)) +
        4 * (r : ℝ) ^ 2 *
          ((SimpleGraph.mulCayley S).srwKernel hdeg).weightedDirichletEnergy
            (SimpleGraph.mulCayley S).degWeight h := by
  classical
  intro B
  let L1 : ℝ := ∑ x ∈ h.support, h x
  let G := SimpleGraph.mulCayley S
  let Eh : ℝ := (G.srwKernel hdeg).weightedDirichletEnergy G.degWeight h
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, Group.cayleyBall_def,
      ← Group.cayleyGrowth_def]
    exact Nat.cast_pos.mpr (Group.one_le_cayleyGrowth hS.finite hS.one_mem r)
  let Ω : Finset Γ := h.support ∪ h.support.biUnion (fun z ↦ B.image (fun u ↦ z * u⁻¹))
  let gr : Γ → ℝ := fun x ↦ (1 / (B.card : ℝ)) * ∑ u ∈ B, h (x * u)
  have hgr_L1 : ∑ x ∈ Ω, gr x = L1 := by
    dsimp [gr]; rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ u ∈ B, ∑ x ∈ Ω, h (x * u) = L1 := fun u hu ↦ by
      rw [← Finset.sum_image (f := fun y ↦ h y) (g := fun x ↦ x * u)
        fun _ _ _ _ heq ↦ mul_left_injective u heq]
      have hsub : h.support ⊆ Ω.image (fun x ↦ x * u) := fun z hz ↦ Finset.mem_image.mpr
        ⟨z * u⁻¹, Finset.subset_union_right (Finset.mem_biUnion.mpr
          ⟨z, hz, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩), inv_mul_cancel_right z u⟩
      exact (Finset.sum_subset hsub fun y _ hy ↦ Finsupp.notMem_support_iff.mp hy).symm
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, one_div,
      inv_mul_cancel_left₀ hB_pos.ne']
  have hgr_L2 : ∑ x ∈ Ω, (gr x) ^ 2 ≤ L1 ^ 2 / (B.card : ℝ) := by
    have hgr_le : ∀ x, gr x ≤ L1 / (B.card : ℝ) := fun x ↦ by
      dsimp [gr]; rw [one_div_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ hB_pos.le
      rw [← Finset.sum_image (f := fun y ↦ h y) (g := fun u ↦ x * u)
        fun _ _ _ _ heq ↦ mul_right_injective x heq,
        ← Finset.sum_filter_of_ne fun y _ hy ↦ Finsupp.mem_support_iff.mpr hy]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun y hy ↦ (Finset.mem_filter.mp hy).2)
        fun y _ _ ↦ hh_nn y
    have hgr_nn : ∀ x, 0 ≤ gr x := fun x ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ hh_nn _)
    calc ∑ x ∈ Ω, (gr x) ^ 2 ≤ ∑ x ∈ Ω, (L1 / (B.card : ℝ)) * gr x :=
          Finset.sum_le_sum fun x _ ↦ by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hgr_le x) (hgr_nn x)
      _ = L1 ^ 2 / (B.card : ℝ) := by rw [← Finset.mul_sum, hgr_L1]; ring
  have hdiff_L2 : ∑ x ∈ Ω, (h x - gr x) ^ 2 ≤ 2 * (r : ℝ) ^ 2 * Eh := by
    have hpt : ∀ x ∈ Ω, (h x - gr x) ^ 2 ≤ (1 / (B.card : ℝ)) * ∑ u ∈ B, (h x - h (x * u)) ^ 2 :=
      fun x _ ↦ by
        have hrew : h x - gr x = (1 / (B.card : ℝ)) * ∑ u ∈ B, (h x - h (x * u)) := by
          dsimp [gr]; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          field_simp [hB_pos.ne']
        rw [hrew, mul_pow, one_div, inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos hB_pos),
          show (B.card : ℝ) ^ 2 * ((B.card : ℝ)⁻¹ * ∑ u ∈ B, (h x - h (x * u)) ^ 2) =
            (B.card : ℝ) * ∑ u ∈ B, (h x - h (x * u)) ^ 2 by field_simp [hB_pos.ne']]
        exact sq_sum_le_card_mul_sum_sq B (fun u ↦ h x - h (x * u))
    calc ∑ x ∈ Ω, (h x - gr x) ^ 2
        ≤ (1 / (B.card : ℝ)) * ∑ u ∈ B, ∑ x ∈ Ω, (h x - h (x * u)) ^ 2 :=
          (Finset.sum_le_sum hpt).trans_eq (by rw [← Finset.mul_sum, Finset.sum_comm])
      _ ≤ (1 / (B.card : ℝ)) * ∑ _u ∈ B, (2 * (r : ℝ) ^ 2 * Eh) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu ↦
            cayley_shift_sq_sum_le hdeg h
              ((Group.finite_cayleyBall hS.finite r).mem_toFinset.mp hu) Ω) (by positivity)
      _ = 2 * (r : ℝ) ^ 2 * Eh := by
          rw [Finset.sum_const, nsmul_eq_mul, one_div, inv_mul_cancel_left₀ hB_pos.ne']
  have hL2_Ω : ∑ x ∈ h.support, (h x) ^ 2 = ∑ x ∈ Ω, (h x) ^ 2 :=
    Finset.sum_subset Finset.subset_union_left fun x _ hx ↦ by
      simp [Finsupp.notMem_support_iff.mp hx]
  have hsum2 : ∑ x ∈ Ω, (h x) ^ 2 ≤ 2 * ∑ x ∈ Ω, (gr x) ^ 2 + 2 * ∑ x ∈ Ω, (h x - gr x) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ ↦ by nlinarith [sq_nonneg (h x - 2 * gr x)]
  linarith

/-- **3-dimensional polynomial Nash inequality on cubic-growth Cayley graphs**: if `S ⊆ Γ` is a
finite symmetric generating set containing `1` with `b₁ * r ^ 3 ≤ Group.cayleyGrowth S r` for all
`r ≥ 1` (`b₁ > 0`), then `SimpleGraph.mulCayley S` satisfies the $D = 3$ polynomial Nash
inequality. -/
theorem polyNash_three_mulCayley {Γ : Type*} [Group Γ]
    [MeasurableSpace Γ] [Countable Γ] [MeasurableSingletonClass Γ]
    {S : Set Γ} (hS : Group.IsFiniteSymmGenSet S) [(SimpleGraph.mulCayley S).LocallyFinite]
    (hdeg : ∀ x : Γ, 0 < (SimpleGraph.mulCayley S).degree x)
    {b₁ : ℝ} (hb₁ : 0 < b₁)
    (hgrowth : ∀ r : ℕ, 1 ≤ r → b₁ * (r : ℝ) ^ 3 ≤ (Group.cayleyGrowth S r : ℝ)) :
    ∃ c > 0, ∀ f : Γ →₀ ℝ, f ≠ 0 →
      c * (weightedL2NormSq (SimpleGraph.mulCayley S).degWeight f) ^ (1 + 2 / (3 : ℝ)) /
          (weightedL1Norm (SimpleGraph.mulCayley S).degWeight f) ^ (4 / (3 : ℝ)) ≤
        ((SimpleGraph.mulCayley S).srwKernel hdeg).weightedDirichletEnergy
          (SimpleGraph.mulCayley S).degWeight f := by
  classical
  let G := SimpleGraph.mulCayley S
  let d : ℝ := G.degWeight (1 : Γ)
  have hd_eq : ∀ x : Γ, G.degWeight x = d := fun x ↦ by
    dsimp [d, degWeight]
    have hdeg_eq := (mulCayleyLeftIso S x).degree_eq 1
    rw [mulCayleyLeftIso_apply, mul_one] at hdeg_eq; exact congrArg Nat.cast hdeg_eq
  have hd_pos : 0 < d := G.degWeight_pos (hdeg := hdeg) 1
  let b : ℝ := min b₁ 1
  have hb_pos : 0 < b := lt_min hb₁ zero_lt_one
  let c_u : ℝ := 1 / (32 * (4 / b) ^ (2 / 3 : ℝ))
  refine ⟨c_u / d ^ (1 / 3 : ℝ), by positivity, fun f hf ↦ ?_⟩
  let h : Γ →₀ ℝ := f.mapRange abs abs_zero
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦ abs_nonneg (f x)
  let L1 : ℝ := ∑ x ∈ h.support, h x
  let L2 : ℝ := ∑ x ∈ h.support, (h x) ^ 2
  have hL1_eq : weightedL1Norm G.degWeight f = d * L1 := by
    rw [← weightedL1Norm_abs, weightedL1Norm_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hd_eq x, abs_of_nonneg (hh_nn x)]
  have hL2_eq : weightedL2NormSq G.degWeight f = d * L2 := by
    rw [← weightedL2NormSq_abs, weightedL2NormSq_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hd_eq x]
  have hL1_pos : 0 < L1 :=
    pos_of_mul_pos_right (hL1_eq ▸ weightedL1Norm_pos (G.degWeight_pos (hdeg := hdeg)) hf) hd_pos.le
  have hL2_pos : 0 < L2 := pos_of_mul_pos_right
    (hL2_eq ▸ weightedL2NormSq_pos (G.degWeight_pos (hdeg := hdeg)) hf) hd_pos.le
  have hL2_le_L1sq : L2 ≤ L1 ^ 2 := by
    dsimp [L1, L2]; rw [sq, Finset.sum_mul]
    exact Finset.sum_le_sum fun x hx ↦ by
      rw [sq]; exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun y _ ↦ hh_nn y) hx) (hh_nn x)
  let R₀ : ℝ := (4 * L1 ^ 2 / (b * L2)) ^ (1 / 3 : ℝ)
  have hbase_ge4 : 4 ≤ 4 * L1 ^ 2 / (b * L2) := by
    rw [le_div_iff₀ (mul_pos hb_pos hL2_pos)]
    linarith [mul_le_mul (min_le_right b₁ 1) hL2_le_L1sq hL2_pos.le zero_le_one]
  have hR₀_ge1 : 1 ≤ R₀ := Real.one_le_rpow (by linarith) (by norm_num)
  let r : ℕ := ⌈R₀⌉₊
  have hr1 : 1 ≤ r := by exact_mod_cast (hR₀_ge1.trans (Nat.le_ceil R₀))
  have hr_ge : R₀ ≤ (r : ℝ) := Nat.le_ceil R₀
  have hr_le : (r : ℝ) ≤ 2 * R₀ := by linarith [Nat.ceil_lt_add_one (show 0 ≤ R₀ by linarith)]
  let B : Finset Γ := (Group.finite_cayleyBall hS.finite r).toFinset
  have hB_ge : b * (r : ℝ) ^ 3 ≤ (B.card : ℝ) := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, Group.cayleyBall_def,
      ← Group.cayleyGrowth_def]
    exact (mul_le_mul_of_nonneg_right (min_le_left b₁ 1) (by positivity)).trans (hgrowth r hr1)
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := lt_of_lt_of_le (by
    have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega); positivity) hB_ge
  let Eh : ℝ := (G.srwKernel hdeg).weightedDirichletEnergy G.degWeight h
  have hsplit : L2 ≤ 2 * (L1 ^ 2 / (B.card : ℝ)) + 4 * (r : ℝ) ^ 2 * Eh :=
    cayley_ball_avg_l2_decomp hS hdeg h hh_nn r
  have hfirst : 2 * (L1 ^ 2 / (B.card : ℝ)) ≤ L2 / 2 := by
    have hr3 : 4 * L1 ^ 2 / (b * L2) ≤ (r : ℝ) ^ 3 := by
      rw [← show R₀ ^ (3 : ℝ) = 4 * L1 ^ 2 / (b * L2) by
            dsimp [R₀]; rw [← Real.rpow_mul (by positivity)]; norm_num,
        ← Real.rpow_natCast]
      exact Real.rpow_le_rpow (by linarith) hr_ge (by norm_num)
    have h4 : 4 * L1 ^ 2 ≤ (r : ℝ) ^ 3 * (b * L2) := (div_le_iff₀ (mul_pos hb_pos hL2_pos)).mp hr3
    have hB_lb : 4 * L1 ^ 2 ≤ L2 * (B.card : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hB_ge hL2_pos.le]
    rw [show 2 * (L1 ^ 2 / (B.card : ℝ)) = (2 * L1 ^ 2) / (B.card : ℝ) by ring,
      div_le_div_iff₀ hB_pos (by norm_num)]
    linarith
  have hEh_nn : 0 ≤ Eh := weightedDirichletEnergy_nonneg G.degWeight_nonneg
    (G.degWeight_mul_transProb_srwKernel_reversible hdeg) h
  have hsecond : L2 / 2 ≤ 16 * R₀ ^ 2 * Eh := by
    linarith [mul_le_mul_of_nonneg_right (by nlinarith : (r : ℝ) ^ 2 ≤ 4 * R₀ ^ 2) hEh_nn]
  have hunw : c_u * L2 ^ (1 + 2 / (3 : ℝ)) / L1 ^ (4 / (3 : ℝ)) ≤ Eh := by
    have hR0_sq : R₀ ^ 2 = (4 / b) ^ (2 / 3 : ℝ) * (L1 ^ (4 / (3 : ℝ)) / L2 ^ (2 / (3 : ℝ))) := by
      dsimp [R₀]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (1 / 3 : ℝ) * (2 : ℕ) = 2 / 3 by norm_num,
        show 4 * L1 ^ 2 / (b * L2) = (4 / b) * (L1 ^ 2 / L2) by ring,
        Real.mul_rpow (by positivity) (by positivity),
        Real.div_rpow (sq_nonneg L1) hL2_pos.le,
        ← Real.rpow_natCast L1 2, ← Real.rpow_mul hL1_pos.le]
      norm_num
    rw [hR0_sq] at hsecond
    have hmul := mul_le_mul_of_nonneg_right hsecond (Real.rpow_nonneg hL2_pos.le (2 / 3 : ℝ))
    rw [div_mul_eq_mul_div, show L2 * L2 ^ (2 / 3 : ℝ) = L2 ^ (1 + 2 / (3 : ℝ)) by
          rw [Real.rpow_add hL2_pos, Real.rpow_one],
      show 16 * ((4 / b) ^ (2 / 3 : ℝ) * (L1 ^ (4 / (3 : ℝ)) / L2 ^ (2 / (3 : ℝ)))) * Eh *
          L2 ^ (2 / 3 : ℝ) = 16 * (4 / b) ^ (2 / 3 : ℝ) * L1 ^ (4 / (3 : ℝ)) * Eh by
        field_simp [(Real.rpow_pos_of_pos hL2_pos (2 / 3 : ℝ)).ne']] at hmul
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hL1_pos _)]
    dsimp [c_u]
    rw [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 32 * (4 / b) ^ (2 / 3 : ℝ))]
    linarith
  have hscale : (c_u / d ^ (1 / 3 : ℝ)) * (weightedL2NormSq G.degWeight f) ^ (1 + 2 / (3 : ℝ)) /
      (weightedL1Norm G.degWeight f) ^ (4 / (3 : ℝ)) =
      c_u * L2 ^ (1 + 2 / (3 : ℝ)) / L1 ^ (4 / (3 : ℝ)) := by
    rw [hL1_eq, hL2_eq, Real.mul_rpow hd_pos.le hL2_pos.le, Real.mul_rpow hd_pos.le hL1_pos.le,
      show d ^ (1 + 2 / (3 : ℝ)) = d ^ (1 / 3 : ℝ) * d ^ (4 / (3 : ℝ)) by
        rw [← Real.rpow_add hd_pos]; congr 1; norm_num]
    field_simp [(Real.rpow_pos_of_pos hd_pos _).ne', (Real.rpow_pos_of_pos hL1_pos _).ne']
  rw [hscale]
  exact hunw.trans (weightedDirichletEnergy_abs_le G.degWeight_nonneg
    (G.degWeight_mul_transProb_srwKernel_reversible hdeg) f)

private lemma rpow_log_le_mul_rpow_quarter {γ : ℝ} (hγ : 0 < γ) (y : ℝ) (hy : 1 ≤ y) :
    (Real.log y) ^ γ ≤ (4 * γ) ^ γ * y ^ (1 / 4 : ℝ) := by
  have hy_pos : 0 < y := by linarith
  have hlog := (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos (1 / (4 * γ)))).trans
    (by linarith : y ^ (1 / (4 * γ)) - 1 ≤ y ^ (1 / (4 * γ)))
  rw [Real.log_rpow hy_pos] at hlog
  have hle : Real.log y ≤ (4 * γ) * y ^ (1 / (4 * γ)) := by
    have h1 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 4 * γ by linarith)
    rwa [← mul_assoc, mul_one_div_cancel (by linarith), one_mul] at h1
  exact (Real.rpow_le_rpow (Real.log_nonneg hy) hle hγ.le).trans_eq (by
    rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg hy_pos.le _),
      ← Real.rpow_mul hy_pos.le, show 1 / (4 * γ) * γ = 1 / 4 by field_simp])

/-- **Impossibility of two-sided logarithmic diagonal heat-kernel bounds on vertex-transitive
polynomial-growth graphs**: for every infinite connected locally finite vertex-transitive simple
graph `G` with `G.HasPolynomialVolumeGrowth` and every `δ, C₁, C₂ > 0`, the simple random walk
cannot satisfy
$C_1 / (n\,(\log(n + 1))^{2 + \delta}) \le p_n(x, x) + p_{n+1}(x, x) \le
C_2 / (n\,(\log(n + 1))^{2 + \delta})$ for all $x$ and $n \ge 1$. -/
theorem not_twoSided_logDiag_of_vertexTransitive_polynomialGrowth.{u}
    {V : Type u} [Infinite V] [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hvt : G.IsVertexTransitive) (hpoly : G.HasPolynomialVolumeGrowth)
    (hdeg : ∀ v, 0 < G.degree v)
    {δ C₁ C₂ : ℝ} (hδ : 0 < δ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ¬ (∀ x : V, ∀ n : ℕ, 1 ≤ n →
      C₁ / ((n : ℝ) * (Real.log ((n : ℝ) + 1)) ^ (2 + δ)) ≤
          (G.srwKernel hdeg).transProbPow n x x + (G.srwKernel hdeg).transProbPow (n + 1) x x ∧
        (G.srwKernel hdeg).transProbPow n x x + (G.srwKernel hdeg).transProbPow (n + 1) x x ≤
          C₂ / ((n : ℝ) * (Real.log ((n : ℝ) + 1)) ^ (2 + δ))) := by
  intro htwo
  obtain ⟨D, c₁, c₂, Γ, hgrp, hinfΓ, S, hS, f, b₁, _, hD1, hc₁, _, hvolG, _, _, hb₁, _,
    hvolΓ, hQI⟩ := G.exists_polynomialVolumeGrowthDegree hconn hvt hpoly
  obtain ⟨Δ, hΔ⟩ := hvt.exists_hasBoundedDegree
  obtain ⟨x₀⟩ := (inferInstance : Nonempty V)
  by_cases hD2 : D ≤ 2
  · exact not_srwKernel_logDiag_of_ball_growth_le_sq hdeg hΔ x₀
      (by exact_mod_cast hD1 : (0 : ℝ) < (D : ℝ)) (by exact_mod_cast hD2 : (D : ℝ) ≤ 2) hc₁
      (fun r hr ↦ by simpa only [Real.rpow_natCast] using hvolG x₀ r hr)
      hC₂ (by linarith) fun x n hn ↦
        (le_add_of_nonneg_right (transProbPow_nonneg ..)).trans (htwo x n hn).2
  · have hD3 : 3 ≤ D := by omega
    let instM : MeasurableSpace Γ := ⊤
    have instMS : MeasurableSingletonClass Γ := ⟨fun _ ↦ trivial⟩
    have instC : Countable Γ := Set.countable_univ_iff.mp <|
      (Set.countable_iUnion fun n : ℕ ↦ (Group.finite_cayleyBall hS.finite n).countable).mono
        fun g _ ↦ Set.mem_iUnion.mpr (hS.exists_mem_cayleyBall g)
    let instLF : (SimpleGraph.mulCayley S).LocallyFinite :=
      SimpleGraph.locallyFiniteMulCayley hS.finite
    have hdegΓ : ∀ g : Γ, 0 < (SimpleGraph.mulCayley S).degree g := fun g ↦
      hS.connected_mulCayley.preconnected.degree_pos_of_nontrivial g
    have hΔΓ := SimpleGraph.hasBoundedDegree_mulCayley hS.inv_eq_self hS.finite
    obtain ⟨cΓ, hcΓ, hnashΓ⟩ := polyNash_three_mulCayley hS hdegΓ hb₁ fun r hr ↦
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hr) hD3) hb₁.le).trans
        (hvolΓ r hr).1
    obtain ⟨cG, hcG, hnashG⟩ := polyNash_of_isQuasiIsometry hdegΓ hdeg hΔΓ hΔ
      hQI.isQuasiIsometry_quasiIsoInv hcΓ (by norm_num) hnashΓ
    obtain ⟨C₃, hC₃, hdiag3⟩ := transProbPow_diag_le_of_polyNash hcG (by norm_num : (0 : ℝ) < 3)
      zero_lt_one (fun x ↦ by simpa using G.one_le_degWeight (hdeg := hdeg) x)
      (G.degWeight_mul_transProb_srwKernel_reversible hdeg) hnashG
    let A : ℝ := 2 * ((Δ : ℝ) + 1) * C₃
    let K : ℝ := (4 * (2 + δ)) ^ (2 + δ) * (2 : ℝ) ^ (1 / 4 : ℝ)
    let n : ℕ := max 1 (⌈(A * K / C₁) ^ 4⌉₊ + 1)
    have hn1 : 1 ≤ n := le_max_left _ _
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hp_ge : ∀ m : ℕ, n ≤ m → (G.srwKernel hdeg).transProbPow m x₀ x₀ ≤
        ((Δ : ℝ) + 1) * C₃ * (n : ℝ) ^ (-(3 / 2 : ℝ)) := fun m hm ↦ by
      have h1 := (div_le_iff₀ (G.degWeight_pos (hdeg := hdeg) x₀)).mp (hdiag3 x₀ m (hn1.trans hm))
      have hmono : (m : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hn_pos (by exact_mod_cast hm) (by norm_num)
      have hdx_le : G.degWeight x₀ ≤ (Δ : ℝ) + 1 :=
        (G.degWeight_le_of_hasBoundedDegree hΔ x₀).trans (by linarith)
      exact (h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hmono hC₃.le) hdx_le
        (G.degWeight_nonneg x₀)
        (mul_nonneg hC₃.le (Real.rpow_nonneg hn_pos.le (-(3 / 2 : ℝ)))))).trans_eq (by ring)
    have hupper : C₁ / ((n : ℝ) * (Real.log ((n : ℝ) + 1)) ^ (2 + δ)) ≤
        A * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have h1 := (htwo x₀ n hn1).1; have h2 := hp_ge n le_rfl; have h3 := hp_ge (n + 1) (by omega)
      dsimp [A]; linarith
    have hlog_bd : (Real.log ((n : ℝ) + 1)) ^ (2 + δ) ≤ K * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := rpow_log_le_mul_rpow_quarter (by linarith : 0 < 2 + δ) ((n : ℝ) + 1) (by linarith)
      have h2 : ((n : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.mul_rpow (by norm_num) hn_pos.le]
        exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq
        (by dsimp [K]; ring)
    have hC1_le : C₁ ≤ A * K * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
      have hmul := (div_le_iff₀ (mul_pos hn_pos
        (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _))).mp hupper
      have hpow : (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) =
          (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [show (n : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) by
          rw [Real.rpow_one], ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; norm_num
      exact hmul.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_bd hn_pos.le)
        (mul_nonneg (by positivity) (Real.rpow_nonneg hn_pos.le (-(3 / 2 : ℝ))))).trans_eq
        (by rw [← hpow]; ring))
    have hn_gt : (A * K / C₁) ^ 4 < (n : ℝ) := by
      have h2 : ((⌈(A * K / C₁) ^ 4⌉₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) :=
        Nat.cast_le.mpr (le_max_right _ _)
      push_cast at h2; linarith [Nat.le_ceil ((A * K / C₁) ^ 4)]
    have hq_gt : A * K / C₁ < (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_lt_rpow (by positivity) hn_gt (by norm_num : (0 : ℝ) < 1 / 4)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    have hmul_lt : A * K < (n : ℝ) ^ (1 / 4 : ℝ) * C₁ := (div_lt_iff₀ hC₁).mp hq_gt
    have hmul_le : C₁ * (n : ℝ) ^ (1 / 4 : ℝ) ≤ A * K := by
      have h1 := mul_le_mul_of_nonneg_right hC1_le (Real.rpow_nonneg hn_pos.le (1 / 4 : ℝ))
      rwa [mul_assoc, ← Real.rpow_add hn_pos, show -(1 / 4 : ℝ) + 1 / 4 = 0 by norm_num,
        Real.rpow_zero, mul_one] at h1
    linarith

end CubicCayleyAndVertexTransitive

end SimpleGraph
