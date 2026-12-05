module

public import PaperLib.Geometry.DiscreteConformal.EuclideanDegen
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Field

/-!
# Continuous Angle Extension, Boundary Blowup, and Extended Ricci Energy of Euclidean Triangles

This module establishes the boundary blowup of the Euclidean single-triangle angle Jacobian along
each degeneration frontier $\partial V_i$, constructs Xu's global continuous extension
`euclidAngleExt` of the inner angles from the admissible domain to all of $\mathbb{R}^3$, and
proves that the extended single-triangle Ricci energy `euclidTriEnergyExt` is a globally $C^1$
concave potential satisfying $\nabla \mathcal{E}^E = \widetilde{\theta}$ and the uniform conformal
shift law $\mathcal{E}^E(u + c\mathbf{1}) = \mathcal{E}^E(u) + c\pi$.

## Main declarations

- `DiscreteConformal.euclidEdgeWeightNum_pos_on_frontier_degen`,
  `DiscreteConformal.tendsto_euclidEdgeWeight_atTop_of_frontier`,
  `DiscreteConformal.tendsto_euclidTriJacobian_offDiag_atBot_of_frontier`,
  `DiscreteConformal.tendsto_euclidTriJacobian_diag_atTop_of_frontier`: positivity of adjacent
  edge-weight numerators on $\partial V_i$ and $\pm\infty$ Jacobian blowup along $\partial V_i$.
- `DiscreteConformal.euclidAngleExt`, `DiscreteConformal.euclidAngleExt_eq_arccos_cosAngle`,
  `DiscreteConformal.continuous_euclidAngleExt`, `DiscreteConformal.euclidAngleExt_sum_eq_pi`:
  continuous extension $\widetilde{\theta}_i : \mathbb{R}^3 \to [0, \pi]$ with angle sum $\pi$.
- `DiscreteConformal.euclidTriEnergyExt`,
  `DiscreteConformal.euclidTriEnergyExt_sub_eq_lineIntegral`,
  `DiscreteConformal.hasFDerivAt_euclidTriEnergyExt`,
  `DiscreteConformal.contDiff_euclidTriEnergyExt`,
  `DiscreteConformal.concaveOn_euclidTriEnergyExt`,
  `DiscreteConformal.euclidTriEnergyExt_add_const`:
  path-independent $C^1$ globally concave extended Ricci energy and uniform conformal shift law.
- `DiscreteConformal.euclidAngleExt_eq_imp_diff_const`,
  `DiscreteConformal.not_lipschitzOnWith_euclidAngleExt`: local conformal rigidity and
  non-Lipschitz boundary behavior along $\partial V_i$ (Xu Remark 2.15).
-/

public section

namespace DiscreteConformal

open Set Filter MeasureTheory intervalIntegral
open scoped Topology ContDiff Matrix

/-! ### Local Unfolding Bridges and `Fin 3` Helpers -/

private lemma cosAngle_eq (ε η u : Fin 3 → ℝ) (i : Fin 3) : euclidCosAngle ε η u i =
    (euclidEdgeLenSq ε η u (i + 1) + euclidEdgeLenSq ε η u (i + 2) - euclidEdgeLenSq ε η u i) /
      (2 * euclidEdgeLen ε η u (i + 1) * euclidEdgeLen ε η u (i + 2)) := rfl

private lemma edgeWeightNum_eq (ε η u : Fin 3 → ℝ) (k : Fin 3) : euclidEdgeWeightNum ε η u k =
    Real.exp (u (k + 1)) * Real.exp (u (k + 2)) *
      ((ε (k + 1) * ε (k + 2) - η k ^ 2) * Real.exp (u (k + 1)) * Real.exp (u (k + 2)) +
        (ε (k + 1) * η (k + 1) + η k * η (k + 2)) * Real.exp (u (k + 1)) * Real.exp (u k) +
        (ε (k + 2) * η (k + 2) + η k * η (k + 1)) * Real.exp (u (k + 2)) * Real.exp (u k)) := rfl

private lemma edgeWeight_eq (ε η u : Fin 3 → ℝ) (k : Fin 3) : euclidEdgeWeight ε η u k =
    euclidEdgeWeightNum ε η u k / (euclidEdgeLenSq ε η u k * Real.sqrt (euclidHeronSq ε η u)) :=
  rfl

private lemma fin3_ne_cases {q i : Fin 3} (hne : i ≠ q) : q = i + 1 ∨ q = i + 2 := by
  revert hne; fin_cases q <;> fin_cases i <;> decide

private lemma fin3_add_one_add_one (k : Fin 3) : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl

private lemma fin3_add_one_add_two (k : Fin 3) : k + 1 + 2 = k := by fin_cases k <;> rfl

private lemma fin3_add_two_add_one (k : Fin 3) : k + 2 + 1 = k := by fin_cases k <;> rfl

private lemma fin3_add_two_add_two (k : Fin 3) : k + 2 + 2 = k + 1 := by fin_cases k <;> rfl

private def homeomorphCompPerm (σ : Equiv.Perm (Fin 3)) :
    Homeomorph (Fin 3 → ℝ) (Fin 3 → ℝ) where
  toFun u := u ∘ σ; invFun u := u ∘ σ.symm
  left_inv u := by ext i; simp
  right_inv u := by ext i; simp
  continuous_toFun := continuous_pi fun i ↦ continuous_apply (A := fun _ : Fin 3 ↦ ℝ) (σ i)
  continuous_invFun := continuous_pi fun i ↦ continuous_apply (A := fun _ : Fin 3 ↦ ℝ) (σ.symm i)

private lemma mem_frontier_degenRegion_comp_perm {ε η u : Fin 3 → ℝ} (σ : Equiv.Perm (Fin 3))
    {q : Fin 3} (hu : u ∈ frontier (euclidDegenRegion ε η (σ q))) :
    (u ∘ σ) ∈ frontier (euclidDegenRegion (ε ∘ σ) (η ∘ σ) q) := by
  let Φ := homeomorphCompPerm σ
  have hpre : Φ ⁻¹' euclidDegenRegion (ε ∘ σ) (η ∘ σ) q = euclidDegenRegion ε η (σ q) := by
    ext v; exact mem_euclidDegenRegion_comp_perm_iff ε η v σ q
  have hfr : Φ ⁻¹' frontier (euclidDegenRegion (ε ∘ σ) (η ∘ σ) q) =
      frontier (euclidDegenRegion ε η (σ q)) := by rw [Φ.preimage_frontier, hpre]
  change u ∈ Φ ⁻¹' frontier (euclidDegenRegion (ε ∘ σ) (η ∘ σ) q); rwa [hfr]

/-! ### Boundary Blowup of Edge Weights and Jacobian Entries -/

/-- For any boundary point `u₀ ∈ frontier (euclidDegenRegion ε η i)` under `EuclidTriStructCond`,
the restricted neighborhood filter `𝓝[{u | IsEuclidTriAdmissible ε η u}] u₀` is `NeBot`. -/
lemma nhdsWithin_euclidTriAdmissible_neBot_of_frontier {ε η u₀ : Fin 3 → ℝ}
    (h : EuclidTriStructCond ε η) {i : Fin 3} (hu₀ : u₀ ∈ frontier (euclidDegenRegion ε η i)) :
    (𝓝[{u | IsEuclidTriAdmissible ε η u}] u₀).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (frontier_euclidDegenRegion_subset_closure_admissible h i hu₀)

private lemma heronSq_eq_sum_weightNum (ε η u : Fin 3 → ℝ) : euclidHeronSq ε η u =
    euclidEdgeWeightNum ε η u 0 + euclidEdgeWeightNum ε η u 1 + euclidEdgeWeightNum ε η u 2 := by
  rw [euclidHeronSq_eq_of_index ε η u 0, edgeWeightNum_eq, edgeWeightNum_eq, edgeWeightNum_eq]
  simp only [euclidEdgeLenSq_eq_exp, show (0 : Fin 3) + 1 = 1 from rfl,
    show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl]; ring

private lemma weightNum_cofactor_eq_zero_of_heronSq_zero {ε η u : Fin 3 → ℝ}
    (hε : ∀ m, ε m = 0 ∨ ε m = 1) (hA : euclidHeronSq ε η u = 0) :
    euclidEdgeWeightNum ε η u 0 * euclidEdgeWeightNum ε η u 1 * euclidEdgeLenSq ε η u 2 +
      euclidEdgeWeightNum ε η u 0 * euclidEdgeWeightNum ε η u 2 * euclidEdgeLenSq ε η u 1 +
      euclidEdgeWeightNum ε η u 1 * euclidEdgeWeightNum ε η u 2 * euclidEdgeLenSq ε η u 0 = 0 := by
  have hB : euclidEdgeWeightNum ε η u 0 * euclidEdgeWeightNum ε η u 1 * euclidEdgeLenSq ε η u 2 +
      euclidEdgeWeightNum ε η u 0 * euclidEdgeWeightNum ε η u 2 * euclidEdgeLenSq ε η u 1 +
      euclidEdgeWeightNum ε η u 1 * euclidEdgeWeightNum ε η u 2 * euclidEdgeLenSq ε η u 0 =
      euclidHeronSq ε η u * (Real.exp (u 0) * Real.exp (u 1) * Real.exp (u 2) *
        ((ε 0 * Real.exp (u 0) + η 2 * Real.exp (u 1)) *
            (ε 1 * Real.exp (u 1) + η 0 * Real.exp (u 2)) *
            (ε 2 * Real.exp (u 2) + η 1 * Real.exp (u 0)) +
          (ε 0 * Real.exp (u 0) + η 1 * Real.exp (u 2)) *
            (ε 2 * Real.exp (u 2) + η 0 * Real.exp (u 1)) *
            (ε 1 * Real.exp (u 1) + η 2 * Real.exp (u 0)))) := by
    rw [euclidHeronSq_eq_of_index ε η u 0, edgeWeightNum_eq, edgeWeightNum_eq, edgeWeightNum_eq]
    simp only [euclidEdgeLenSq_eq_exp, show (0 : Fin 3) + 1 = 1 from rfl,
      show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl]
    rcases hε 0 with h0 | h0 <;> rcases hε 1 with h1 | h1 <;> rcases hε 2 with h2 | h2 <;>
      · rw [h0, h1, h2]; ring
  rw [hB, hA, zero_mul]

private lemma weightNum_linear_combo_zero (ε η u : Fin 3 → ℝ) :
    2 * (euclidEdgeWeightNum ε η u 1 * euclidEdgeLenSq ε η u 2 +
        euclidEdgeWeightNum ε η u 2 * euclidEdgeLenSq ε η u 1) =
      euclidEdgeLenSq ε η u 2 *
          (euclidEdgeLenSq ε η u 1 - euclidEdgeLenSq ε η u 2 + euclidEdgeLenSq ε η u 0) *
          (Real.exp (u 0) * (ε 0 * Real.exp (u 0) + η 1 * Real.exp (u 2))) +
        euclidEdgeLenSq ε η u 1 *
          (euclidEdgeLenSq ε η u 2 - euclidEdgeLenSq ε η u 1 + euclidEdgeLenSq ε η u 0) *
          (Real.exp (u 0) * (ε 0 * Real.exp (u 0) + η 2 * Real.exp (u 1))) := by
  rw [edgeWeightNum_eq, edgeWeightNum_eq]
  simp only [euclidEdgeLenSq_eq_exp, show (0 : Fin 3) + 1 = 1 from rfl,
    show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl]; ring

private lemma edgeWeightNum_pos_on_frontier_zero {ε η u₀ : Fin 3 → ℝ}
    (h : EuclidTriStructCond ε η) (hu₀ : u₀ ∈ frontier (euclidDegenRegion ε η 0)) :
    0 < euclidEdgeWeightNum ε η u₀ 1 ∧ 0 < euclidEdgeWeightNum ε η u₀ 2 := by
  have hq : 0 < euclidDegenCoeff ε η 0 := not_le.mp fun hle ↦ by
    rw [euclidDegenRegion_eq_empty_of_nonpos h hle, frontier_empty] at hu₀; exact hu₀
  have hsum_len := edgeLen_eq_sum_on_frontier h hu₀
  rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl] at hsum_len
  set l1 := euclidEdgeLen ε η u₀ 1; set l2 := euclidEdgeLen ε η u₀ 2
  have hl1 : 0 < l1 := h.edgeLen_pos u₀ 1; have hl2 : 0 < l2 := h.edgeLen_pos u₀ 2
  have hs0 : euclidEdgeLenSq ε η u₀ 0 = (l1 + l2) ^ 2 := by
    rw [← sq_euclidEdgeLen (h.edgeLenSq_pos u₀ 0).le, ← hsum_len]
  have hs1 := (sq_euclidEdgeLen (h.edgeLenSq_pos u₀ 1).le).symm
  have hs2 := (sq_euclidEdgeLen (h.edgeLenSq_pos u₀ 2).le).symm
  have hHeron : euclidHeronSq ε η u₀ = 0 := by
    rw [euclidHeronSq_eq_mul fun m ↦ (h.edgeLenSq_pos u₀ m).le, ← hsum_len]; ring
  set N0 := euclidEdgeWeightNum ε η u₀ 0; set N1 := euclidEdgeWeightNum ε η u₀ 1
  set N2 := euclidEdgeWeightNum ε η u₀ 2
  have hN0 : N0 = -(N1 + N2) := by
    have := heronSq_eq_sum_weightNum ε η u₀; rw [hHeron] at this; linarith
  have hcof := weightNum_cofactor_eq_zero_of_heronSq_zero h.1 hHeron
  change N0 * N1 * euclidEdgeLenSq ε η u₀ 2 + N0 * N2 * euclidEdgeLenSq ε η u₀ 1 +
    N1 * N2 * euclidEdgeLenSq ε η u₀ 0 = 0 at hcof
  rw [hN0, hs0, hs1, hs2] at hcof
  have hprop : N2 * l1 = N1 * l2 := by
    linarith [sq_eq_zero_iff.mp (by linarith : (N1 * l2 - N2 * l1) ^ 2 = 0)]
  have hd_pos := deriv_sum_euclidEdgeLen_update_pos h hq u₀ (u₀ 0)
  have hd_eq := (hasDerivAt_sum_euclidEdgeLen_update h u₀ 0 (u₀ 0)).deriv
  rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl] at hd_pos hd_eq
  rw [Function.update_eq_self] at hd_eq; rw [hd_eq] at hd_pos
  set d1 := Real.exp (u₀ 0) * (ε 0 * Real.exp (u₀ 0) + η 1 * Real.exp (u₀ 2))
  set d2 := Real.exp (u₀ 0) * (ε 0 * Real.exp (u₀ 0) + η 2 * Real.exp (u₀ 1))
  have hd_pos' : 0 < d1 / l1 + d2 / l2 := by
    rwa [show d1 / l1 + d2 / l2 = Real.exp (u₀ 0) *
      ((ε 0 * Real.exp (u₀ 0) + η 1 * Real.exp (u₀ 2)) / l1 +
        (ε 0 * Real.exp (u₀ 0) + η 2 * Real.exp (u₀ 1)) / l2) by simp only [d1, d2]; ring]
  have hlin := weightNum_linear_combo_zero ε η u₀
  change 2 * (N1 * euclidEdgeLenSq ε η u₀ 2 + N2 * euclidEdgeLenSq ε η u₀ 1) =
    euclidEdgeLenSq ε η u₀ 2 * (euclidEdgeLenSq ε η u₀ 1 - euclidEdgeLenSq ε η u₀ 2 +
      euclidEdgeLenSq ε η u₀ 0) * d1 + euclidEdgeLenSq ε η u₀ 1 *
      (euclidEdgeLenSq ε η u₀ 2 - euclidEdgeLenSq ε η u₀ 1 + euclidEdgeLenSq ε η u₀ 0) * d2
    at hlin
  rw [hs0, hs1, hs2] at hlin
  have hN1_eq : 2 * (l1 + l2) * l2 * N1 =
      2 * (l1 + l2) * l1 * l2 ^ 2 * l1 * (d1 / l1 + d2 / l2) := by
    have := hl1.ne'; have := hl2.ne'
    have h1 : l1 * l2 * (d1 / l1 + d2 / l2) = l2 * d1 + l1 * d2 := by field_simp
    linear_combination hlin - 2 * l1 * hprop + 2 * (l1 + l2) * l1 * l2 * h1.symm
  have hrhs_pos : 0 < 2 * (l1 + l2) * l1 * l2 ^ 2 * l1 * (d1 / l1 + d2 / l2) := by positivity
  have hN1_pos : 0 < N1 :=
    pos_of_mul_pos_right (by linarith) (by positivity : 0 ≤ 2 * (l1 + l2) * l2)
  exact ⟨hN1_pos, pos_of_mul_pos_left (by rw [hprop]; positivity) hl1.le⟩

/-- At any boundary point `u₀ ∈ frontier (euclidDegenRegion ε η i)` under `EuclidTriStructCond`,
both adjacent edge-weight numerators `euclidEdgeWeightNum ε η u₀ k` (`k ≠ i`) are strictly
positive. -/
theorem euclidEdgeWeightNum_pos_on_frontier_degen {ε η u₀ : Fin 3 → ℝ}
    (h : EuclidTriStructCond ε η) {i k : Fin 3}
    (hu₀ : u₀ ∈ frontier (euclidDegenRegion ε η i)) (hki : k ≠ i) :
    0 < euclidEdgeWeightNum ε η u₀ k := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 i
  have hpos := edgeWeightNum_pos_on_frontier_zero (h.comp_perm σ)
    (mem_frontier_degenRegion_comp_perm σ (by dsimp [σ]; rwa [Equiv.swap_apply_left]))
  have hk_ne : σ.symm k ≠ 0 := fun heq ↦ hki (by simpa [σ] using congrArg σ heq)
  have hperm := euclidEdgeWeightNum_comp_perm ε η u₀ σ (σ.symm k)
  rw [Equiv.apply_symm_apply] at hperm; rw [← hperm]
  rcases show σ.symm k = 1 ∨ σ.symm k = 2 by
      revert hk_ne; generalize σ.symm k = m; fin_cases m <;> decide with heq | heq <;> rw [heq]
  exacts [hpos.1, hpos.2]

private lemma continuous_edgeWeightNum (ε η : Fin 3 → ℝ) (k : Fin 3) :
    Continuous (fun u : Fin 3 → ℝ ↦ euclidEdgeWeightNum ε η u k) := by
  simp_rw [edgeWeightNum_eq]; fun_prop

private lemma continuous_heronSq (ε η : Fin 3 → ℝ) : Continuous (euclidHeronSq ε η) := by
  rw [funext (heronSq_eq_sum_weightNum ε η)]
  exact ((continuous_edgeWeightNum ε η 0).add (continuous_edgeWeightNum ε η 1)).add
    (continuous_edgeWeightNum ε η 2)

/-- As admissible conformal factors `u` converge to `u₀ ∈ frontier (euclidDegenRegion ε η i)`,
each adjacent edge weight `euclidEdgeWeight ε η u k` (`k ≠ i`) diverges to `+∞`. -/
theorem tendsto_euclidEdgeWeight_atTop_of_frontier {ε η u₀ : Fin 3 → ℝ}
    (h : EuclidTriStructCond ε η) {i k : Fin 3}
    (hu₀ : u₀ ∈ frontier (euclidDegenRegion ε η i)) (hki : k ≠ i) :
    Tendsto (fun u ↦ euclidEdgeWeight ε η u k)
      (𝓝[{u | IsEuclidTriAdmissible ε η u}] u₀) atTop := by
  have hN₀ := euclidEdgeWeightNum_pos_on_frontier_degen h hu₀ hki
  have hHeron₀ : euclidHeronSq ε η u₀ = 0 := by
    rw [euclidHeronSq_eq_mul fun m ↦ (h.edgeLenSq_pos u₀ m).le]
    have hsum := edgeLen_eq_sum_on_frontier h hu₀
    fin_cases i
    · change euclidEdgeLen ε η u₀ 1 + euclidEdgeLen ε η u₀ 2 = euclidEdgeLen ε η u₀ 0 at hsum
      rw [← hsum]; ring
    · change euclidEdgeLen ε η u₀ 2 + euclidEdgeLen ε η u₀ 0 = euclidEdgeLen ε η u₀ 1 at hsum
      rw [← hsum]; ring
    · change euclidEdgeLen ε η u₀ 0 + euclidEdgeLen ε η u₀ 1 = euclidEdgeLen ε η u₀ 2 at hsum
      rw [← hsum]; ring
  let den : (Fin 3 → ℝ) → ℝ := fun u ↦ euclidEdgeLenSq ε η u k * Real.sqrt (euclidHeronSq ε η u)
  have hcs : Continuous (fun u : Fin 3 → ℝ ↦ euclidEdgeLenSq ε η u k) := by
    simp_rw [euclidEdgeLenSq_def]; fun_prop
  have hden_cont : Continuous den := hcs.mul (continuous_heronSq ε η).sqrt
  have hden₀ : den u₀ = 0 := by simp [den, hHeron₀]
  have hden_gt : Tendsto den (𝓝[{u | IsEuclidTriAdmissible ε η u}] u₀) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by rw [← hden₀]; exact
      hden_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun u hu ↦
        mul_pos (hu.edgeLenSq_pos k) (Real.sqrt_pos.mpr hu.heronSq_pos)⟩
  have hnum_tend : Tendsto (fun u ↦ euclidEdgeWeightNum ε η u k)
      (𝓝[{u | IsEuclidTriAdmissible ε η u}] u₀) (𝓝 (euclidEdgeWeightNum ε η u₀ k)) :=
    ((continuous_edgeWeightNum ε η k).continuousAt (x := u₀)).tendsto.mono_left nhdsWithin_le_nhds
  exact (Tendsto.pos_mul_atTop hN₀ hnum_tend (tendsto_inv_nhdsGT_zero.comp hden_gt)).congr fun u ↦
    by dsimp [Function.comp_apply, den]; rw [edgeWeight_eq, div_eq_mul_inv]

/-- Off-diagonal boundary blowup: as admissible `u` approaches
`u₀ ∈ frontier (euclidDegenRegion ε η i)`, every off-diagonal Jacobian entry
`euclidTriJacobian ε η u i j` (`j ≠ i`) diverges to $-\infty$. -/
theorem tendsto_euclidTriJacobian_offDiag_atBot_of_frontier {ε η u₀ : Fin 3 → ℝ}
    (h : EuclidTriStructCond ε η) {i j : Fin 3}
    (hu₀ : u₀ ∈ frontier (euclidDegenRegion ε η i)) (hij : i ≠ j) :
    Tendsto (fun u ↦ euclidTriJacobian ε η u i j)
      (𝓝[{u | IsEuclidTriAdmissible ε η u}] u₀) atBot := by
  have hki : -(i + j) ≠ i := by revert hij; fin_cases i <;> fin_cases j <;> decide
  exact (tendsto_neg_atTop_atBot.comp
    (tendsto_euclidEdgeWeight_atTop_of_frontier h hu₀ hki)).congr fun u ↦
    (euclidTriJacobian_apply_offDiag ε η u hij).symm

/-- Diagonal boundary blowup: as admissible `u` approaches
`u₀ ∈ frontier (euclidDegenRegion ε η i)`, the diagonal Jacobian entry
`euclidTriJacobian ε η u i i` diverges to $+\infty$. -/
theorem tendsto_euclidTriJacobian_diag_atTop_of_frontier {ε η u₀ : Fin 3 → ℝ}
    (h : EuclidTriStructCond ε η) {i : Fin 3}
    (hu₀ : u₀ ∈ frontier (euclidDegenRegion ε η i)) :
    Tendsto (fun u ↦ euclidTriJacobian ε η u i i)
      (𝓝[{u | IsEuclidTriAdmissible ε η u}] u₀) atTop := by
  have h1 := tendsto_euclidEdgeWeight_atTop_of_frontier h hu₀
    (show i + 1 ≠ i by fin_cases i <;> decide)
  have h2 := tendsto_euclidEdgeWeight_atTop_of_frontier h hu₀
    (show i + 2 ≠ i by fin_cases i <;> decide)
  refine tendsto_atTop.mpr fun M ↦ ?_
  filter_upwards [tendsto_atTop.mp h1 M, tendsto_atTop.mp h2 0] with u hu1 hu2
  rw [euclidTriJacobian_apply_diag]; linarith

/-! ### Global Continuous Extension of Euclidean Inner Angles -/

/-- Global extension $\widetilde{\theta}_i : \mathbb{R}^3 \to \mathbb{R}$ of the Euclidean inner
angle at vertex `i : Fin 3`: equal to `euclidAngle ε η u i` on the admissible domain, `Real.pi` on
`euclidDegenRegion ε η i`, and `0` elsewhere. -/
noncomputable def euclidAngleExt (ε η u : Fin 3 → ℝ) (i : Fin 3) : ℝ := by
  classical
  exact if IsEuclidTriAdmissible ε η u then euclidAngle ε η u i
    else if u ∈ euclidDegenRegion ε η i then Real.pi else 0

/-- Unfolding identity for `euclidAngleExt` on admissible conformal factors. -/
@[grind =]
lemma euclidAngleExt_of_admissible {ε η u : Fin 3 → ℝ} (hu : IsEuclidTriAdmissible ε η u)
    (i : Fin 3) : euclidAngleExt ε η u i = euclidAngle ε η u i := by
  classical rw [euclidAngleExt]; split_ifs; rfl

/-- On `euclidDegenRegion ε η i`, `euclidAngleExt ε η u i` equals $\pi$. -/
lemma euclidAngleExt_of_mem_degenRegion {ε η u : Fin 3 → ℝ} {i : Fin 3}
    (hu : u ∈ euclidDegenRegion ε η i) : euclidAngleExt ε η u i = Real.pi := by
  have : ¬ IsEuclidTriAdmissible ε η u := fun hadm ↦
    not_lt_of_ge (mem_euclidDegenRegion_iff.mp hu) (hadm.2 i)
  classical rw [euclidAngleExt]; split_ifs; rfl

/-- Outside the admissible domain and `euclidDegenRegion ε η i`, `euclidAngleExt` vanishes. -/
lemma euclidAngleExt_of_not_admissible_of_not_mem {ε η u : Fin 3 → ℝ} {i : Fin 3}
    (hadm : ¬ IsEuclidTriAdmissible ε η u) (hmem : u ∉ euclidDegenRegion ε η i) :
    euclidAngleExt ε η u i = 0 := by
  classical rw [euclidAngleExt]; split_ifs; rfl

/-- Under `EuclidTriStructCond`, on `euclidDegenRegion ε η q` the extended angle at any other
vertex `i ≠ q` vanishes. -/
lemma euclidAngleExt_of_mem_degenRegion_of_ne {ε η u : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    {q i : Fin 3} (hu : u ∈ euclidDegenRegion ε η q) (hne : i ≠ q) :
    euclidAngleExt ε η u i = 0 :=
  euclidAngleExt_of_not_admissible_of_not_mem
    (fun hadm ↦ not_lt_of_ge (mem_euclidDegenRegion_iff.mp hu) (hadm.2 q))
    (fun hi ↦ Set.disjoint_left.mp (euclidDegenRegion_pairwise_disjoint h hne) hi hu)

/-- Complete three-branch characterization of `euclidAngleExt`. -/
lemma euclidAngleExt_def (ε η u : Fin 3 → ℝ) (i : Fin 3) [Decidable (IsEuclidTriAdmissible ε η u)]
    [Decidable (u ∈ euclidDegenRegion ε η i)] :
    euclidAngleExt ε η u i =
      if IsEuclidTriAdmissible ε η u then euclidAngle ε η u i
      else if u ∈ euclidDegenRegion ε η i then Real.pi else 0 := by
  split_ifs with hadm hmem
  exacts [euclidAngleExt_of_admissible hadm i, euclidAngleExt_of_mem_degenRegion hmem,
    euclidAngleExt_of_not_admissible_of_not_mem hadm hmem]

/-- Under `EuclidTriStructCond`, `euclidAngleExt ε η u i` coincides globally on all of
`Fin 3 → ℝ` with `Real.arccos (euclidCosAngle ε η u i)`. -/
theorem euclidAngleExt_eq_arccos_cosAngle {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    (u : Fin 3 → ℝ) (i : Fin 3) :
    euclidAngleExt ε η u i = Real.arccos (euclidCosAngle ε η u i) := by
  by_cases hadm : IsEuclidTriAdmissible ε η u
  · rw [euclidAngleExt_of_admissible hadm, euclidAngle_def]
  · have hcomp : u ∈ {w | IsEuclidTriAdmissible ε η w}ᶜ := hadm
    rw [compl_euclidTriAdmissible_eq_iUnion h, Set.mem_iUnion₂] at hcomp
    obtain ⟨q, _, hq_mem⟩ := hcomp
    have hl_le := mem_euclidDegenRegion_iff.mp hq_mem
    have hl1 := h.edgeLen_pos u (i + 1); have hl2 := h.edgeLen_pos u (i + 2)
    have hl0 := h.edgeLen_pos u i
    have hs1 := (sq_euclidEdgeLen (h.edgeLenSq_pos u (i + 1)).le).symm
    have hs2 := (sq_euclidEdgeLen (h.edgeLenSq_pos u (i + 2)).le).symm
    have hs0 := (sq_euclidEdgeLen (h.edgeLenSq_pos u i).le).symm
    by_cases hiq : i = q
    · rw [← hiq] at hq_mem hl_le; rw [euclidAngleExt_of_mem_degenRegion hq_mem, eq_comm]
      refine Real.arccos_of_le_neg_one ?_
      rw [cosAngle_eq, hs1, hs2, hs0, div_le_iff₀ (by positivity)]; nlinarith
    · rw [euclidAngleExt_of_mem_degenRegion_of_ne h hq_mem hiq, eq_comm]
      refine Real.arccos_of_one_le ?_
      rw [cosAngle_eq, hs1, hs2, hs0, le_div_iff₀ (by positivity)]
      rcases fin3_ne_cases hiq with rfl | rfl
      · rw [fin3_add_one_add_one, fin3_add_one_add_two] at hl_le; nlinarith
      · rw [fin3_add_two_add_one, fin3_add_two_add_two] at hl_le; nlinarith

/-- Under `EuclidTriStructCond`, `u ↦ euclidAngleExt ε η u i` is globally continuous on
`Fin 3 → ℝ`. -/
theorem continuous_euclidAngleExt {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η) (i : Fin 3) :
    Continuous (fun u : Fin 3 → ℝ ↦ euclidAngleExt ε η u i) := by
  simp_rw [euclidAngleExt_eq_arccos_cosAngle h _ i, cosAngle_eq]
  have hs : ∀ m : Fin 3, Continuous (fun u : Fin 3 → ℝ ↦ euclidEdgeLenSq ε η u m) := fun m ↦ by
    simp_rw [euclidEdgeLenSq_def]; fun_prop
  have hl : ∀ m : Fin 3, Continuous (fun u : Fin 3 → ℝ ↦ euclidEdgeLen ε η u m) := fun m ↦ by
    simp_rw [euclidEdgeLen_def]; exact (hs m).sqrt
  refine Real.continuous_arccos.comp (((hs (i + 1)).add (hs (i + 2))).sub (hs i) |>.div
    ((continuous_const.mul (hl (i + 1))).mul (hl (i + 2))) fun u ↦ ?_)
  have := h.edgeLen_pos u (i + 1); have := h.edgeLen_pos u (i + 2); positivity

/-- Every extended angle `euclidAngleExt ε η u i` lies in `[0, π]`. -/
lemma euclidAngleExt_mem_Icc (ε η u : Fin 3 → ℝ) (i : Fin 3) :
    euclidAngleExt ε η u i ∈ Set.Icc 0 Real.pi := by
  classical unfold euclidAngleExt; split_ifs
  · rw [euclidAngle_def]; exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  exacts [⟨Real.pi_nonneg, le_rfl⟩, ⟨le_rfl, Real.pi_nonneg⟩]

/-- Under `EuclidTriStructCond`, the sum of the three extended inner angles equals $\pi$ at every
point `u : Fin 3 → ℝ`. -/
theorem euclidAngleExt_sum_eq_pi {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    (u : Fin 3 → ℝ) : ∑ i : Fin 3, euclidAngleExt ε η u i = Real.pi := by
  by_cases hadm : IsEuclidTriAdmissible ε η u
  · simp_rw [euclidAngleExt_of_admissible hadm]; exact euclidAngleSum_eq_pi hadm
  · have hcomp : u ∈ {w | IsEuclidTriAdmissible ε η w}ᶜ := hadm
    rw [compl_euclidTriAdmissible_eq_iUnion h, Set.mem_iUnion₂] at hcomp
    obtain ⟨q, _, hq_mem⟩ := hcomp
    rw [Finset.sum_eq_single q
      (fun i _ hiq ↦ euclidAngleExt_of_mem_degenRegion_of_ne h hq_mem hiq)
      (fun hnot ↦ absurd (Finset.mem_univ q) hnot)]
    exact euclidAngleExt_of_mem_degenRegion hq_mem

/-- Invariance of `euclidAngleExt` under uniform conformal shifts $u \mapsto u + c\mathbf{1}$. -/
theorem euclidAngleExt_add_const (ε η u : Fin 3 → ℝ) (c : ℝ) :
    euclidAngleExt ε η (fun j ↦ u j + c) = euclidAngleExt ε η u := by
  classical ext i; unfold euclidAngleExt
  rw [isEuclidTriAdmissible_add_const_iff, mem_euclidDegenRegion_add_const_iff,
    congrFun (euclidAngle_add_const ε η u c) i]

/-- Permutation equivariance of `euclidAngleExt`. -/
lemma euclidAngleExt_comp_perm (ε η u : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    euclidAngleExt (ε ∘ σ) (η ∘ σ) (u ∘ σ) i = euclidAngleExt ε η u (σ i) := by
  classical unfold euclidAngleExt
  rw [isEuclidTriAdmissible_comp_perm_iff, mem_euclidDegenRegion_comp_perm_iff,
    euclidAngle_comp_perm]

private lemma fin_sum_angleExt_perm (ε η x v : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    (∑ i : Fin 3, euclidAngleExt (ε ∘ σ) (η ∘ σ) (x ∘ σ) i * (v ∘ σ) i) =
      ∑ j : Fin 3, euclidAngleExt ε η x j * v j := by
  simp_rw [euclidAngleExt_comp_perm, Function.comp_apply]
  exact Equiv.sum_comp σ fun j ↦ euclidAngleExt ε η x j * v j

/-! ### Poincaré Primitives, Goursat Closedness, and Extended Ricci Energy -/

/-- The extended single-triangle Euclidean Ricci energy
$\mathcal{E}^E(u) = \int_0^1 \sum_{i=0}^2 \widetilde{\theta}_i(tu)\,u_i\,\mathrm{d}t$ on
`Fin 3 → ℝ`. -/
noncomputable def euclidTriEnergyExt (ε η u : Fin 3 → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∑ i : Fin 3, euclidAngleExt ε η (t • u) i * u i

lemma euclidTriEnergyExt_def (ε η u : Fin 3 → ℝ) :
    euclidTriEnergyExt ε η u =
      ∫ t in (0 : ℝ)..1, ∑ i : Fin 3, euclidAngleExt ε η (t • u) i * u i := by rfl

@[simp]
lemma euclidTriEnergyExt_zero (ε η : Fin 3 → ℝ) : euclidTriEnergyExt ε η 0 = 0 := by
  simp [euclidTriEnergyExt]

/-- Permutation invariance of `euclidTriEnergyExt`. -/
lemma euclidTriEnergyExt_comp_perm (ε η u : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    euclidTriEnergyExt (ε ∘ σ) (η ∘ σ) (u ∘ σ) = euclidTriEnergyExt ε η u := by
  rw [euclidTriEnergyExt_def, euclidTriEnergyExt_def]; congr 1; ext t
  exact fin_sum_angleExt_perm ε η (t • u) u σ

private noncomputable def angleForm (ε η x : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin 3, euclidAngleExt ε η x i •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i

@[simp]
private lemma angleForm_apply (ε η x v : Fin 3 → ℝ) :
    angleForm ε η x v = ∑ i : Fin 3, euclidAngleExt ε η x i * v i := by
  simp [angleForm, smul_eq_mul]

private lemma continuous_angleForm {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η) :
    Continuous (angleForm ε η) := by
  have h012 : angleForm ε η = fun x ↦
      (euclidAngleExt ε η x 0 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
        euclidAngleExt ε η x 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1) +
        euclidAngleExt ε η x 2 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2 := by
    ext x v; simp [angleForm, Fin.sum_univ_three, smul_eq_mul]
  rw [h012]
  exact (((continuous_euclidAngleExt h 0).smul continuous_const).add
    ((continuous_euclidAngleExt h 1).smul continuous_const)).add
    ((continuous_euclidAngleExt h 2).smul continuous_const)

private lemma integral_segment_eq_sub {V : Set (Fin 3 → ℝ)} (hV_conv : Convex ℝ V)
    {U : (Fin 3 → ℝ) → ℝ} {α : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] ℝ}
    (hα_cont : Continuous α) (hU : ∀ x ∈ V, HasFDerivAt U (α x) x)
    {a b : Fin 3 → ℝ} (ha : a ∈ V) (hb : b ∈ V) :
    (∫ s in (0 : ℝ)..1, α (a + s • (b - a)) (b - a)) = U b - U a := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ ↦ U (a + τ • (b - a))) (α (a + s • (b - a)) (b - a)) s := by
    intro s hs; rw [uIcc_of_le zero_le_one] at hs
    have hmem : a + s • (b - a) ∈ V := (by module : (1 - s) • a + s • b = a + s • (b - a)) ▸
      hV_conv ha hb (sub_nonneg.mpr hs.2) hs.1 (by ring)
    exact (hU _ hmem).comp_hasDerivAt s
      ((((hasDerivAt_id s).smul_const (b - a)).const_add a).congr_deriv (one_smul _ _))
  have hc : Continuous (fun s : ℝ ↦ α (a + s • (b - a)) (b - a)) :=
    (continuous_eval_const (b - a)).comp (hα_cont.comp (by fun_prop))
  simpa using integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable 0 1)

private lemma hasFDerivAt_poincare {V : Set (Fin 3 → ℝ)} (hV_open : IsOpen V)
    (hV_conv : Convex ℝ V) {b : Fin 3 → ℝ} (hb : b ∈ V)
    {α : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] ℝ} (hα : ContDiffOn ℝ 1 α V)
    (hsym : ∀ z ∈ V, ∀ u v : Fin 3 → ℝ, (fderiv ℝ α z u) v = (fderiv ℝ α z v) u) :
    ∀ x ∈ V, HasFDerivAt (fun x ↦ ∫ t in (0 : ℝ)..1, α (b + t • (x - b)) (x - b)) (α x) x := by
  intro x₀ hx₀
  let f : (Fin 3 → ℝ) → ℝ → ℝ := fun x t ↦ α (b + t • (x - b)) (x - b)
  have hmem_seg : ∀ x ∈ V, ∀ t ∈ uIcc (0 : ℝ) 1, b + t • (x - b) ∈ V := fun x hx t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    exact (by module : (1 - t) • b + t • x = b + t • (x - b)) ▸
      hV_conv hb hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hseg_cd : ContDiff ℝ 1 (fun q : (Fin 3 → ℝ) × ℝ ↦ b + q.2 • (q.1 - b)) := by fun_prop
  have hcd_f : ContDiffOn ℝ 1 f.uncurry (V ×ˢ uIcc (0 : ℝ) 1) :=
    (hα.comp hseg_cd.contDiffOn (s := V ×ˢ uIcc (0 : ℝ) 1)
      fun q hq ↦ hmem_seg q.1 hq.1 q.2 hq.2).clm_apply
      (contDiff_fst.sub contDiff_const).contDiffOn
  refine (hasFDerivAt_integral_of_contDiffOn (μ := volume) (hV_open.mem_nhds hx₀)
    hcd_f).congr_fderiv ?_
  ext v
  have hderiv_at : ∀ t ∈ uIcc (0 : ℝ) 1,
      let z := b + t • (x₀ - b)
      HasFDerivAt (fun x ↦ f x t)
        (((fderiv ℝ α z).comp (t • ContinuousLinearMap.id ℝ (Fin 3 → ℝ))).flip (x₀ - b) + α z)
        x₀ := by
    intro t ht z
    have hz_mem := hmem_seg x₀ hx₀ t ht
    have hα_diff := (hα.differentiableOn one_ne_zero z hz_mem).differentiableAt
      (hV_open.mem_nhds hz_mem)
    exact ((hα_diff.hasFDerivAt.comp x₀
      ((((hasFDerivAt_id x₀).sub_const b).const_smul t).const_add b)).clm_apply
      ((hasFDerivAt_id x₀).sub_const b)).congr_fderiv (by
      ext w; simp [z, ContinuousLinearMap.flip_apply, add_comm])
  have hfderiv_eq : ∀ t ∈ uIcc (0 : ℝ) 1,
      (fderiv ℝ (fun x ↦ f x t) x₀) v =
        t * ((fderiv ℝ α (b + t • (x₀ - b)) (x₀ - b)) v) + α (b + t • (x₀ - b)) v := by
    intro t ht; rw [(hderiv_at t ht).fderiv]
    simp only [add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    rw [hsym _ (hmem_seg x₀ hx₀ t ht) v (x₀ - b)]
  have hcont_clm : ContinuousOn (fun t ↦ fderiv ℝ (fun x ↦ f x t) x₀) (uIcc (0 : ℝ) 1) := by
    refine ContinuousOn.congr (f := fun t ↦
      (((fderiv ℝ α (b + t • (x₀ - b))).comp
        (t • ContinuousLinearMap.id ℝ (Fin 3 → ℝ))).flip (x₀ - b) + α (b + t • (x₀ - b)))) ?_
      fun t ht ↦ (hderiv_at t ht).fderiv
    have hα_fd := hα.continuousOn_fderiv_of_isOpen hV_open le_rfl
    have hp_c : ContinuousOn (fun t : ℝ ↦ b + t • (x₀ - b)) (uIcc (0 : ℝ) 1) := by fun_prop
    exact (((ContinuousLinearMap.flipₗᵢ ℝ (Fin 3 → ℝ) (Fin 3 → ℝ) ℝ).continuous.comp_continuousOn
      ((hα_fd.comp hp_c (hmem_seg x₀ hx₀)).clm_comp
        (continuousOn_id.smul continuousOn_const))).clm_apply continuousOn_const).add
      (hα.continuousOn.comp hp_c (hmem_seg x₀ hx₀))
  change (ContinuousLinearMap.apply ℝ ℝ v) (∫ t in (0 : ℝ)..1, fderiv ℝ (fun x ↦ f x t) x₀) = _
  rw [uIcc_of_le zero_le_one] at hcont_clm
  rw [← (ContinuousLinearMap.apply ℝ ℝ v).intervalIntegral_comp_comm
    (hcont_clm.intervalIntegrable_of_Icc zero_le_one)]
  simp only [ContinuousLinearMap.apply_apply]
  have hftc : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s * α (b + s • (x₀ - b)) v)
        ((fderiv ℝ (fun x ↦ f x t) x₀) v) t := fun t ht ↦ by
    have hz_mem := hmem_seg x₀ hx₀ t ht
    have hα_diff := (hα.differentiableOn one_ne_zero _ hz_mem).differentiableAt
      (hV_open.mem_nhds hz_mem)
    have hz_t : HasDerivAt (fun s : ℝ ↦ b + s • (x₀ - b)) (x₀ - b) t :=
      (((hasDerivAt_id t).smul_const (x₀ - b)).const_add b).congr_deriv (one_smul _ _)
    have hval_t : HasDerivAt (fun s : ℝ ↦ α (b + s • (x₀ - b)) v)
        ((fderiv ℝ α (b + t • (x₀ - b)) (x₀ - b)) v) t :=
      ((hα_diff.hasFDerivAt.comp_hasDerivAt t hz_t).clm_apply
        (hasDerivAt_const t v)).congr_deriv (by simp)
    exact ((hasDerivAt_id t).mul hval_t).congr_deriv (by rw [hfderiv_eq t ht]; simp; ring)
  rw [integral_eq_sub_of_hasDerivAt hftc
    ((continuous_eval_const v |>.comp_continuousOn hcont_clm).intervalIntegrable_of_Icc
      zero_le_one)]; simp

private lemma contDiffOn_angleForm_admissible (ε η : Fin 3 → ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (angleForm ε η) {u | IsEuclidTriAdmissible ε η u} := by
  refine (ContDiffOn.sum (s := Finset.univ)
    (f := fun i x ↦ euclidAngle ε η x i •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i)
    fun i _ ↦ (((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).comp_contDiffOn
      (contDiffOn_euclidAngle ε η (n := n))).smul contDiffOn_const)).congr fun x hx ↦ ?_
  ext v; simp [angleForm, euclidAngleExt_of_admissible hx, smul_eq_mul]

private lemma fderiv_angleForm_admissible_symm {ε η z : Fin 3 → ℝ}
    (hz : IsEuclidTriAdmissible ε η z) (u v : Fin 3 → ℝ) :
    (fderiv ℝ (angleForm ε η) z u) v = (fderiv ℝ (angleForm ε η) z v) u := by
  let proj : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
    fun k ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k
  have hev : angleForm ε η =ᶠ[𝓝 z] fun x ↦ ∑ i : Fin 3, euclidAngle ε η x i • proj i :=
    eventually_of_mem ((isOpen_euclidTriAdmissible ε η).mem_nhds hz) fun x hx ↦ by
      ext w; simp [angleForm, proj, euclidAngleExt_of_admissible hx, smul_eq_mul]
  have hfd : HasFDerivAt (angleForm ε η)
      (∑ i : Fin 3, ContinuousLinearMap.smulRight
        (-(∑ j : Fin 3, euclidTriJacobian ε η z i j • proj j)) (proj i)) z :=
    (HasFDerivAt.sum fun i _ ↦ (hasFDerivAt_euclidAngle hz i).smul_const (proj i))
      |>.congr_of_eventuallyEq hev
  rw [hfd.fderiv]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, neg_apply, smul_apply, proj,
    ContinuousLinearMap.proj_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib, neg_inj]
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hs : euclidTriJacobian ε η z i j = euclidTriJacobian ε η z j i := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (euclidTriJacobian_isSymm ε η z) j) i
  rw [hs]; ring

private lemma exists_local_primitive_admissible {ε η p : Fin 3 → ℝ}
    (hp : IsEuclidTriAdmissible ε η p) : ∃ r > 0, ∃ U : (Fin 3 → ℝ) → ℝ,
      ∀ x ∈ Metric.ball p r, HasFDerivAt U (angleForm ε η x) x := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_euclidTriAdmissible ε η) p hp
  exact ⟨r, hr, _, hasFDerivAt_poincare Metric.isOpen_ball (convex_ball p r)
    (Metric.mem_ball_self hr) ((contDiffOn_angleForm_admissible ε η (n := 1)).mono hball)
    (fun z hz ↦ fderiv_angleForm_admissible_symm (hball hz))⟩

private lemma exists_local_primitive_interior {ε η p : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    {q : Fin 3} (hp : p ∈ interior (euclidDegenRegion ε η q)) :
    ∃ r > 0, ∃ U : (Fin 3 → ℝ) → ℝ, ∀ x ∈ Metric.ball p r, HasFDerivAt U (angleForm ε η x) x := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  refine ⟨r, hr, fun x ↦ Real.pi * x q, fun x hx ↦ ?_⟩
  have hxV : x ∈ euclidDegenRegion ε η q := interior_subset (hball hx)
  refine (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) q).hasFDerivAt
    (x := x)).const_mul Real.pi).congr_fderiv ?_
  ext v; simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, angleForm_apply]
  rw [Finset.sum_eq_single q
    (fun i _ hiq ↦ by rw [euclidAngleExt_of_mem_degenRegion_of_ne h hxV hiq, zero_mul])
    (fun hnot ↦ absurd (Finset.mem_univ q) hnot), euclidAngleExt_of_mem_degenRegion hxV]

private lemma exists_local_primitive_frontier_zero {ε η p : Fin 3 → ℝ}
    (h : EuclidTriStructCond ε η) (hp : p ∈ frontier (euclidDegenRegion ε η 0)) :
    ∃ r > 0, ∃ U : (Fin 3 → ℝ) → ℝ, ∀ x ∈ Metric.ball p r, HasFDerivAt U (angleForm ε η x) x := by
  have hq : 0 < euclidDegenCoeff ε η 0 := not_le.mp fun hle ↦ by
    rw [euclidDegenRegion_eq_empty_of_nonpos h hle, frontier_empty] at hp; exact hp
  let φ : ℝ × ℝ → ℝ := fun ab ↦ euclidDegenThreshold ε η 0 ab.1 ab.2
  have hφ_cd : ∀ {n : ℕ∞ω}, ContDiff ℝ n φ := contDiff_euclidDegenThreshold h hq
  let Ψs : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun c y i ↦
    if i = 0 then y 0 + c * φ (y 1, y 2) else y i
  have hΨs_cd : ∀ c : ℝ, ContDiff ℝ ⊤ (Ψs c) := fun c ↦ contDiff_pi.mpr fun i ↦ by
    by_cases hi : i = 0
    · rw [hi]; simp only [Ψs, ↓reduceIte]
      exact (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).add (contDiff_const.mul
        (hφ_cd.comp ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1).prodMk
          (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2))))
    · simp only [Ψs, hi, ↓reduceIte]; exact contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i
  let Ψ := Ψs 1; let Ψinv := Ψs (-1)
  have hΨ_cd : ContDiff ℝ ⊤ Ψ := hΨs_cd 1; have hΨinv_cd : ContDiff ℝ ⊤ Ψinv := hΨs_cd (-1)
  have hright : ∀ x, Ψ (Ψinv x) = x := fun x ↦ by ext i; fin_cases i <;> simp [Ψ, Ψinv, Ψs]
  let y₀ : Fin 3 → ℝ := Ψinv p
  have hy₀_zero : y₀ 0 = 0 := by
    simp [y₀, Ψinv, Ψs, (mem_frontier_euclidDegenRegion_iff h hq p).mp hp, φ]
  have hy₀_1 : y₀ 1 = p 1 := by simp [y₀, Ψinv, Ψs]
  have hy₀_2 : y₀ 2 = p 2 := by simp [y₀, Ψinv, Ψs]
  have hp_mem0 : p ∈ euclidDegenRegion ε η 0 := (isClosed_euclidDegenRegion ε η 0).closure_eq ▸ hp.1
  have hp_not12 : p ∉ euclidDegenRegion ε η 1 ∪ euclidDegenRegion ε η 2 := by
    rintro (h1 | h2)
    · exact Set.disjoint_left.mp (euclidDegenRegion_pairwise_disjoint h (by decide)) hp_mem0 h1
    · exact Set.disjoint_left.mp (euclidDegenRegion_pairwise_disjoint h (by decide)) hp_mem0 h2
  obtain ⟨r, hr, hball_y⟩ := Metric.isOpen_iff.mp
    (((isClosed_euclidDegenRegion ε η 1).union
      (isClosed_euclidDegenRegion ε η 2)).isOpen_compl.preimage hΨ_cd.continuous)
    y₀ (show y₀ ∈ Ψ ⁻¹' (euclidDegenRegion ε η 1 ∪ euclidDegenRegion ε η 2)ᶜ by
      rw [Set.mem_preimage, hright p]; exact hp_not12)
  have hΨ_V0 : ∀ y, Ψ y ∈ euclidDegenRegion ε η 0 ↔ y 0 ≤ 0 := fun y ↦ by
    rw [mem_euclidDegenRegion_iff_le_threshold h hq]; simp [Ψ, Ψs, φ]
  have hΨ_adm : ∀ y ∈ Metric.ball y₀ r, 0 < y 0 → IsEuclidTriAdmissible ε η (Ψ y) := by
    intro y hy hy0; by_contra hnot
    have hc : Ψ y ∈ {w | IsEuclidTriAdmissible ε η w}ᶜ := hnot
    rw [compl_euclidTriAdmissible_eq_iUnion h, Set.mem_iUnion₂] at hc
    obtain ⟨m, _, hm⟩ := hc
    rcases show m = 0 ∨ m = 1 ∨ m = 2 by fin_cases m <;> decide with rfl | rfl | rfl
    · linarith [(hΨ_V0 y).mp hm]
    exacts [hball_y hy (Or.inl hm), hball_y hy (Or.inr hm)]
  let ωtilde : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] ℝ := fun x ↦
    angleForm ε η x - Real.pi • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let ηForm : (Fin 3 → ℝ) → (Fin 3 → ℝ) →L[ℝ] ℝ := fun y ↦ (ωtilde (Ψ y)).comp (fderiv ℝ Ψ y)
  have hη_cont : Continuous ηForm :=
    (((continuous_angleForm h).sub continuous_const).comp hΨ_cd.continuous).clm_comp
      (hΨ_cd.continuous_fderiv (by simp))
  have hη_zero_of_nonpos : ∀ y ∈ Metric.ball y₀ r, y 0 ≤ 0 → ηForm y = 0 := fun y _ hy0 ↦ by
    have hV : Ψ y ∈ euclidDegenRegion ε η 0 := (hΨ_V0 y).mpr hy0
    have hω : ωtilde (Ψ y) = 0 := by
      ext v; simp only [ωtilde, sub_apply, angleForm_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, zero_apply]
      rw [Fin.sum_univ_three, euclidAngleExt_of_mem_degenRegion hV,
        euclidAngleExt_of_mem_degenRegion_of_ne h hV (by decide),
        euclidAngleExt_of_mem_degenRegion_of_ne h hV (by decide)]; ring
    simp [ηForm, hω]
  let F₀ : ℝ → ℝ → ℝ → ℝ := fun t a b ↦ euclidAngleExt ε η (Ψ ![t, a, b]) 0 - Real.pi
  have hF₀_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ F₀ q.1 q.2.1 q.2.2) :=
    ((continuous_euclidAngleExt h 0).comp (hΨ_cd.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i <;> fun_prop))).sub continuous_const
  have hη_e0 : ∀ y, ηForm y ![1, 0, 0] = F₀ (y 0) (y 1) (y 2) := fun y ↦ by
    have hΨ_shift : ∀ t : ℝ, Ψ (y + t • ![1, 0, 0]) = Ψ y + t • ![1, 0, 0] := fun t ↦ by
      ext i; fin_cases i
      · change (y 0 + t * 1) + 1 * φ (y 1 + t * 0, y 2 + t * 0) = (y 0 + 1 * φ (y 1, y 2)) + t * 1
        simp only [mul_zero, add_zero, mul_one, one_mul]; ring
      exacts [rfl, rfl]
    have hlin : HasDerivAt (fun t : ℝ ↦ Ψ (y + t • ![1, 0, 0])) ![1, 0, 0] 0 := by
      simp_rw [hΨ_shift]
      exact (((hasDerivAt_id (0 : ℝ)).smul_const (![1, 0, 0] : Fin 3 → ℝ)).const_add
        (Ψ y)).congr_deriv (one_smul _ _)
    have hbase : HasFDerivAt Ψ (fderiv ℝ Ψ y) (y + (0 : ℝ) • ![1, 0, 0]) := by
      rw [zero_smul, add_zero]; exact ((hΨ_cd.differentiable (by simp)) y).hasFDerivAt
    have harg : HasDerivAt (fun t : ℝ ↦ y + t • ![1, 0, 0]) ![1, 0, 0] 0 :=
      ((((hasDerivAt_id (0 : ℝ) : HasDerivAt (fun t : ℝ ↦ t) 1 0)).smul_const
        (![1, 0, 0] : Fin 3 → ℝ)).const_add y).congr_deriv (one_smul _ _)
    have hchain := hbase.comp_hasDerivAt (0 : ℝ) harg
    have hy_vec : (![y 0, y 1, y 2] : Fin 3 → ℝ) = y := by ext i; fin_cases i <;> rfl
    simp [ηForm, ωtilde, F₀, hchain.unique hlin, Fin.sum_univ_three, hy_vec]
  let g : (Fin 3 → ℝ) → ℝ := fun y ↦ ∫ t in (0 : ℝ)..(y 0), F₀ t (y 1) (y 2)
  have hg_fderiv : ∀ y ∈ Metric.ball y₀ r, HasFDerivAt g (ηForm y) y := fun y hy ↦ by
    rcases lt_trichotomy (y 0) 0 with hy_neg | hy_eq | hy_pos
    · have hopen_neg : IsOpen {z ∈ Metric.ball y₀ r | z 0 < 0} := Metric.isOpen_ball.inter
        (isOpen_lt (continuous_apply (A := fun _ : Fin 3 ↦ ℝ) 0) continuous_const)
      have hev_zero : g =ᶠ[𝓝 y] 0 := by
        filter_upwards [hopen_neg.mem_nhds ⟨hy, hy_neg⟩] with z hz
        simp only [g, Pi.zero_apply]
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ by
          rw [uIcc_of_ge hz.2.le] at ht
          simp [F₀, euclidAngleExt_of_mem_degenRegion ((hΨ_V0 ![t, z 1, z 2]).mpr ht.2)]]
        exact intervalIntegral.integral_zero
      rw [hη_zero_of_nonpos y hy hy_neg.le]
      exact (hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hev_zero
    · rw [hη_zero_of_nonpos y hy hy_eq.le, hasFDerivAt_iff_isLittleO_nhds_zero]
      have hgy : g y = 0 := by simp [g, hy_eq]
      refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
      have hF₀_base : F₀ 0 (y 1) (y 2) = 0 := by
        simp [F₀, euclidAngleExt_of_mem_degenRegion ((hΨ_V0 ![0, y 1, y 2]).mpr le_rfl)]
      obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp
        (hF₀_cont.continuousAt (x := (0, y 1, y 2))) c hc
      filter_upwards [Metric.ball_mem_nhds (0 : Fin 3 → ℝ) hδ] with v hv
      rw [mem_ball_zero_iff] at hv
      have hv_c : ∀ i : Fin 3, |v i| < δ := fun i ↦ (norm_le_pi_norm v i).trans_lt hv
      have hbound : ∀ t ∈ uIoc (0 : ℝ) ((y + v) 0), ‖F₀ t ((y + v) 1) ((y + v) 2)‖ ≤ c := by
        intro t ht; simp only [Pi.add_apply, hy_eq, zero_add] at ht
        have ht_abs : |t| < δ := by
          rcases le_total 0 (v 0) with hnn | hnp
          · rw [uIoc_of_le hnn] at ht; rw [abs_of_pos ht.1]
            exact ht.2.trans_lt ((le_abs_self _).trans_lt (hv_c 0))
          · rw [uIoc_of_ge hnp] at ht; rw [abs_of_nonpos ht.2]
            linarith [ht.1, abs_of_nonpos hnp, hv_c 0]
        have hdist : dist (t, (y + v) 1, (y + v) 2) (0, y 1, y 2) < δ := by
          simp only [Prod.dist_eq, Real.dist_eq, sub_zero, Pi.add_apply, add_sub_cancel_left]
          exact max_lt ht_abs (max_lt (hv_c 1) (hv_c 2))
        have hlt_c := hδ_lt hdist
        dsimp only at hlt_c; rw [hF₀_base, Real.dist_eq, sub_zero] at hlt_c; exact hlt_c.le
      simp only [hgy, sub_zero, zero_apply]
      exact (norm_integral_le_of_norm_le_const hbound).trans (by
        rw [show |(y + v) 0 - 0| = ‖v 0‖ by simp [hy_eq, Real.norm_eq_abs]]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v 0) hc.le)
    · let Qpos : Set (Fin 3 → ℝ) := Metric.ball y₀ r ∩ {w | 0 < w 0}
      have hQ_open : IsOpen Qpos := Metric.isOpen_ball.inter
        (isOpen_lt continuous_const (continuous_apply (A := fun _ : Fin 3 ↦ ℝ) 0))
      have hQ_conv : Convex ℝ Qpos := (convex_ball y₀ r).inter fun a ha b hb α β hα hβ hsum ↦ by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha hb ⊢
        rcases eq_or_lt_of_le hα with rfl | hα' <;> [simp_all; positivity]
      let bstar : Fin 3 → ℝ := ![r / 2, p 1, p 2]
      have hbstar : bstar ∈ Qpos := by
        refine ⟨(dist_pi_lt_iff hr).mpr fun i ↦ ?_, by simp [bstar]; linarith⟩
        fin_cases i
        · change dist (r / 2) (y₀ 0) < r
          rw [hy₀_zero, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith
        · change dist (p 1) (y₀ 1) < r; rw [hy₀_1, dist_self]; exact hr
        · change dist (p 2) (y₀ 2) < r; rw [hy₀_2, dist_self]; exact hr
      have hη_cd : ContDiffOn ℝ 2 ηForm Qpos :=
        (((contDiffOn_angleForm_admissible ε η (n := 2)).sub contDiffOn_const).comp
          (s := Qpos) (hΨ_cd.of_le le_top).contDiffOn fun w hw ↦ hΨ_adm w hw.1 hw.2).clm_comp
          (hΨ_cd.fderiv_right (m := 2) (by simp)).contDiffOn
      have hη_sym : ∀ z ∈ Qpos, ∀ u v : Fin 3 → ℝ,
          (fderiv ℝ ηForm z u) v = (fderiv ℝ ηForm z v) u := fun z hz u v ↦ by
        obtain ⟨ρ, hρ, Uadm, hUadm⟩ := exists_local_primitive_admissible (hΨ_adm z hz.1 hz.2)
        let Hloc : (Fin 3 → ℝ) → ℝ := fun w ↦ Uadm (Ψ w) - Real.pi * (Ψ w) 0
        have hpre_open := hQ_open.inter
          ((Metric.isOpen_ball : IsOpen (Metric.ball (Ψ z) ρ)).preimage hΨ_cd.continuous)
        have hz_pre : z ∈ Qpos ∩ Ψ ⁻¹' Metric.ball (Ψ z) ρ := ⟨hz, Metric.mem_ball_self hρ⟩
        have hH_fd : ∀ w ∈ Qpos ∩ Ψ ⁻¹' Metric.ball (Ψ z) ρ, HasFDerivAt Hloc (ηForm w) w :=
          fun w hw ↦ by
            have h1 := (hUadm (Ψ w) hw.2).comp w ((hΨ_cd.differentiable (by simp)) w).hasFDerivAt
            have h2 := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt
              (x := Ψ w)).comp w ((hΨ_cd.differentiable (by simp)) w).hasFDerivAt).const_mul Real.pi
            exact (h1.sub h2).congr_fderiv (by ext m; simp [ηForm, ωtilde, smul_eq_mul])
        have hH_cd2 : ContDiffAt ℝ (1 + 1 : ℕ) Hloc z :=
          contDiffAt_succ_iff_hasFDerivAt.mpr ⟨ηForm, ⟨_, hpre_open.mem_nhds hz_pre, hH_fd⟩,
            ((hη_cd.of_le (by norm_num)).contDiffAt (hQ_open.mem_nhds hz))⟩
        have hev_fd : fderiv ℝ Hloc =ᶠ[𝓝 z] ηForm :=
          eventually_of_mem (hpre_open.mem_nhds hz_pre) fun w hw ↦ (hH_fd w hw).fderiv
        rw [← hev_fd.fderiv_eq]; exact (hH_cd2.isSymmSndFDerivAt (by simp)) u v
      let Upos : (Fin 3 → ℝ) → ℝ := fun w ↦
        ∫ s in (0 : ℝ)..1, ηForm (bstar + s • (w - bstar)) (w - bstar)
      have hUpos_fd : ∀ w ∈ Qpos, HasFDerivAt Upos (ηForm w) w :=
        hasFDerivAt_poincare hQ_open hQ_conv hbstar (hη_cd.of_le (by norm_num)) hη_sym
      have hy_Q : y ∈ Qpos := ⟨hy, hy_pos⟩
      set Cstar : ℝ := ∫ t in (0 : ℝ)..(r / 2), F₀ t (p 1) (p 2)
      have hg_eq_Upos : ∀ w ∈ Qpos, g w = Upos w + (Cstar - Upos bstar) := fun w hw ↦ by
        have hw_lt : ∀ i : Fin 3, dist (w i) (y₀ i) < r := (dist_pi_lt_iff hr).mp hw.1
        let εseq : ℕ → ℝ := fun n ↦ min (w 0) (r / 2) / (n + 2)
        have hε_pos : ∀ n, 0 < εseq n := fun n ↦ div_pos (lt_min hw.2 (half_pos hr)) (by positivity)
        have hε_lt : ∀ n, εseq n < min (w 0) (r / 2) := fun n ↦
          div_lt_self (lt_min hw.2 (half_pos hr)) (by linarith)
        have hε_tend : Tendsto εseq atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hmem_slice : ∀ (a₁ a₂ : ℝ), dist a₁ (y₀ 1) < r → dist a₂ (y₀ 2) < r →
            ∀ n, (![εseq n, a₁, a₂] : Fin 3 → ℝ) ∈ Qpos := fun a₁ a₂ hd1 hd2 n ↦ by
          refine ⟨(dist_pi_lt_iff hr).mpr fun i ↦ ?_, hε_pos n⟩; fin_cases i
          · change dist (εseq n) (y₀ 0) < r
            rw [hy₀_zero, Real.dist_eq, sub_zero, abs_of_pos (hε_pos n)]
            linarith [(hε_lt n).trans_le (min_le_right _ _)]
          exacts [hd1, hd2]
        have hmem_w := hmem_slice (w 1) (w 2) (hw_lt 1) (hw_lt 2)
        have hmem_p := hmem_slice (p 1) (p 2)
          (by rw [hy₀_1, dist_self]; exact hr) (by rw [hy₀_2, dist_self]; exact hr)
        have hvert_int : ∀ (c d a₁ a₂ : ℝ),
            (![c, a₁, a₂] : Fin 3 → ℝ) ∈ Qpos → (![d, a₁, a₂] : Fin 3 → ℝ) ∈ Qpos →
            Upos ![d, a₁, a₂] - Upos ![c, a₁, a₂] = ∫ t in c..d, F₀ t a₁ a₂ := by
          intro c d a₁ a₂ hc_m hd_m
          rw [← integral_segment_eq_sub hQ_conv hη_cont hUpos_fd hc_m hd_m]
          have hstep : ∀ s : ℝ, ηForm (![c, a₁, a₂] + s • (![d, a₁, a₂] - ![c, a₁, a₂]))
                (![d, a₁, a₂] - ![c, a₁, a₂]) = (d - c) * F₀ (c + (d - c) * s) a₁ a₂ := fun s ↦ by
            have hpt : (![c, a₁, a₂] + s • (![d, a₁, a₂] - ![c, a₁, a₂]) : Fin 3 → ℝ) =
                ![c + (d - c) * s, a₁, a₂] := by ext i; fin_cases i <;> simp [mul_comm s]
            have hdiff : (![d, a₁, a₂] - ![c, a₁, a₂] : Fin 3 → ℝ) = (d - c) • ![1, 0, 0] := by
              ext i; fin_cases i <;> simp
            rw [hpt, hdiff, map_smul, smul_eq_mul, hη_e0]; rfl
          simp_rw [hstep]; rw [intervalIntegral.integral_const_mul, ← smul_eq_mul,
            smul_integral_comp_add_mul (f := fun t ↦ F₀ t a₁ a₂) (d - c) c]; simp
        have hid_n : ∀ n, Upos w - Upos bstar = (∫ t in (εseq n)..(w 0), F₀ t (w 1) (w 2)) +
            (∫ s in (0 : ℝ)..1, ηForm (![εseq n, p 1, p 2] + s • ![0, w 1 - p 1, w 2 - p 2])
              (![0, w 1 - p 1, w 2 - p 2])) - (∫ t in (εseq n)..(r / 2), F₀ t (p 1) (p 2)) :=
          fun n ↦ by
            have hw_vec : (![w 0, w 1, w 2] : Fin 3 → ℝ) = w := by ext i; fin_cases i <;> rfl
            have hv1 := hvert_int (εseq n) (w 0) (w 1) (w 2) (hmem_w n) (hw_vec.symm ▸ hw)
            rw [hw_vec] at hv1
            have hv2 := hvert_int (εseq n) (r / 2) (p 1) (p 2) (hmem_p n) hbstar
            have hh := (integral_segment_eq_sub hQ_conv hη_cont hUpos_fd (hmem_p n) (hmem_w n)).symm
            have hsub_pw : (![εseq n, w 1, w 2] - ![εseq n, p 1, p 2] : Fin 3 → ℝ) =
                ![0, w 1 - p 1, w 2 - p 2] := by ext i; fin_cases i <;> simp
            rw [hsub_pw] at hh; linarith
        have ht_int : ∀ (b a₁ a₂ : ℝ), Tendsto (fun n ↦ ∫ t in (εseq n)..b, F₀ t a₁ a₂) atTop
            (𝓝 (∫ t in (0 : ℝ)..b, F₀ t a₁ a₂)) := fun b a₁ a₂ ↦ by
          have hc : Continuous (fun t ↦ F₀ t a₁ a₂) :=
            hF₀_cont.comp (f := fun t : ℝ ↦ (t, a₁, a₂)) (by fun_prop)
          have hprim : Continuous (fun x ↦ ∫ t in x..b, F₀ t a₁ a₂) := by
            have hneg : Continuous (fun x ↦ -(∫ t in b..x, F₀ t a₁ a₂)) :=
              (continuous_primitive (fun x y ↦ hc.intervalIntegrable x y) b).neg
            exact hneg.congr fun x ↦ by rw [intervalIntegral.integral_symm, neg_neg]
          exact hprim.continuousAt.tendsto.comp hε_tend
        have ht2 : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..1, ηForm
              (![εseq n, p 1, p 2] + s • ![0, w 1 - p 1, w 2 - p 2])
              (![0, w 1 - p 1, w 2 - p 2])) atTop (𝓝 0) := by
          let K : ℝ × ℝ → ℝ := fun q ↦
            ηForm ![q.1, p 1 + q.2 * (w 1 - p 1), p 2 + q.2 * (w 2 - p 2)]
              ![0, w 1 - p 1, w 2 - p 2]
          have hK_cont : Continuous K := (continuous_eval_const _).comp
            (hη_cont.comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop))
          have hw0_ball : (![0, w 1, w 2] : Fin 3 → ℝ) ∈ Metric.ball y₀ r := by
            refine (dist_pi_lt_iff hr).mpr fun i ↦ ?_; fin_cases i
            · change dist (0 : ℝ) (y₀ 0) < r; rw [hy₀_zero, dist_self]; exact hr
            exacts [hw_lt 1, hw_lt 2]
          have hK_zero : ∀ s ∈ Icc (0 : ℝ) 1, K (0, s) = 0 := fun s hs ↦ by
            have hconv_pt : (![0, p 1 + s * (w 1 - p 1), p 2 + s * (w 2 - p 2)] : Fin 3 → ℝ) =
                (1 - s) • y₀ + s • ![0, w 1, w 2] := by
              ext i; fin_cases i
              · change (0 : ℝ) = (1 - s) * y₀ 0 + s * 0; rw [hy₀_zero]; ring
              · change p 1 + s * (w 1 - p 1) = (1 - s) * y₀ 1 + s * w 1; rw [hy₀_1]; ring
              · change p 2 + s * (w 2 - p 2) = (1 - s) * y₀ 2 + s * w 2; rw [hy₀_2]; ring
            have hball_s := hconv_pt.symm ▸ convex_ball y₀ r (Metric.mem_ball_self hr) hw0_ball
              (sub_nonneg.mpr hs.2) hs.1 (by ring)
            simp [K, hη_zero_of_nonpos _ hball_s le_rfl]
          have huc := ((isCompact_Icc (a := (0 : ℝ)) (b := r / 2)).prod
            (isCompact_Icc (a := (0 : ℝ)) (b := 1))).uniformContinuousOn_of_continuous
            hK_cont.continuousOn
          refine Metric.tendsto_nhds.mpr fun ε₀ hε₀ ↦ ?_
          obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε₀ / 2) (half_pos hε₀)
          filter_upwards [hε_tend.eventually (Metric.ball_mem_nhds 0 hδ)] with n hn
          rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos n)] at hn
          have hle_int : ‖∫ s in (0 : ℝ)..1, K (εseq n, s)‖ ≤ ε₀ / 2 * |1 - (0 : ℝ)| := by
            refine norm_integral_le_of_norm_le_const fun s hs ↦ ?_
            rw [uIoc_of_le zero_le_one] at hs
            have hs_cc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
            have hd := hδ_uc (εseq n, s)
              ⟨⟨(hε_pos n).le, ((hε_lt n).trans_le (min_le_right _ _)).le⟩, hs_cc⟩ (0, s)
              ⟨⟨le_rfl, (half_pos hr).le⟩, hs_cc⟩ (by
                rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_self, abs_zero,
                  abs_of_pos (hε_pos n)]; exact max_lt hn hδ)
            rw [hK_zero s hs_cc, Real.dist_eq, sub_zero] at hd; exact hd.le
          have heq_int : (∫ s in (0 : ℝ)..1, ηForm
              (![εseq n, p 1, p 2] + s • ![0, w 1 - p 1, w 2 - p 2])
              (![0, w 1 - p 1, w 2 - p 2])) = ∫ s in (0 : ℝ)..1, K (εseq n, s) :=
            congrArg (fun f ↦ ∫ s in (0 : ℝ)..1, f s) (funext fun s ↦ congrArg
              (fun x ↦ ηForm x ![0, w 1 - p 1, w 2 - p 2]) (by ext i; fin_cases i <;> simp))
          rw [heq_int, Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
          linarith [show |(1 : ℝ) - 0| = 1 by norm_num]
        have hconst_tend : Tendsto (fun _ : ℕ ↦ Upos w - Upos bstar) atTop
            (𝓝 (g w + 0 - Cstar)) :=
          (((ht_int (w 0) (w 1) (w 2)).add ht2).sub (ht_int (r / 2) (p 1) (p 2))).congr
            fun n ↦ (hid_n n).symm
        linarith [tendsto_nhds_unique tendsto_const_nhds hconst_tend]
      exact ((hUpos_fd y hy_Q).add_const (Cstar - Upos bstar)).congr_of_eventuallyEq
        (eventually_of_mem (hQ_open.mem_nhds hy_Q) hg_eq_Upos)
  obtain ⟨ρ, hρ, hball_x⟩ := Metric.isOpen_iff.mp
    (Metric.isOpen_ball.preimage hΨinv_cd.continuous) p (Metric.mem_ball_self hr)
  refine ⟨ρ, hρ, fun x ↦ Real.pi * x 0 + g (Ψinv x), fun x hx ↦ ?_⟩
  have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt
    (x := x)).const_mul Real.pi
  have h2 := (hg_fderiv (Ψinv x) (hball_x hx)).comp x
    ((hΨinv_cd.differentiable (by simp)) x).hasFDerivAt
  refine (h1.add h2).congr_fderiv ?_
  have hid_comp : (fderiv ℝ Ψ (Ψinv x)).comp (fderiv ℝ Ψinv x) =
      ContinuousLinearMap.id ℝ (Fin 3 → ℝ) :=
    (((hΨ_cd.differentiable (by simp)) (Ψinv x)).hasFDerivAt.comp x
      ((hΨinv_cd.differentiable (by simp)) x).hasFDerivAt).unique
      ((hasFDerivAt_id x).congr_of_eventuallyEq (Eventually.of_forall hright))
  ext v
  have hv_id : fderiv ℝ Ψ (Ψinv x) (fderiv ℝ Ψinv x v) = v :=
    congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) ↦ L v) hid_comp
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ωtilde, ηForm, angleForm_apply, sub_apply, hright x, hv_id]
  ring

private lemma exists_local_primitive_frontier {ε η p : Fin 3 → ℝ}
    (h : EuclidTriStructCond ε η) {q : Fin 3} (hp : p ∈ frontier (euclidDegenRegion ε η q)) :
    ∃ r > 0, ∃ U : (Fin 3 → ℝ) → ℝ, ∀ x ∈ Metric.ball p r, HasFDerivAt U (angleForm ε η x) x := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 q
  obtain ⟨r, hr, U', hU'⟩ := exists_local_primitive_frontier_zero (h.comp_perm σ)
    (mem_frontier_degenRegion_comp_perm σ (by simpa [σ] using hp))
  let Lσ : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (σ i)
  refine ⟨r, hr, fun x ↦ U' (Lσ x), fun x hx ↦ ?_⟩
  have hx' : Lσ x ∈ Metric.ball (p ∘ σ) r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr] at hx ⊢; exact fun i ↦ hx (σ i)
  refine ((hU' (Lσ x) hx').comp x Lσ.hasFDerivAt).congr_fderiv ?_
  ext v; simp only [ContinuousLinearMap.comp_apply, angleForm_apply]
  exact fin_sum_angleExt_perm ε η x v σ

private lemma exists_local_primitive {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    (p : Fin 3 → ℝ) : ∃ r > 0, ∃ U : (Fin 3 → ℝ) → ℝ,
      ∀ x ∈ Metric.ball p r, HasFDerivAt U (angleForm ε η x) x := by
  by_cases hadm : IsEuclidTriAdmissible ε η p
  · exact exists_local_primitive_admissible hadm
  · have hcomp : p ∈ {w | IsEuclidTriAdmissible ε η w}ᶜ := hadm
    rw [compl_euclidTriAdmissible_eq_iUnion h, Set.mem_iUnion₂] at hcomp
    obtain ⟨q, _, hq_mem⟩ := hcomp
    by_cases hint : p ∈ interior (euclidDegenRegion ε η q)
    · exact exists_local_primitive_interior h hint
    · exact exists_local_primitive_frontier (q := q) h
        (by rw [frontier, (isClosed_euclidDegenRegion ε η q).closure_eq]; exact ⟨hq_mem, hint⟩)

/-! ### Goursat Bisection and Global Path Independence -/

private noncomputable def lineInt (ε η u v : Fin 3 → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, angleForm ε η (u + t • (v - u)) (v - u)

private lemma lineInt_eq_sum (ε η u v : Fin 3 → ℝ) : lineInt ε η u v =
    ∫ t in (0 : ℝ)..1, ∑ i : Fin 3, euclidAngleExt ε η (u + t • (v - u)) i * (v i - u i) := by
  simp [lineInt]

private lemma lineInt_symm {ε η : Fin 3 → ℝ} (u v : Fin 3 → ℝ) :
    lineInt ε η v u = -lineInt ε η u v := by
  unfold lineInt
  have hsub := integral_comp_sub_left
    (fun t : ℝ ↦ angleForm ε η (u + t • (v - u)) (v - u)) 1 (a := 0) (b := 1)
  rw [sub_self, sub_zero] at hsub; rw [← hsub, ← intervalIntegral.integral_neg]
  congr 1; ext t
  rw [show v + t • (u - v) = u + (1 - t) • (v - u) by module,
    show u - v = -(v - u) by module, map_neg]

private lemma lineInt_midpoint {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η) (a b : Fin 3 → ℝ) :
    let m := (2 : ℝ)⁻¹ • (a + b)
    lineInt ε η a b = lineInt ε η a m + lineInt ε η m b := by
  intro m
  let F : ℝ → ℝ := fun t ↦ angleForm ε η (a + t • (b - a)) (b - a)
  have hF : Continuous F :=
    (continuous_eval_const (b - a)).comp ((continuous_angleForm h).comp (by fun_prop))
  have h1 : lineInt ε η a m = ∫ t in (0 : ℝ)..(1 / 2), F t := by
    have hsm := smul_integral_comp_add_mul (f := F) (1 / 2 : ℝ) 0 (a := (0 : ℝ)) (b := 1)
    simp only [mul_zero, add_zero, mul_one, zero_add] at hsm
    rw [← hsm]; unfold lineInt; rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    congr 1; ext t
    rw [show a + t • (m - a) = a + (1 / 2 * t) • (b - a) by simp [m]; module,
      show m - a = (1 / 2 : ℝ) • (b - a) by simp [m]; module, map_smul, smul_eq_mul]
  have h2 : lineInt ε η m b = ∫ t in (1 / 2 : ℝ)..1, F t := by
    have hsm := smul_integral_comp_add_mul (f := F) (1 / 2 : ℝ) (1 / 2) (a := (0 : ℝ)) (b := 1)
    rw [show (1 / 2 : ℝ) + 1 / 2 * 0 = 1 / 2 by ring,
      show (1 / 2 : ℝ) + 1 / 2 * 1 = 1 by ring] at hsm
    rw [← hsm]; unfold lineInt; rw [smul_eq_mul, ← intervalIntegral.integral_const_mul]
    congr 1; ext t
    rw [show m + t • (b - m) = a + (1 / 2 + 1 / 2 * t) • (b - a) by simp [m]; module,
      show b - m = (1 / 2 : ℝ) • (b - a) by simp [m]; module, map_smul, smul_eq_mul]
  rw [h1, h2]
  exact (integral_add_adjacent_intervals (μ := volume) (hF.intervalIntegrable 0 (1 / 2))
    (hF.intervalIntegrable (1 / 2) 1)).symm

private lemma lineInt_triangle_zero_of_ball {ε η p : Fin 3 → ℝ} {r : ℝ} {U : (Fin 3 → ℝ) → ℝ}
    (h : EuclidTriStructCond ε η) (hU : ∀ x ∈ Metric.ball p r, HasFDerivAt U (angleForm ε η x) x)
    {a b c : Fin 3 → ℝ} (ha : a ∈ Metric.ball p r) (hb : b ∈ Metric.ball p r)
    (hc : c ∈ Metric.ball p r) : lineInt ε η a b + lineInt ε η b c + lineInt ε η c a = 0 := by
  unfold lineInt
  rw [integral_segment_eq_sub (convex_ball p r) (continuous_angleForm h) hU ha hb,
    integral_segment_eq_sub (convex_ball p r) (continuous_angleForm h) hU hb hc,
    integral_segment_eq_sub (convex_ball p r) (continuous_angleForm h) hU hc ha]; ring

private noncomputable def triLoop (ε η : Fin 3 → ℝ)
    (T : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  lineInt ε η T.1 T.2.1 + lineInt ε η T.2.1 T.2.2 + lineInt ε η T.2.2 T.1

private noncomputable def triDiam (T : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  max (dist T.1 T.2.1) (max (dist T.2.1 T.2.2) (dist T.2.2 T.1))

private lemma dist_midpoint_left (x y : Fin 3 → ℝ) :
    dist x ((2 : ℝ)⁻¹ • (x + y)) = dist x y / 2 := by
  rw [dist_eq_norm, dist_eq_norm, show x - (2 : ℝ)⁻¹ • (x + y) = (2 : ℝ)⁻¹ • (x - y) by module,
    norm_smul, Real.norm_of_nonneg (by norm_num)]; ring

private lemma dist_midpoint_right (x y : Fin 3 → ℝ) :
    dist ((2 : ℝ)⁻¹ • (x + y)) y = dist x y / 2 := by
  rw [dist_comm, add_comm, dist_midpoint_left, dist_comm]

private lemma dist_midpoint_mid (x y z : Fin 3 → ℝ) :
    dist ((2 : ℝ)⁻¹ • (x + z)) ((2 : ℝ)⁻¹ • (y + z)) = dist x y / 2 := by
  rw [dist_eq_norm, dist_eq_norm, show (2 : ℝ)⁻¹ • (x + z) - (2 : ℝ)⁻¹ • (y + z) =
    (2 : ℝ)⁻¹ • (x - y) by module, norm_smul, Real.norm_of_nonneg (by norm_num)]; ring

private lemma goursat_bisect_step {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    (T : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    ∃ T' : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ), |triLoop ε η T| ≤ 4 * |triLoop ε η T'| ∧
      triDiam T' ≤ triDiam T / 2 ∧ dist T.1 T'.1 ≤ triDiam T := by
  rcases T with ⟨a, b, c⟩
  let mab := (2 : ℝ)⁻¹ • (a + b); let mbc := (2 : ℝ)⁻¹ • (b + c); let mca := (2 : ℝ)⁻¹ • (c + a)
  let T1 := (a, mab, mca); let T2 := (mab, b, mbc)
  let T3 := (mca, mbc, c); let T4 := (mbc, mca, mab)
  have hsum : triLoop ε η (a, b, c) =
      triLoop ε η T1 + triLoop ε η T2 + triLoop ε η T3 + triLoop ε η T4 := by
    simp only [triLoop, T1, T2, T3, T4]
    rw [lineInt_midpoint h a b, lineInt_midpoint h b c, lineInt_midpoint h c a]
    have hs1 := lineInt_symm (ε := ε) (η := η) mab mca
    have hs2 := lineInt_symm (ε := ε) (η := η) mbc mab
    have hs3 := lineInt_symm (ε := ε) (η := η) mca mbc
    dsimp only [mab, mbc, mca] at hs1 hs2 hs3 ⊢; linarith
  set D := triDiam (a, b, c)
  have hab : dist a b ≤ D := le_max_left _ _
  have hbc : dist b c ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hca : dist c a ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hD_nn : 0 ≤ D := dist_nonneg.trans hab
  have hd_T1 : triDiam T1 ≤ D / 2 := max_le (by rw [dist_midpoint_left]; linarith)
    (max_le (by dsimp [T1, mab, mca]; rw [add_comm a b, dist_midpoint_mid]; linarith)
      (by rw [dist_midpoint_right]; linarith))
  have hd_T2 : triDiam T2 ≤ D / 2 := max_le (by rw [dist_midpoint_right]; linarith)
    (max_le (by rw [dist_midpoint_left]; linarith)
      (by dsimp [T2, mab, mbc]; rw [add_comm b c, dist_midpoint_mid]; linarith))
  have hd_T3 : triDiam T3 ≤ D / 2 := max_le
    (by dsimp [T3, mca, mbc]; rw [add_comm c a, dist_midpoint_mid]; linarith)
    (max_le (by rw [dist_midpoint_right]; linarith) (by rw [dist_midpoint_left]; linarith))
  have hd_T4 : triDiam T4 ≤ D / 2 := max_le
    (by dsimp [T4]; rw [dist_comm]; exact (le_max_left _ _).trans hd_T3)
    (max_le (by dsimp [T4]; rw [dist_comm]; exact ((le_max_left _ _).trans
      (le_max_right _ _)).trans hd_T1)
      (by dsimp [T4]; rw [dist_comm]; exact ((le_max_right _ _).trans
        (le_max_right _ _)).trans hd_T2))
  have hshift1 : dist a T1.1 ≤ D := by simp [T1, hD_nn]
  have hshift2 : dist a T2.1 ≤ D := by dsimp [T2, mab]; rw [dist_midpoint_left]; linarith
  have hshift3 : dist a T3.1 ≤ D := by
    dsimp [T3, mca]; rw [dist_comm, dist_midpoint_right]; linarith
  have hshift4 : dist a T4.1 ≤ D := by
    dsimp [T4, mbc]
    rw [dist_eq_norm, show a - (2 : ℝ)⁻¹ • (b + c) = (2 : ℝ)⁻¹ • ((a - b) + (a - c)) by module,
      norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h1 := norm_add_le (a - b) (a - c)
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm a c] at h1; linarith
  have habs : |triLoop ε η (a, b, c)| ≤
      |triLoop ε η T1| + |triLoop ε η T2| + |triLoop ε η T3| + |triLoop ε η T4| := by
    rw [hsum]; linarith [abs_add_le (triLoop ε η T1 + triLoop ε η T2 + triLoop ε η T3)
      (triLoop ε η T4), abs_add_le (triLoop ε η T1 + triLoop ε η T2) (triLoop ε η T3),
      abs_add_le (triLoop ε η T1) (triLoop ε η T2)]
  by_contra! hnone; dsimp only at hnone
  have hlt_of : ∀ T', triDiam T' ≤ D / 2 → dist a T'.1 ≤ D →
      4 * |triLoop ε η T'| < |triLoop ε η (a, b, c)| := fun T' hd _ ↦ by
    by_contra! hge; linarith [hnone T' hge hd]
  linarith [hlt_of T1 hd_T1 hshift1, hlt_of T2 hd_T2 hshift2,
    hlt_of T3 hd_T3 hshift3, hlt_of T4 hd_T4 hshift4]

private lemma lineInt_triangle_eq_zero {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    (a b c : Fin 3 → ℝ) : lineInt ε η a b + lineInt ε η b c + lineInt ε η c a = 0 := by
  classical
  let step : ((Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)) →
      ((Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)) := fun T ↦ (goursat_bisect_step h T).choose
  have hstep : ∀ T, |triLoop ε η T| ≤ 4 * |triLoop ε η (step T)| ∧
      triDiam (step T) ≤ triDiam T / 2 ∧ dist T.1 (step T).1 ≤ triDiam T :=
    fun T ↦ (goursat_bisect_step h T).choose_spec
  let seq : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) := fun n ↦ step^[n] (a, b, c)
  have hseq_succ : ∀ n, seq (n + 1) = step (seq n) := fun n ↦ Function.iterate_succ_apply' _ n _
  set D := triDiam (a, b, c)
  have hdiam : ∀ n, triDiam (seq n) ≤ D / 2 ^ n := fun n ↦ by
    induction n with
    | zero => simp [seq, D]
    | succ n ih =>
      rw [hseq_succ, pow_succ, ← div_div]
      exact (hstep _).2.1.trans (div_le_div_of_nonneg_right ih (by norm_num))
  have hloop : ∀ n, |triLoop ε η (a, b, c)| ≤ 4 ^ n * |triLoop ε η (seq n)| := fun n ↦ by
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      rw [hseq_succ, pow_succ, mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left (hstep _).1 (by positivity))
  have hdist_succ : ∀ n, dist (seq n).1 (seq (n + 1)).1 ≤ (2 * D) / 2 / 2 ^ n := fun n ↦ by
    rw [hseq_succ, mul_div_cancel_left₀ D two_ne_zero]; exact (hstep _).2.2.trans (hdiam n)
  obtain ⟨p, hp_tend⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hdist_succ)
  have hdist_lim : ∀ n, dist (seq n).1 p ≤ 2 * D / 2 ^ n :=
    dist_le_of_le_geometric_two_of_tendsto hdist_succ hp_tend
  obtain ⟨r, hr, U, hU⟩ := exists_local_primitive h p
  obtain ⟨n, hn⟩ := ((tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two) :
    Tendsto (fun n : ℕ ↦ (3 * D + 1) / 2 ^ n) atTop (𝓝 0)).eventually_lt_const hr).exists
  have hball_of_dist : ∀ x : Fin 3 → ℝ, dist x (seq n).1 ≤ D / 2 ^ n → x ∈ Metric.ball p r := by
    intro x hx
    have hsum : D / 2 ^ n + 2 * D / 2 ^ n ≤ (3 * D + 1) / 2 ^ n := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact Metric.mem_ball.mpr
      (((dist_triangle x (seq n).1 p).trans (add_le_add hx (hdist_lim n))).trans_lt
        (hsum.trans_lt hn))
  have ha_b := hball_of_dist (seq n).1
    (by have : 0 ≤ D := dist_nonneg.trans (le_max_left _ _); simp only [dist_self]; positivity)
  have hb_b := hball_of_dist (seq n).2.1
    (by rw [dist_comm]; exact (le_max_left _ _).trans (hdiam n))
  have hc_b := hball_of_dist (seq n).2.2
    (((le_max_right _ _).trans (le_max_right _ _)).trans (hdiam n))
  have hle0 := hloop n; dsimp only [triLoop] at hle0
  rw [lineInt_triangle_zero_of_ball h hU ha_b hb_b hc_b, abs_zero, mul_zero] at hle0
  exact abs_nonpos_iff.mp hle0

/-- Path-independent line-integral difference identity for `euclidTriEnergyExt` between any two
conformal factor vectors `u, v : Fin 3 → ℝ` under `EuclidTriStructCond`. -/
theorem euclidTriEnergyExt_sub_eq_lineIntegral {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    (u v : Fin 3 → ℝ) :
    euclidTriEnergyExt ε η v - euclidTriEnergyExt ε η u =
      ∫ t in (0 : ℝ)..1, ∑ i : Fin 3, euclidAngleExt ε η (u + t • (v - u)) i * (v i - u i) := by
  rw [← lineInt_eq_sum]
  have htri := lineInt_triangle_eq_zero h 0 u v; have hsym := lineInt_symm (ε := ε) (η := η) 0 v
  have h0u : euclidTriEnergyExt ε η u = lineInt ε η 0 u := by simp [euclidTriEnergyExt, lineInt]
  have h0v : euclidTriEnergyExt ε η v = lineInt ε η 0 v := by simp [euclidTriEnergyExt, lineInt]
  linarith

/-- Under `EuclidTriStructCond`, `euclidTriEnergyExt ε η` has Fréchet derivative
$\sum_i \widetilde{\theta}_i(u)\,\mathrm{d}u_i$ at every point `u : Fin 3 → ℝ`. -/
theorem hasFDerivAt_euclidTriEnergyExt {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    (u : Fin 3 → ℝ) :
    HasFDerivAt (euclidTriEnergyExt ε η)
      (∑ i : Fin 3, euclidAngleExt ε η u i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) u := by
  obtain ⟨r, hr, U, hU⟩ := exists_local_primitive h u
  have hev : euclidTriEnergyExt ε η =ᶠ[𝓝 u] fun v ↦ U v + (euclidTriEnergyExt ε η u - U u) := by
    filter_upwards [Metric.ball_mem_nhds u hr] with v hv
    have hdiff := euclidTriEnergyExt_sub_eq_lineIntegral h u v; rw [← lineInt_eq_sum] at hdiff
    have hseg := integral_segment_eq_sub (convex_ball u r) (continuous_angleForm h) hU
      (Metric.mem_ball_self hr) hv
    change lineInt ε η u v = U v - U u at hseg; linarith
  exact ((hU u (Metric.mem_ball_self hr)).add_const _).congr_of_eventuallyEq hev

/-- Directional evaluation of `fderiv ℝ (euclidTriEnergyExt ε η) u`. -/
lemma fderiv_euclidTriEnergyExt_apply {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    (u v : Fin 3 → ℝ) :
    fderiv ℝ (euclidTriEnergyExt ε η) u v = ∑ i : Fin 3, euclidAngleExt ε η u i * v i := by
  rw [(hasFDerivAt_euclidTriEnergyExt h u).fderiv]; simp [smul_eq_mul]

/-- Under `EuclidTriStructCond`, the extended single-triangle Ricci energy `euclidTriEnergyExt ε η`
is globally $C^1$ (`ContDiff ℝ 1`) on `Fin 3 → ℝ`. -/
theorem contDiff_euclidTriEnergyExt {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η) :
    ContDiff ℝ 1 (euclidTriEnergyExt ε η) :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨angleForm ε η, continuous_angleForm h,
    hasFDerivAt_euclidTriEnergyExt h⟩

/-! ### Global Concavity and Uniform Conformal Shift Law -/

private lemma le_of_deriv_nonpos_off_closed_const :
    ∀ (m : ℕ) (K : Fin m → Set ℝ) (val : Fin m → ℝ) {ψ : ℝ → ℝ} (_ : Continuous ψ)
      (_ : ∀ j, IsClosed (K j)) (_ : ∀ j t, t ∈ K j → ψ t = val j) {a b : ℝ} (_ : a ≤ b)
      (_ : ∀ t ∈ Set.Ioo a b, (∀ j, t ∉ K j) → DifferentiableAt ℝ ψ t ∧ deriv ψ t ≤ 0),
      ψ b ≤ ψ a
  | 0, _, _, ψ, hψ, _, _, a, b, hab, hderiv => by
    rcases eq_or_lt_of_le hab with rfl | _
    · exact le_rfl
    · refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hψ.continuousOn
        (by rw [interior_Icc]
            exact fun t ht ↦ (hderiv t ht (fun j ↦ Fin.elim0 j)).1.differentiableWithinAt)
        (by rw [interior_Icc]; exact fun t ht ↦ (hderiv t ht (fun j ↦ Fin.elim0 j)).2)
        (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  | m + 1, K, val, ψ, hψ, hK, hval, a, b, hab, hderiv => by
    let S : Set ℝ := K (Fin.last m) ∩ Set.Icc a b
    by_cases hSne : S.Nonempty
    · have hS_comp : IsCompact S := isCompact_Icc.inter_left (hK (Fin.last m))
      have ht_min : sInf S ∈ S := hS_comp.sInf_mem hSne
      have ht_max : sSup S ∈ S := hS_comp.sSup_mem hSne
      have h_eq : ψ (sSup S) = ψ (sInf S) :=
        (hval (Fin.last m) _ ht_max.1).trans (hval (Fin.last m) _ ht_min.1).symm
      have hleft : ψ (sInf S) ≤ ψ a :=
        le_of_deriv_nonpos_off_closed_const m (K ∘ Fin.castSucc) (val ∘ Fin.castSucc) hψ
          (fun j ↦ hK (Fin.castSucc j)) (fun j t ht ↦ hval (Fin.castSucc j) t ht) ht_min.2.1
          fun t ht hnot ↦ hderiv t ⟨ht.1, ht.2.trans_le ht_min.2.2⟩ fun j ↦
            Fin.lastCases (fun hlast ↦ not_le_of_gt ht.2
              (csInf_le hS_comp.bddBelow ⟨hlast, ht.1.le, ht.2.le.trans ht_min.2.2⟩)) hnot j
      have hright : ψ b ≤ ψ (sSup S) :=
        le_of_deriv_nonpos_off_closed_const m (K ∘ Fin.castSucc) (val ∘ Fin.castSucc) hψ
          (fun j ↦ hK (Fin.castSucc j)) (fun j t ht ↦ hval (Fin.castSucc j) t ht) ht_max.2.2
          fun t ht hnot ↦ hderiv t ⟨ht_max.2.1.trans_lt ht.1, ht.2⟩ fun j ↦
            Fin.lastCases (fun hlast ↦ not_le_of_gt ht.1
              (le_csSup hS_comp.bddAbove ⟨hlast, ht_max.2.1.trans ht.1.le, ht.2.le⟩)) hnot j
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hSne
      exact le_of_deriv_nonpos_off_closed_const m (K ∘ Fin.castSucc) (val ∘ Fin.castSucc) hψ
        (fun j ↦ hK (Fin.castSucc j)) (fun j t ht ↦ hval (Fin.castSucc j) t ht) hab
        fun t ht hnot ↦ hderiv t ht fun j ↦ Fin.lastCases
          (fun hlast ↦ Set.eq_empty_iff_forall_notMem.mp hSne t ⟨hlast, ht.1.le, ht.2.le⟩) hnot j

private lemma hasDerivAt_angleExt_line {ε η : Fin 3 → ℝ} (x w : Fin 3 → ℝ) {t : ℝ}
    (hadm : IsEuclidTriAdmissible ε η (x + t • w)) :
    HasDerivAt (fun s : ℝ ↦ ∑ i : Fin 3, euclidAngleExt ε η (x + s • w) i * w i)
      (-dotProduct w (euclidTriJacobian ε η (x + t • w) *ᵥ w)) t := by
  have hev : (fun s : ℝ ↦ ∑ i : Fin 3, euclidAngle ε η (x + s • w) i * w i) =ᶠ[𝓝 t]
      fun s : ℝ ↦ ∑ i : Fin 3, euclidAngleExt ε η (x + s • w) i * w i := by
    filter_upwards [((isOpen_euclidTriAdmissible ε η).preimage
      (by fun_prop : Continuous fun s : ℝ ↦ x + s • w)).mem_nhds hadm] with s hs
    exact Finset.sum_congr rfl fun i _ ↦ by rw [euclidAngleExt_of_admissible hs]
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • w) w t :=
    (((hasDerivAt_id t).smul_const w).const_add x).congr_deriv (one_smul _ _)
  have hsum : HasDerivAt (fun s : ℝ ↦ ∑ i : Fin 3, euclidAngle ε η (x + s • w) i * w i)
      (∑ i : Fin 3, -(∑ j : Fin 3, euclidTriJacobian ε η (x + t • w) i j * w j) * w i) t :=
    HasDerivAt.fun_sum fun i _ ↦
      (((hasFDerivAt_euclidAngle hadm i).comp_hasDerivAt t hline).mul_const (w i)).congr_deriv
        (by simp [smul_eq_mul])
  refine (hsum.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  simp only [dotProduct, Matrix.mulVec, neg_mul, Finset.sum_neg_distrib, neg_inj]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma antitone_angleExt_along_line {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    (x w : Fin 3 → ℝ) :
    Antitone (fun t : ℝ ↦ ∑ i : Fin 3, euclidAngleExt ε η (x + t • w) i * w i) := by
  intro a b hab
  let K : Fin 3 → Set ℝ := fun j ↦ {t : ℝ | x + t • w ∈ euclidDegenRegion ε η j}
  have hψ : Continuous (fun t : ℝ ↦ ∑ i : Fin 3, euclidAngleExt ε η (x + t • w) i * w i) := by
    have hc : Continuous (fun t : ℝ ↦ angleForm ε η (x + t • w) w) :=
      (continuous_eval_const w).comp ((continuous_angleForm h).comp (by fun_prop))
    simpa [angleForm_apply] using hc
  have hval : ∀ j t, t ∈ K j →
      (∑ i : Fin 3, euclidAngleExt ε η (x + t • w) i * w i) = Real.pi * w j := fun j t ht ↦ by
    rw [Finset.sum_eq_single j
      (fun i _ hij ↦ by rw [euclidAngleExt_of_mem_degenRegion_of_ne h ht hij, zero_mul])
      (fun hnot ↦ absurd (Finset.mem_univ j) hnot), euclidAngleExt_of_mem_degenRegion ht]
  refine le_of_deriv_nonpos_off_closed_const 3 K (fun j ↦ Real.pi * w j) hψ
    (fun j ↦ (isClosed_euclidDegenRegion ε η j).preimage (by fun_prop)) hval hab fun t _ hnot ↦ ?_
  have hadm : IsEuclidTriAdmissible ε η (x + t • w) := by
    by_contra hna; have hc : x + t • w ∈ {z | IsEuclidTriAdmissible ε η z}ᶜ := hna
    rw [compl_euclidTriAdmissible_eq_iUnion h, Set.mem_iUnion₂] at hc
    obtain ⟨j, _, hj⟩ := hc; exact hnot j hj
  have hhd := hasDerivAt_angleExt_line x w hadm
  have hpsd : 0 ≤ dotProduct w (euclidTriJacobian ε η (x + t • w) *ᵥ w) := by
    simpa [star_trivial] using
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp (euclidTriJacobian_posSemidef h hadm)).2 w
  exact ⟨hhd.differentiableAt, by rw [hhd.deriv]; linarith⟩

/-- Monotonicity of the negated extended angle map: for all `u, v : Fin 3 → ℝ`,
$\sum_i (\widetilde{\theta}_i(v) - \widetilde{\theta}_i(u))(v_i - u_i) \le 0$. -/
theorem euclidAngleExt_inner_sub_nonpos {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    (u v : Fin 3 → ℝ) :
    ∑ i : Fin 3, (euclidAngleExt ε η v i - euclidAngleExt ε η u i) * (v i - u i) ≤ 0 := by
  have hanti := antitone_angleExt_along_line h u (v - u) (zero_le_one' ℝ)
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel, Pi.sub_apply] at hanti
  have hsub : ∑ i : Fin 3, (euclidAngleExt ε η v i - euclidAngleExt ε η u i) * (v i - u i) =
      (∑ i : Fin 3, euclidAngleExt ε η v i * (v i - u i)) -
        ∑ i : Fin 3, euclidAngleExt ε η u i * (v i - u i) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ sub_mul _ _ _
  linarith

/-- Under `EuclidTriStructCond`, the extended single-triangle Euclidean Ricci energy
`euclidTriEnergyExt ε η` is globally concave on `Fin 3 → ℝ`. -/
theorem concaveOn_euclidTriEnergyExt {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η) :
    ConcaveOn ℝ Set.univ (euclidTriEnergyExt ε η) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦ euclidTriEnergyExt ε η (x + t • (y - x))
  have hg_hd : ∀ t : ℝ, HasDerivAt g
      (∑ i : Fin 3, euclidAngleExt ε η (x + t • (y - x)) i * (y i - x i)) t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t :=
      (((hasDerivAt_id t).smul_const (y - x)).const_add x).congr_deriv (one_smul _ _)
    refine ((hasFDerivAt_euclidTriEnergyExt h
      (x + t • (y - x))).comp_hasDerivAt t hline).congr_deriv ?_
    simp [smul_eq_mul]
  have hg_anti : Antitone (deriv g) := fun s t hst ↦ by
    rw [(hg_hd s).deriv, (hg_hd t).deriv]
    simpa [Pi.sub_apply] using antitone_angleExt_along_line h x (y - x) hst
  have hineq := (Antitone.concaveOn_univ_of_deriv (fun t ↦ (hg_hd t).differentiableAt) hg_anti).2
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) ha hb hab
  have hpt : x + b • (y - x) = a • x + b • y := by rw [show a = 1 - b by linarith]; module
  simp only [g, zero_smul, add_zero, one_smul, add_sub_cancel, smul_eq_mul, mul_zero,
    mul_one, zero_add] at hineq
  simpa [hpt, smul_eq_mul] using hineq

/-- Uniform conformal shift law for `euclidTriEnergyExt`: under `EuclidTriStructCond`,
$\mathcal{E}^E(u + c\mathbf{1}) = \mathcal{E}^E(u) + c\pi$ for all `u : Fin 3 → ℝ` and `c : ℝ`. -/
theorem euclidTriEnergyExt_add_const {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    (u : Fin 3 → ℝ) (c : ℝ) :
    euclidTriEnergyExt ε η (fun i ↦ u i + c) = euclidTriEnergyExt ε η u + c * Real.pi := by
  have hdiff := euclidTriEnergyExt_sub_eq_lineIntegral h u (fun i ↦ u i + c)
  have hintegrand : ∀ t : ℝ, (∑ i : Fin 3, euclidAngleExt ε η
      (u + t • ((fun j ↦ u j + c) - u)) i * ((u i + c) - u i)) = c * Real.pi := fun t ↦ by
    have hshift : u + t • ((fun j ↦ u j + c) - u) = fun j ↦ u j + t * c := by
      ext j; simp [smul_eq_mul]
    simp_rw [add_sub_cancel_left, hshift, ← Finset.sum_mul, euclidAngleExt_sum_eq_pi h]; ring
  simp_rw [hintegrand] at hdiff; rw [intervalIntegral.integral_const] at hdiff
  simp only [sub_zero, smul_eq_mul, one_mul] at hdiff; linarith

/-- Local conformal rigidity: if `u` is Euclidean-admissible and
`euclidAngleExt ε η u = euclidAngleExt ε η v`, then `u` and `v` differ by a uniform constant
($u_i - v_i = u_j - v_j$ for all `i, j`). -/
theorem euclidAngleExt_eq_imp_diff_const {ε η u v : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    (hu : IsEuclidTriAdmissible ε η u) (heq : euclidAngleExt ε η u = euclidAngleExt ε η v) :
    ∀ i j : Fin 3, u i - v i = u j - v j := by
  let w : Fin 3 → ℝ := v - u
  let ψ : ℝ → ℝ := fun t ↦ ∑ i : Fin 3, euclidAngleExt ε η (u + t • w) i * w i
  have hanti : Antitone ψ := antitone_angleExt_along_line h u w
  have h01 : ψ 1 = ψ 0 := by simp only [ψ, zero_smul, add_zero, one_smul, w, add_sub_cancel, ← heq]
  have hconst : ∀ t ∈ Icc (0 : ℝ) 1, ψ t = ψ 0 := fun t ht ↦
    le_antisymm (hanti ht.1) (h01 ▸ hanti ht.2)
  have hu0 : IsEuclidTriAdmissible ε η (u + (0 : ℝ) • w) := by simpa using hu
  have hhd := hasDerivAt_angleExt_line u w hu0; rw [zero_smul, add_zero] at hhd
  have hzero : HasDerivWithinAt ψ 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (ψ 0)).congr_of_eventuallyEq
      (eventually_nhdsWithin_iff.mpr (eventually_of_mem (Iio_mem_nhds zero_lt_one)
        fun t ht_lt ht_ge ↦ hconst t ⟨ht_ge, ht_lt.le⟩)) (hconst 0 ⟨le_rfl, zero_le_one⟩)
  have hw_hd : HasDerivWithinAt ψ (-dotProduct w (euclidTriJacobian ε η u *ᵥ w)) (Ici 0) 0 :=
    hhd.hasDerivWithinAt
  have hquad : dotProduct w (euclidTriJacobian ε η u *ᵥ w) = 0 := by
    have := hw_hd.derivWithin (uniqueDiffWithinAt_Ici 0)
    rw [hzero.derivWithin (uniqueDiffWithinAt_Ici 0)] at this; linarith
  intro i j; have hcw := (euclidTriJacobian_quadForm_eq_zero_iff h hu w).mp hquad i j
  simp only [w, Pi.sub_apply] at hcw; linarith

/-- Non-Lipschitz boundary behavior: under `EuclidTriStructCond`, near any
boundary point `u₀ ∈ frontier (euclidDegenRegion ε η i)`, the extended angle map
`u ↦ euclidAngleExt ε η u i` is not Lipschitz on any open ball `Metric.ball u₀ r` (`0 < r`). -/
theorem not_lipschitzOnWith_euclidAngleExt {ε η u₀ : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    {i : Fin 3} (hu₀ : u₀ ∈ frontier (euclidDegenRegion ε η i)) {r : ℝ} (hr : 0 < r)
    (K : NNReal) : ¬ LipschitzOnWith K (fun u ↦ euclidAngleExt ε η u i) (Metric.ball u₀ r) := by
  intro hLip
  have : (𝓝[{u | IsEuclidTriAdmissible ε η u}] u₀).NeBot :=
    nhdsWithin_euclidTriAdmissible_neBot_of_frontier h hu₀
  have hball : ∀ᶠ u in 𝓝[{u | IsEuclidTriAdmissible ε η u}] u₀, u ∈ Metric.ball u₀ r :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds u₀ hr)
  have hbig : ∀ᶠ u in 𝓝[{u | IsEuclidTriAdmissible ε η u}] u₀,
      (K : ℝ) + 1 ≤ euclidTriJacobian ε η u i i :=
    (tendsto_euclidTriJacobian_diag_atTop_of_frontier h hu₀).eventually (eventually_ge_atTop _)
  obtain ⟨u, hu_ball, hu_big, hu_adm⟩ := (hball.and (hbig.and eventually_mem_nhdsWithin)).exists
  let ei : Fin 3 → ℝ := Pi.single i 1
  have hei_norm : ‖ei‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
    by_cases hj : j = i <;> simp [ei, hj]
  let g : ℝ → ℝ := fun t ↦ euclidAngleExt ε η (u + t • ei) i
  have hu0 : IsEuclidTriAdmissible ε η (u + (0 : ℝ) • ei) := by simpa using hu_adm
  have hgd : HasDerivAt g (-euclidTriJacobian ε η u i i) 0 := by
    refine (hasDerivAt_angleExt_line u ei hu0 |>.congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · simp only [ei, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, g]
    · rw [zero_smul, add_zero]
      simp only [dotProduct, Matrix.mulVec, ei, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_mul, one_mul, zero_mul]
  have hs : {t : ℝ | u + t • ei ∈ Metric.ball u₀ r} ∈ 𝓝 (0 : ℝ) :=
    (Metric.isOpen_ball.preimage (by fun_prop)).mem_nhds (by simpa using hu_ball)
  have hg_lip : LipschitzOnWith K g {t : ℝ | u + t • ei ∈ Metric.ball u₀ r} :=
    LipschitzOnWith.of_dist_le_mul fun s hs_m t ht_m ↦ by
      have hd : dist (u + s • ei) (u + t • ei) ≤ dist s t := by
        rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, ← dist_eq_norm]
        exact mul_le_of_le_one_right dist_nonneg hei_norm
      exact (hLip.dist_le_mul (u + s • ei) hs_m (u + t • ei) ht_m).trans
        (mul_le_mul_of_nonneg_left hd K.coe_nonneg)
  have hleK := norm_deriv_le_of_lipschitzOn hs hg_lip
  rw [hgd.deriv, norm_neg, Real.norm_eq_abs] at hleK
  linarith [le_abs_self (euclidTriJacobian ε η u i i)]

/-! ### Concrete `[Nontrivial]` and Sharpness Witnesses -/

/-- Witness: on the equilateral admissible triangle ($\varepsilon \equiv 1, \eta \equiv 1,
u \equiv 0$), every extended inner angle equals $\pi / 3$. -/
lemma euclidAngleExt_equilateral (i : Fin 3) :
    euclidAngleExt (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) i = Real.pi / 3 := by
  rw [euclidAngleExt_of_admissible isEuclidTriAdmissible_equilateral, euclidAngle_equilateral]

/-- Degenerate angle witness: for unit vertex-scaling weights ($\varepsilon \equiv 0,
\eta \equiv 1$) at $u = (0, 0, -2) \in V_2$, `euclidAngleExt` equals $\pi$ at vertex `2` and `0`
at vertex `0`. -/
lemma euclidAngleExt_vertexScaling_degenerate :
    euclidAngleExt (fun _ ↦ 0) (fun _ ↦ 1) ![0, 0, -2] 2 = Real.pi ∧
      euclidAngleExt (fun _ ↦ 0) (fun _ ↦ 1) ![0, 0, -2] 0 = 0 := by
  have hcond : EuclidTriStructCond (fun _ ↦ 0) (fun _ ↦ 1) :=
    euclidTriStructCond_iff.mpr ⟨fun _ ↦ Or.inl rfl, fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  exact ⟨euclidAngleExt_of_mem_degenRegion mem_euclidDegenRegion_vertexScaling_witness,
    euclidAngleExt_of_mem_degenRegion_of_ne hcond mem_euclidDegenRegion_vertexScaling_witness
      (by decide)⟩

/-- Explicit boundary witness: for unit vertex-scaling weights ($\varepsilon \equiv 0,
\eta \equiv 1$), $u_0 = (0, 0, -\log 4)$ lies on `frontier (euclidDegenRegion ... 2)`, witnessing
non-vacuity of the boundary blowup theorems. -/
lemma mem_frontier_vertexScaling_witness :
    ![0, 0, -Real.log 4] ∈ frontier (euclidDegenRegion (fun _ ↦ 0) (fun _ ↦ 1) 2) := by
  have hcond : EuclidTriStructCond (fun _ ↦ 0) (fun _ ↦ 1) :=
    euclidTriStructCond_iff.mpr ⟨fun _ ↦ Or.inl rfl, fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  have hcoeff : 0 < euclidDegenCoeff (fun _ ↦ 0) (fun _ ↦ 1) 2 := by
    rw [euclidDegenCoeff_def]; norm_num
  rw [mem_frontier_euclidDegenRegion_iff hcond hcoeff]
  simp only [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ← euclidDegenThreshold_unique hcond hcoeff, ite_self]
  have hlog : Real.exp (-Real.log 4) = 1 / 4 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hl_eq : ∀ k : Fin 3, (k = 0 ∨ k = 1) →
      euclidEdgeLen (fun _ ↦ 0) (fun _ ↦ 1)
        (Function.update (fun _ : Fin 3 ↦ (0 : ℝ)) 2 (-Real.log 4)) k = Real.sqrt 2 / 2 := by
    intro k hk
    have hsq : euclidEdgeLenSq (fun _ ↦ 0) (fun _ ↦ 1)
        (Function.update (fun _ : Fin 3 ↦ (0 : ℝ)) 2 (-Real.log 4)) k = 1 / 2 := by
      rw [euclidEdgeLenSq_def]; rcases hk with rfl | rfl
      · rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
          Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), Function.update_self, zero_add, hlog]
        simp only [zero_mul, mul_one, zero_add]; norm_num
      · rw [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
          Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2), Function.update_self, add_zero, hlog]
        simp only [zero_mul, mul_one, zero_add]; norm_num
    rw [euclidEdgeLen_def, hsq, one_div, Real.sqrt_inv]; field_simp; rw [Real.sq_sqrt (by norm_num)]
  change euclidEdgeLen (fun _ ↦ 0) (fun _ ↦ 1)
      (Function.update (fun _ : Fin 3 ↦ (0 : ℝ)) 2 (-Real.log 4)) 0 +
    euclidEdgeLen (fun _ ↦ 0) (fun _ ↦ 1)
      (Function.update (fun _ : Fin 3 ↦ (0 : ℝ)) 2 (-Real.log 4)) 1 =
    euclidEdgeLen (fun _ ↦ 0) (fun _ ↦ 1)
      (Function.update (fun _ : Fin 3 ↦ (0 : ℝ)) 2 (-Real.log 4)) 2
  rw [hl_eq 0 (Or.inl rfl), hl_eq 1 (Or.inr rfl), euclidEdgeLen_def, euclidEdgeLenSq_def]
  simp only [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
    Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), mul_zero, Real.exp_zero,
    add_zero, zero_add, mul_one]; ring

/-- Sharpness witness: `euclidTriEnergyExt` is concave (`concaveOn_euclidTriEnergyExt`) on
`Fin 3 → ℝ` but NEVER strictly concave on `Set.univ`, because it is affine along uniform conformal
shifts $u \mapsto u + c\mathbf{1}$. -/
lemma not_strictConcaveOn_euclidTriEnergyExt {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η) :
    ¬ StrictConcaveOn ℝ Set.univ (euclidTriEnergyExt ε η) := by
  intro hsc
  have hlt := hsc.2 (Set.mem_univ (0 : Fin 3 → ℝ)) (Set.mem_univ (fun _ : Fin 3 ↦ (2 : ℝ)))
    (by intro heq; have := congrFun heq 0; norm_num at this)
    (by positivity : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < 1 / 2) (by ring)
  rw [show (1 / 2 : ℝ) • (0 : Fin 3 → ℝ) + (1 / 2 : ℝ) • (fun _ : Fin 3 ↦ (2 : ℝ)) =
      fun i ↦ (0 : Fin 3 → ℝ) i + 1 by ext i; simp,
    show (fun _ : Fin 3 ↦ (2 : ℝ)) = fun i ↦ (0 : Fin 3 → ℝ) i + 2 by ext i; simp,
    euclidTriEnergyExt_add_const h, euclidTriEnergyExt_add_const h, euclidTriEnergyExt_zero] at hlt
  simp only [smul_eq_mul, zero_add] at hlt; linarith

end DiscreteConformal
