/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticCriticalSet.HolderBound

import PaperLib.Analysis.EllipticCriticalSet.Counterexample
import PaperLib.Analysis.EllipticCriticalSet.HuangJiangProof

/-!
# The Huang–Jiang Critical-Set Theorem and Unconditional Corollaries

This module pairs a connected-domain unique-continuation propagation lemma for contained-subball
$L^2$-oscillation doubling with the proved Huang–Jiang theorem (2023) on codimension-two Hausdorff
measure bounds for critical sets of divergence-form elliptic equations
$\mathrm{div}(A \nabla u) = 0$ with uniformly elliptic $\alpha$-Hölder coefficients, and derives
the full suite of unconditional corollaries under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Connected-domain unique continuation**:
   `eqOn_of_isPreconnected_hasSubballL2DoublingOn` and
   `exists_ne_on_ball_of_isPreconnected_hasSubballL2DoublingOn` propagate constancy (and
   equivalently non-constancy) of any continuous function satisfying `HasSubballL2DoublingOn` on a
   connected open domain $U$ across every open subball $B_r(x_0) \subseteq U$ ($r > 0$).
2. **Canonical Huang–Jiang theorem**:
   `huangJiang_holder_criticalSet_bound` asserts the scale-normalized unit-ball estimate
   $\mathcal{H}^{d-2}(\mathcal{C}(u, B_4(0)) \cap B_1(0)) \le C(d, \lambda_0, \alpha, M, N_0)$
   for $d \ge 2$, $\lambda_0 \in (0, 1]$, $\alpha \in (0, 1)$, $M \ge 0$, and $N_0 \ge 0$.
3. **Unconditional parameter, classical, geometric, and compact-domain corollaries**:
   unconditional `PaperLib.Analysis.EllipticCriticalSet.HasUniformCriticalSetBound` across all
   $d \ge 2$ and $\alpha \in (0, 1]$, Cheeger–Naber–Valtorta Lipschitz ($\alpha = 1$) and classical
   harmonic ($A \equiv I_d$) estimates, singular-set and planar cardinality bounds, single-constant,
   subball-doubling, and two-constant forms, scale-normalized, bounded-radius, and fixed-radius
   arbitrary-ball bounds, $C^1$-diffeomorphism, boundary-collar, and finite-covering estimates, and
   local codimension-two Hausdorff finiteness (planar finiteness at $d = 2$) on compact subsets of
   connected open domains.

## Main declarations

- `eqOn_of_isPreconnected_hasSubballL2DoublingOn`,
  `exists_ne_on_ball_of_isPreconnected_hasSubballL2DoublingOn`: connected-domain
  unique-continuation propagation of constancy and non-constancy under contained-subball $L^2$
  doubling.
- `huangJiang_holder_criticalSet_bound`: Huang–Jiang Hölder critical-set bound (2023).
- `hasUniformCriticalSetBound_of_two_le`, `cheegerNaberValtorta_lipschitz_criticalSet_bound`,
  `exists_harmonic_criticalSet_bound`: unconditional
  `PaperLib.Analysis.EllipticCriticalSet.HasUniformCriticalSetBound` for $d \ge 2$ and
  $\alpha \in (0, 1]$, Lipschitz, and harmonic critical-set bounds.
- `exists_singularSet_bound`, `exists_planar_criticalSet_finite_and_ncard_le`,
  `exists_singleConst_criticalSet_bound`, `exists_subball_criticalSet_bound`,
  `exists_twoConst_criticalSet_bound`: singular-set, planar cardinality, and parameter-variant
  unit-ball bounds for all $\alpha \in (0, 1]$.
- `exists_scaleNorm_ball_criticalSet_bound`, `exists_boundedRadius_ball_criticalSet_bound`,
  `exists_ball_criticalSet_bound`, `exists_diffeo_criticalSet_bound`,
  `exists_collar_boundaryCriticalSet_bound`, `exists_finset_ball_criticalSet_bound`,
  `exists_finset_collar_boundaryCriticalSet_bound`: scale-invariant arbitrary-ball, diffeomorphism,
  boundary-collar, and finite-covering bounds.
- `hausdorffMeasure_ellipticCriticalSet_inter_compact_lt_top`,
  `finite_ellipticCriticalSet_inter_compact_two`: local codimension-two finiteness and planar
  finiteness on compact subsets of connected open domains.

## References

- J. Cheeger and A. Naber, *Quantitative Stratification and the Regularity of Harmonic Maps and
  Minimal Currents*, Comm. Pure Appl. Math. 66 (2013), no. 6, 965–990.
  DOI: 10.1002/cpa.21446.
- J. Cheeger, A. Naber, and D. Valtorta, *Critical Sets of Elliptic Equations*,
  Comm. Pure Appl. Math. 68 (2015), no. 2, 173–209. DOI: 10.1002/cpa.21518.
- Q. Han and F. Lin, *Elliptic Partial Differential Equations*, Courant Lecture Notes,
  American Mathematical Society, 2000. DOI: 10.1090/cln/001. ISBN: 9780821826911.
- Y. Huang and W. Jiang, *Volume estimates for singular sets and critical sets of elliptic
  equations with Hölder coefficients*, arXiv:2309.08089, 2023.
- A. Logunov, *Nodal sets of Laplace eigenfunctions: polynomial upper estimates of the Hausdorff
  measure*, Ann. of Math. (2) 187 (2018), no. 1, 221–239. DOI: 10.4007/annals.2018.187.1.4.
- L. Simon, *Theorems on Regularity and Singularity of Energy Minimizing Maps*,
  Birkhäuser, 1996. DOI: 10.1007/978-3-0348-9193-6. ISBN: 9783764353971.
-/

public section

namespace PaperLib.Analysis.EllipticCriticalSet

section ConnectedUniqueContinuation

open MeasureTheory Metric Set

/-- Connected-domain unique continuation of constancy from contained-subball $L^2$-oscillation
doubling: if a continuous function $u$ on an open preconnected set $U \subseteq \mathbb{R}^d$
satisfies `HasSubballL2DoublingOn u U D₀` and takes a constant value $c$ on some open ball
$B_r(x_0) \subseteq U$ ($r > 0$), then $u(y) = c$ for every $y \in U$. -/
theorem eqOn_of_isPreconnected_hasSubballL2DoublingOn {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ} {D₀ c : ℝ}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (hu_cont : ContinuousOn u U)
    (hdoub : HasSubballL2DoublingOn u U D₀) {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hr : 0 < r) (hball : ball x₀ r ⊆ U) (hconst : ∀ y ∈ ball x₀ r, u y = c) :
    ∀ y ∈ U, u y = c := by
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    {x ∈ U | ∃ ρ > 0, ball x ρ ⊆ U ∧ ∀ y ∈ ball x ρ, u y = c}
  have hx₀_ball : x₀ ∈ ball x₀ r := mem_ball_self hr
  have hx₀_S : x₀ ∈ S := ⟨hball hx₀_ball, r, hr, hball, hconst⟩
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    rintro x ⟨_, ρ, hρ_pos, hbρ_U, hbρ_c⟩
    refine ⟨ρ, hρ_pos, fun y hy ↦ ?_⟩
    have hρ'_pos : 0 < ρ - dist y x := sub_pos.mpr (mem_ball.mp hy)
    have hsub : ball y (ρ - dist y x) ⊆ ball x ρ := fun z hz ↦ by
      rw [mem_ball] at hz ⊢; linarith [dist_triangle z y x]
    exact ⟨hbρ_U hy, ρ - dist y x, hρ'_pos, hsub.trans hbρ_U, fun w hw ↦ hbρ_c w (hsub hw)⟩
  have hS_cl : closure S ∩ U ⊆ S := by
    rintro x ⟨hx_cl, hx_U⟩
    obtain ⟨R, hR_pos, hBR_U⟩ := Metric.isOpen_iff.mp hU_open x hx_U
    let ρ : ℝ := R / 4
    have hρ_pos : 0 < ρ := by positivity
    have hball_x : ball x (4 * ρ) ⊆ U := by
      rw [show 4 * ρ = R by dsimp only [ρ]; ring]
      exact hBR_U
    obtain ⟨z, hz_S, hxz⟩ := Metric.mem_closure_iff.mp hx_cl (2 * ρ) (by positivity)
    have hz_2ρ : z ∈ ball x (2 * ρ) := by rwa [mem_ball, dist_comm]
    obtain ⟨_, δ, hδ_pos, _, hδ_c⟩ := hz_S
    let δ' : ℝ := min δ ρ
    have hδ'_pos : 0 < δ' := lt_min hδ_pos hρ_pos
    have hδ'_le : δ' ≤ ρ := min_le_right _ _
    have huz : u z = c := hδ_c z (mem_ball_self hδ_pos)
    have hzero : (∫ y in ball z δ', (u y - u z) ^ 2) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
        rw [hδ_c y (ball_subset_ball (min_le_left _ _) hy), huz, sub_self, zero_pow two_ne_zero]
    have hdoub_x : HasNormalizedBallL2DoublingOn u x ρ (doublingFreqOfConst D₀) :=
      (hdoub.mono_set hball_x).hasNormalizedBallL2DoublingOn hρ_pos
    have heq := eqOn_ball_four_mul_of_setIntegral_sub_sq_eq_zero hdoub_x (hu_cont.mono hball_x)
      hz_2ρ hδ'_pos hδ'_le hzero
    have hux : u x = c := (heq z (ball_subset_ball (by linarith) hz_2ρ)).symm.trans huz
    exact ⟨hx_U, 4 * ρ, by positivity, hball_x, fun y hy ↦ (heq y hy).trans hux⟩
  have hU_sub : U ⊆ S ∪ (closure S)ᶜ := fun y hy ↦ by
    by_cases hyc : y ∈ closure S
    · exact Or.inl (hS_cl ⟨hyc, hy⟩)
    · exact Or.inr hyc
  have hdisj : Disjoint S (closure S)ᶜ := Set.disjoint_compl_right_iff_subset.mpr subset_closure
  have hU_in_S : U ⊆ S :=
    hU_conn.subset_left_of_subset_union hS_open isClosed_closure.isOpen_compl hdisj hU_sub
      ⟨x₀, hball hx₀_ball, hx₀_S⟩
  intro y hy
  obtain ⟨_, ry, hry, _, hyc⟩ := hU_in_S hy
  exact hyc y (mem_ball_self hry)

/-- Connected-domain unique continuation of non-constancy from contained-subball $L^2$-oscillation
doubling: if a continuous function $u$ on an open preconnected set $U \subseteq \mathbb{R}^d$
satisfies `HasSubballL2DoublingOn u U D₀` and is non-constant on $U$, then $u$ is non-constant on
every open ball $B_r(x_0) \subseteq U$ with $r > 0$. -/
theorem exists_ne_on_ball_of_isPreconnected_hasSubballL2DoublingOn {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ} {D₀ : ℝ}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (hu_cont : ContinuousOn u U)
    (hdoub : HasSubballL2DoublingOn u U D₀) (hnc : ∃ x ∈ U, ∃ y ∈ U, u x ≠ u y)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r) (hball : ball x₀ r ⊆ U) :
    ∃ x ∈ ball x₀ r, ∃ y ∈ ball x₀ r, u x ≠ u y := by
  by_contra hconst
  push Not at hconst
  have hU_const := eqOn_of_isPreconnected_hasSubballL2DoublingOn hU_open hU_conn hu_cont hdoub
    hr hball (fun y hy ↦ hconst y hy x₀ (mem_ball_self hr))
  obtain ⟨p, hp, q, hq, hne⟩ := hnc
  exact hne ((hU_const p hp).trans (hU_const q hq).symm)

end ConnectedUniqueContinuation

section HuangJiangTheoremAndCorollaries

open MeasureTheory Metric Set Finset
open scoped ContDiff ENNReal NNReal

/-!
### Canonical Huang–Jiang Critical-Set Theorem

For uniformly elliptic divergence-form equations $\mathrm{div}(A \nabla u) = 0$ with merely
$\alpha$-Hölder coefficients ($\alpha \in (0, 1)$), classical Almgren frequency monotonicity fails
because the Rellich–Pohozaev identity acquires non-differentiable coefficient errors. Huang and
Jiang (2023, *Volume estimates for singular sets and critical sets of elliptic equations with
Hölder coefficients*) established the uniform interior codimension-two Hausdorff measure bound
below via multi-scale harmonic approximation, quantitative stratification, and neck-region
decompositions.
-/

/-- **Huang–Jiang Hölder critical-set bound** (Huang–Jiang 2023): for every dimension $d \ge 2$ and
all parameters $\lambda_0 \in (0, 1]$, $\alpha \in (0, 1)$, $M \ge 0$, and $N_0 \ge 0$, there exists
a structural constant $C = C(d, \lambda_0, \alpha, M, N_0) > 0$ such that
$\mathcal{H}^{d-2}(\mathcal{C}(u, B_4(0)) \cap B_1(0)) \le C$ for every symmetric
$(\lambda_0, \lambda_0^{-1})$-uniformly elliptic, entrywise $(\alpha, M)$-Hölder matrix field $A$
on $B_4(0) \subseteq \mathbb{R}^d$ and every non-constant weak solution $u$ of
$\mathrm{div}(A \nabla u) = 0$ on $B_4(0)$ satisfying normalized ball $L^2$-oscillation doubling at
$(0, 1)$ with frequency parameter $N_0$. -/
theorem huangJiang_holder_criticalSet_bound {d : ℕ} (hd : 2 ≤ d)
    {lam α M N₀ : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1)
    (hα_pos : 0 < α) (hα_lt : α < 1) (hM : 0 ≤ M) (hN₀ : 0 ≤ N₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (u : EuclideanSpace ℝ (Fin d) → ℝ),
        IsUniformlyEllipticMatrixField lam A (ball 0 4) →
        HasHolderMatrixBound α M A (ball 0 4) →
        IsWeakDivFormSolutionOn A u (ball 0 4) →
        HasNormalizedBallL2DoublingOn u 0 1 N₀ →
        (∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4,
          ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4, u x ≠ u y) →
        μH[(d - 2 : ℝ)] (ellipticCriticalSet u (ball 0 4) ∩ ball 0 1) ≤ ENNReal.ofReal C :=
  huangJiang_holder_criticalSet_bound_proof hd hlam_pos hlam_le hα_pos hα_lt hM hN₀

/-- Unconditional fixed-parameter unit-ball critical-set bound `HasUniformCriticalSetBound` for
all $d \ge 2$, $\lambda_0 \in (0, 1]$, $\alpha \in (0, 1]$ (including Lipschitz coefficients),
$M \ge 0$, and $N_0 \ge 0$. -/
theorem hasUniformCriticalSetBound_of_two_le {d : ℕ} (hd : 2 ≤ d) {lam α M N₀ : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hM : 0 ≤ M) (hN₀ : 0 ≤ N₀) : HasUniformCriticalSetBound d lam α M N₀ :=
  hasUniformCriticalSetBound_of_forall_lt_one hα_pos hα_le hM
    fun _ hα'_pos hα'_lt _ hM' ↦
      hasUniformCriticalSetBound_iff.mpr
        ⟨hd, huangJiang_holder_criticalSet_bound hd hlam_pos hlam_le hα'_pos hα'_lt hM' hN₀⟩

/-- **Cheeger–Naber–Valtorta Lipschitz critical-set bound** ($\alpha = 1$): uniform unit-ball
codimension-two critical-set estimate for divergence-form elliptic equations with symmetric
uniformly elliptic, entrywise $L$-Lipschitz coefficients ($d \ge 2$). -/
theorem cheegerNaberValtorta_lipschitz_criticalSet_bound {d : ℕ} (hd : 2 ≤ d)
    {lam L N₀ : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) (hL : 0 ≤ L) (hN₀ : 0 ≤ N₀) :
    HasUniformCriticalSetBound d lam 1 L N₀ :=
  hasUniformCriticalSetBound_of_two_le hd hlam_pos hlam_le zero_lt_one le_rfl hL hN₀

/-- Classical harmonic critical-set bound ($A \equiv I_d$): for $d \ge 2$ and $N_0 \ge 0$, there
exists $C = C(d, N_0) > 0$ bounding $\mathcal{H}^{d-2}(\mathcal{C}(u, B_4(0)) \cap B_1(0)) \le C$
for every non-constant $C^2$ harmonic function $u$ on $B_4(0) \subseteq \mathbb{R}^d$ satisfying
normalized ball $L^2$-oscillation doubling at $(0, 1)$ with parameter $N_0$. -/
theorem exists_harmonic_criticalSet_bound {d : ℕ} (hd : 2 ≤ d) {N₀ : ℝ} (hN₀ : 0 ≤ N₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ),
        ContDiffOn ℝ 2 u (ball 0 4) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4,
          ∑ i : Fin d,
            fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1)) x
              (EuclideanSpace.single i 1) = 0) →
        HasNormalizedBallL2DoublingOn u 0 1 N₀ →
        (∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4,
          ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4, u x ≠ u y) →
        μH[(d - 2 : ℝ)] (ellipticCriticalSet u (ball 0 4) ∩ ball 0 1) ≤ ENNReal.ofReal C := by
  obtain ⟨_, C, hC_pos, hC⟩ := hasUniformCriticalSetBound_iff.mp
    (cheegerNaberValtorta_lipschitz_criticalSet_bound hd zero_lt_one le_rfl le_rfl hN₀)
  exact ⟨C, hC_pos, fun u hu_c2 hlap hdoub hnc ↦
    hC (fun _ ↦ 1) u (isUniformlyEllipticMatrixField_one d (ball 0 4))
      (hasHolderMatrixBound_const zero_lt_one le_rfl 1 (ball 0 4))
      (isWeakDivFormSolutionOn_one_of_laplacian_eq_zero isOpen_ball hu_c2 hlap) hdoub hnc⟩

/-- Unconditional singular-set codimension-two Hausdorff measure bound for all $d \ge 2$ and
$\alpha \in (0, 1]$: $\mathcal{H}^{d-2}(\mathcal{S}(u, B_4(0)) \cap B_1(0)) \le C$. -/
theorem exists_singularSet_bound {d : ℕ} (hd : 2 ≤ d) {lam α M N₀ : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hM : 0 ≤ M) (hN₀ : 0 ≤ N₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (u : EuclideanSpace ℝ (Fin d) → ℝ),
        IsUniformlyEllipticMatrixField lam A (ball 0 4) →
        HasHolderMatrixBound α M A (ball 0 4) →
        IsWeakDivFormSolutionOn A u (ball 0 4) →
        HasNormalizedBallL2DoublingOn u 0 1 N₀ →
        (∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4,
          ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4, u x ≠ u y) →
        μH[(d - 2 : ℝ)] (ellipticSingularSet u (ball 0 4) ∩ ball 0 1) ≤ ENNReal.ofReal C :=
  (hasUniformCriticalSetBound_of_two_le hd hlam_pos hlam_le hα_pos hα_le hM
    hN₀).exists_singularSet_bound

/-- Unconditional planar critical-set finiteness and explicit floor cardinality bound ($d = 2$,
$\alpha \in (0, 1]$): $\mathcal{C}(u, B_4(0)) \cap B_1(0)$ is finite with cardinality at most
$\lfloor C \rfloor$. -/
theorem exists_planar_criticalSet_finite_and_ncard_le {lam α M N₀ : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hM : 0 ≤ M) (hN₀ : 0 ≤ N₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
        (u : EuclideanSpace ℝ (Fin 2) → ℝ),
        IsUniformlyEllipticMatrixField lam A (ball 0 4) →
        HasHolderMatrixBound α M A (ball 0 4) →
        IsWeakDivFormSolutionOn A u (ball 0 4) →
        HasNormalizedBallL2DoublingOn u 0 1 N₀ →
        (∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 4,
          ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 4, u x ≠ u y) →
        (ellipticCriticalSet u (ball 0 4) ∩ ball 0 1).Finite ∧
          (ellipticCriticalSet u (ball 0 4) ∩ ball 0 1).ncard ≤ ⌊C⌋₊ :=
  (hasUniformCriticalSetBound_of_two_le le_rfl hlam_pos hlam_le hα_pos hα_le hM
    hN₀).exists_finite_and_ncard_le_two

/-- Unconditional single-constant critical-set bound for $d \ge 2$, $\alpha \in (0, 1]$,
$\Lambda \ge 1$, and $N_0 \ge 0$, uniform over all $\lambda_0 > 0$ and $M$ satisfying
$\lambda_0^{-1} \le \Lambda$ and $M \le \Lambda$. -/
theorem exists_singleConst_criticalSet_bound {d : ℕ} (hd : 2 ≤ d) {α Λ N₀ : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hΛ : 1 ≤ Λ) (hN₀ : 0 ≤ N₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (lam M : ℝ) (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (u : EuclideanSpace ℝ (Fin d) → ℝ),
        0 < lam → lam⁻¹ ≤ Λ → M ≤ Λ →
        IsUniformlyEllipticMatrixField lam A (ball 0 4) →
        HasHolderMatrixBound α M A (ball 0 4) →
        IsWeakDivFormSolutionOn A u (ball 0 4) →
        HasNormalizedBallL2DoublingOn u 0 1 N₀ →
        (∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4,
          ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4, u x ≠ u y) →
        μH[(d - 2 : ℝ)] (ellipticCriticalSet u (ball 0 4) ∩ ball 0 1) ≤ ENNReal.ofReal C := by
  have hΛ_pos : 0 < Λ := zero_lt_one.trans_le hΛ
  exact exists_singleConst_criticalSet_bound_of_hasUniformCriticalSetBound hΛ
    (hasUniformCriticalSetBound_of_two_le hd (inv_pos.mpr hΛ_pos) (inv_le_one_of_one_le₀ hΛ)
      hα_pos hα_le hΛ_pos.le hN₀)

/-- Unconditional contained-subball doubling critical-set bound on $B_4(0) \subseteq \mathbb{R}^d$
for all $d \ge 2$, $\alpha \in (0, 1]$, and $D_0 \in \mathbb{R}$. -/
theorem exists_subball_criticalSet_bound {d : ℕ} (hd : 2 ≤ d) {lam α M : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hM : 0 ≤ M) (D₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (u : EuclideanSpace ℝ (Fin d) → ℝ),
        IsUniformlyEllipticMatrixField lam A (ball 0 4) →
        HasHolderMatrixBound α M A (ball 0 4) →
        IsWeakDivFormSolutionOn A u (ball 0 4) →
        HasSubballL2DoublingOn u (ball 0 4) D₀ →
        (∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4,
          ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4, u x ≠ u y) →
        μH[(d - 2 : ℝ)] (ellipticCriticalSet u (ball 0 4) ∩ ball 0 1) ≤ ENNReal.ofReal C :=
  exists_subball_criticalSet_bound_of_hasUniformCriticalSetBound D₀
    (hasUniformCriticalSetBound_of_two_le hd hlam_pos hlam_le hα_pos hα_le hM
      (doublingFreqOfConst_nonneg D₀))

/-- Unconditional two-constant $(\lambda_*, \Lambda_*)$ ellipticity critical-set bound on
$B_4(0) \subseteq \mathbb{R}^d$ for $d \ge 2$, $0 < \lambda_* \le \Lambda_*$, and
$\alpha \in (0, 1]$. -/
theorem exists_twoConst_criticalSet_bound {d : ℕ} (hd : 2 ≤ d) {lam_lo lam_hi α M N₀ : ℝ}
    (hlo : 0 < lam_lo) (hle : lam_lo ≤ lam_hi) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hM : 0 ≤ M) (hN₀ : 0 ≤ N₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (u : EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4, (A x).IsSymm) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4, ∀ ξ : EuclideanSpace ℝ (Fin d),
          lam_lo * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A x i j * ξ i * ξ j ∧
            ∑ i, ∑ j, A x i j * ξ i * ξ j ≤ lam_hi * ‖ξ‖ ^ 2) →
        HasHolderMatrixBound α M A (ball 0 4) →
        IsWeakDivFormSolutionOn A u (ball 0 4) →
        HasNormalizedBallL2DoublingOn u 0 1 N₀ →
        (∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4,
          ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4, u x ≠ u y) →
        μH[(d - 2 : ℝ)] (ellipticCriticalSet u (ball 0 4) ∩ ball 0 1) ≤ ENNReal.ofReal C :=
  exists_twoConst_criticalSet_bound_of_hasUniformCriticalSetBound hlo hle
    (hasUniformCriticalSetBound_of_two_le hd
      (ellipticityRatioConst_pos_iff.mpr ⟨hlo, hlo.trans_le hle⟩)
      (ellipticityRatioConst_le_one lam_lo lam_hi) hα_pos hα_le hM hN₀)

/-- Unconditional scale-invariant arbitrary-ball critical-set bound ($d \ge 2$, $\alpha \in (0, 1]$)
under scale-normalized Hölder seminorm $M_0 r_0^{-\alpha}$ on $B_{4 r_0}(x_0)$. -/
theorem exists_scaleNorm_ball_criticalSet_bound {d : ℕ} (hd : 2 ≤ d) {lam α M₀ N₀ : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hM₀ : 0 ≤ M₀) (hN₀ : 0 ≤ N₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (r₀ : ℝ), 0 < r₀ →
        ∀ (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
          (u : EuclideanSpace ℝ (Fin d) → ℝ),
          IsUniformlyEllipticMatrixField lam A (ball x₀ (4 * r₀)) →
          HasHolderMatrixBound α (M₀ * (r₀ ^ α)⁻¹) A (ball x₀ (4 * r₀)) →
          IsWeakDivFormSolutionOn A u (ball x₀ (4 * r₀)) →
          HasNormalizedBallL2DoublingOn u x₀ r₀ N₀ →
          (∃ x ∈ ball x₀ (4 * r₀), ∃ y ∈ ball x₀ (4 * r₀), u x ≠ u y) →
          μH[(d - 2 : ℝ)] (ellipticCriticalSet u (ball x₀ (4 * r₀)) ∩ ball x₀ r₀) ≤
            ENNReal.ofReal (C * r₀ ^ (d - 2 : ℝ)) :=
  (hasUniformCriticalSetBound_of_two_le hd hlam_pos hlam_le hα_pos hα_le hM₀
    hN₀).exists_scaleNorm_ball_bound

/-- Unconditional bounded-radius arbitrary-ball critical-set bound ($d \ge 2$, $\alpha \in (0, 1]$,
$0 < r_0 \le R_{\max}$) at unscaled $(\alpha, M)$-Hölder seminorm. -/
theorem exists_boundedRadius_ball_criticalSet_bound {d : ℕ} (hd : 2 ≤ d)
    {lam α M R_max N₀ : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hM : 0 ≤ M) (hR_max : 0 < R_max) (hN₀ : 0 ≤ N₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (r₀ : ℝ), 0 < r₀ → r₀ ≤ R_max →
        ∀ (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
          (u : EuclideanSpace ℝ (Fin d) → ℝ),
          IsUniformlyEllipticMatrixField lam A (ball x₀ (4 * r₀)) →
          HasHolderMatrixBound α M A (ball x₀ (4 * r₀)) →
          IsWeakDivFormSolutionOn A u (ball x₀ (4 * r₀)) →
          HasNormalizedBallL2DoublingOn u x₀ r₀ N₀ →
          (∃ x ∈ ball x₀ (4 * r₀), ∃ y ∈ ball x₀ (4 * r₀), u x ≠ u y) →
          μH[(d - 2 : ℝ)] (ellipticCriticalSet u (ball x₀ (4 * r₀)) ∩ ball x₀ r₀) ≤
            ENNReal.ofReal (C * r₀ ^ (d - 2 : ℝ)) :=
  (hasUniformCriticalSetBound_of_two_le hd hlam_pos hlam_le hα_pos hα_le
    (by positivity) hN₀).exists_boundedRadius_ball_bound hα_pos.le hM hR_max

/-- Unconditional fixed-radius arbitrary-ball critical-set bound ($d \ge 2$, $\alpha \in (0, 1]$,
$r_0 > 0$), uniform over all centers $x_0 \in \mathbb{R}^d$. -/
theorem exists_ball_criticalSet_bound {d : ℕ} (hd : 2 ≤ d) {lam α M r₀ N₀ : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hM : 0 ≤ M) (hr₀ : 0 < r₀) (hN₀ : 0 ≤ N₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d))
        (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (u : EuclideanSpace ℝ (Fin d) → ℝ),
        IsUniformlyEllipticMatrixField lam A (ball x₀ (4 * r₀)) →
        HasHolderMatrixBound α M A (ball x₀ (4 * r₀)) →
        IsWeakDivFormSolutionOn A u (ball x₀ (4 * r₀)) →
        HasNormalizedBallL2DoublingOn u x₀ r₀ N₀ →
        (∃ x ∈ ball x₀ (4 * r₀), ∃ y ∈ ball x₀ (4 * r₀), u x ≠ u y) →
        μH[(d - 2 : ℝ)] (ellipticCriticalSet u (ball x₀ (4 * r₀)) ∩ ball x₀ r₀) ≤
          ENNReal.ofReal (C * r₀ ^ (d - 2 : ℝ)) :=
  (hasUniformCriticalSetBound_of_two_le hd hlam_pos hlam_le hα_pos hα_le
    (by positivity) hN₀).exists_ball_criticalSet_bound hα_pos.le hM hr₀

/-- Unconditional $C^1$-diffeomorphism interior critical-set bound ($d \ge 2$, $\alpha \in (0, 1]$,
$0 < r_0 \le R_{\max}$). -/
theorem exists_diffeo_criticalSet_bound {d : ℕ} (hd : 2 ≤ d)
    {lam α M R_max N₀ : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hM : 0 ≤ M) (hR_max : 0 < R_max) (hN₀ : 0 ≤ N₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin d)) (r₀ : ℝ), 0 < r₀ → r₀ ≤ R_max →
        ∀ (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (K : ℝ≥0)
          (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
          (u u_tilde : EuclideanSpace ℝ (Fin d) → ℝ),
          ContDiffOn ℝ 1 G (ball x₀ (4 * r₀)) →
          (∀ x ∈ ball x₀ r₀, Function.Bijective (fderiv ℝ G x)) →
          LipschitzOnWith K G (ball x₀ r₀) →
          EqOn u_tilde (u ∘ G) (ball x₀ (4 * r₀)) →
          IsUniformlyEllipticMatrixField lam A (ball x₀ (4 * r₀)) →
          HasHolderMatrixBound α M A (ball x₀ (4 * r₀)) →
          IsWeakDivFormSolutionOn A u_tilde (ball x₀ (4 * r₀)) →
          HasNormalizedBallL2DoublingOn u_tilde x₀ r₀ N₀ →
          (∃ x ∈ ball x₀ (4 * r₀), ∃ y ∈ ball x₀ (4 * r₀), u_tilde x ≠ u_tilde y) →
          μH[(d - 2 : ℝ)]
            (ellipticCriticalSet u (G '' ball x₀ (4 * r₀)) ∩ G '' ball x₀ r₀) ≤
            ENNReal.ofReal ((K : ℝ) ^ (d - 2) * C * r₀ ^ (d - 2 : ℝ)) :=
  (hasUniformCriticalSetBound_of_two_le hd hlam_pos hlam_le hα_pos hα_le
    (by positivity) hN₀).exists_diffeo_criticalSet_bound hα_pos.le hM hR_max

/-- Unconditional Lipschitz boundary-collar critical-set bound ($d \ge 2$, $\alpha \in (0, 1]$,
$0 < r_0 \le R_{\max}$). -/
theorem exists_collar_boundaryCriticalSet_bound {d : ℕ} (hd : 2 ≤ d)
    {lam α M R_max N₀ : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hM : 0 ≤ M) (hR_max : 0 < R_max) (hN₀ : 0 ≤ N₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Set (EuclideanSpace ℝ (Fin d))) (x₀ : EuclideanSpace ℝ (Fin d)) (r₀ : ℝ),
        0 < r₀ → r₀ ≤ R_max →
        ∀ (S : Set (EuclideanSpace ℝ (Fin d)))
          (G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (K : ℝ≥0)
          (A_tilde : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
          (u u_tilde : EuclideanSpace ℝ (Fin d) → ℝ),
          S ⊆ ball x₀ r₀ →
          (∀ x ∈ S, fderivWithin ℝ u (closure D) (G x) = 0 → fderiv ℝ u_tilde x = 0) →
          LipschitzOnWith K G S →
          IsUniformlyEllipticMatrixField lam A_tilde (ball x₀ (4 * r₀)) →
          HasHolderMatrixBound α M A_tilde (ball x₀ (4 * r₀)) →
          IsWeakDivFormSolutionOn A_tilde u_tilde (ball x₀ (4 * r₀)) →
          HasNormalizedBallL2DoublingOn u_tilde x₀ r₀ N₀ →
          (∃ x ∈ ball x₀ (4 * r₀), ∃ y ∈ ball x₀ (4 * r₀), u_tilde x ≠ u_tilde y) →
          μH[(d - 2 : ℝ)] (boundaryCriticalSet u D ∩ G '' S) ≤
            ENNReal.ofReal ((K : ℝ) ^ (d - 2) * C * r₀ ^ (d - 2 : ℝ)) :=
  (hasUniformCriticalSetBound_of_two_le hd hlam_pos hlam_le hα_pos hα_le
    (by positivity) hN₀).exists_collar_boundaryCriticalSet_bound hα_pos.le hM hR_max

/-- Unconditional `Finset`-indexed interior ball-covering critical-set bound ($d \ge 2$,
$\alpha \in (0, 1]$, $0 < r_i \le R_{\max}$). -/
theorem exists_finset_ball_criticalSet_bound {d : ℕ} (hd : 2 ≤ d)
    {lam α M R_max N₀ : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hM : 0 ≤ M) (hR_max : 0 < R_max) (hN₀ : 0 ≤ N₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type*} (I : Finset ι) (x : ι → EuclideanSpace ℝ (Fin d)) (r : ι → ℝ)
        (U W : Set (EuclideanSpace ℝ (Fin d)))
        (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (u : EuclideanSpace ℝ (Fin d) → ℝ),
        W ⊆ ⋃ i ∈ I, ball (x i) (r i) →
        (∀ i ∈ I, 0 < r i ∧ r i ≤ R_max ∧ ball (x i) (4 * r i) ⊆ U) →
        IsUniformlyEllipticMatrixField lam A U →
        HasHolderMatrixBound α M A U →
        IsWeakDivFormSolutionOn A u U →
        (∀ i ∈ I, HasNormalizedBallL2DoublingOn u (x i) (r i) N₀) →
        (∀ i ∈ I, ∃ p ∈ ball (x i) (4 * r i), ∃ q ∈ ball (x i) (4 * r i), u p ≠ u q) →
        μH[(d - 2 : ℝ)] (ellipticCriticalSet u U ∩ W) ≤
          ENNReal.ofReal (C * ∑ i ∈ I, (r i) ^ (d - 2 : ℝ)) :=
  (hasUniformCriticalSetBound_of_two_le hd hlam_pos hlam_le hα_pos hα_le
    (by positivity) hN₀).exists_finset_ball_criticalSet_bound hα_pos.le hM hR_max

/-- Unconditional `Finset`-indexed global boundary-collar and interior-ball covering bound
($d \ge 2$, $\alpha \in (0, 1]$, radii capped by $R_{\max} > 0$). -/
theorem exists_finset_collar_boundaryCriticalSet_bound {d : ℕ} (hd : 2 ≤ d)
    {lam α M R_max N₀ : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hM : 0 ≤ M) (hR_max : 0 < R_max) (hN₀ : 0 ≤ N₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι κ : Type*} (D W : Set (EuclideanSpace ℝ (Fin d)))
        (u : EuclideanSpace ℝ (Fin d) → ℝ)
        (J : Finset κ) (z : κ → EuclideanSpace ℝ (Fin d)) (ρ : κ → ℝ)
        (S : κ → Set (EuclideanSpace ℝ (Fin d)))
        (G : κ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (K : κ → ℝ≥0)
        (A_bdry : κ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (u_bdry : κ → EuclideanSpace ℝ (Fin d) → ℝ)
        (I : Finset ι) (x : ι → EuclideanSpace ℝ (Fin d)) (r : ι → ℝ)
        (A_int : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        IsOpen D →
        W ⊆ (⋃ j ∈ J, G j '' S j) ∪ (⋃ i ∈ I, ball (x i) (r i)) →
        (∀ j ∈ J, 0 < ρ j ∧ ρ j ≤ R_max ∧ S j ⊆ ball (z j) (ρ j) ∧
          (∀ y ∈ S j, fderivWithin ℝ u (closure D) (G j y) = 0 → fderiv ℝ (u_bdry j) y = 0) ∧
          LipschitzOnWith (K j) (G j) (S j) ∧
          IsUniformlyEllipticMatrixField lam (A_bdry j) (ball (z j) (4 * ρ j)) ∧
          HasHolderMatrixBound α M (A_bdry j) (ball (z j) (4 * ρ j)) ∧
          IsWeakDivFormSolutionOn (A_bdry j) (u_bdry j) (ball (z j) (4 * ρ j)) ∧
          HasNormalizedBallL2DoublingOn (u_bdry j) (z j) (ρ j) N₀ ∧
          (∃ p ∈ ball (z j) (4 * ρ j), ∃ q ∈ ball (z j) (4 * ρ j),
            u_bdry j p ≠ u_bdry j q)) →
        (∀ i ∈ I, 0 < r i ∧ r i ≤ R_max ∧ ball (x i) (4 * r i) ⊆ D ∧
          HasNormalizedBallL2DoublingOn u (x i) (r i) N₀ ∧
          (∃ p ∈ ball (x i) (4 * r i), ∃ q ∈ ball (x i) (4 * r i), u p ≠ u q)) →
        IsUniformlyEllipticMatrixField lam A_int D →
        HasHolderMatrixBound α M A_int D →
        IsWeakDivFormSolutionOn A_int u D →
        μH[(d - 2 : ℝ)] (boundaryCriticalSet u D ∩ W) ≤
          ENNReal.ofReal (C * ((∑ j ∈ J, ((K j : ℝ) ^ (d - 2) * (ρ j) ^ (d - 2 : ℝ))) +
            ∑ i ∈ I, (r i) ^ (d - 2 : ℝ))) :=
  (hasUniformCriticalSetBound_of_two_le hd hlam_pos hlam_le hα_pos hα_le
    (by positivity) hN₀).exists_finset_collar_boundaryCriticalSet_bound hα_pos.le hM hR_max

/-- Local codimension-two Hausdorff finiteness on compact subsets of connected open domains: if
$d \ge 2$, $U \subseteq \mathbb{R}^d$ is open and preconnected, $K \subseteq U$ is compact, $A$ is
uniformly elliptic and $(\alpha, M)$-Hölder on $U$ ($\alpha \in (0, 1]$), and $u$ is a non-constant
weak solution of $\mathrm{div}(A \nabla u) = 0$ on $U$ satisfying `HasSubballL2DoublingOn u U D₀`,
then $\mathcal{H}^{d-2}(\mathcal{C}(u, U) \cap K) < \infty$. -/
theorem hausdorffMeasure_ellipticCriticalSet_inter_compact_lt_top {d : ℕ} (hd : 2 ≤ d)
    {lam α M D₀ : ℝ} {U K : Set (EuclideanSpace ℝ (Fin d))}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hU_conn : IsPreconnected U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hell : IsUniformlyEllipticMatrixField lam A U)
    (hhol : HasHolderMatrixBound α M A U)
    (hsol : IsWeakDivFormSolutionOn A u U)
    (hdoub : HasSubballL2DoublingOn u U D₀)
    (hnc : ∃ x ∈ U, ∃ y ∈ U, u x ≠ u y) :
    μH[(d - 2 : ℝ)] (ellipticCriticalSet u U ∩ K) < ⊤ := by
  have hrad : ∀ x : EuclideanSpace ℝ (Fin d), ∃ r : ℝ,
      x ∈ K → 0 < r ∧ r ≤ 1 ∧ ball x (4 * r) ⊆ U := fun x ↦ by
    by_cases hx : x ∈ K
    · obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hsol.1 x (hKU hx)
      exact ⟨min 1 (R / 4), fun _ ↦ ⟨lt_min zero_lt_one (by positivity), min_le_left _ _,
        (ball_subset_ball (by linarith [min_le_right 1 (R / 4)])).trans hR_sub⟩⟩
    · exact ⟨1, fun h ↦ absurd h hx⟩
  choose r hr using hrad
  obtain ⟨t, htK, ht_fin, hcov_t⟩ := hK.elim_finite_subcover_image (fun x _ ↦ isOpen_ball)
    (fun x hx ↦ mem_biUnion hx (mem_ball_self (hr x hx).1))
  let I : Finset (EuclideanSpace ℝ (Fin d)) := ht_fin.toFinset
  have hIK : ∀ x ∈ I, x ∈ K := fun x hx ↦ htK (ht_fin.mem_toFinset.mp hx)
  have hcov : K ⊆ ⋃ x ∈ I, ball x (r x) := by
    intro y hy
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.mp (hcov_t hy)
    exact mem_iUnion₂.mpr ⟨x, ht_fin.mem_toFinset.mpr hxt, hyx⟩
  obtain ⟨C, _, hC⟩ := exists_finset_ball_criticalSet_bound hd hell.1 hell.2.1 hhol.1 hhol.2.1
    hhol.2.2.1 zero_lt_one (doublingFreqOfConst_nonneg D₀)
  have hbound := hC I id r U K A u hcov
    (fun x hx ↦ hr x (hIK x hx)) hell hhol hsol
    (fun x hx ↦ ((hdoub.mono_set (hr x (hIK x hx)).2.2).hasNormalizedBallL2DoublingOn
      (hr x (hIK x hx)).1))
    (fun x hx ↦ exists_ne_on_ball_of_isPreconnected_hasSubballL2DoublingOn hsol.1 hU_conn
      hsol.2.1.continuousOn hdoub hnc (mul_pos zero_lt_four (hr x (hIK x hx)).1)
      (hr x (hIK x hx)).2.2)
  exact lt_of_le_of_lt hbound ENNReal.ofReal_lt_top

/-- Planar local critical-set finiteness on compact subsets of connected open domains ($d = 2$):
for any non-constant weak solution $u$ of $\mathrm{div}(A \nabla u) = 0$ on a connected open set
$U \subseteq \mathbb{R}^2$ with uniformly elliptic $(\alpha, M)$-Hölder coefficients
($\alpha \in (0, 1]$) and contained-subball $L^2$-oscillation doubling on $U$, the set
$\mathcal{C}(u, U) \cap K$ is finite for every compact $K \subseteq U$. -/
theorem finite_ellipticCriticalSet_inter_compact_two {lam α M D₀ : ℝ}
    {U K : Set (EuclideanSpace ℝ (Fin 2))}
    {A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hU_conn : IsPreconnected U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hell : IsUniformlyEllipticMatrixField lam A U)
    (hhol : HasHolderMatrixBound α M A U)
    (hsol : IsWeakDivFormSolutionOn A u U)
    (hdoub : HasSubballL2DoublingOn u U D₀)
    (hnc : ∃ x ∈ U, ∃ y ∈ U, u x ≠ u y) :
    (ellipticCriticalSet u U ∩ K).Finite := by
  have hlt := hausdorffMeasure_ellipticCriticalSet_inter_compact_lt_top le_rfl hU_conn hK hKU
    hell hhol hsol hdoub hnc
  rw [Nat.cast_ofNat, hausdorffMeasure_planar_codim_two_eq_count] at hlt
  by_contra hinf
  rw [Measure.count_apply_infinite hinf] at hlt
  exact lt_irrefl ⊤ hlt

end HuangJiangTheoremAndCorollaries

end PaperLib.Analysis.EllipticCriticalSet

end
