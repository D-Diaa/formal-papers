module

public import Mathlib.Analysis.Normed.Module.Convex

import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Krasnosel'skii's Sum Fixed-Point Theorem

This module develops the parameterized Banach contraction resolvent for Lipschitz perturbations
$x \mapsto P(x) + z$ on nonempty closed subsets $M$ of complete normed additive commutative groups,
proves Krasnosel'skii's sum fixed-point theorem for $P + Q$ on arbitrary (not necessarily bounded)
nonempty closed convex subsets of real Banach spaces via
`TauCeti.schauderFixedPoint_closedConvex_continuousOn`, derives norm-contraction and closed-ball
specializations, and provides non-vacuity witnesses and sharpness counterexamples.

## Main declarations

- `FixedPoint.closure_image_add_mem`, `FixedPoint.dist_of_add_eq_self_le`,
  `FixedPoint.norm_sub_of_add_eq_self_le`: closure-invariance under the closedness of $M$ and
  $(1 - K)^{-1}$-Lipschitz stability bounds for solutions of $P(u) + z = u$ in $M$.
- `FixedPoint.existsUnique_add_fixedPoint_on`, `FixedPoint.addFixedPointOn`,
  `FixedPoint.addFixedPointOn_def`, `FixedPoint.addFixedPointOn_mem`,
  `FixedPoint.addFixedPointOn_eq`, `FixedPoint.eq_addFixedPointOn_of_mem_of_eq`,
  `FixedPoint.dist_addFixedPointOn_le`, `FixedPoint.norm_sub_addFixedPointOn_le`: existence,
  uniqueness, and $(1 - K)^{-1}$-Lipschitz parameter dependence of the Banach perturbation
  resolvent $z \mapsto (I - P)_M^{-1}(z)$.
- `FixedPoint.krasnoselskiiFixedPoint_closedConvex`,
  `FixedPoint.krasnoselskiiFixedPoint_closedConvex_isFixedPt`: Krasnosel'skii's sum fixed-point
  theorem on an arbitrary nonempty closed convex subset $M$ of a real Banach space (boundedness of
  $M$ is not required).
- `FixedPoint.krasnoselskiiFixedPoint_of_norm_sub_le`,
  `FixedPoint.krasnoselskiiFixedPoint_closedBall`,
  `FixedPoint.krasnoselskiiFixedPoint_closedBall_of_norm_sub_le`,
  `FixedPoint.krasnoselskiiFixedPoint_closedBall_zero_of_bounds`: norm-contraction and closed-ball
  specializations.
- `FixedPoint.exists_witness_krasnoselskiiFixedPoint_closedBall`,
  `FixedPoint.exists_counterexample_krasnoselskii_nonexpansive`,
  `FixedPoint.exists_counterexample_krasnoselskii_not_closed`,
  `FixedPoint.exists_counterexample_krasnoselskii_not_convex`: non-vacuity witness in every
  nontrivial real Banach space and one-dimensional counterexamples showing sharpness of $K < 1$,
  closedness of $M$, and convexity of $M$.
-/

public section

open Metric Set TauCeti

namespace FixedPoint

section BanachResolvent

variable {E : Type*} [NormedAddCommGroup E]

/-- Closure-invariance for mixed additive pairs: if $M \subseteq E$ is closed in a normed additive
commutative group and $P(x) + Q(y) \in M$ for all $x, y \in M$, then $P(x) + z \in M$ for all
$x \in M$ and all $z \in \overline{Q(M)}$. -/
theorem closure_image_add_mem {M : Set E} (hM : IsClosed M) {P Q : E → E}
    (hPQ : ∀ x ∈ M, ∀ y ∈ M, P x + Q y ∈ M) :
    ∀ x ∈ M, ∀ z ∈ closure (Q '' M), P x + z ∈ M := by
  intro x hx z hz
  have hcl : IsClosed {w : E | P x + w ∈ M} :=
    hM.preimage (continuous_const.add continuous_id)
  have hsub : Q '' M ⊆ {w : E | P x + w ∈ M} := by
    rintro _ ⟨y, hy, rfl⟩
    exact hPQ x hx y hy
  exact closure_minimal hsub hcl hz

/-- Quantitative $(1 - K)^{-1}$-Lipschitz stability in metric distance for solutions of
$P(u) + z = u$ in $M$: if $P$ is $K$-Lipschitz on $M$ with $K < 1$ and $u_1, u_2 \in M$ satisfy
$P(u_1) + z_1 = u_1$ and $P(u_2) + z_2 = u_2$, then
$\mathrm{dist}(u_1, u_2) \le (1 - K)^{-1} \mathrm{dist}(z_1, z_2)$. -/
theorem dist_of_add_eq_self_le {M : Set E} {K : NNReal} (hK : K < 1)
    {P : E → E} (hP : LipschitzOnWith K P M) {z₁ z₂ u₁ u₂ : E}
    (hu₁ : u₁ ∈ M) (hu₂ : u₂ ∈ M) (heq₁ : P u₁ + z₁ = u₁) (heq₂ : P u₂ + z₂ = u₂) :
    dist u₁ u₂ ≤ (1 - (K : ℝ))⁻¹ * dist z₁ z₂ := by
  have hpos : (0 : ℝ) < 1 - (K : ℝ) := sub_pos.mpr (NNReal.coe_lt_one.mpr hK)
  have hdist : dist u₁ u₂ ≤ (K : ℝ) * dist u₁ u₂ + dist z₁ z₂ := by
    calc dist u₁ u₂
        = dist (P u₁ + z₁) (P u₂ + z₂) := by rw [heq₁, heq₂]
      _ ≤ dist (P u₁ + z₁) (P u₂ + z₁) + dist (P u₂ + z₁) (P u₂ + z₂) := dist_triangle _ _ _
      _ = dist (P u₁) (P u₂) + dist z₁ z₂ := by rw [dist_add_right, dist_add_left]
      _ ≤ (K : ℝ) * dist u₁ u₂ + dist z₁ z₂ :=
        add_le_add (hP.dist_le_mul u₁ hu₁ u₂ hu₂) le_rfl
  have hmul : (1 - (K : ℝ)) * dist u₁ u₂ ≤ dist z₁ z₂ := by linarith
  rw [inv_mul_eq_div]
  exact (le_div_iff₀' hpos).mpr hmul

/-- Norm-difference formulation of `dist_of_add_eq_self_le`: if $P$ is $K$-Lipschitz on $M$ with
$K < 1$ and $u_1, u_2 \in M$ satisfy $P(u_1) + z_1 = u_1$ and $P(u_2) + z_2 = u_2$, then
$\|u_1 - u_2\| \le (1 - K)^{-1} \|z_1 - z_2\|$. -/
theorem norm_sub_of_add_eq_self_le {M : Set E} {K : NNReal} (hK : K < 1)
    {P : E → E} (hP : LipschitzOnWith K P M) {z₁ z₂ u₁ u₂ : E}
    (hu₁ : u₁ ∈ M) (hu₂ : u₂ ∈ M) (heq₁ : P u₁ + z₁ = u₁) (heq₂ : P u₂ + z₂ = u₂) :
    ‖u₁ - u₂‖ ≤ (1 - (K : ℝ))⁻¹ * ‖z₁ - z₂‖ := by
  simpa only [dist_eq_norm] using dist_of_add_eq_self_le hK hP hu₁ hu₂ heq₁ heq₂

section Complete

variable [CompleteSpace E]

/-- Parameterized Banach contraction existence and uniqueness on a nonempty closed subset $M$ of a
complete normed additive commutative group $E$: if $P$ is $K$-Lipschitz on $M$ with $K < 1$ and
$P(x) + z \in M$ for all $x \in M$, then there is a unique $x \in M$ solving $P(x) + z = x$. -/
theorem existsUnique_add_fixedPoint_on {M : Set E} (hM : IsClosed M) (hne : M.Nonempty)
    {K : NNReal} (hK : K < 1) {P : E → E} (hP : LipschitzOnWith K P M)
    {z : E} (hz : ∀ x ∈ M, P x + z ∈ M) :
    ∃! x : E, x ∈ M ∧ P x + z = x := by
  have : Nonempty M := hne.to_subtype
  have : CompleteSpace M := hM.completeSpace_coe
  let F : M → M := fun x ↦ ⟨P x.1 + z, hz x.1 x.2⟩
  have hF : ContractingWith K F := by
    refine ⟨hK, fun x y ↦ ?_⟩
    change edist (P x.1 + z) (P y.1 + z) ≤ K * edist x.1 y.1
    rw [edist_add_right]
    exact hP x.2 y.2
  let x₀ : M := hF.fixedPoint F
  have hx₀ : P x₀.1 + z = x₀.1 := congrArg Subtype.val hF.fixedPoint_isFixedPt.eq
  refine ⟨x₀.1, ⟨x₀.2, hx₀⟩, fun y ⟨hyM, hyeq⟩ ↦ ?_⟩
  have hy_fix : Function.IsFixedPt F ⟨y, hyM⟩ := Subtype.ext hyeq
  exact congrArg Subtype.val (hF.fixedPoint_unique hy_fix)

/-- The unique fixed point in $M$ of the $K$-contractive affine perturbation $x \mapsto P(x) + z$
on a nonempty closed subset $M$ of a complete normed additive commutative group $E$. -/
@[expose] noncomputable def addFixedPointOn {M : Set E} (hM : IsClosed M) (hne : M.Nonempty)
    {K : NNReal} (hK : K < 1) {P : E → E} (hP : LipschitzOnWith K P M)
    {z : E} (hz : ∀ x ∈ M, P x + z ∈ M) : E :=
  (existsUnique_add_fixedPoint_on hM hne hK hP hz).choose

/-- Definitional equality for `addFixedPointOn`. -/
lemma addFixedPointOn_def {M : Set E} (hM : IsClosed M) (hne : M.Nonempty)
    {K : NNReal} (hK : K < 1) {P : E → E} (hP : LipschitzOnWith K P M)
    {z : E} (hz : ∀ x ∈ M, P x + z ∈ M) :
    addFixedPointOn hM hne hK hP hz =
      (existsUnique_add_fixedPoint_on hM hne hK hP hz).choose :=
  rfl

/-- Membership in $M$ for the resolvent point `addFixedPointOn`. -/
lemma addFixedPointOn_mem {M : Set E} (hM : IsClosed M) (hne : M.Nonempty)
    {K : NNReal} (hK : K < 1) {P : E → E} (hP : LipschitzOnWith K P M)
    {z : E} (hz : ∀ x ∈ M, P x + z ∈ M) :
    addFixedPointOn hM hne hK hP hz ∈ M :=
  (existsUnique_add_fixedPoint_on hM hne hK hP hz).choose_spec.1.1

/-- Fixed-point equation $P(x) + z = x$ satisfied by `addFixedPointOn`. -/
@[simp]
lemma addFixedPointOn_eq {M : Set E} (hM : IsClosed M) (hne : M.Nonempty)
    {K : NNReal} (hK : K < 1) {P : E → E} (hP : LipschitzOnWith K P M)
    {z : E} (hz : ∀ x ∈ M, P x + z ∈ M) :
    P (addFixedPointOn hM hne hK hP hz) + z = addFixedPointOn hM hne hK hP hz :=
  (existsUnique_add_fixedPoint_on hM hne hK hP hz).choose_spec.1.2

/-- Uniqueness characterization of `addFixedPointOn`: any $u \in M$ solving $P(u) + z = u$
coincides with `addFixedPointOn`. -/
lemma eq_addFixedPointOn_of_mem_of_eq {M : Set E} (hM : IsClosed M) (hne : M.Nonempty)
    {K : NNReal} (hK : K < 1) {P : E → E} (hP : LipschitzOnWith K P M)
    {z : E} (hz : ∀ x ∈ M, P x + z ∈ M) {u : E} (hu : u ∈ M) (hueq : P u + z = u) :
    u = addFixedPointOn hM hne hK hP hz :=
  (existsUnique_add_fixedPoint_on hM hne hK hP hz).choose_spec.2 u ⟨hu, hueq⟩

/-- Quantitative $(1 - K)^{-1}$-Lipschitz distance bound for `addFixedPointOn` with respect to
the perturbation parameter $z$. -/
theorem dist_addFixedPointOn_le {M : Set E} (hM : IsClosed M) (hne : M.Nonempty)
    {K : NNReal} (hK : K < 1) {P : E → E} (hP : LipschitzOnWith K P M)
    {z₁ z₂ : E} (hz₁ : ∀ x ∈ M, P x + z₁ ∈ M) (hz₂ : ∀ x ∈ M, P x + z₂ ∈ M) :
    dist (addFixedPointOn hM hne hK hP hz₁) (addFixedPointOn hM hne hK hP hz₂) ≤
      (1 - (K : ℝ))⁻¹ * dist z₁ z₂ :=
  dist_of_add_eq_self_le hK hP
    (addFixedPointOn_mem hM hne hK hP hz₁)
    (addFixedPointOn_mem hM hne hK hP hz₂)
    (addFixedPointOn_eq hM hne hK hP hz₁)
    (addFixedPointOn_eq hM hne hK hP hz₂)

/-- Norm-difference $(1 - K)^{-1}$-Lipschitz bound for `addFixedPointOn` with respect to the
perturbation parameter $z$. -/
theorem norm_sub_addFixedPointOn_le {M : Set E} (hM : IsClosed M) (hne : M.Nonempty)
    {K : NNReal} (hK : K < 1) {P : E → E} (hP : LipschitzOnWith K P M)
    {z₁ z₂ : E} (hz₁ : ∀ x ∈ M, P x + z₁ ∈ M) (hz₂ : ∀ x ∈ M, P x + z₂ ∈ M) :
    ‖addFixedPointOn hM hne hK hP hz₁ - addFixedPointOn hM hne hK hP hz₂‖ ≤
      (1 - (K : ℝ))⁻¹ * ‖z₁ - z₂‖ := by
  simpa only [dist_eq_norm] using dist_addFixedPointOn_le hM hne hK hP hz₁ hz₂

end Complete

end BanachResolvent

section KrasnoselskiiSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Krasnosel'skii's sum fixed-point theorem** on a nonempty closed convex subset $M$ of a real
Banach space $E$ (boundedness of $M$ is not required): if $P$ is $K$-Lipschitz on $M$ with
$K < 1$, $Q$ is continuous on $M$ with compact $\overline{Q(M)}$, and $P(x) + Q(y) \in M$ for all
$x, y \in M$, then there exists $x \in M$ such that $P(x) + Q(x) = x$. -/
theorem krasnoselskiiFixedPoint_closedConvex {M : Set E} (hM : IsClosed M)
    (hconv : Convex ℝ M) (hne : M.Nonempty) {P Q : E → E} {K : NNReal} (hK : K < 1)
    (hP : LipschitzOnWith K P M) (hQ_cont : ContinuousOn Q M)
    (hQ_comp : IsCompact (closure (Q '' M)))
    (hPQ : ∀ x ∈ M, ∀ y ∈ M, P x + Q y ∈ M) :
    ∃ x ∈ M, P x + Q x = x := by
  classical
  set K₀ : Set E := closure (Q '' M)
  have hz : ∀ z : K₀, ∀ x ∈ M, P x + z.1 ∈ M := fun z x hx ↦
    closure_image_add_mem hM hPQ x hx z.1 z.2
  let R : K₀ → E := fun z ↦ addFixedPointOn hM hne hK hP (hz z)
  have hpos : (0 : ℝ) < 1 - (K : ℝ) := sub_pos.mpr (NNReal.coe_lt_one.mpr hK)
  have hR_lip : LipschitzWith (Real.toNNReal (1 - (K : ℝ))⁻¹) R := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hpos.le), Subtype.dist_eq]
    exact dist_addFixedPointOn_le hM hne hK hP (hz z₁) (hz z₂)
  have hR_cont : Continuous R := hR_lip.continuous
  have : CompactSpace K₀ := isCompact_iff_compactSpace.mp hQ_comp
  have hrange_comp : IsCompact (Set.range R) := isCompact_range hR_cont
  let S : E → E := fun y ↦
    if hy : y ∈ M then R ⟨Q y, subset_closure (mem_image_of_mem Q hy)⟩ else 0
  have hS_eq : ∀ {y : E} (hy : y ∈ M),
      S y = R ⟨Q y, subset_closure (mem_image_of_mem Q hy)⟩ :=
    fun hy ↦ by simp [S, hy]
  have hS_maps : MapsTo S M M := by
    intro y hy
    rw [hS_eq hy]
    exact addFixedPointOn_mem hM hne hK hP (hz _)
  have hS_cont : ContinuousOn S M := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g : M → K₀ := fun y ↦ ⟨Q y.1, subset_closure (mem_image_of_mem Q y.2)⟩
    have hg_cont : Continuous g :=
      (continuousOn_iff_continuous_domRestrict.mp hQ_cont).subtype_mk _
    exact (hR_cont.comp hg_cont).congr fun y ↦ (hS_eq y.2).symm
  have hS_sub : S '' M ⊆ Set.range R := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hS_eq hy]
    exact mem_range_self _
  have hS_comp : IsCompact (closure (S '' M)) :=
    hrange_comp.of_isClosed_subset isClosed_closure
      (closure_minimal hS_sub hrange_comp.isClosed)
  obtain ⟨x, hxM, hfix⟩ := schauderFixedPoint_closedConvex_continuousOn
    hM hconv hne hS_cont hS_maps hS_comp
  have hSx : S x = x := hfix.eq
  have hRx : R ⟨Q x, subset_closure (mem_image_of_mem Q hxM)⟩ = x := by
    simpa only [hS_eq hxM] using hSx
  refine ⟨x, hxM, ?_⟩
  have heq := addFixedPointOn_eq hM hne hK hP (hz ⟨Q x, subset_closure (mem_image_of_mem Q hxM)⟩)
  change P (R ⟨Q x, subset_closure (mem_image_of_mem Q hxM)⟩) + Q x =
    R ⟨Q x, subset_closure (mem_image_of_mem Q hxM)⟩ at heq
  rwa [hRx] at heq

/-- Fixed-point predicate form of `krasnoselskiiFixedPoint_closedConvex`: under the hypotheses of
Krasnosel'skii's sum fixed-point theorem, $P + Q$ admits a fixed point in $M$. -/
theorem krasnoselskiiFixedPoint_closedConvex_isFixedPt {M : Set E} (hM : IsClosed M)
    (hconv : Convex ℝ M) (hne : M.Nonempty) {P Q : E → E} {K : NNReal} (hK : K < 1)
    (hP : LipschitzOnWith K P M) (hQ_cont : ContinuousOn Q M)
    (hQ_comp : IsCompact (closure (Q '' M)))
    (hPQ : ∀ x ∈ M, ∀ y ∈ M, P x + Q y ∈ M) :
    ∃ x ∈ M, Function.IsFixedPt (fun x ↦ P x + Q x) x :=
  krasnoselskiiFixedPoint_closedConvex hM hconv hne hK hP hQ_cont hQ_comp hPQ

/-- Norm-contraction form of Krasnosel'skii's sum fixed-point theorem on a nonempty closed convex
subset $M$ of a real Banach space $E$, taking a real contraction constant $k < 1$ such that
$\|P(x) - P(y)\| \le k \|x - y\|$ for all $x, y \in M$. -/
theorem krasnoselskiiFixedPoint_of_norm_sub_le {M : Set E} (hM : IsClosed M)
    (hconv : Convex ℝ M) (hne : M.Nonempty) {P Q : E → E} {k : ℝ} (hk : k < 1)
    (hP : ∀ x ∈ M, ∀ y ∈ M, ‖P x - P y‖ ≤ k * ‖x - y‖) (hQ_cont : ContinuousOn Q M)
    (hQ_comp : IsCompact (closure (Q '' M)))
    (hPQ : ∀ x ∈ M, ∀ y ∈ M, P x + Q y ∈ M) :
    ∃ x ∈ M, P x + Q x = x := by
  have hK : Real.toNNReal k < 1 := by
    rw [← Real.toNNReal_one]
    exact (Real.toNNReal_lt_toNNReal_iff zero_lt_one).mpr hk
  have hLip : LipschitzOnWith (Real.toNNReal k) P M :=
    LipschitzOnWith.of_dist_le' fun x hx y hy ↦ by
      simpa only [dist_eq_norm] using hP x hx y hy
  exact krasnoselskiiFixedPoint_closedConvex hM hconv hne hK hLip hQ_cont hQ_comp hPQ

/-- Closed-ball specialization of Krasnosel'skii's sum fixed-point theorem for a $K$-Lipschitz
map $P$ ($K < 1$) and continuous compact-closure map $Q$ on $\overline{B}_r(x_0)$ ($r \ge 0$). -/
theorem krasnoselskiiFixedPoint_closedBall {x₀ : E} {r : ℝ} (hr : 0 ≤ r)
    {P Q : E → E} {K : NNReal} (hK : K < 1)
    (hP : LipschitzOnWith K P (closedBall x₀ r))
    (hQ_cont : ContinuousOn Q (closedBall x₀ r))
    (hQ_comp : IsCompact (closure (Q '' closedBall x₀ r)))
    (hPQ : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r, P x + Q y ∈ closedBall x₀ r) :
    ∃ x ∈ closedBall x₀ r, P x + Q x = x :=
  krasnoselskiiFixedPoint_closedConvex isClosed_closedBall (convex_closedBall x₀ r)
    (nonempty_closedBall.mpr hr) hK hP hQ_cont hQ_comp hPQ

/-- Closed-ball norm-contraction specialization of Krasnosel'skii's sum fixed-point theorem on
$\overline{B}_r(x_0)$ ($r \ge 0$) with real contraction constant $k < 1$. -/
theorem krasnoselskiiFixedPoint_closedBall_of_norm_sub_le {x₀ : E} {r : ℝ} (hr : 0 ≤ r)
    {P Q : E → E} {k : ℝ} (hk : k < 1)
    (hP : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r, ‖P x - P y‖ ≤ k * ‖x - y‖)
    (hQ_cont : ContinuousOn Q (closedBall x₀ r))
    (hQ_comp : IsCompact (closure (Q '' closedBall x₀ r)))
    (hPQ : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall x₀ r, P x + Q y ∈ closedBall x₀ r) :
    ∃ x ∈ closedBall x₀ r, P x + Q x = x :=
  krasnoselskiiFixedPoint_of_norm_sub_le isClosed_closedBall (convex_closedBall x₀ r)
    (nonempty_closedBall.mpr hr) hk hP hQ_cont hQ_comp hPQ

/-- Origin-centered closed-ball specialization of Krasnosel'skii's sum fixed-point theorem on
$\overline{B}_r(0)$ ($r \ge 0$) under the norm-sum bound $\|P(x)\| + \|Q(y)\| \le r$. -/
theorem krasnoselskiiFixedPoint_closedBall_zero_of_bounds {r : ℝ} (hr : 0 ≤ r)
    {P Q : E → E} {k : ℝ} (hk : k < 1)
    (hP : ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r, ‖P x - P y‖ ≤ k * ‖x - y‖)
    (hQ_cont : ContinuousOn Q (closedBall (0 : E) r))
    (hQ_comp : IsCompact (closure (Q '' closedBall (0 : E) r)))
    (hbound : ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r, ‖P x‖ + ‖Q y‖ ≤ r) :
    ∃ x ∈ closedBall (0 : E) r, P x + Q x = x := by
  refine krasnoselskiiFixedPoint_closedBall_of_norm_sub_le hr hk hP hQ_cont hQ_comp ?_
  intro x hx y hy
  rw [mem_closedBall_zero_iff]
  exact (norm_add_le (P x) (Q y)).trans (hbound x hx y hy)

end KrasnoselskiiSum

section Witnesses

private lemma isCompact_closure_image_const {E : Type*} [TopologicalSpace E] [T2Space E]
    (M : Set E) (c : E) :
    IsCompact (closure ((fun _ : E ↦ c) '' M)) := by
  refine (isCompact_singleton (x := c)).of_isClosed_subset isClosed_closure ?_
  exact closure_minimal (by rintro _ ⟨_, _, rfl⟩; rfl) isClosed_singleton

/-- Non-vacuity witness: on every nontrivial real Banach space $E$, there exist nonzero maps
$P, Q : E \to E$ with $P$ non-constant satisfying all hypotheses of
`krasnoselskiiFixedPoint_closedBall` on $\overline{B}_1(0)$ with $K = 1/3$ and admitting a fixed
point in $\overline{B}_1(0)$. -/
theorem exists_witness_krasnoselskiiFixedPoint_closedBall {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    ∃ P Q : E → E, P ≠ 0 ∧ (¬ ∀ x y : E, P x = P y) ∧ Q ≠ 0 ∧
      LipschitzOnWith (1 / 3 : NNReal) P (closedBall (0 : E) 1) ∧
      ContinuousOn Q (closedBall (0 : E) 1) ∧
      IsCompact (closure (Q '' closedBall (0 : E) 1)) ∧
      (∀ x ∈ closedBall (0 : E) 1, ∀ y ∈ closedBall (0 : E) 1,
        P x + Q y ∈ closedBall (0 : E) 1) ∧
      ∃ x ∈ closedBall (0 : E) 1, P x + Q x = x := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let e : E := (3 * ‖v‖)⁻¹ • v
  have he_norm : ‖e‖ = 1 / 3 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  have he_ne : e ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at he_norm
    norm_num at he_norm
  let P : E → E := fun x ↦ (1 / 3 : ℝ) • x
  let Q : E → E := fun _ ↦ e
  have hP_nonconst : ¬ ∀ x y : E, P x = P y := by
    intro hconst
    have h0 := hconst v 0
    simp only [P, smul_zero] at h0
    exact (smul_ne_zero (by norm_num) hv) h0
  have hP_ne : P ≠ 0 := by
    intro h0
    exact hP_nonconst fun x y ↦ by simp [h0]
  have hQ_ne : Q ≠ 0 := fun h0 ↦ he_ne (congrFun h0 0)
  have hP_lip : LipschitzOnWith (1 / 3 : NNReal) P (closedBall (0 : E) 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, show P x - P y = (1 / 3 : ℝ) • (x - y) by simp [P, smul_sub],
      norm_smul, Real.norm_of_nonneg (by norm_num)]
    push_cast
    rfl
  have hQ_cont : ContinuousOn Q (closedBall (0 : E) 1) := continuousOn_const
  have hQ_comp : IsCompact (closure (Q '' closedBall (0 : E) 1)) :=
    isCompact_closure_image_const (closedBall (0 : E) 1) e
  have hPQ : ∀ x ∈ closedBall (0 : E) 1, ∀ y ∈ closedBall (0 : E) 1,
      P x + Q y ∈ closedBall (0 : E) 1 := by
    intro x hx y _
    rw [mem_closedBall_zero_iff] at hx ⊢
    calc ‖P x + Q y‖ ≤ ‖P x‖ + ‖Q y‖ := norm_add_le _ _
      _ = (1 / 3 : ℝ) * ‖x‖ + 1 / 3 := by
        simp only [P, Q, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3), he_norm]
      _ ≤ (1 / 3 : ℝ) * 1 + 1 / 3 := by gcongr
      _ ≤ 1 := by norm_num
  have hfix : ∃ x ∈ closedBall (0 : E) 1, P x + Q x = x :=
    krasnoselskiiFixedPoint_closedBall zero_le_one (by norm_num) hP_lip hQ_cont hQ_comp hPQ
  exact ⟨P, Q, hP_ne, hP_nonconst, hQ_ne, hP_lip, hQ_cont, hQ_comp, hPQ, hfix⟩

/-- Sharpness counterexample showing that the strict contraction condition $K < 1$ cannot be
weakened to $K = 1$: on $M = [0, \infty) \subseteq \mathbb{R}$, $P = \mathrm{id}$ ($1$-Lipschitz)
and $Q \equiv 1$ satisfy all remaining hypotheses of `krasnoselskiiFixedPoint_closedConvex`, yet
$P(x) + Q(x) = x + 1 \neq x$ for all $x \in M$. -/
theorem exists_counterexample_krasnoselskii_nonexpansive :
    ∃ (M : Set ℝ) (P Q : ℝ → ℝ),
      IsClosed M ∧ Convex ℝ M ∧ M.Nonempty ∧
        LipschitzOnWith 1 P M ∧ ContinuousOn Q M ∧
        IsCompact (closure (Q '' M)) ∧
        (∀ x ∈ M, ∀ y ∈ M, P x + Q y ∈ M) ∧
        ∀ x ∈ M, P x + Q x ≠ x := by
  refine ⟨Ici (0 : ℝ), id, fun _ ↦ (1 : ℝ), isClosed_Ici, convex_Ici 0, nonempty_Ici,
    LipschitzWith.id.lipschitzOnWith, continuousOn_const,
    isCompact_closure_image_const (Ici 0) 1, ?_, ?_⟩
  · intro x hx y _
    change 0 ≤ x + 1
    linarith [mem_Ici.mp hx]
  · intro x _ h
    change x + 1 = x at h
    linarith

/-- Sharpness counterexample showing that closedness of $M$ cannot be dropped: on the bounded
convex open interval $M = (0, 1) \subseteq \mathbb{R}$, $P(x) = x / 2$ ($1/2$-Lipschitz) and
$Q \equiv 0$ satisfy all remaining hypotheses of `krasnoselskiiFixedPoint_closedConvex`, yet
$P(x) + Q(x) = x / 2 \neq x$ for all $x \in M$. -/
theorem exists_counterexample_krasnoselskii_not_closed :
    ∃ (M : Set ℝ) (P Q : ℝ → ℝ),
      Bornology.IsBounded M ∧ Convex ℝ M ∧ M.Nonempty ∧
        LipschitzOnWith (1 / 2 : NNReal) P M ∧ ContinuousOn Q M ∧
        IsCompact (closure (Q '' M)) ∧
        (∀ x ∈ M, ∀ y ∈ M, P x + Q y ∈ M) ∧
        ∀ x ∈ M, P x + Q x ≠ x := by
  refine ⟨Ioo (0 : ℝ) 1, fun x ↦ x / 2, 0, isBounded_Ioo 0 1, convex_Ioo 0 1,
    ⟨1 / 2, by norm_num, by norm_num⟩, ?_, continuousOn_const,
    isCompact_closure_image_const (Ioo 0 1) 0, ?_, ?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, show x / 2 - y / 2 = (1 / 2 : ℝ) * (x - y) by ring, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  · intro x hx _ _
    simp only [Pi.zero_apply, add_zero]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro x hx h
    simp only [Pi.zero_apply, add_zero] at h
    have hx0 : x = 0 := by linarith
    linarith [hx.1]

/-- Sharpness counterexample showing that convexity of $M$ cannot be dropped: on the finite closed
bounded subset $M = \{-1, 1\} \subseteq \mathbb{R}$, $P \equiv 0$ ($0$-Lipschitz) and
$Q(y) = -y$ satisfy all remaining hypotheses of `krasnoselskiiFixedPoint_closedConvex`, yet
$P(x) + Q(x) = -x \neq x$ for all $x \in M$. -/
theorem exists_counterexample_krasnoselskii_not_convex :
    ∃ (M : Set ℝ) (P Q : ℝ → ℝ),
      IsClosed M ∧ Bornology.IsBounded M ∧ M.Nonempty ∧
        LipschitzOnWith 0 P M ∧ ContinuousOn Q M ∧
        IsCompact (closure (Q '' M)) ∧
        (∀ x ∈ M, ∀ y ∈ M, P x + Q y ∈ M) ∧
        ∀ x ∈ M, P x + Q x ≠ x := by
  let M : Set ℝ := {-1, 1}
  have hM_fin : M.Finite := (finite_singleton (1 : ℝ)).insert (-1)
  have hM_comp : IsCompact M := hM_fin.isCompact
  have hQ_cont : ContinuousOn (fun y : ℝ ↦ -y) M := continuous_neg.continuousOn
  have hQ_img_comp : IsCompact ((fun y : ℝ ↦ -y) '' M) := hM_comp.image_of_continuousOn hQ_cont
  refine ⟨M, 0, fun y ↦ -y, hM_fin.isClosed, hM_fin.isBounded, ⟨1, by simp [M]⟩,
    LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp, hQ_cont,
    by rwa [hQ_img_comp.isClosed.closure_eq], ?_, ?_⟩
  · intro x _ y hy
    rcases mem_insert_iff.mp hy with rfl | hy1
    · simp [M]
    · rw [mem_singleton_iff.mp hy1]
      simp [M]
  · intro x hx h
    have hx0 : x = 0 := by linarith [show (0 : ℝ) + -x = x from h]
    rcases mem_insert_iff.mp hx with rfl | hx1
    · norm_num at hx0
    · rw [mem_singleton_iff.mp hx1] at hx0
      norm_num at hx0

end Witnesses

end FixedPoint
