/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.GameTheory.NormalMap

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Local Variational Inequalities, Cost-Minimization Nash Equilibria, and Convexity

This module develops local Stampacchia variational inequalities, unconstrained cost-minimization
Nash equilibria, first-order local VI characterizations of `GameTheory.IsCostNashEquilibriumOn`,
compact-convex equilibrium existence, and separation witnesses demonstrating the necessity of
convexity:

1. **Local Stampacchia variational inequalities**: `GameTheory.IsLocalVariationalInequalitySol`
   requires `x ∈ K` together with a convex neighborhood `V ∈ 𝓝 x` on which
   `0 ≤ inner ℝ (G x) (y - x)` for all `y ∈ K ∩ V`. We establish its basic API,
   `IsVariationalInequalitySol.isLocalVariationalInequalitySol`,
   `IsLocalVariationalInequalitySol.mem`, subset restriction
   (`IsLocalVariationalInequalitySol.mono`),
   local-to-global equivalence on convex sets
   (`isLocalVariationalInequalitySol_iff_isVariationalInequalitySol_of_convex`), Minty's local
   characterization (`isLocalVariationalInequalitySol_iff_minty`), and uniqueness under strict
   monotonicity.
2. **Cost-minimization Nash equilibrium helpers**: projection lemmas
   `GameTheory.IsCostNashEquilibriumOn.coord_mem` and `GameTheory.IsCostNashEquilibriumOn.le`,
   together with unconstrained cost-minimization Nash equilibria `GameTheory.IsCostNashEquilibrium`
   and negation duality (`isCostNashEquilibrium_iff_isNashEquilibrium_neg`).
3. **First-order local VI characterization and existence**: on product strategy sets
   `piLpStrategySet S`, if each feasible set `S i` is convex and each unilateral cost section
   `w ↦ J i (Function.update (WithLp.ofLp zStar) i w)` is convex on `S i` with gradient
   `F zStar i` at `zStar i`, then every local variational inequality solution `zStar` yields a
   global cost-minimization Nash equilibrium `WithLp.ofLp zStar`
   (`isCostNashEquilibriumOn_of_isLocalVariationalInequalitySol`), with `HasFDerivAt` and
   `DifferentiableAt` variants, the first-order necessary converse
   (`isLocalVariationalInequalitySol_of_isCostNashEquilibriumOn`), and global existence on nonempty
   compact convex strategy sets in finite-dimensional real inner product spaces via
   Hartman–Stampacchia (`exists_isCostNashEquilibriumOn_of_compact_convex`).
4. **Nontrivial separation witnesses**: concrete positive and negative witnesses on `ℝ` and
   `EuclideanSpace ℝ (Fin 2)`, including a nonconvex quartic cost game on `[-2, 2]` where
   `zStar = 0` is a local variational inequality solution (and local minimizer) yet fails to be a
   global cost-minimization Nash equilibrium, proving the necessity of convexity.

## Main declarations

- `GameTheory.IsLocalVariationalInequalitySol`, `GameTheory.isLocalVariationalInequalitySol_def`,
  `GameTheory.isLocalVariationalInequalitySol_iff`,
  `GameTheory.IsLocalVariationalInequalitySol.mem`,
  `GameTheory.IsLocalVariationalInequalitySol.mono`,
  `GameTheory.IsVariationalInequalitySol.isLocalVariationalInequalitySol`,
  `GameTheory.isLocalVariationalInequalitySol_iff_isVariationalInequalitySol_of_convex`,
  `GameTheory.isLocalVariationalInequalitySol_iff_minty`,
  `GameTheory.minty_of_isLocalVariationalInequalitySol_of_isMonotoneOperatorOn`,
  `GameTheory.eq_of_isLocalVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn`: local
  Stampacchia variational inequalities and local-to-global equivalence.
- `GameTheory.IsCostNashEquilibriumOn.coord_mem`, `GameTheory.IsCostNashEquilibriumOn.le`,
  `GameTheory.IsCostNashEquilibrium`, `GameTheory.isCostNashEquilibrium_def`,
  `GameTheory.isCostNashEquilibrium_iff`, `GameTheory.isCostNashEquilibriumOn_univ_iff`,
  `GameTheory.isCostNashEquilibrium_iff_isNashEquilibrium_neg`: cost-minimization Nash equilibrium
  accessors and unconstrained negation duality.
- `GameTheory.isCostNashEquilibriumOn_of_isLocalVariationalInequalitySol`,
  `GameTheory.isCostNashEquilibriumOn_of_isLocalVariationalInequalitySol_of_hasFDerivAt`,
  `GameTheory.isCostNashEquilibriumOn_of_hasFDerivAt_local`,
  `GameTheory.isCostNashEquilibriumOn_of_isLocalVariationalInequalitySol_of_differentiableAt`,
  `GameTheory.isLocalVariationalInequalitySol_of_isCostNashEquilibriumOn`,
  `GameTheory.isLocalVariationalInequalitySol_of_isCostNashEquilibriumOn_of_hasFDerivAt`,
  `GameTheory.isLocalVariationalInequalitySol_of_isCostNashEquilibriumOn_of_differentiableAt`,
  `GameTheory.isCostNashEquilibriumOn_iff_isLocalVariationalInequalitySol`,
  `GameTheory.isCostNashEquilibriumOn_iff_isLocalVariationalInequalitySol_of_differentiableAt`,
  `GameTheory.exists_isCostNashEquilibriumOn_of_compact_convex`,
  `GameTheory.exists_isCostNashEquilibriumOn_of_compact_convex_of_hasGradientAt`,
  `GameTheory.exists_isCostNashEquilibriumOn_of_compact_convex_of_hasFDerivAt`: local VI to global
  cost-minimization Nash equilibrium theorems and compact-convex existence.
- `GameTheory.quarticNonconvexCost`, `GameTheory.quarticNonconvexGrad`,
  `GameTheory.hasGradientAt_quarticNonconvexCost`,
  `GameTheory.isLocalVariationalInequalitySol_Icc_quarticNonconvexGrad_zero`,
  `GameTheory.isVariationalInequalitySol_Icc_quarticNonconvexGrad_zero`,
  `GameTheory.isLocalMin_quarticNonconvexCost_zero`,
  `GameTheory.not_isMinOn_Icc_quarticNonconvexCost_zero`,
  `GameTheory.not_convexOn_Icc_quarticNonconvexCost`, `GameTheory.quarticGameCost`,
  `GameTheory.quarticGameGrad`, `GameTheory.hasGradientAt_quarticGameCost`,
  `GameTheory.isLocalVariationalInequalitySol_Icc_quarticGameGrad_zero`,
  `GameTheory.not_isCostNashEquilibriumOn_Icc_quarticGameCost_zero`,
  `GameTheory.not_convexOn_Icc_quarticGameCost_zero`, `GameTheory.convexQuadMinGameCost`,
  `GameTheory.convexQuadMinGameGrad`, `GameTheory.convexOn_convexQuadMinGameCost`,
  `GameTheory.hasGradientAt_convexQuadMinGameCost`,
  `GameTheory.isLocalVariationalInequalitySol_Icc_convexQuadMinGameGrad_zero`,
  `GameTheory.isCostNashEquilibriumOn_Icc_convexQuadMinGameCost_zero`,
  `GameTheory.exists_isCostNashEquilibriumOn_convexQuadMinGameCost`,
  `GameTheory.not_isLocalVariationalInequalitySol_Icc_convexQuadMinGameGrad_e0`,
  `GameTheory.not_isCostNashEquilibriumOn_Icc_convexQuadMinGameCost_e0`,
  `GameTheory.isLocalVariationalInequalitySol_Icc_id_zero`,
  `GameTheory.not_isLocalVariationalInequalitySol_Icc_id_one`,
  `GameTheory.isLocalVariationalInequalitySol_nonconvex_const_neg_one`,
  `GameTheory.not_isVariationalInequalitySol_nonconvex_const_neg_one`,
  `GameTheory.exists_nontrivial_isLocalVariationalInequalitySol`,
  `GameTheory.exists_nontrivial_not_isLocalVariationalInequalitySol`,
  `GameTheory.exists_nontrivial_isLocalVariationalInequalitySol_not_isVariationalInequalitySol`,
  `GameTheory.exists_nontrivial_isLocalVariationalInequalitySol_not_isCostNashEquilibriumOn`:
  concrete separation witnesses and quartic nonconvex counterexamples.
-/

public section

open scoped Topology

namespace GameTheory

/-! ### Local Stampacchia Variational Inequalities -/

section LocalVI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A point `x : E` is a local Stampacchia variational inequality solution of `VI(K, G)` on
`K : Set E` for an operator `G : E → E` if `x ∈ K` and there exists a convex neighborhood
`V ∈ 𝓝 x` such that `0 ≤ inner ℝ (G x) (y - x)` for all `y ∈ K ∩ V`. -/
@[expose]
def IsLocalVariationalInequalitySol (K : Set E) (G : E → E) (x : E) : Prop :=
  x ∈ K ∧ ∃ V ∈ 𝓝 x, Convex ℝ V ∧ ∀ y ∈ K ∩ V, 0 ≤ inner ℝ (G x) (y - x)

/-- Definitional equality for `GameTheory.IsLocalVariationalInequalitySol`. -/
theorem isLocalVariationalInequalitySol_def (K : Set E) (G : E → E) (x : E) :
    IsLocalVariationalInequalitySol K G x =
      (x ∈ K ∧ ∃ V ∈ 𝓝 x, Convex ℝ V ∧ ∀ y ∈ K ∩ V, 0 ≤ inner ℝ (G x) (y - x)) :=
  rfl

/-- Logical equivalence unfolding `GameTheory.IsLocalVariationalInequalitySol`. -/
theorem isLocalVariationalInequalitySol_iff {K : Set E} {G : E → E} {x : E} :
    IsLocalVariationalInequalitySol K G x ↔
      x ∈ K ∧ ∃ V ∈ 𝓝 x, Convex ℝ V ∧ ∀ y ∈ K ∩ V, 0 ≤ inner ℝ (G x) (y - x) :=
  Iff.rfl

/-- Any local variational inequality solution of `VI(K, G)` belongs to `K`. -/
theorem IsLocalVariationalInequalitySol.mem {K : Set E} {G : E → E} {x : E}
    (h : IsLocalVariationalInequalitySol K G x) : x ∈ K :=
  h.1

/-- Restricting the feasible set preserves local variational inequality solutions. -/
theorem IsLocalVariationalInequalitySol.mono {K₁ K₂ : Set E} {G : E → E} {x : E}
    (h : IsLocalVariationalInequalitySol K₂ G x) (hsub : K₁ ⊆ K₂) (hx : x ∈ K₁) :
    IsLocalVariationalInequalitySol K₁ G x := by
  obtain ⟨_, V, hV_nhds, hV_conv, hlocal⟩ := h
  exact ⟨hx, V, hV_nhds, hV_conv, fun y hy ↦ hlocal y ⟨hsub hy.1, hy.2⟩⟩

/-- Every global Stampacchia variational inequality solution of `VI(K, G)` is a local variational
inequality solution. -/
theorem IsVariationalInequalitySol.isLocalVariationalInequalitySol {K : Set E} {G : E → E} {x : E}
    (h : IsVariationalInequalitySol K G x) : IsLocalVariationalInequalitySol K G x :=
  ⟨h.mem, Set.univ, Filter.univ_mem, convex_univ, fun _ hy ↦ h.inner_nonneg hy.1⟩

private lemma exists_convex_inter_nhds_mem {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {K V : Set H} (hconv : Convex ℝ K) {x : H} (hV : V ∈ 𝓝 x) (hx : x ∈ K) {y : H}
    (hy : y ∈ K) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ x + t • (y - x) ∈ K ∩ V := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hV
  let d : ℝ := ‖y - x‖ + 1
  have hd_pos : 0 < d := by positivity
  let t : ℝ := min 1 ((r / 2) / d)
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (half_pos hr_pos) hd_pos)
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have hmem_K : x + t • (y - x) ∈ K := by
    rw [show x + t • (y - x) = (1 - t) • x + t • y by rw [sub_smul, one_smul, smul_sub]; abel]
    exact hconv hx hy (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t)
  have hmem_V : x + t • (y - x) ∈ V := by
    apply hr_sub
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    have hmul : t * ‖y - x‖ ≤ r / 2 := by
      have h1 : t * d ≤ r / 2 := (le_div_iff₀ hd_pos).mp (min_le_right _ _)
      linarith [ht_pos]
    linarith
  exact ⟨t, ht_pos, ht_le_one, hmem_K, hmem_V⟩

/-- On a convex set `K : Set E`, every local Stampacchia variational inequality solution of
`VI(K, G)` is a global variational inequality solution. -/
theorem isLocalVariationalInequalitySol_iff_isVariationalInequalitySol_of_convex
    {K : Set E} (hconv : Convex ℝ K) {G : E → E} {x : E} :
    IsLocalVariationalInequalitySol K G x ↔ IsVariationalInequalitySol K G x := by
  refine ⟨fun hloc ↦ ?_, fun hvi ↦ hvi.isLocalVariationalInequalitySol⟩
  obtain ⟨hx, V, hV_nhds, _, hlocal⟩ := hloc
  rw [isVariationalInequalitySol_iff]
  refine ⟨hx, fun y hy ↦ ?_⟩
  obtain ⟨t, ht_pos, _, hmem⟩ := exists_convex_inter_nhds_mem hconv hV_nhds hx hy
  have hvi_z := hlocal (x + t • (y - x)) hmem
  rw [add_sub_cancel_left, real_inner_smul_right] at hvi_z
  exact (mul_nonneg_iff_of_pos_left ht_pos).mp hvi_z

/-- **Minty characterization for local variational inequalities**: when `K : Set E` is convex and
`G : E → E` is monotone and continuous on `K`, `x` is a local solution of `VI(K, G)` if and only
if `x ∈ K` and `0 ≤ inner ℝ (G y) (y - x)` for all `y ∈ K`. -/
theorem isLocalVariationalInequalitySol_iff_minty {K : Set E} (hconv : Convex ℝ K) {G : E → E}
    (hmono : IsMonotoneOperatorOn K G) (hcont : ContinuousOn G K) {x : E} :
    IsLocalVariationalInequalitySol K G x ↔ x ∈ K ∧ ∀ y ∈ K, 0 ≤ inner ℝ (G y) (y - x) :=
  (isLocalVariationalInequalitySol_iff_isVariationalInequalitySol_of_convex hconv).trans
    (isVariationalInequalitySol_iff_minty hconv hmono hcont)

/-- When `K : Set E` is convex and `G : E → E` is monotone on `K`, every local Stampacchia
variational inequality solution `x` of `VI(K, G)` satisfies the Minty inequality
`0 ≤ inner ℝ (G y) (y - x)` for all `y ∈ K` (even without continuity of `G`). -/
theorem minty_of_isLocalVariationalInequalitySol_of_isMonotoneOperatorOn
    {K : Set E} (hconv : Convex ℝ K) {G : E → E} (hmono : IsMonotoneOperatorOn K G)
    {x : E} (hloc : IsLocalVariationalInequalitySol K G x) :
    ∀ y ∈ K, 0 ≤ inner ℝ (G y) (y - x) := by
  have hvi := (isLocalVariationalInequalitySol_iff_isVariationalInequalitySol_of_convex
    hconv).mp hloc
  intro y hy
  have hm := hmono y hy x hvi.mem
  rw [inner_sub_left] at hm
  linarith [hvi.inner_nonneg hy]

/-- Uniqueness of local variational inequality solutions for strictly monotone operators on convex
sets. -/
theorem eq_of_isLocalVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn {K : Set E}
    (hconv : Convex ℝ K) {G : E → E} (hstrict : IsStrictlyMonotoneOperatorOn K G) {x y : E}
    (hx : IsLocalVariationalInequalitySol K G x) (hy : IsLocalVariationalInequalitySol K G y) :
    x = y :=
  eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn hstrict
    ((isLocalVariationalInequalitySol_iff_isVariationalInequalitySol_of_convex hconv).mp hx)
    ((isLocalVariationalInequalitySol_iff_isVariationalInequalitySol_of_convex hconv).mp hy)

end LocalVI

/-! ### Cost-Minimization Nash Equilibria -/

section CostNashEquilibrium

variable {ι : Type*} {E : ι → Type*}

/-- Coordinatewise feasibility for a constrained cost-minimization Nash equilibrium. -/
theorem IsCostNashEquilibriumOn.coord_mem [DecidableEq ι] {S : ∀ i, Set (E i)}
    {J : ι → (∀ j, E j) → ℝ} {x : ∀ j, E j} (h : IsCostNashEquilibriumOn S J x) (i : ι) :
    x i ∈ S i :=
  h.1 i

/-- Unilateral optimality inequality for a constrained cost-minimization Nash equilibrium. -/
theorem IsCostNashEquilibriumOn.le [DecidableEq ι] {S : ∀ i, Set (E i)}
    {J : ι → (∀ j, E j) → ℝ} {x : ∀ j, E j} (h : IsCostNashEquilibriumOn S J x) (i : ι)
    {z : E i} (hz : z ∈ S i) :
    J i x ≤ J i (Function.update x i z) :=
  h.2 i z hz

/-- Unconstrained cost-minimization Nash equilibrium across the full strategy spaces `E i`. -/
@[expose]
def IsCostNashEquilibrium [DecidableEq ι] (J : ι → (∀ j, E j) → ℝ) (x : ∀ j, E j) : Prop :=
  ∀ i (z : E i), J i x ≤ J i (Function.update x i z)

/-- Definitional equality for `GameTheory.IsCostNashEquilibrium`. -/
theorem isCostNashEquilibrium_def [DecidableEq ι] (J : ι → (∀ j, E j) → ℝ) (x : ∀ j, E j) :
    IsCostNashEquilibrium J x = (∀ i (z : E i), J i x ≤ J i (Function.update x i z)) :=
  rfl

/-- Logical characterization of `GameTheory.IsCostNashEquilibrium`. -/
theorem isCostNashEquilibrium_iff [DecidableEq ι] {J : ι → (∀ j, E j) → ℝ} {x : ∀ j, E j} :
    IsCostNashEquilibrium J x ↔ ∀ i (z : E i), J i x ≤ J i (Function.update x i z) :=
  Iff.rfl

/-- Constrained cost-minimization Nash equilibrium on `fun _ ↦ Set.univ` coincides with
`GameTheory.IsCostNashEquilibrium`. -/
theorem isCostNashEquilibriumOn_univ_iff [DecidableEq ι] {J : ι → (∀ j, E j) → ℝ}
    {x : ∀ j, E j} :
    IsCostNashEquilibriumOn (fun _ ↦ Set.univ) J x ↔ IsCostNashEquilibrium J x := by
  simp only [isCostNashEquilibriumOn_iff, Set.mem_univ, implies_true, true_and,
    forall_true_left, isCostNashEquilibrium_iff]

/-- Unconstrained cost-minimization Nash equilibria for costs `J` coincide with unconstrained
utility-maximization Nash equilibria (`GameTheory.IsNashEquilibrium`) for `fun i y ↦ -J i y`. -/
theorem isCostNashEquilibrium_iff_isNashEquilibrium_neg [DecidableEq ι]
    {J : ι → (∀ j, E j) → ℝ} {x : ∀ j, E j} :
    IsCostNashEquilibrium J x ↔ IsNashEquilibrium (fun i y ↦ -J i y) x := by
  simp only [isCostNashEquilibrium_iff, isNashEquilibrium_iff, neg_le_neg_iff]

end CostNashEquilibrium

/-! ### Local Variational Inequalities and Cost-Minimization Nash Equilibria -/

section LocalVIAndCostNash

private lemma hasDerivAt_lineSegment {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {φ : H → ℝ} {L : H →L[ℝ] ℝ} {x : H} (hf : HasFDerivAt φ L x) (y : H) :
    HasDerivAt (fun t : ℝ ↦ φ (x + t • (y - x))) (L (y - x)) 0 := by
  have hseg : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (y - x)).const_add x
  have hf0 : HasFDerivAt φ L (x + (0 : ℝ) • (y - x)) := by
    simpa only [zero_smul, add_zero] using hf
  exact hf0.comp_hasDerivAt 0 hseg

private lemma add_smul_sub_mem_convex {H : Type*} [AddCommGroup H] [Module ℝ H] {K : Set H}
    (hK : Convex ℝ K) {x y : H} (hx : x ∈ K) (hy : y ∈ K) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    x + t • (y - x) ∈ K := by
  rw [show x + t • (y - x) = (1 - t) • x + t • y by rw [sub_smul, one_smul, smul_sub]; abel]
  exact hK hx hy (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

private lemma isMinOn_of_hasFDerivAt_of_convexOn {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {K : Set H} {φ : H → ℝ} {L : H →L[ℝ] ℝ} {x : H}
    (hconv : ConvexOn ℝ K φ) (hx : x ∈ K) (hf : HasFDerivAt φ L x)
    (hvi : ∀ y ∈ K, 0 ≤ L (y - x)) : IsMinOn φ K x := by
  intro y hy
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp
    (hasDerivAt_lineSegment hf y).hasDerivWithinAt
  have hle : L (y - x) ≤ φ y - φ x := by
    refine le_of_tendsto hslope ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcv := hconv.2 hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [show (1 - t) • x + t • y = x + t • (y - x) by rw [sub_smul, one_smul, smul_sub]; abel]
      at hcv
    simp only [smul_eq_mul] at hcv
    rw [slope_def_field, zero_smul, add_zero, sub_zero, div_le_iff₀ ht.1]
    linarith
  exact sub_nonneg.mp ((hvi y hy).trans hle)

private lemma forall_nonneg_of_isMinOn_of_hasFDerivAt {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {K : Set H} {φ : H → ℝ} {L : H →L[ℝ] ℝ} {x : H}
    (hconv : Convex ℝ K) (hx : x ∈ K) (hf : HasFDerivAt φ L x)
    (hmin : IsMinOn φ K x) : ∀ y ∈ K, 0 ≤ L (y - x) := by
  intro y hy
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp
    (hasDerivAt_lineSegment hf y).hasDerivWithinAt) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [slope_def_field, zero_smul, add_zero, sub_zero]
  exact div_nonneg (sub_nonneg.mpr
    (isMinOn_iff.mp hmin _ (add_smul_sub_mem_convex hconv hx hy ht.1.le ht.2.le))) ht.1.le

section InnerProductUnilateral

variable {ι : Type*} {E : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]

/-- **First-order local VI sufficiency for convex minimization games**: if each unilateral cost
section `w ↦ J i (Function.update (WithLp.ofLp zStar) i w)` is convex on `S i` and has gradient
`F zStar i` at `zStar i`, and `zStar` is a local variational inequality solution of
`VI(piLpStrategySet S, F)`, then `WithLp.ofLp zStar` is a global cost-minimization Nash
equilibrium on `S` for `J`. -/
theorem isCostNashEquilibriumOn_of_isLocalVariationalInequalitySol
    {S : ∀ i, Set (E i)} {J : ι → (∀ j, E j) → ℝ} {F : PiLp 2 E → PiLp 2 E}
    {zStar : PiLp 2 E}
    (hconv : ∀ i, ConvexOn ℝ (S i) (fun w ↦ J i (Function.update (WithLp.ofLp zStar) i w)))
    (hgrad : ∀ i, HasGradientAt (fun w ↦ J i (Function.update (WithLp.ofLp zStar) i w))
      (F zStar i) (zStar i))
    (hloc : IsLocalVariationalInequalitySol (piLpStrategySet S) F zStar) :
    IsCostNashEquilibriumOn S J (WithLp.ofLp zStar) := by
  have hvi : IsVariationalInequalitySol (piLpStrategySet S) F zStar :=
    (isLocalVariationalInequalitySol_iff_isVariationalInequalitySol_of_convex
      (convex_piLpStrategySet fun i ↦ (hconv i).1)).mp hloc
  rw [isVariationalInequalitySol_piLpStrategySet_iff] at hvi
  rw [isCostNashEquilibriumOn_iff]
  refine ⟨fun i ↦ (hvi i).1, fun i z hz ↦ ?_⟩
  have hmin : IsMinOn (fun w ↦ J i (Function.update (WithLp.ofLp zStar) i w))
      (S i) (zStar i) :=
    isMinOn_of_hasFDerivAt_of_convexOn (hconv i) (hvi i).1 (hgrad i).hasFDerivAt
      fun y hy ↦ by simpa only [InnerProductSpace.toDual_apply_apply] using (hvi i).2 y hy
  simpa only [Function.update_eq_self] using isMinOn_iff.mp hmin z hz

/-- Fréchet-derivative (`HasFDerivAt` via Riesz dual) variant of
`GameTheory.isCostNashEquilibriumOn_of_isLocalVariationalInequalitySol`. -/
theorem isCostNashEquilibriumOn_of_isLocalVariationalInequalitySol_of_hasFDerivAt
    {S : ∀ i, Set (E i)} {J : ι → (∀ j, E j) → ℝ} {F : PiLp 2 E → PiLp 2 E}
    {zStar : PiLp 2 E}
    (hconv : ∀ i, ConvexOn ℝ (S i) (fun w ↦ J i (Function.update (WithLp.ofLp zStar) i w)))
    (hderiv : ∀ i, HasFDerivAt (fun w ↦ J i (Function.update (WithLp.ofLp zStar) i w))
      (InnerProductSpace.toDual ℝ (E i) (F zStar i)) (zStar i))
    (hloc : IsLocalVariationalInequalitySol (piLpStrategySet S) F zStar) :
    IsCostNashEquilibriumOn S J (WithLp.ofLp zStar) :=
  isCostNashEquilibriumOn_of_isLocalVariationalInequalitySol hconv
    (fun i ↦ hasGradientAt_iff_hasFDerivAt.mpr (hderiv i)) hloc

/-- First-order necessary optimality condition: on convex strategy sets `S i`, every global
cost-minimization Nash equilibrium `WithLp.ofLp zStar` at which unilateral cost sections have
gradients `F zStar i` is a local (in fact global) variational inequality solution of
`VI(piLpStrategySet S, F)`. -/
theorem isLocalVariationalInequalitySol_of_isCostNashEquilibriumOn
    {S : ∀ i, Set (E i)} {J : ι → (∀ j, E j) → ℝ} {F : PiLp 2 E → PiLp 2 E}
    {zStar : PiLp 2 E}
    (hS : ∀ i, Convex ℝ (S i))
    (hgrad : ∀ i, HasGradientAt (fun w ↦ J i (Function.update (WithLp.ofLp zStar) i w))
      (F zStar i) (zStar i))
    (hnash : IsCostNashEquilibriumOn S J (WithLp.ofLp zStar)) :
    IsLocalVariationalInequalitySol (piLpStrategySet S) F zStar := by
  refine IsVariationalInequalitySol.isLocalVariationalInequalitySol ?_
  rw [isVariationalInequalitySol_piLpStrategySet_iff]
  intro i
  refine ⟨hnash.coord_mem i, fun y hy ↦ ?_⟩
  have hmin : IsMinOn (fun w ↦ J i (Function.update (WithLp.ofLp zStar) i w))
      (S i) (zStar i) :=
    isMinOn_iff.mpr fun w hw ↦ by
      simpa only [Function.update_eq_self] using hnash.le i hw
  simpa only [InnerProductSpace.toDual_apply_apply] using
    forall_nonneg_of_isMinOn_of_hasFDerivAt (hS i) (hnash.coord_mem i)
      (hgrad i).hasFDerivAt hmin y hy

/-- Fréchet-derivative (`HasFDerivAt` via Riesz dual) variant of
`GameTheory.isLocalVariationalInequalitySol_of_isCostNashEquilibriumOn`. -/
theorem isLocalVariationalInequalitySol_of_isCostNashEquilibriumOn_of_hasFDerivAt
    {S : ∀ i, Set (E i)} {J : ι → (∀ j, E j) → ℝ} {F : PiLp 2 E → PiLp 2 E}
    {zStar : PiLp 2 E}
    (hS : ∀ i, Convex ℝ (S i))
    (hderiv : ∀ i, HasFDerivAt (fun w ↦ J i (Function.update (WithLp.ofLp zStar) i w))
      (InnerProductSpace.toDual ℝ (E i) (F zStar i)) (zStar i))
    (hnash : IsCostNashEquilibriumOn S J (WithLp.ofLp zStar)) :
    IsLocalVariationalInequalitySol (piLpStrategySet S) F zStar :=
  isLocalVariationalInequalitySol_of_isCostNashEquilibriumOn hS
    (fun i ↦ hasGradientAt_iff_hasFDerivAt.mpr (hderiv i)) hnash

/-- Full equivalence between global cost-minimization Nash equilibria and local variational
inequality solutions when unilateral cost sections are convex and admit gradients `F zStar i`. -/
theorem isCostNashEquilibriumOn_iff_isLocalVariationalInequalitySol
    {S : ∀ i, Set (E i)} {J : ι → (∀ j, E j) → ℝ} {F : PiLp 2 E → PiLp 2 E}
    {zStar : PiLp 2 E}
    (hconv : ∀ i, ConvexOn ℝ (S i) (fun w ↦ J i (Function.update (WithLp.ofLp zStar) i w)))
    (hgrad : ∀ i, HasGradientAt (fun w ↦ J i (Function.update (WithLp.ofLp zStar) i w))
      (F zStar i) (zStar i)) :
    IsCostNashEquilibriumOn S J (WithLp.ofLp zStar) ↔
      IsLocalVariationalInequalitySol (piLpStrategySet S) F zStar :=
  ⟨isLocalVariationalInequalitySol_of_isCostNashEquilibriumOn (fun i ↦ (hconv i).1) hgrad,
    isCostNashEquilibriumOn_of_isLocalVariationalInequalitySol hconv hgrad⟩

/-- `DifferentiableAt` variant of
`GameTheory.isCostNashEquilibriumOn_of_isLocalVariationalInequalitySol` using the unilateral Riesz
gradient operator. -/
theorem isCostNashEquilibriumOn_of_isLocalVariationalInequalitySol_of_differentiableAt
    {S : ∀ i, Set (E i)} {J : ι → (∀ j, E j) → ℝ} {zStar : PiLp 2 E}
    (hconv : ∀ i, ConvexOn ℝ (S i) (fun w ↦ J i (Function.update (WithLp.ofLp zStar) i w)))
    (hdiff : ∀ i, DifferentiableAt ℝ
      (fun w ↦ J i (Function.update (WithLp.ofLp zStar) i w)) (zStar i))
    (hloc : IsLocalVariationalInequalitySol (piLpStrategySet S)
      (fun z ↦ WithLp.toLp 2 fun i ↦
        gradient (fun w ↦ J i (Function.update (WithLp.ofLp z) i w)) (z i))
      zStar) :
    IsCostNashEquilibriumOn S J (WithLp.ofLp zStar) :=
  isCostNashEquilibriumOn_of_isLocalVariationalInequalitySol hconv
    (fun i ↦ (hdiff i).hasGradientAt) hloc

/-- `DifferentiableAt` variant of
`GameTheory.isLocalVariationalInequalitySol_of_isCostNashEquilibriumOn`. -/
theorem isLocalVariationalInequalitySol_of_isCostNashEquilibriumOn_of_differentiableAt
    {S : ∀ i, Set (E i)} {J : ι → (∀ j, E j) → ℝ} {zStar : PiLp 2 E}
    (hS : ∀ i, Convex ℝ (S i))
    (hdiff : ∀ i, DifferentiableAt ℝ
      (fun w ↦ J i (Function.update (WithLp.ofLp zStar) i w)) (zStar i))
    (hnash : IsCostNashEquilibriumOn S J (WithLp.ofLp zStar)) :
    IsLocalVariationalInequalitySol (piLpStrategySet S)
      (fun z ↦ WithLp.toLp 2 fun i ↦
        gradient (fun w ↦ J i (Function.update (WithLp.ofLp z) i w)) (z i))
      zStar :=
  isLocalVariationalInequalitySol_of_isCostNashEquilibriumOn hS
    (fun i ↦ (hdiff i).hasGradientAt) hnash

/-- Full equivalence between global cost-minimization Nash equilibria and local variational
inequality solutions for unilaterally convex differentiable cost functions. -/
theorem isCostNashEquilibriumOn_iff_isLocalVariationalInequalitySol_of_differentiableAt
    {S : ∀ i, Set (E i)} {J : ι → (∀ j, E j) → ℝ} {zStar : PiLp 2 E}
    (hconv : ∀ i, ConvexOn ℝ (S i) (fun w ↦ J i (Function.update (WithLp.ofLp zStar) i w)))
    (hdiff : ∀ i, DifferentiableAt ℝ
      (fun w ↦ J i (Function.update (WithLp.ofLp zStar) i w)) (zStar i)) :
    IsCostNashEquilibriumOn S J (WithLp.ofLp zStar) ↔
      IsLocalVariationalInequalitySol (piLpStrategySet S)
        (fun z ↦ WithLp.toLp 2 fun i ↦
          gradient (fun w ↦ J i (Function.update (WithLp.ofLp z) i w)) (z i))
        zStar :=
  isCostNashEquilibriumOn_iff_isLocalVariationalInequalitySol hconv
    (fun i ↦ (hdiff i).hasGradientAt)

end InnerProductUnilateral

section NormedDualUnilateral

/-- Dual Fréchet-derivative variant of
`GameTheory.isCostNashEquilibriumOn_of_isLocalVariationalInequalitySol`: for arbitrary real normed
strategy spaces `E i` and bounded linear functionals `L i : E i →L[ℝ] ℝ`, a local dual
variational inequality solution with unilaterally convex costs is a global cost-minimization Nash
equilibrium. -/
theorem isCostNashEquilibriumOn_of_hasFDerivAt_local
    {ι : Type*} {E : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {S : ∀ i, Set (E i)} {J : ι → (∀ j, E j) → ℝ} {L : ∀ i, E i →L[ℝ] ℝ}
    {zStar : PiLp 2 E}
    (hconv : ∀ i, ConvexOn ℝ (S i) (fun w ↦ J i (Function.update (WithLp.ofLp zStar) i w)))
    (hderiv : ∀ i, HasFDerivAt (fun w ↦ J i (Function.update (WithLp.ofLp zStar) i w))
      (L i) (zStar i))
    (hmem : zStar ∈ piLpStrategySet S)
    (hloc : ∃ V ∈ 𝓝 zStar, Convex ℝ V ∧
      ∀ y ∈ piLpStrategySet S ∩ V, 0 ≤ ∑ i, L i (y i - zStar i)) :
    IsCostNashEquilibriumOn S J (WithLp.ofLp zStar) := by
  obtain ⟨V, hV_nhds, _, hlocal⟩ := hloc
  rw [isCostNashEquilibriumOn_iff]
  refine ⟨fun i ↦ hmem i, fun i z hz ↦ ?_⟩
  have hmin : IsMinOn (fun w ↦ J i (Function.update (WithLp.ofLp zStar) i w))
      (S i) (zStar i) := by
    refine isMinOn_of_hasFDerivAt_of_convexOn (hconv i) (hmem i) (hderiv i) fun w hw ↦ ?_
    let y : PiLp 2 E := WithLp.toLp 2 (Function.update (WithLp.ofLp zStar) i w)
    have hy_mem : y ∈ piLpStrategySet S := by
      intro j
      by_cases hji : j = i
      · subst hji; simpa only [y, PiLp.toLp_apply, Function.update_self] using hw
      · simpa only [y, PiLp.toLp_apply, Function.update_of_ne hji] using hmem j
    obtain ⟨t, ht_pos, _, hzt⟩ := exists_convex_inter_nhds_mem
      (convex_piLpStrategySet fun j ↦ (hconv j).1) hV_nhds hmem hy_mem
    have hsum := hlocal (zStar + t • (y - zStar)) hzt
    have hterm : ∀ j, L j ((zStar + t • (y - zStar)) j - zStar j) =
        if j = i then t * L i (w - zStar i) else 0 := by
      intro j
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, add_sub_cancel_left, map_smul,
        smul_eq_mul]
      by_cases hji : j = i
      · subst hji; simp [y]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji]
        simp [y, hji]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
    exact (mul_nonneg_iff_of_pos_left ht_pos).mp hsum
  simpa only [Function.update_eq_self] using isMinOn_iff.mp hmin z hz

end NormedDualUnilateral

section FiniteDimensionalExistence

variable {ι : Type*} {E : ι → Type*} [Finite ι] [DecidableEq ι]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

/-- Existence of a global cost-minimization Nash equilibrium on nonempty compact convex strategy
sets in finite-dimensional real inner product spaces via Hartman–Stampacchia
(`GameTheory.exists_isVariationalInequalitySol_of_compact_convex`) for an explicit unilateral
gradient map `F`. -/
theorem exists_isCostNashEquilibriumOn_of_compact_convex_of_hasGradientAt
    {S : ∀ i, Set (E i)} {J : ι → (∀ j, E j) → ℝ} {F : PiLp 2 E → PiLp 2 E}
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsCompact (S i))
    (hconv : ∀ i, ∀ x ∈ Set.pi Set.univ S,
      ConvexOn ℝ (S i) (fun w ↦ J i (Function.update x i w)))
    (hgrad : ∀ i, ∀ z ∈ piLpStrategySet S,
      HasGradientAt (fun w ↦ J i (Function.update (WithLp.ofLp z) i w)) (F z i) (z i))
    (hcont : ContinuousOn F (piLpStrategySet S)) :
    ∃ x : ∀ i, E i, IsCostNashEquilibriumOn S J x := by
  have := Fintype.ofFinite ι
  have hx₀ : (fun j ↦ (hne j).some) ∈ Set.pi Set.univ S := fun j _ ↦ (hne j).some_mem
  have hS_conv : Convex ℝ (piLpStrategySet S) :=
    convex_piLpStrategySet fun i ↦ (hconv i _ hx₀).1
  obtain ⟨zStar, hzStar⟩ := exists_isVariationalInequalitySol_of_compact_convex
    (nonempty_piLpStrategySet hne) (isCompact_piLpStrategySet hcomp) hS_conv hcont
  refine ⟨WithLp.ofLp zStar, isCostNashEquilibriumOn_of_isLocalVariationalInequalitySol ?_ ?_
    hzStar.isLocalVariationalInequalitySol⟩
  · exact fun i ↦ hconv i (WithLp.ofLp zStar) (fun j _ ↦ hzStar.mem j)
  · exact fun i ↦ hgrad i zStar hzStar.mem

/-- Fréchet-derivative (`HasFDerivAt`) variant of
`GameTheory.exists_isCostNashEquilibriumOn_of_compact_convex_of_hasGradientAt`. -/
theorem exists_isCostNashEquilibriumOn_of_compact_convex_of_hasFDerivAt
    {S : ∀ i, Set (E i)} {J : ι → (∀ j, E j) → ℝ} {F : PiLp 2 E → PiLp 2 E}
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsCompact (S i))
    (hconv : ∀ i, ∀ x ∈ Set.pi Set.univ S,
      ConvexOn ℝ (S i) (fun w ↦ J i (Function.update x i w)))
    (hderiv : ∀ i, ∀ z ∈ piLpStrategySet S,
      HasFDerivAt (fun w ↦ J i (Function.update (WithLp.ofLp z) i w))
        (InnerProductSpace.toDual ℝ (E i) (F z i)) (z i))
    (hcont : ContinuousOn F (piLpStrategySet S)) :
    ∃ x : ∀ i, E i, IsCostNashEquilibriumOn S J x :=
  exists_isCostNashEquilibriumOn_of_compact_convex_of_hasGradientAt hne hcomp hconv
    (fun i z hz ↦ hasGradientAt_iff_hasFDerivAt.mpr (hderiv i z hz)) hcont

/-- Existence of a global cost-minimization Nash equilibrium on nonempty compact convex strategy
sets in finite-dimensional real inner product spaces via Hartman–Stampacchia
(`GameTheory.exists_isVariationalInequalitySol_of_compact_convex`) when unilateral cost sections
are convex and differentiable and the unilateral gradient map is continuous on
`piLpStrategySet S`. -/
theorem exists_isCostNashEquilibriumOn_of_compact_convex
    {S : ∀ i, Set (E i)} {J : ι → (∀ j, E j) → ℝ}
    (hne : ∀ i, (S i).Nonempty) (hcomp : ∀ i, IsCompact (S i))
    (hconv : ∀ i, ∀ x ∈ Set.pi Set.univ S,
      ConvexOn ℝ (S i) (fun w ↦ J i (Function.update x i w)))
    (hdiff : ∀ i, ∀ x ∈ Set.pi Set.univ S,
      DifferentiableAt ℝ (fun w ↦ J i (Function.update x i w)) (x i))
    (hcont : ContinuousOn
      (fun z : PiLp 2 E ↦ WithLp.toLp 2 fun i ↦
        gradient (fun w ↦ J i (Function.update (WithLp.ofLp z) i w)) (z i))
      (piLpStrategySet S)) :
    ∃ x : ∀ i, E i, IsCostNashEquilibriumOn S J x :=
  exists_isCostNashEquilibriumOn_of_compact_convex_of_hasGradientAt hne hcomp hconv
    (fun i z hz ↦ (hdiff i (WithLp.ofLp z) (fun j _ ↦ hz j)).hasGradientAt) hcont

end FiniteDimensionalExistence

end LocalVIAndCostNash

/-! ### Nontrivial Separation Witnesses and Nonconvex Quartic Counterexamples -/

section SeparationWitnesses

private lemma nontrivial_Icc_of_lt {a b : ℝ} (hab : a < b) : Nontrivial ↥(Set.Icc a b) := by
  refine ⟨⟨a, le_rfl, hab.le⟩, ⟨b, hab.le, le_rfl⟩, fun h ↦ ?_⟩
  have hval := congrArg Subtype.val h
  linarith

/-- Nonconvex quartic scalar cost `t ↦ (1 / 2) * t ^ 2 - (1 / 4) * t ^ 4` on `ℝ`, which has a
strict local minimizer and stationary point at `0` yet achieves a strictly lower value `-2 < 0` at
`2 ∈ [-2, 2]`. -/
@[expose]
noncomputable def quarticNonconvexCost (t : ℝ) : ℝ :=
  (1 / 2) * t ^ 2 - (1 / 4) * t ^ 4

/-- Definitional equality for `GameTheory.quarticNonconvexCost`. -/
theorem quarticNonconvexCost_def (t : ℝ) :
    quarticNonconvexCost t = (1 / 2) * t ^ 2 - (1 / 4) * t ^ 4 :=
  rfl

@[simp, grind =]
theorem quarticNonconvexCost_apply (t : ℝ) :
    quarticNonconvexCost t = (1 / 2) * t ^ 2 - (1 / 4) * t ^ 4 :=
  rfl

/-- Gradient `t ↦ t - t ^ 3` of `GameTheory.quarticNonconvexCost`. -/
@[expose]
def quarticNonconvexGrad (t : ℝ) : ℝ :=
  t - t ^ 3

/-- Definitional equality for `GameTheory.quarticNonconvexGrad`. -/
theorem quarticNonconvexGrad_def (t : ℝ) :
    quarticNonconvexGrad t = t - t ^ 3 :=
  rfl

@[simp, grind =]
theorem quarticNonconvexGrad_apply (t : ℝ) :
    quarticNonconvexGrad t = t - t ^ 3 :=
  rfl

/-- `GameTheory.quarticNonconvexCost` has derivative/gradient `t - t ^ 3` everywhere on `ℝ`. -/
theorem hasGradientAt_quarticNonconvexCost (t : ℝ) :
    HasGradientAt quarticNonconvexCost (quarticNonconvexGrad t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) ((1 / 2 : ℝ) * (2 * t ^ 1)) t :=
    (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 4 : ℝ) * s ^ 4) ((1 / 4 : ℝ) * (4 * t ^ 3)) t :=
    (hasDerivAt_pow 4 t).const_mul (1 / 4 : ℝ)
  have hsub : HasDerivAt quarticNonconvexCost (quarticNonconvexGrad t) t := by
    have hfun : quarticNonconvexCost =
        (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) - (fun s : ℝ ↦ (1 / 4 : ℝ) * s ^ 4) := rfl
    have hder : (1 / 2 : ℝ) * (2 * t ^ 1) - (1 / 4 : ℝ) * (4 * t ^ 3) =
        quarticNonconvexGrad t := by
      rw [quarticNonconvexGrad_def]
      ring
    rw [hfun, ← hder]
    exact h1.sub h2
  exact hsub.hasGradientAt

/-- `0` is a local variational inequality solution for `quarticNonconvexGrad` on `[-2, 2]`. -/
theorem isLocalVariationalInequalitySol_Icc_quarticNonconvexGrad_zero :
    IsLocalVariationalInequalitySol (Set.Icc (-2 : ℝ) 2) quarticNonconvexGrad 0 := by
  refine ⟨⟨by norm_num, by norm_num⟩, Metric.ball 0 1, Metric.ball_mem_nhds 0 zero_lt_one,
    convex_ball 0 1, fun y _ ↦ ?_⟩
  have hzero : quarticNonconvexGrad 0 = 0 := by norm_num [quarticNonconvexGrad_def]
  rw [hzero, inner_zero_left]

/-- `0` is also a global Stampacchia stationary VI solution for `quarticNonconvexGrad` on
`[-2, 2]`. -/
theorem isVariationalInequalitySol_Icc_quarticNonconvexGrad_zero :
    IsVariationalInequalitySol (Set.Icc (-2 : ℝ) 2) quarticNonconvexGrad 0 :=
  (isLocalVariationalInequalitySol_iff_isVariationalInequalitySol_of_convex
    (convex_Icc (-2) 2)).mp isLocalVariationalInequalitySol_Icc_quarticNonconvexGrad_zero

/-- `0` is a local minimizer of `quarticNonconvexCost` on `Metric.ball 0 1`, showing that `0` is
a genuine local minimum (not merely a saddle point) that fails global optimality on `[-2, 2]`. -/
theorem isLocalMin_quarticNonconvexCost_zero :
    ∀ t ∈ Metric.ball (0 : ℝ) 1, quarticNonconvexCost 0 ≤ quarticNonconvexCost t := by
  intro t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
  have hsq : t ^ 2 ≤ 1 := by nlinarith
  have hdiff : quarticNonconvexCost t - quarticNonconvexCost 0 =
      (1 / 4) * t ^ 2 * (2 - t ^ 2) := by
    rw [quarticNonconvexCost_def, quarticNonconvexCost_def]
    ring
  have hnonneg : 0 ≤ (1 / 4 : ℝ) * t ^ 2 * (2 - t ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg t)) (by linarith)
  linarith

/-- `0` fails to be a global minimizer of `quarticNonconvexCost` on `[-2, 2]` (since
`quarticNonconvexCost 2 = -2 < 0 = quarticNonconvexCost 0`). -/
theorem not_isMinOn_Icc_quarticNonconvexCost_zero :
    ¬ IsMinOn quarticNonconvexCost (Set.Icc (-2 : ℝ) 2) 0 := by
  intro hmin
  have hle := isMinOn_iff.mp hmin 2 ⟨by norm_num, le_rfl⟩
  norm_num [quarticNonconvexCost_def] at hle

/-- `quarticNonconvexCost` is not convex on `[-2, 2]`. -/
theorem not_convexOn_Icc_quarticNonconvexCost :
    ¬ ConvexOn ℝ (Set.Icc (-2 : ℝ) 2) quarticNonconvexCost := by
  intro hconv
  have h0 : (0 : ℝ) ∈ Set.Icc (-2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have h2 : (2 : ℝ) ∈ Set.Icc (-2 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
  have hineq := hconv.2 h0 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  norm_num [quarticNonconvexCost_def] at hineq

/-- Two-player nonconvex quartic cost game on `[-2, 2]²` (`EuclideanSpace ℝ (Fin 2)`):
`J i x = (1 / 2) * (x i) ^ 2 - (1 / 4) * (x i) ^ 4`. -/
@[expose]
noncomputable def quarticGameCost (i : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  quarticNonconvexCost (x i)

/-- Definitional equality for `GameTheory.quarticGameCost`. -/
theorem quarticGameCost_def (i : Fin 2) (x : Fin 2 → ℝ) :
    quarticGameCost i x = quarticNonconvexCost (x i) :=
  rfl

@[simp, grind =]
theorem quarticGameCost_apply (i : Fin 2) (x : Fin 2 → ℝ) :
    quarticGameCost i x = (1 / 2) * (x i) ^ 2 - (1 / 4) * (x i) ^ 4 :=
  rfl

/-- Unilateral gradient operator on `EuclideanSpace ℝ (Fin 2)` for `GameTheory.quarticGameCost`. -/
@[expose]
def quarticGameGrad (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ quarticNonconvexGrad (z i)

/-- Definitional equality for `GameTheory.quarticGameGrad`. -/
theorem quarticGameGrad_def (z : EuclideanSpace ℝ (Fin 2)) :
    quarticGameGrad z = WithLp.toLp 2 fun i ↦ quarticNonconvexGrad (z i) :=
  rfl

@[simp, grind =]
theorem quarticGameGrad_apply (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    quarticGameGrad z i = z i - (z i) ^ 3 :=
  rfl

/-- Unilateral gradient verification for `GameTheory.quarticGameCost`. -/
theorem hasGradientAt_quarticGameCost (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    HasGradientAt (fun w ↦ quarticGameCost i (Function.update (WithLp.ofLp z) i w))
      (quarticGameGrad z i) (z i) := by
  have hfun : (fun w ↦ quarticGameCost i (Function.update (WithLp.ofLp z) i w)) =
      quarticNonconvexCost := by
    ext w
    simp only [quarticGameCost_def, Function.update_self]
  rw [hfun]
  exact hasGradientAt_quarticNonconvexCost (z i)

/-- On `[-2, 2]²`, `zStar = 0` is a local variational inequality solution for `quarticGameGrad`. -/
theorem isLocalVariationalInequalitySol_Icc_quarticGameGrad_zero :
    IsLocalVariationalInequalitySol
      (piLpStrategySet (fun _ : Fin 2 ↦ Set.Icc (-2 : ℝ) 2)) quarticGameGrad 0 := by
  refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, Metric.ball 0 1,
    Metric.ball_mem_nhds 0 zero_lt_one, convex_ball 0 1, fun y _ ↦ ?_⟩
  have hzero : quarticGameGrad 0 = 0 := by
    ext i
    simp only [quarticGameGrad_apply, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero]
  rw [hzero, inner_zero_left]

/-- On `[-2, 2]²`, `zStar = 0` fails to be a global cost-minimization Nash equilibrium for
`quarticGameCost`, proving the necessity of unilateral convexity in
`GameTheory.isCostNashEquilibriumOn_of_isLocalVariationalInequalitySol`. -/
theorem not_isCostNashEquilibriumOn_Icc_quarticGameCost_zero :
    ¬ IsCostNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Icc (-2 : ℝ) 2) quarticGameCost
      (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 2))) := by
  rw [isCostNashEquilibriumOn_iff]
  rintro ⟨_, hmin⟩
  have hle := hmin 0 2 ⟨by norm_num, le_rfl⟩
  simp only [quarticGameCost_apply, PiLp.zero_apply, Function.update_self] at hle
  norm_num at hle

/-- Player `0`'s unilateral cost section in `quarticGameCost` at `0` fails convexity on
`[-2, 2]`. -/
theorem not_convexOn_Icc_quarticGameCost_zero :
    ¬ ConvexOn ℝ (Set.Icc (-2 : ℝ) 2)
      (fun w ↦ quarticGameCost 0
        (Function.update (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 2))) 0 w)) := by
  have hfun : (fun w ↦ quarticGameCost 0
      (Function.update (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 2))) 0 w)) =
      quarticNonconvexCost := by
    ext w
    simp only [quarticGameCost_def, Function.update_self]
  rw [hfun]
  exact not_convexOn_Icc_quarticNonconvexCost

/-- Coupled two-player convex quadratic minimization game on `ℝ²`:
`J 0 x = (1 / 2) * (x 0) ^ 2 + (1 / 2) * (x 0 * x 1)` and
`J 1 x = (1 / 2) * (x 1) ^ 2 - (1 / 2) * (x 0 * x 1)`. -/
@[expose]
noncomputable def convexQuadMinGameCost (i : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  if i = 0 then (1 / 2) * (x 0) ^ 2 + (1 / 2) * (x 0 * x 1)
  else (1 / 2) * (x 1) ^ 2 - (1 / 2) * (x 0 * x 1)

/-- Definitional equality for `GameTheory.convexQuadMinGameCost`. -/
theorem convexQuadMinGameCost_def (i : Fin 2) (x : Fin 2 → ℝ) :
    convexQuadMinGameCost i x =
      if i = 0 then (1 / 2) * (x 0) ^ 2 + (1 / 2) * (x 0 * x 1)
      else (1 / 2) * (x 1) ^ 2 - (1 / 2) * (x 0 * x 1) :=
  rfl

@[simp, grind =]
theorem convexQuadMinGameCost_zero (x : Fin 2 → ℝ) :
    convexQuadMinGameCost 0 x = (1 / 2) * (x 0) ^ 2 + (1 / 2) * (x 0 * x 1) :=
  rfl

@[simp, grind =]
theorem convexQuadMinGameCost_one (x : Fin 2 → ℝ) :
    convexQuadMinGameCost 1 x = (1 / 2) * (x 1) ^ 2 - (1 / 2) * (x 0 * x 1) :=
  rfl

/-- Unilateral gradient operator on `EuclideanSpace ℝ (Fin 2)` for
`GameTheory.convexQuadMinGameCost`. -/
@[expose]
noncomputable def convexQuadMinGameGrad (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z 0 + (1 / 2) * z 1, z 1 - (1 / 2) * z 0]

/-- Definitional equality for `GameTheory.convexQuadMinGameGrad`. -/
theorem convexQuadMinGameGrad_def (z : EuclideanSpace ℝ (Fin 2)) :
    convexQuadMinGameGrad z = WithLp.toLp 2 ![z 0 + (1 / 2) * z 1, z 1 - (1 / 2) * z 0] :=
  rfl

@[simp, grind =]
theorem convexQuadMinGameGrad_zero (z : EuclideanSpace ℝ (Fin 2)) :
    convexQuadMinGameGrad z 0 = z 0 + (1 / 2) * z 1 :=
  rfl

@[simp, grind =]
theorem convexQuadMinGameGrad_one (z : EuclideanSpace ℝ (Fin 2)) :
    convexQuadMinGameGrad z 1 = z 1 - (1 / 2) * z 0 :=
  rfl

/-- Unilateral convexity of `GameTheory.convexQuadMinGameCost` on `[-1, 1]`. -/
theorem convexOn_convexQuadMinGameCost (i : Fin 2) (x : Fin 2 → ℝ) :
    ConvexOn ℝ (Set.Icc (-1 : ℝ) 1)
      (fun w ↦ convexQuadMinGameCost i (Function.update x i w)) := by
  fin_cases i
  · change ConvexOn ℝ (Set.Icc (-1 : ℝ) 1)
      (fun w ↦ convexQuadMinGameCost 0 (Function.update x 0 w))
    refine ⟨convex_Icc (-1) 1, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, convexQuadMinGameCost_zero, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    have hsq : 0 ≤ a * b * (w₁ - w₂) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    nlinarith
  · change ConvexOn ℝ (Set.Icc (-1 : ℝ) 1)
      (fun w ↦ convexQuadMinGameCost 1 (Function.update x 1 w))
    refine ⟨convex_Icc (-1) 1, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, convexQuadMinGameCost_one, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    have hsq : 0 ≤ a * b * (w₁ - w₂) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    nlinarith

/-- Unilateral gradient verification for `GameTheory.convexQuadMinGameCost`. -/
theorem hasGradientAt_convexQuadMinGameCost (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    HasGradientAt (fun w ↦ convexQuadMinGameCost i (Function.update (WithLp.ofLp z) i w))
      (convexQuadMinGameGrad z i) (z i) := by
  fin_cases i
  · have h1 : HasDerivAt (fun w : ℝ ↦ (1 / 2 : ℝ) * w ^ 2)
        ((1 / 2 : ℝ) * (2 * (z 0) ^ 1)) (z 0) :=
      (hasDerivAt_pow 2 (z 0)).const_mul (1 / 2 : ℝ)
    have h2 : HasDerivAt (fun w : ℝ ↦ (1 / 2 : ℝ) * (w * z 1))
        ((1 / 2 : ℝ) * (1 * z 1)) (z 0) :=
      ((hasDerivAt_id (z 0)).mul_const (z 1)).const_mul (1 / 2 : ℝ)
    have hsum : HasDerivAt
        (fun w ↦ convexQuadMinGameCost 0 (Function.update (WithLp.ofLp z) 0 w))
        (convexQuadMinGameGrad z 0) (z 0) := by
      convert h1.add h2 using 1
      · ext w
        simp only [convexQuadMinGameCost_zero, Function.update_self,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        rfl
      · simp only [convexQuadMinGameGrad_zero]
        ring
    exact hsum.hasGradientAt
  · have h1 : HasDerivAt (fun w : ℝ ↦ (1 / 2 : ℝ) * w ^ 2)
        ((1 / 2 : ℝ) * (2 * (z 1) ^ 1)) (z 1) :=
      (hasDerivAt_pow 2 (z 1)).const_mul (1 / 2 : ℝ)
    have h2 : HasDerivAt (fun w : ℝ ↦ (1 / 2 : ℝ) * (z 0 * w))
        ((1 / 2 : ℝ) * (z 0 * 1)) (z 1) :=
      ((hasDerivAt_id (z 1)).const_mul (z 0)).const_mul (1 / 2 : ℝ)
    have hsub : HasDerivAt
        (fun w ↦ convexQuadMinGameCost 1 (Function.update (WithLp.ofLp z) 1 w))
        (convexQuadMinGameGrad z 1) (z 1) := by
      convert h1.sub h2 using 1
      · ext w
        simp only [convexQuadMinGameCost_one, Function.update_self,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        rfl
      · simp only [convexQuadMinGameGrad_one]
        ring
    exact hsub.hasGradientAt

/-- `0` is a local variational inequality solution for `convexQuadMinGameGrad` on `[-1, 1]²`. -/
theorem isLocalVariationalInequalitySol_Icc_convexQuadMinGameGrad_zero :
    IsLocalVariationalInequalitySol
      (piLpStrategySet (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1)) convexQuadMinGameGrad 0 := by
  refine ⟨fun _ ↦ ⟨by norm_num, zero_le_one⟩, Metric.ball 0 1,
    Metric.ball_mem_nhds 0 zero_lt_one, convex_ball 0 1, fun y _ ↦ ?_⟩
  have hzero : convexQuadMinGameGrad 0 = 0 := by
    ext i
    fin_cases i <;> simp
  rw [hzero, inner_zero_left]

/-- `0` is a global cost-minimization Nash equilibrium for `convexQuadMinGameCost` on
`[-1, 1]²`. -/
theorem isCostNashEquilibriumOn_Icc_convexQuadMinGameCost_zero :
    IsCostNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) convexQuadMinGameCost
      (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 2))) :=
  isCostNashEquilibriumOn_of_isLocalVariationalInequalitySol
    (fun i ↦ convexOn_convexQuadMinGameCost i _)
    (fun i ↦ hasGradientAt_convexQuadMinGameCost 0 i)
    isLocalVariationalInequalitySol_Icc_convexQuadMinGameGrad_zero

/-- Concrete application of `GameTheory.exists_isCostNashEquilibriumOn_of_compact_convex` on the
coupled two-player convex quadratic game `convexQuadMinGameCost` over `[-1, 1]²`. -/
theorem exists_isCostNashEquilibriumOn_convexQuadMinGameCost :
    ∃ x : Fin 2 → ℝ,
      IsCostNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) convexQuadMinGameCost x := by
  refine exists_isCostNashEquilibriumOn_of_compact_convex
    (fun _ ↦ ⟨0, by norm_num, zero_le_one⟩) (fun _ ↦ isCompact_Icc)
    (fun i x _ ↦ convexOn_convexQuadMinGameCost i x)
    (fun i x _ ↦ (hasGradientAt_convexQuadMinGameCost (WithLp.toLp 2 x) i).differentiableAt) ?_
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 fun i ↦
      gradient (fun w ↦ convexQuadMinGameCost i (Function.update (WithLp.ofLp z) i w)) (z i)) =
      convexQuadMinGameGrad := by
    ext z i
    exact (hasGradientAt_convexQuadMinGameCost z i).gradient
  rw [heq]
  have hcont : Continuous convexQuadMinGameGrad := by
    have h0 : Continuous (fun a : EuclideanSpace ℝ (Fin 2) ↦ a 0 + (1 / 2 : ℝ) * a 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).add
        (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
    have h1 : Continuous (fun a : EuclideanSpace ℝ (Fin 2) ↦ a 1 - (1 / 2 : ℝ) * a 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).sub
        (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0))
    refine Continuous.comp (PiLp.continuous_toLp 2 _) (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact h0
    · exact h1
  exact hcont.continuousOn

/-- `(1, 0)` is not a global cost-minimization Nash equilibrium for `convexQuadMinGameCost` on
`[-1, 1]²`. -/
theorem not_isCostNashEquilibriumOn_Icc_convexQuadMinGameCost_e0 :
    ¬ IsCostNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) convexQuadMinGameCost
      (WithLp.ofLp (WithLp.toLp 2 ![1, 0])) := by
  rw [isCostNashEquilibriumOn_iff]
  rintro ⟨_, hmin⟩
  have hle := hmin 0 0 ⟨by norm_num, zero_le_one⟩
  simp only [convexQuadMinGameCost_zero, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)] at hle
  norm_num at hle

/-- `(1, 0)` is not a local variational inequality solution for `convexQuadMinGameGrad` on
`[-1, 1]²`. -/
theorem not_isLocalVariationalInequalitySol_Icc_convexQuadMinGameGrad_e0 :
    ¬ IsLocalVariationalInequalitySol
      (piLpStrategySet (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1)) convexQuadMinGameGrad
      (WithLp.toLp 2 ![1, 0]) :=
  fun hloc ↦ not_isCostNashEquilibriumOn_Icc_convexQuadMinGameCost_e0
    (isCostNashEquilibriumOn_of_isLocalVariationalInequalitySol
      (fun i ↦ convexOn_convexQuadMinGameCost i _)
      (fun i ↦ hasGradientAt_convexQuadMinGameCost (WithLp.toLp 2 ![1, 0]) i) hloc)

/-- `0` is a local variational inequality solution for `id` on `[-1, 1] ⊆ ℝ`. -/
theorem isLocalVariationalInequalitySol_Icc_id_zero :
    IsLocalVariationalInequalitySol (Set.Icc (-1 : ℝ) 1) id 0 := by
  refine ⟨⟨by norm_num, zero_le_one⟩, Metric.ball 0 1, Metric.ball_mem_nhds 0 zero_lt_one,
    convex_ball 0 1, fun y _ ↦ ?_⟩
  simp only [id_eq, inner_zero_left, le_refl]

/-- `1` is not a local variational inequality solution for `id` on `[-1, 1] ⊆ ℝ`. -/
theorem not_isLocalVariationalInequalitySol_Icc_id_one :
    ¬ IsLocalVariationalInequalitySol (Set.Icc (-1 : ℝ) 1) id 1 := by
  rw [isLocalVariationalInequalitySol_iff]
  rintro ⟨_, V, hV, _, hlocal⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hV
  let δ : ℝ := min (1 / 2) (r / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hr_pos)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_lt_r : δ < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos)
  have hy_mem : 1 - δ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hy_ball : 1 - δ ∈ V := hr_sub (by
    rw [Metric.mem_ball, Real.dist_eq, show (1 - δ) - 1 = -δ by ring, abs_neg,
      abs_of_pos hδ_pos]
    exact hδ_lt_r)
  have hineq := hlocal (1 - δ) ⟨hy_mem, hy_ball⟩
  simp only [id_eq, RCLike.inner_apply, conj_trivial, mul_one] at hineq
  linarith

/-- On the nonconvex set `insert 0 (Set.Icc 1 2) ⊆ ℝ`, `0` is a local variational inequality
solution for the constant monotone operator `y ↦ -1`. -/
theorem isLocalVariationalInequalitySol_nonconvex_const_neg_one :
    IsLocalVariationalInequalitySol (insert (0 : ℝ) (Set.Icc 1 2)) (fun _ ↦ -1) 0 := by
  refine ⟨Set.mem_insert 0 _, Metric.ball 0 (1 / 2), Metric.ball_mem_nhds 0 (by norm_num),
    convex_ball 0 (1 / 2), fun y ⟨hyK, hyB⟩ ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hyB
  rcases Set.mem_insert_iff.mp hyK with rfl | ⟨hy1, _⟩
  · simp only [sub_self, inner_zero_right, le_refl]
  · exfalso
    linarith [le_abs_self y]

/-- On the nonconvex set `insert 0 (Set.Icc 1 2) ⊆ ℝ`, `0` fails to be a global variational
inequality solution for `y ↦ -1`, demonstrating sharpness of convexity in
`GameTheory.isLocalVariationalInequalitySol_iff_isVariationalInequalitySol_of_convex`. -/
theorem not_isVariationalInequalitySol_nonconvex_const_neg_one :
    ¬ IsVariationalInequalitySol (insert (0 : ℝ) (Set.Icc 1 2)) (fun _ ↦ -1) 0 := by
  rw [isVariationalInequalitySol_iff]
  rintro ⟨_, hvi⟩
  have hineq := hvi 1 (Set.mem_insert_of_mem 0 ⟨le_rfl, by norm_num⟩)
  norm_num at hineq

/-- Positive nontrivial witness for `GameTheory.IsLocalVariationalInequalitySol`. -/
theorem exists_nontrivial_isLocalVariationalInequalitySol :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 2)))
      (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x : EuclideanSpace ℝ (Fin 2)),
      Nontrivial ↥K ∧ IsLocalVariationalInequalitySol K G x := by
  refine ⟨piLpStrategySet (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1), convexQuadMinGameGrad, 0, ?_,
    isLocalVariationalInequalitySol_Icc_convexQuadMinGameGrad_zero⟩
  refine ⟨⟨0, fun _ ↦ ⟨by norm_num, zero_le_one⟩⟩,
    ⟨WithLp.toLp 2 ![1, 0], fun i ↦ by fin_cases i <;> simp⟩, fun h ↦ ?_⟩
  have h0 := congrArg (fun v : ↥(piLpStrategySet (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1)) ↦
    v.1 0) h
  norm_num at h0

/-- Negative nontrivial witness for `GameTheory.IsLocalVariationalInequalitySol`. -/
theorem exists_nontrivial_not_isLocalVariationalInequalitySol :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 2)))
      (G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x : EuclideanSpace ℝ (Fin 2)),
      Nontrivial ↥K ∧ x ∈ K ∧ ¬ IsLocalVariationalInequalitySol K G x := by
  refine ⟨piLpStrategySet (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1), convexQuadMinGameGrad,
    WithLp.toLp 2 ![1, 0], ?_, fun i ↦ by fin_cases i <;> simp,
    not_isLocalVariationalInequalitySol_Icc_convexQuadMinGameGrad_e0⟩
  refine ⟨⟨0, fun _ ↦ ⟨by norm_num, zero_le_one⟩⟩,
    ⟨WithLp.toLp 2 ![1, 0], fun i ↦ by fin_cases i <;> simp⟩, fun h ↦ ?_⟩
  have h0 := congrArg (fun v : ↥(piLpStrategySet (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1)) ↦
    v.1 0) h
  norm_num at h0

/-- Nontrivial separation witness showing that on a nonconvex set `K ⊆ ℝ` with a monotone operator
`G`, a local variational inequality solution need not be a global variational inequality
solution. -/
theorem exists_nontrivial_isLocalVariationalInequalitySol_not_isVariationalInequalitySol :
    ∃ (K : Set ℝ) (G : ℝ → ℝ) (x : ℝ),
      Nontrivial ↥K ∧ IsMonotoneOperatorOn K G ∧
        IsLocalVariationalInequalitySol K G x ∧ ¬ IsVariationalInequalitySol K G x := by
  refine ⟨insert (0 : ℝ) (Set.Icc 1 2), fun _ ↦ -1, 0, ?_, ?_,
    isLocalVariationalInequalitySol_nonconvex_const_neg_one,
    not_isVariationalInequalitySol_nonconvex_const_neg_one⟩
  · refine ⟨⟨0, Set.mem_insert 0 _⟩, ⟨1, Set.mem_insert_of_mem 0 ⟨le_rfl, by norm_num⟩⟩,
      fun h ↦ ?_⟩
    have hval := congrArg Subtype.val h
    norm_num at hval
  · intro x _ y _
    simp only [sub_self, inner_zero_left, le_refl]

/-- Nontrivial separation witness via the nonconvex quartic game on `[-2, 2]²` at `zStar = 0`,
demonstrating that all differentiability and local VI conditions hold at `0` while unilateral
convexity fails and `0` fails to be a global cost-minimization Nash equilibrium. -/
theorem exists_nontrivial_isLocalVariationalInequalitySol_not_isCostNashEquilibriumOn :
    ∃ (S : ∀ _ : Fin 2, Set ℝ) (J : Fin 2 → (Fin 2 → ℝ) → ℝ)
      (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (zStar : EuclideanSpace ℝ (Fin 2)),
      (∀ i, Nontrivial ↥(S i)) ∧ (∀ i, IsCompact (S i)) ∧ (∀ i, Convex ℝ (S i)) ∧
        (∀ i, HasGradientAt (fun w ↦ J i (Function.update (WithLp.ofLp zStar) i w))
          (F zStar i) (zStar i)) ∧
        IsLocalVariationalInequalitySol (piLpStrategySet S) F zStar ∧
        ¬ ConvexOn ℝ (S 0)
          (fun w ↦ J 0 (Function.update (WithLp.ofLp zStar) 0 w)) ∧
        ¬ IsCostNashEquilibriumOn S J (WithLp.ofLp zStar) :=
  ⟨fun _ ↦ Set.Icc (-2 : ℝ) 2, quarticGameCost, quarticGameGrad, 0,
    fun _ ↦ nontrivial_Icc_of_lt (by norm_num), fun _ ↦ isCompact_Icc,
    fun _ ↦ convex_Icc (-2) 2, fun i ↦ hasGradientAt_quarticGameCost 0 i,
    isLocalVariationalInequalitySol_Icc_quarticGameGrad_zero,
    not_convexOn_Icc_quarticGameCost_zero,
    not_isCostNashEquilibriumOn_Icc_quarticGameCost_zero⟩

end SeparationWitnesses

end GameTheory
