module

public import PaperLib.LowDimTopology.Surface.MobiusBand
public import PaperLib.Topology.Hyperspace.FiniteSubset
public import PaperLib.Topology.Hyperspace.FiniteSubsetBoundary
public import PaperLib.Topology.Hyperspace.Ganea
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Topology.Covering.Basic

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.ZMultiples
import TauCeti.Topology.Covering.Prod

/-!
# The Second Finite Subset Hyperspace of the Circle as the Compact Möbius Band

This module formalizes Morton's theorem identifying $\mathrm{Exp}_2(S^1)$
(`TopologicalSpace.FiniteSubsets Circle 2`) with the compact Möbius band
`PaperLib.LowDimTopology.MobiusBand`, together with the universal covering square, equivariance
under $N = \mathbb{Z} \rtimes S_2 \trianglelefteq G = \mathbb{Z}^2 \rtimes S_2$, boundary and
stratum identifications, local sections, compatible atlas charts, and witnesses. No global
`ChartedSpace` or `IsManifold` instance is attached to `FiniteSubsets Circle 2`.

## Main declarations

* `circleCovering`, `isCoveringMap_circleCovering`, `torusCovering`, `isCoveringMap_torusCovering`,
  `isQuotientMap_torusCovering`: universal covers $\mathbb{R} \to S^1$ and
  $\mathbb{R}^2 \to S^1 \times S^1$.
* `foldToUnit`, `torusToStrip`, `stripSection`, `isClosedEmbedding_stripSection`,
  `isQuotientMap_torusToStrip`: Morton's folding map and closed strip section.
* `TorusDeckGroup`, `torusDeckAct`, `stripDeckSubgroup`, `stripDeckNu`, `stripDeckRho`,
  `torusToStrip_torusDeckAct`, `torusToStrip_eq_iff`: deck actions of $G$ and $N$.
* `circleProdToFiniteSubsets`, `circleTwoHomeomorphMobius`, `morton_commutative_square`,
  `stripToCircleTwo`, `isCoveringMap_stripToCircleTwo`: $\mathrm{Exp}_2(S^1) \simeq_t M$.
* `PaperLib.TopologicalSpace.FiniteSubsets.compl_openStratum_two`,
  `circleTwoHomeomorphMobius_symm_image_boundary`,
  `circleTwoHomeomorphMobius_symm_image_interior`: boundary and open stratum.
* `prop_q_local_invert`, `prop_q_local_invert_transition`, `cor_q_local_invert`,
  `circleAngleChart`, `torusRectChart`, `prop_mobius_atlas`: local sections and product charts.
* `antipodalPairCircle`: antipodal pair interior witness.

`\label{sec:lowdim-surf-circle-second-mobius}`, formalizing Morton's symmetric-square
identification of the Möbius band (H. R. Morton, *Symmetric products of the circle*, Proc.
Cambridge Philos. Soc. 63 (1967), 349–352):

* `\label{def:csm-circle-torus-cover}`: `circleCovering`, `circleCovering_def`,
  `circleCovering_apply`, `torusCovering`, `torusCovering_def`, `torusCovering_apply`.
* `\label{prop:csm-covering-maps}`: `continuous_circleCovering`, `circleCovering_zero`,
  `circleCovering_half`, `circleCovering_add_int`, `circleCovering_add_one`,
  `circleCovering_eq_iff`, `circleCovering_surjective`, `isCoveringMap_circleCovering`,
  `isQuotientMap_circleCovering`, `circleCovering_injOn_Ioo`, `continuous_torusCovering`,
  `torusCovering_surjective`, `torusCovering_eq_iff`, `isCoveringMap_torusCovering`,
  `isQuotientMap_torusCovering`, `torusCovering_injOn_Ioo_prod`.
* `\label{def:csm-fold-strip}`: `foldToUnit`, `foldToUnit_def`, `foldToUnit_apply`,
  `torusToStrip`, `torusToStrip_def`, `torusToStrip_fst_val`, `torusToStrip_snd`,
  `stripSection`, `stripSection_def`, `stripSection_apply`.
* `\label{prop:csm-fold-properties}`: `foldToUnit_nonneg`, `foldToUnit_le_one`,
  `foldToUnit_mem_Icc`, `foldToUnit_eq_self`, `foldToUnit_add_two`,
  `foldToUnit_add_two_mul_int`, `foldToUnit_neg`, `foldToUnit_add_one`,
  `continuous_foldToUnit`, `foldToUnit_eq_iff`.
* `\label{prop:csm-strip-section}`: `continuous_torusToStrip`, `torusToStrip_surjective`,
  `continuous_stripSection`, `torusToStrip_stripSection`, `torusToStrip_comp_stripSection`,
  `isClosedEmbedding_stripSection`, `isQuotientMap_torusToStrip`.
* `\label{def:csm-deck-groups}`: `torusSwapHom`, `torusSwapHom_apply`, `TorusDeckGroup`,
  `torusDeckAct`, `torusDeckAct_def`, `torusDeckAct_apply`, `stripSumHom`, `stripSumHom_apply`,
  `stripDeckSubgroup`, `stripDeckSubgroup_def`, `mem_stripDeckSubgroup_iff`,
  `normal_stripDeckSubgroup`, `stripDeckNu`, `stripDeckRho`, `stripDeckNu_apply`,
  `stripDeckRho_apply`, `intNegHom`, `StripDeckIsoGroup`, `stripDeckSubgroupEquiv`.
* `\label{prop:csm-deck-equivariance}`: `torusDeckAct_one`, `torusDeckAct_mul`,
  `torusDeckAct_continuous`, `contDiff_torusDeckAct`, `torusDeckHomeomorph`,
  `torusDeckHomeomorph_apply`, `torusDeckHomeomorph_symm`, `closure_stripDeckNu_stripDeckRho`,
  `torusToStrip_torusDeckAct`, `torusToStrip_eq_iff`, `torusCovering_torusDeckAct`.
* `\label{thm:csm-morton-homeomorph}`: `circleProdToFiniteSubsets`,
  `circleProdToFiniteSubsets_def`, `circleProdToFiniteSubsets_apply`,
  `coe_circleProdToFiniteSubsets`, `circleProdToFiniteSubsets_swap`,
  `circleProdToFiniteSubsets_eq_iff`, `circleProdToFiniteSubsets_torusCovering_torusDeckAct`,
  `continuous_circleProdToFiniteSubsets`, `isQuotientMap_circleProdToFiniteSubsets`,
  `circleProdToFiniteSubsets_torusCovering_eq_iff`, `mobiusProj_comp_torusToStrip_eq_iff`,
  `circleTwoHomeomorphMobius`, `circleTwoHomeomorphMobius_torusCovering`,
  `morton_commutative_square`, `circleTwoHomeomorphMobius_symm_proj`, `stripToCircleTwo`,
  `stripToCircleTwo_def`, `stripToCircleTwo_apply`, `stripToCircleTwo_comp_torusToStrip`,
  `isCoveringMap_stripToCircleTwo`, `stripToCircleTwo_surjective`,
  `isQuotientMap_stripToCircleTwo`.
* `\label{thm:csm-boundary-stratum}`:
  `PaperLib.TopologicalSpace.FiniteSubsets.compl_openStratum_two`,
  `PaperLib.TopologicalSpace.FiniteSubsets.openStratum_two_eq_compl_range_singleton`,
  `circleTwoHomeomorphMobius_symm_boundaryPoint`,
  `boundaryHomeomorphCircle_circleTwoHomeomorphMobius`,
  `circleTwoHomeomorphMobius_symm_image_boundary`,
  `circleTwoHomeomorphMobius_symm_image_boundary_eq_compl`,
  `circleProdToFiniteSubsets_image_diagonal`,
  `circleTwoHomeomorphMobius_symm_image_boundary_eq_image_diagonal`,
  `circleTwoHomeomorphMobius_symm_image_interior`.
* `\label{prop:q_local_invert}`: `prop_q_local_invert`, `prop_q_local_invert_transition`,
  `prop_q_local_invert_strip_transition`.
* `\label{cor:q_local_invert}`: `cor_q_local_invert`.
* `\label{prop:mobius_atlas}`: `circleTwoHalfChartFalse`, `circleTwoHalfChartTrue`,
  `circleTwoHalfChartFalse_def`, `circleTwoHalfChartTrue_def`, `circleTwoHalfChartFalse_apply`,
  `circleTwoHalfChartTrue_apply`, `circleTwoHalfChartFalse_source`,
  `circleTwoHalfChartTrue_source`, `circleAngleChart`, `circleAngleChart_source`,
  `circleAngleChart_target`, `circleAngleChart_apply_circleCovering`,
  `circleAngleChart_symm_apply`, `torusRectChart`, `torusRectChart_def`, `torusRectChart_source`,
  `torusRectChart_target`, `torusRectChart_apply_torusCovering`, `torusRectChart_symm_apply`,
  `prop_mobius_atlas`, `continuous_factored_iff_of_symmetric`,
  `prop_mobius_atlas_halfChart_compat`.
* `\label{prop:csm-witnesses}`: `antipodalPairCircle`, `antipodalPairCircle_def`,
  `coe_antipodalPairCircle`, `antipodalPairCircle_mem_openStratum`,
  `circleTwoHomeomorphMobius_antipodalPairCircle`,
  `isInteriorPoint_circleTwoHomeomorphMobius_antipodalPairCircle`,
  `circleTwoHomeomorphMobius_singleton_one`,
  `isBoundaryPoint_circleTwoHomeomorphMobius_singleton_one`,
  `singleton_one_notMem_openStratum`.

## References

* H. R. Morton, *Symmetric products of the circle*, Math. Proc. Cambridge Philos. Soc. 63
  (1967), no. 2, 349–352, DOI `10.1017/s0305004100041256`.
* Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN `0-521-79540-0`.
-/

public section

noncomputable section

open Function Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace PaperLib.LowDimTopology

/-! ### 1. Universal Cover of $S^1$ and $S^1 \times S^1$ -/

/-- The canonical universal covering map $\mathbb{R} \to S^1$, $t \mapsto \exp(2\pi i t)$. -/
def circleCovering (t : ℝ) : Circle := Circle.exp (2 * Real.pi * t)
/-- Definitional unfolding of `PaperLib.LowDimTopology.circleCovering`. -/
theorem circleCovering_def : circleCovering = fun t : ℝ ↦ Circle.exp (2 * Real.pi * t) := by rfl
/-- Pointwise formula for `PaperLib.LowDimTopology.circleCovering`. -/
theorem circleCovering_apply (t : ℝ) : circleCovering t = Circle.exp (2 * Real.pi * t) := by rfl

/-- `circleCovering` is continuous. -/
@[continuity, fun_prop]
theorem continuous_circleCovering : Continuous circleCovering :=
  Circle.exp.continuous.comp (continuous_const.mul continuous_id)
/-- `circleCovering 0 = 1`. -/
@[simp, grind =]
theorem circleCovering_zero : circleCovering 0 = 1 := by simp [circleCovering_apply]
/-- `circleCovering` evaluates to `-1` at `1 / 2`. -/
theorem circleCovering_half : circleCovering (1 / 2) = -1 := by
  refine Subtype.ext ?_
  rw [circleCovering_apply, Circle.coe_exp,
    show ((2 * Real.pi * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]; rfl
/-- `circleCovering` is invariant under integer translations. -/
@[simp, grind =]
theorem circleCovering_add_int (t : ℝ) (k : ℤ) : circleCovering (t + k) = circleCovering t := by
  rw [circleCovering_apply, circleCovering_apply, mul_add, Circle.exp_add,
    show 2 * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) by ring,
    Circle.exp_int_mul_two_pi, mul_one]
/-- `circleCovering` has period `1`. -/
@[simp, grind =]
theorem circleCovering_add_one (t : ℝ) : circleCovering (t + 1) = circleCovering t := by
  simpa using circleCovering_add_int t 1

/-- Fiber equivalence characterization for `circleCovering`. -/
theorem circleCovering_eq_iff (t₁ t₂ : ℝ) :
    circleCovering t₁ = circleCovering t₂ ↔ ∃ k : ℤ, t₂ = t₁ + k := by
  rw [circleCovering_apply, circleCovering_apply, Circle.exp_eq_exp]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨-m, ?_⟩, fun ⟨k, h⟩ ↦ ⟨-k, by rw [h]; push_cast; ring⟩⟩
  have hmul : (t₂ + (m : ℝ) - t₁) * (2 * Real.pi) = 0 := by
    have : 2 * Real.pi * t₂ + (m : ℝ) * (2 * Real.pi) - 2 * Real.pi * t₁ = 0 := by
      rw [← hm, sub_self]
    linarith
  rcases mul_eq_zero.mp hmul with h0 | hpi0
  · push_cast; linarith
  · exact absurd hpi0 Real.two_pi_pos.ne'

/-- `circleCovering` is surjective. -/
theorem circleCovering_surjective : Function.Surjective circleCovering := fun z ↦
  ⟨Complex.arg z / (2 * Real.pi),
    by rw [circleCovering_apply, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
/-- `circleCovering : ℝ → Circle` is a covering map via `AddCircle.isCoveringMap_coe 1`. -/
theorem isCoveringMap_circleCovering : IsCoveringMap circleCovering := by
  have hcomp : circleCovering = (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)) ∘
      ((↑) : ℝ → AddCircle (1 : ℝ)) := by
    ext t
    simp [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, circleCovering_apply]
  rw [hcomp]
  exact (AddCircle.isCoveringMap_coe (1 : ℝ)).homeomorph_comp
    (AddCircle.homeomorphCircle one_ne_zero)
/-- `circleCovering : ℝ → Circle` is a topological quotient map. -/
theorem isQuotientMap_circleCovering : Topology.IsQuotientMap circleCovering :=
  isCoveringMap_circleCovering.isQuotientMap circleCovering_surjective
/-- `circleCovering` is injective on every open interval `(x - 1/2, x + 1/2)` of length `1`. -/
theorem circleCovering_injOn_Ioo (x : ℝ) :
    Set.InjOn circleCovering (Set.Ioo (x - 1 / 2) (x + 1 / 2)) := by
  intro t₁ ht₁ t₂ ht₂ heq; obtain ⟨k, rfl⟩ := (circleCovering_eq_iff t₁ t₂).mp heq
  have hk1 : k < 1 := Int.cast_lt.mp (by push_cast; linarith [ht₁.1, ht₂.2] : (k : ℝ) < (1 : ℤ))
  have hk2 : -1 < k := Int.cast_lt.mp (by push_cast; linarith [ht₁.2, ht₂.1] : ((-1 : ℤ) : ℝ) < k)
  have hk0 : k = 0 := by omega
  subst hk0; simp

/-- The universal covering map $\mathbb{R}^2 \to S^1 \times S^1$. -/
def torusCovering (p : ℝ × ℝ) : Circle × Circle := (circleCovering p.1, circleCovering p.2)
/-- Definitional unfolding of `PaperLib.LowDimTopology.torusCovering`. -/
theorem torusCovering_def : torusCovering = Prod.map circleCovering circleCovering := by rfl
/-- Pointwise evaluation of `PaperLib.LowDimTopology.torusCovering`. -/
theorem torusCovering_apply (p : ℝ × ℝ) :
    torusCovering p = (circleCovering p.1, circleCovering p.2) := by rfl
/-- `torusCovering` is continuous. -/
@[continuity, fun_prop]
theorem continuous_torusCovering : Continuous torusCovering :=
  continuous_circleCovering.prodMap continuous_circleCovering
/-- `torusCovering` is surjective. -/
theorem torusCovering_surjective : Function.Surjective torusCovering :=
  circleCovering_surjective.prodMap circleCovering_surjective
/-- Fiber equivalence characterization for `torusCovering`. -/
theorem torusCovering_eq_iff (p q : ℝ × ℝ) :
    torusCovering p = torusCovering q ↔ ∃ k₁ k₂ : ℤ, q = (p.1 + k₁, p.2 + k₂) := by
  rw [torusCovering_apply, torusCovering_apply, Prod.ext_iff,
    circleCovering_eq_iff, circleCovering_eq_iff]
  exact ⟨fun ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ ↦ ⟨k₁, k₂, Prod.ext hk₁ hk₂⟩,
    fun ⟨k₁, k₂, h⟩ ↦ ⟨⟨k₁, congrArg Prod.fst h⟩, ⟨k₂, congrArg Prod.snd h⟩⟩⟩
/-- `torusCovering : ℝ × ℝ → Circle × Circle` is a covering map. -/
theorem isCoveringMap_torusCovering : IsCoveringMap torusCovering := by
  rw [torusCovering_def]; exact isCoveringMap_circleCovering.prodMap isCoveringMap_circleCovering
/-- `torusCovering : ℝ × ℝ → Circle × Circle` is a topological quotient map. -/
theorem isQuotientMap_torusCovering : Topology.IsQuotientMap torusCovering :=
  isCoveringMap_torusCovering.isQuotientMap torusCovering_surjective
/-- `torusCovering` is injective on every open unit square. -/
theorem torusCovering_injOn_Ioo_prod (a b : ℝ) :
    Set.InjOn torusCovering
      (Set.Ioo (a - 1 / 2) (a + 1 / 2) ×ˢ Set.Ioo (b - 1 / 2) (b + 1 / 2)) :=
  fun _ hp _ hq hpq ↦ Prod.ext
    (circleCovering_injOn_Ioo a hp.1 hq.1 (congrArg Prod.fst hpq))
    (circleCovering_injOn_Ioo b hp.2 hq.2 (congrArg Prod.snd hpq))

/-! ### 2. Morton's Folding Map, Strip Section, and Deck Symmetry Groups -/

/-- Morton's `2`-periodic triangle-wave folding map $\mathbb{R} \to [0, 1]$. -/
def foldToUnit (u : ℝ) : ℝ := 1 - |1 - (u - 2 * ↑⌊u / 2⌋)|
/-- Definitional unfolding of `PaperLib.LowDimTopology.foldToUnit`. -/
theorem foldToUnit_def : foldToUnit = fun u : ℝ ↦ 1 - |1 - (u - 2 * ↑⌊u / 2⌋)| := by rfl
/-- Pointwise formula for `PaperLib.LowDimTopology.foldToUnit`. -/
theorem foldToUnit_apply (u : ℝ) : foldToUnit u = 1 - |1 - (u - 2 * ↑⌊u / 2⌋)| := by rfl

private lemma sub_two_floor_mem_Ico (u : ℝ) : u - 2 * (⌊u / 2⌋ : ℝ) ∈ Set.Ico (0 : ℝ) 2 :=
  ⟨by linarith [Int.floor_le (u / 2)], by linarith [Int.lt_floor_add_one (u / 2)]⟩

/-- `foldToUnit u` is always nonnegative. -/
theorem foldToUnit_nonneg (u : ℝ) : 0 ≤ foldToUnit u := by
  obtain ⟨h0, h2⟩ := sub_two_floor_mem_Ico u
  have habs : |1 - (u - 2 * (⌊u / 2⌋ : ℝ))| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [foldToUnit_apply]; linarith
/-- `foldToUnit u` is always at most `1`. -/
theorem foldToUnit_le_one (u : ℝ) : foldToUnit u ≤ 1 := by
  rw [foldToUnit_apply]; linarith [abs_nonneg (1 - (u - 2 * (⌊u / 2⌋ : ℝ)))]
/-- `foldToUnit u` lies in `[0, 1]`. -/
theorem foldToUnit_mem_Icc (u : ℝ) : foldToUnit u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨foldToUnit_nonneg u, foldToUnit_le_one u⟩

/-- On `[0, 1]`, `foldToUnit` is the identity. -/
theorem foldToUnit_eq_self {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : foldToUnit u = u := by
  rw [foldToUnit_apply]; rcases eq_or_lt_of_le hu.2 with rfl | hlt
  · have hfl : ⌊(1 : ℝ) / 2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hfl]; norm_num
  · have hfl : ⌊u / 2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by linarith [hu.1], by linarith⟩
    rw [hfl, Int.cast_zero, mul_zero, sub_zero, abs_of_nonneg (by linarith)]; ring

private lemma foldToUnit_eq_one_sub_abs {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 2) :
    foldToUnit u = 1 - |1 - u| := by
  rw [foldToUnit_apply]; rcases eq_or_lt_of_le hu.2 with rfl | hlt
  · have hfl : ⌊(2 : ℝ) / 2⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [hfl]; norm_num
  · have hfl : ⌊u / 2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by linarith [hu.1], by linarith⟩
    rw [hfl]; norm_num

/-- `foldToUnit` is `2`-periodic. -/
@[simp, grind =]
theorem foldToUnit_add_two (u : ℝ) : foldToUnit (u + 2) = foldToUnit u := by
  rw [foldToUnit_apply, foldToUnit_apply,
    show (u + 2) / 2 = u / 2 + (1 : ℤ) by push_cast; ring, Int.floor_add_intCast]
  push_cast; ring_nf
/-- `foldToUnit` is invariant under shifts by `2 * k` for `k : ℤ`. -/
@[simp, grind =]
theorem foldToUnit_add_two_mul_int (u : ℝ) (k : ℤ) : foldToUnit (u + 2 * k) = foldToUnit u := by
  rw [foldToUnit_apply, foldToUnit_apply,
    show (u + 2 * (k : ℝ)) / 2 = u / 2 + k by ring, Int.floor_add_intCast]
  push_cast; ring_nf

/-- `foldToUnit` is even: `foldToUnit (-u) = foldToUnit u`. -/
@[simp, grind =]
theorem foldToUnit_neg (u : ℝ) : foldToUnit (-u) = foldToUnit u := by
  let m : ℤ := ⌊u / 2⌋; have hle := Int.floor_le (u / 2); have hlt := Int.lt_floor_add_one (u / 2)
  rcases eq_or_lt_of_le hle with heq | hgt
  · have hu : u = 2 * (m : ℝ) := by linarith
    have hfl_neg : ⌊(-u) / 2⌋ = -m := by
      rw [show (-u) / 2 = ((-m : ℤ) : ℝ) by rw [hu]; push_cast; ring, Int.floor_intCast]
    rw [foldToUnit_apply, foldToUnit_apply, hfl_neg,
      show -u - 2 * ((-m : ℤ) : ℝ) = 0 by rw [hu]; push_cast; ring,
      show u - 2 * (⌊u / 2⌋ : ℝ) = 0 by change u - 2 * (m : ℝ) = 0; rw [hu]; ring]
  · have hfl_neg : ⌊(-u) / 2⌋ = -m - 1 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [foldToUnit_apply, foldToUnit_apply, hfl_neg]
    change 1 - |1 - (-u - 2 * ((-m - 1 : ℤ) : ℝ))| = 1 - |1 - (u - 2 * (m : ℝ))|
    rw [show 1 - (-u - 2 * ((-m - 1 : ℤ) : ℝ)) = -(1 - (u - 2 * (m : ℝ))) by push_cast; ring,
      abs_neg]

private lemma foldToUnit_eq_abs {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) : foldToUnit u = |u| := by
  by_cases h0 : 0 ≤ u
  · rw [foldToUnit_eq_self ⟨h0, hu.2⟩, abs_of_nonneg h0]
  · rw [← foldToUnit_neg, foldToUnit_eq_self ⟨by linarith, by linarith [hu.1]⟩,
      abs_of_neg (not_le.mp h0)]

/-- Shifting `foldToUnit` by `1` reflects `[0, 1]` via `u ↦ 1 - u`. -/
@[simp, grind =]
theorem foldToUnit_add_one (u : ℝ) : foldToUnit (u + 1) = 1 - foldToUnit u := by
  let k : ℤ := ⌊u / 2⌋; let r : ℝ := u - 2 * k; have hr := sub_two_floor_mem_Ico u
  have h1 : foldToUnit u = foldToUnit r := by
    conv_lhs => rw [show u = r + 2 * k by simp [r], foldToUnit_add_two_mul_int]
  have h2 : foldToUnit (u + 1) = foldToUnit (r + 1) := by
    conv_lhs => rw [show u + 1 = (r + 1) + 2 * k by simp [r]; ring, foldToUnit_add_two_mul_int]
  rw [h1, h2]; by_cases hr1 : r ≤ 1
  · rw [foldToUnit_eq_self ⟨hr.1, hr1⟩, foldToUnit_eq_one_sub_abs ⟨by linarith [hr.1], by linarith⟩,
      abs_of_nonpos (by linarith [hr.1])]; ring
  · have : 1 < r := not_le.mp hr1
    rw [show r + 1 = (r - 1) + 2 * (1 : ℤ) by push_cast; ring, foldToUnit_add_two_mul_int,
      foldToUnit_eq_self ⟨by linarith, by linarith [hr.2]⟩,
      foldToUnit_eq_one_sub_abs ⟨hr.1, hr.2.le⟩, abs_of_neg (by linarith)]; ring

/-- `foldToUnit : ℝ → ℝ` is continuous. -/
@[continuity, fun_prop]
theorem continuous_foldToUnit : Continuous foldToUnit := by
  rw [continuous_iff_continuousAt]; intro u₀
  let k : ℤ := ⌊u₀ / 2⌋; let r₀ : ℝ := u₀ - 2 * k; have hr₀ := sub_two_floor_mem_Ico u₀
  by_cases hlt : r₀ < 1
  · have hmem : Set.Ioo (2 * (k : ℝ) - 1) (2 * (k : ℝ) + 1) ∈ 𝓝 u₀ :=
      isOpen_Ioo.mem_nhds ⟨by linarith [hr₀.1], by linarith⟩
    refine ContinuousAt.congr (f := fun u : ℝ ↦ |u - 2 * (k : ℝ)|) (by fun_prop)
      (Filter.eventuallyEq_of_mem hmem fun u hu ↦ ?_)
    conv_rhs => rw [show u = (u - 2 * (k : ℝ)) + 2 * k by ring, foldToUnit_add_two_mul_int,
      foldToUnit_eq_abs ⟨by linarith [hu.1], by linarith [hu.2]⟩]
  · have : 1 ≤ r₀ := not_lt.mp hlt
    have hmem : Set.Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 2) ∈ 𝓝 u₀ :=
      isOpen_Ioo.mem_nhds ⟨by linarith, by linarith [hr₀.2]⟩
    refine ContinuousAt.congr (f := fun u : ℝ ↦ 1 - |1 - (u - 2 * (k : ℝ))|) (by fun_prop)
      (Filter.eventuallyEq_of_mem hmem fun u hu ↦ ?_)
    conv_rhs => rw [show u = (u - 2 * (k : ℝ)) + 2 * k by ring, foldToUnit_add_two_mul_int,
      foldToUnit_eq_one_sub_abs ⟨by linarith [hu.1], by linarith [hu.2]⟩]

/-- Fiber characterization of `foldToUnit`. -/
theorem foldToUnit_eq_iff (u₁ u₂ : ℝ) :
    foldToUnit u₁ = foldToUnit u₂ ↔ ∃ (b : Bool) (k : ℤ), u₂ = (if b then u₁ else -u₁) + 2 * k := by
  refine ⟨fun heq ↦ ?_, fun ⟨b, k, h⟩ ↦ by rw [h]; cases b <;> simp⟩
  let k₁ : ℤ := ⌊u₁ / 2⌋; let k₂ : ℤ := ⌊u₂ / 2⌋
  let r₁ : ℝ := u₁ - 2 * k₁; let r₂ : ℝ := u₂ - 2 * k₂
  have hr₁ := sub_two_floor_mem_Ico u₁; have hr₂ := sub_two_floor_mem_Ico u₂
  have hu₁ : foldToUnit r₁ = foldToUnit u₁ := by
    conv_rhs => rw [show u₁ = r₁ + 2 * k₁ by simp [r₁], foldToUnit_add_two_mul_int]
  have hu₂ : foldToUnit r₂ = foldToUnit u₂ := by
    conv_rhs => rw [show u₂ = r₂ + 2 * k₂ by simp [r₂], foldToUnit_add_two_mul_int]
  have habs : |1 - r₁| = |1 - r₂| := by
    have := foldToUnit_eq_one_sub_abs ⟨hr₁.1, hr₁.2.le⟩
    have := foldToUnit_eq_one_sub_abs ⟨hr₂.1, hr₂.2.le⟩; linarith
  rcases abs_eq_abs.mp habs with hpos | hneg
  · exact ⟨true, k₂ - k₁, by simp only [↓reduceIte, Int.cast_sub]; linarith⟩
  · exact ⟨false, k₂ + k₁ + 1,
      by simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_one]; linarith⟩

/-- Morton's quotient map $\tilde{q} \colon \mathbb{R}^2 \to [0, 1] \times \mathbb{R}$. -/
def torusToStrip (p : ℝ × ℝ) : MobiusStrip :=
  (⟨foldToUnit (p.2 - p.1), foldToUnit_mem_Icc (p.2 - p.1)⟩, p.1 + p.2)
/-- Definitional unfolding of `PaperLib.LowDimTopology.torusToStrip`. -/
theorem torusToStrip_def : torusToStrip = fun p : ℝ × ℝ ↦
    (⟨foldToUnit (p.2 - p.1), foldToUnit_mem_Icc (p.2 - p.1)⟩, p.1 + p.2) := by rfl
/-- First coordinate of `torusToStrip p` in `ℝ`. -/
@[simp, grind =]
theorem torusToStrip_fst_val (p : ℝ × ℝ) :
    ((torusToStrip p).1 : ℝ) = foldToUnit (p.2 - p.1) := by rfl
/-- Second coordinate of `torusToStrip p`. -/
@[simp, grind =]
theorem torusToStrip_snd (p : ℝ × ℝ) : (torusToStrip p).2 = p.1 + p.2 := by rfl
/-- `torusToStrip : ℝ × ℝ → MobiusStrip` is continuous. -/
@[continuity, fun_prop]
theorem continuous_torusToStrip : Continuous torusToStrip :=
  (continuous_foldToUnit.comp (continuous_snd.sub continuous_fst)).subtype_mk _ |>.prodMk
    (continuous_fst.add continuous_snd)

/-- Global right-inverse section $\lambda \colon [0, 1] \times \mathbb{R} \to \mathbb{R}^2$. -/
def stripSection (q : MobiusStrip) : ℝ × ℝ := ((q.2 - (q.1 : ℝ)) / 2, (q.2 + (q.1 : ℝ)) / 2)
/-- Definitional unfolding of `PaperLib.LowDimTopology.stripSection`. -/
theorem stripSection_def :
    stripSection = fun q : MobiusStrip ↦ ((q.2 - (q.1 : ℝ)) / 2, (q.2 + (q.1 : ℝ)) / 2) := by rfl
/-- Pointwise formula for `PaperLib.LowDimTopology.stripSection`. -/
theorem stripSection_apply (q : MobiusStrip) :
    stripSection q = ((q.2 - (q.1 : ℝ)) / 2, (q.2 + (q.1 : ℝ)) / 2) := by rfl
/-- `stripSection : MobiusStrip → ℝ × ℝ` is continuous. -/
@[continuity, fun_prop]
theorem continuous_stripSection : Continuous stripSection :=
  ((continuous_snd.sub (continuous_subtype_val.comp continuous_fst)).div_const 2).prodMk
    ((continuous_snd.add (continuous_subtype_val.comp continuous_fst)).div_const 2)
/-- Pointwise right-inverse law: `torusToStrip (stripSection q) = q`. -/
@[simp, grind =]
theorem torusToStrip_stripSection (q : MobiusStrip) : torusToStrip (stripSection q) = q := by
  refine Prod.ext (Subtype.ext ?_) (by rw [torusToStrip_snd, stripSection_apply]; ring)
  rw [torusToStrip_fst_val, stripSection_apply,
    show (q.2 + (q.1 : ℝ)) / 2 - (q.2 - (q.1 : ℝ)) / 2 = (q.1 : ℝ) by ring,
    foldToUnit_eq_self q.1.2]
/-- Function-composition right-inverse law: `torusToStrip ∘ stripSection = id`. -/
theorem torusToStrip_comp_stripSection : torusToStrip ∘ stripSection = id :=
  funext torusToStrip_stripSection
/-- `torusToStrip` is surjective. -/
theorem torusToStrip_surjective : Function.Surjective torusToStrip :=
  fun q ↦ ⟨stripSection q, torusToStrip_stripSection q⟩
/-- `stripSection : MobiusStrip → ℝ × ℝ` is a closed topological embedding. -/
theorem isClosedEmbedding_stripSection : IsClosedEmbedding stripSection where
  toIsEmbedding := IsEmbedding.of_leftInverse torusToStrip_stripSection
    continuous_torusToStrip continuous_stripSection
  isClosed_range := by
    have heq : Set.range stripSection = {p : ℝ × ℝ | stripSection (torusToStrip p) = p} := by
      ext p; exact ⟨fun ⟨q, hq⟩ ↦ hq ▸ congrArg stripSection (torusToStrip_stripSection q),
        fun hp ↦ ⟨torusToStrip p, hp⟩⟩
    rw [heq]; exact isClosed_eq (continuous_stripSection.comp continuous_torusToStrip) continuous_id
/-- `torusToStrip : ℝ × ℝ → MobiusStrip` is a topological quotient map. -/
theorem isQuotientMap_torusToStrip : Topology.IsQuotientMap torusToStrip :=
  Topology.IsQuotientMap.of_inverse continuous_stripSection continuous_torusToStrip
    torusToStrip_stripSection

/-! #### Deck Groups $G = \mathbb{Z}^2 \rtimes S_2$ and $N = \mathbb{Z} \rtimes S_2$ -/

private lemma perm_fin_two_eq_one_or_swap (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 :=
  (by decide : ∀ τ : Equiv.Perm (Fin 2), τ = 1 ∨ τ = Equiv.swap 0 1) σ

private def swapProdMulEquiv :
    (Multiplicative ℤ × Multiplicative ℤ) ≃* (Multiplicative ℤ × Multiplicative ℤ) where
  toFun p := (p.2, p.1); invFun p := (p.2, p.1)
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl

/-- The swapping action $S_2 \to \mathrm{Aut}(\mathbb{Z}^2)$ forming
$G = \mathbb{Z}^2 \rtimes S_2$. -/
def torusSwapHom :
    Equiv.Perm (Fin 2) →* MulAut (Multiplicative ℤ × Multiplicative ℤ) where
  toFun σ := if σ = 1 then 1 else swapProdMulEquiv
  map_one' := by simp
  map_mul' σ₁ σ₂ := by
    have hsq : Equiv.swap (0 : Fin 2) 1 * Equiv.swap (0 : Fin 2) 1 = 1 := by decide
    have hne : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by decide
    rcases perm_fin_two_eq_one_or_swap σ₁ with rfl | rfl <;>
      rcases perm_fin_two_eq_one_or_swap σ₂ with rfl | rfl <;>
      [simp; simp; simp; (simp only [hsq, hne, ↓reduceIte]; ext p <;> rfl)]
/-- Evaluation of `torusSwapHom` on a pair of integers. -/
theorem torusSwapHom_apply (σ : Equiv.Perm (Fin 2)) (p : Multiplicative ℤ × Multiplicative ℤ) :
    torusSwapHom σ p = if σ = 1 then p else (p.2, p.1) := by
  change (if σ = 1 then (1 : MulAut _) else swapProdMulEquiv) p = _; split_ifs <;> rfl
/-- Pointwise characterization of `torusSwapHom`. -/
theorem torusSwapHom_eq (σ : Equiv.Perm (Fin 2)) (p : Multiplicative ℤ × Multiplicative ℤ) :
    torusSwapHom σ p = if σ = 1 then p else (p.2, p.1) :=
  torusSwapHom_apply σ p

/-- The deck symmetry group $G = \mathbb{Z}^2 \rtimes S_2$ acting on $\mathbb{R}^2$. -/
abbrev TorusDeckGroup : Type :=
  SemidirectProduct (Multiplicative ℤ × Multiplicative ℤ) (Equiv.Perm (Fin 2)) torusSwapHom

/-- Affine action of `g : TorusDeckGroup` on `ℝ × ℝ`. -/
def torusDeckAct (g : TorusDeckGroup) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((if g.right = 1 then p.1 else p.2) + g.left.1.toAdd,
    (if g.right = 1 then p.2 else p.1) + g.left.2.toAdd)
/-- Definitional unfolding of `PaperLib.LowDimTopology.torusDeckAct`. -/
theorem torusDeckAct_def : torusDeckAct = fun (g : TorusDeckGroup) (p : ℝ × ℝ) ↦
    ((if g.right = 1 then p.1 else p.2) + g.left.1.toAdd,
      (if g.right = 1 then p.2 else p.1) + g.left.2.toAdd) := by rfl
/-- Pointwise evaluation of `PaperLib.LowDimTopology.torusDeckAct`. -/
theorem torusDeckAct_apply (g : TorusDeckGroup) (p : ℝ × ℝ) : torusDeckAct g p =
    ((if g.right = 1 then p.1 else p.2) + g.left.1.toAdd,
      (if g.right = 1 then p.2 else p.1) + g.left.2.toAdd) := by rfl
/-- Identity element acts trivially under `torusDeckAct`. -/
@[simp, grind =]
theorem torusDeckAct_one (p : ℝ × ℝ) : torusDeckAct 1 p = p := by simp [torusDeckAct_apply]
/-- Multiplicative group action law for `torusDeckAct`. -/
theorem torusDeckAct_mul (g₁ g₂ : TorusDeckGroup) (p : ℝ × ℝ) :
    torusDeckAct (g₁ * g₂) p = torusDeckAct g₁ (torusDeckAct g₂ p) := by
  rcases g₁ with ⟨⟨a₁, a₂⟩, σ₁⟩; rcases g₂ with ⟨⟨b₁, b₂⟩, σ₂⟩
  have hsq : Equiv.swap (0 : Fin 2) 1 * Equiv.swap (0 : Fin 2) 1 = 1 := by decide
  have hne : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by decide
  rcases perm_fin_two_eq_one_or_swap σ₁ with rfl | rfl <;>
    rcases perm_fin_two_eq_one_or_swap σ₂ with rfl | rfl <;>
    simp [torusDeckAct_apply, torusSwapHom_apply, toAdd_mul, hsq, hne] <;> constructor <;> ring
/-- Each `torusDeckAct g` is continuous. -/
@[continuity, fun_prop]
theorem torusDeckAct_continuous (g : TorusDeckGroup) : Continuous (torusDeckAct g) := by
  by_cases h : g.right = 1 <;> simp only [torusDeckAct_def, h, ↓reduceIte] <;> fun_prop
/-- Each `torusDeckAct g` is smooth (`ContDiff ℝ n` for all `n : ℕ∞ω`). -/
theorem contDiff_torusDeckAct (g : TorusDeckGroup) (n : ℕ∞ω) :
    ContDiff ℝ n (torusDeckAct g) := by
  by_cases h : g.right = 1 <;> simp only [torusDeckAct_def, h, ↓reduceIte] <;> fun_prop

/-- Each deck element `g : TorusDeckGroup` acts as a self-homeomorphism of `ℝ × ℝ`. -/
@[expose] def torusDeckHomeomorph (g : TorusDeckGroup) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := torusDeckAct g; invFun := torusDeckAct g⁻¹
  left_inv p := by rw [← torusDeckAct_mul, inv_mul_cancel, torusDeckAct_one]
  right_inv p := by rw [← torusDeckAct_mul, mul_inv_cancel, torusDeckAct_one]
  continuous_toFun := torusDeckAct_continuous g; continuous_invFun := torusDeckAct_continuous g⁻¹
/-- Pointwise evaluation of `torusDeckHomeomorph`. -/
@[simp, grind =]
theorem torusDeckHomeomorph_apply (g : TorusDeckGroup) (p : ℝ × ℝ) :
    torusDeckHomeomorph g p = torusDeckAct g p := by rfl
/-- Inverse of `torusDeckHomeomorph`. -/
@[simp, grind =]
theorem torusDeckHomeomorph_symm (g : TorusDeckGroup) :
    (torusDeckHomeomorph g).symm = torusDeckHomeomorph g⁻¹ := by ext p <;> rfl

/-- Sum-of-translations homomorphism $G \to \mathbb{Z}$. -/
@[expose] def stripSumHom : TorusDeckGroup →* Multiplicative ℤ where
  toFun g := g.left.1 * g.left.2; map_one' := by simp
  map_mul' g₁ g₂ := by
    rcases g₁ with ⟨⟨a₁, a₂⟩, σ₁⟩; rcases g₂ with ⟨⟨b₁, b₂⟩, σ₂⟩
    simp only [SemidirectProduct.mul_left, torusSwapHom_apply, Prod.fst_mul, Prod.snd_mul]
    split_ifs <;> simp [mul_comm, mul_left_comm]
/-- Pointwise evaluation of `PaperLib.LowDimTopology.stripSumHom`. -/
@[simp, grind =]
theorem stripSumHom_apply (g : TorusDeckGroup) : stripSumHom g = g.left.1 * g.left.2 := by rfl

/-- The normal subgroup $N = \mathbb{Z} \rtimes S_2 \trianglelefteq G$ with $k_1 + k_2 = 0$. -/
def stripDeckSubgroup : Subgroup TorusDeckGroup := stripSumHom.ker
/-- Definitional unfolding of `PaperLib.LowDimTopology.stripDeckSubgroup`. -/
theorem stripDeckSubgroup_def : stripDeckSubgroup = stripSumHom.ker := by rfl
/-- Membership characterization for `stripDeckSubgroup`. -/
@[simp, grind =]
theorem mem_stripDeckSubgroup_iff (g : TorusDeckGroup) :
    g ∈ stripDeckSubgroup ↔ g.left.1.toAdd + g.left.2.toAdd = 0 := by
  change stripSumHom g = 1 ↔ _
  rw [stripSumHom_apply, ← Multiplicative.toAdd.injective.eq_iff, toAdd_mul, toAdd_one]
/-- `stripDeckSubgroup` is normal in `TorusDeckGroup`. -/
theorem normal_stripDeckSubgroup : stripDeckSubgroup.Normal := MonoidHom.normal_ker stripSumHom

/-- Generator $\nu \in N$ acting on $\mathbb{R}^2$ by $\nu(x_1, x_2) = (x_1 - 1, x_2 + 1)$. -/
def stripDeckNu : TorusDeckGroup := ⟨(Multiplicative.ofAdd (-1), Multiplicative.ofAdd 1), 1⟩
/-- Definitional unfolding lemma for `stripDeckNu`. -/
theorem stripDeckNu_def :
    stripDeckNu = ⟨(Multiplicative.ofAdd (-1), Multiplicative.ofAdd 1), 1⟩ := by rfl
/-- Generator $\rho \in N$ acting on $\mathbb{R}^2$ by $\rho(x_1, x_2) = (x_2, x_1)$. -/
def stripDeckRho : TorusDeckGroup := ⟨1, Equiv.swap 0 1⟩
/-- Definitional unfolding lemma for `stripDeckRho`. -/
theorem stripDeckRho_def : stripDeckRho = ⟨1, Equiv.swap 0 1⟩ := by rfl
/-- Action of `stripDeckNu` on `ℝ × ℝ`. -/
@[simp, grind =]
theorem stripDeckNu_apply (p : ℝ × ℝ) : torusDeckAct stripDeckNu p = (p.1 - 1, p.2 + 1) := by
  ext <;> simp [stripDeckNu, torusDeckAct_apply, sub_eq_add_neg]
/-- Action of `stripDeckRho` on `ℝ × ℝ`. -/
@[simp, grind =]
theorem stripDeckRho_apply (p : ℝ × ℝ) : torusDeckAct stripDeckRho p = (p.2, p.1) := by
  have hne : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by decide
  simp [stripDeckRho, torusDeckAct_apply, hne]

private lemma zpow_stripDeckNu (m : ℤ) :
    stripDeckNu ^ m = ⟨(Multiplicative.ofAdd (-m), Multiplicative.ofAdd m), 1⟩ := by
  have hnat : ∀ n : ℕ, stripDeckNu ^ n =
      ⟨(Multiplicative.ofAdd (-(n : ℤ)), Multiplicative.ofAdd (n : ℤ)), 1⟩ := fun n ↦ by
    induction n with
    | zero => ext <;> simp
    | succ n ih => rw [pow_succ, ih]; ext <;> simp [stripDeckNu]; omega
  cases m with
  | ofNat n => simpa using hnat n
  | negSucc n => rw [zpow_negSucc, hnat (n + 1)]; ext <;> simp; omega

/-- `stripDeckSubgroup` is generated by `stripDeckNu` and `stripDeckRho`. -/
theorem closure_stripDeckNu_stripDeckRho :
    Subgroup.closure ({stripDeckNu, stripDeckRho} : Set TorusDeckGroup) = stripDeckSubgroup := by
  apply le_antisymm
  · rw [Subgroup.closure_le]; rintro g (rfl | rfl) <;>
      exact (mem_stripDeckSubgroup_iff _).mpr (by simp [stripDeckNu, stripDeckRho])
  · intro g hg; rw [mem_stripDeckSubgroup_iff] at hg
    let k : ℤ := g.left.2.toAdd; have h1 : g.left.1.toAdd = -k := by dsimp [k]; linarith
    have hnu : stripDeckNu ^ k ∈ Subgroup.closure ({stripDeckNu, stripDeckRho} : Set _) :=
      Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) k
    rcases perm_fin_two_eq_one_or_swap g.right with hσ | hσ
    · rwa [show g = stripDeckNu ^ k by rw [zpow_stripDeckNu]; ext <;> simp [hσ, h1, k]]
    · rw [show g = stripDeckNu ^ k * stripDeckRho by
        rw [zpow_stripDeckNu]; ext <;> simp [h1, k, stripDeckRho, hσ]]
      exact Subgroup.mul_mem _ hnu (Subgroup.subset_closure (by simp))

/-- Sign-negation homomorphism $S_2 \to \mathrm{Aut}(\mathbb{Z})$ defining
$\mathbb{Z} \rtimes S_2$. -/
@[expose] def intNegHom : Equiv.Perm (Fin 2) →* MulAut (Multiplicative ℤ) where
  toFun σ := if σ = 1 then 1 else MulEquiv.inv (Multiplicative ℤ)
  map_one' := by simp
  map_mul' σ₁ σ₂ := by
    have hsq : Equiv.swap (0 : Fin 2) 1 * Equiv.swap (0 : Fin 2) 1 = 1 := by decide
    have hne : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by decide
    rcases perm_fin_two_eq_one_or_swap σ₁ with rfl | rfl <;>
      rcases perm_fin_two_eq_one_or_swap σ₂ with rfl | rfl <;>
      [simp; simp; simp; (simp only [hsq, hne, ↓reduceIte]; ext x; simp)]

/-- Evaluation formula for `intNegHom`. -/
theorem intNegHom_apply (σ : Equiv.Perm (Fin 2)) (x : Multiplicative ℤ) :
    intNegHom σ x = if σ = 1 then x else x⁻¹ := by
  change (if σ = 1 then (1 : MulAut (Multiplicative ℤ)) else MulEquiv.inv (Multiplicative ℤ)) x = _
  split_ifs <;> rfl
/-- Abstract semidirect product group $\mathbb{Z} \rtimes S_2$. -/
abbrev StripDeckIsoGroup : Type :=
  SemidirectProduct (Multiplicative ℤ) (Equiv.Perm (Fin 2)) intNegHom
/-- Group isomorphism identifying `stripDeckSubgroup` with $\mathbb{Z} \rtimes S_2$. -/
@[expose] def stripDeckSubgroupEquiv : stripDeckSubgroup ≃* StripDeckIsoGroup where
  toFun g := ⟨g.1.left.2, g.1.right⟩
  invFun x := ⟨⟨(x.left⁻¹, x.left), x.right⟩, (mem_stripDeckSubgroup_iff _).mpr (by simp)⟩
  left_inv g := by
    apply Subtype.ext; have hg := (mem_stripDeckSubgroup_iff g.1).mp g.2
    ext <;> [ (dsimp; linarith); rfl; rfl ]
  right_inv x := by ext <;> rfl
  map_mul' g₁ g₂ := by
    rcases g₁ with ⟨⟨⟨a₁, a₂⟩, σ₁⟩, _⟩; rcases g₂ with ⟨⟨⟨b₁, b₂⟩, σ₂⟩, hg₂⟩
    rw [mem_stripDeckSubgroup_iff] at hg₂
    have hb1 : b₁ = b₂⁻¹ := by rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_inv]; linarith
    refine SemidirectProduct.ext ?_ rfl
    change (⟨a₁, a₂⟩ * torusSwapHom σ₁ ⟨b₁, b₂⟩).2 = a₂ * intNegHom σ₁ b₂
    rcases perm_fin_two_eq_one_or_swap σ₁ with rfl | rfl
    · simp [intNegHom]
    · have hne : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by decide
      simp [torusSwapHom_apply, intNegHom, hne, hb1, MulEquiv.inv_apply]
/-- Evaluation formula for `stripDeckSubgroupEquiv`. -/
@[simp, grind =]
theorem stripDeckSubgroupEquiv_apply (g : stripDeckSubgroup) :
    stripDeckSubgroupEquiv g = ⟨g.1.left.2, g.1.right⟩ := by rfl
/-- Inverse evaluation formula for `stripDeckSubgroupEquiv`. -/
@[simp, grind =]
theorem stripDeckSubgroupEquiv_symm_apply (x : StripDeckIsoGroup) :
    (stripDeckSubgroupEquiv.symm x : TorusDeckGroup) = ⟨(x.left⁻¹, x.left), x.right⟩ := by rfl
/-- Master equivariance identity for `torusToStrip` under `torusDeckAct`. -/
@[simp, grind =]
theorem torusToStrip_torusDeckAct (g : TorusDeckGroup) (p : ℝ × ℝ) :
    torusToStrip (torusDeckAct g p) = glideAct (stripSumHom g).toAdd (torusToStrip p) := by
  rcases g with ⟨⟨a₁, a₂⟩, σ⟩
  let k₁ : ℤ := a₁.toAdd; let k₂ : ℤ := a₂.toAdd; let k : ℤ := k₁ + k₂
  rw [show (stripSumHom ⟨(a₁, a₂), σ⟩).toAdd = k by simp [stripSumHom_apply, k, k₁, k₂, toAdd_mul]]
  refine Prod.ext (Subtype.ext ?_) (by
    rw [torusToStrip_snd, glideAct_snd, torusToStrip_snd]
    simp only [torusDeckAct_apply, k, k₁, k₂]; split_ifs <;> push_cast <;> ring)
  rw [torusToStrip_fst_val, glideAct_fst_val, torusToStrip_fst_val]
  have hdiff : (torusDeckAct ⟨(a₁, a₂), σ⟩ p).2 - (torusDeckAct ⟨(a₁, a₂), σ⟩ p).1 =
      ((if σ = 1 then p.2 - p.1 else -(p.2 - p.1)) + k) + 2 * ((-k₁ : ℤ) : ℝ) := by
    simp only [torusDeckAct_apply]; split_ifs <;> simp only [k, k₁, k₂] <;> push_cast <;> ring
  rw [hdiff, foldToUnit_add_two_mul_int]
  rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hev : Even k := ⟨m, hm⟩
    simp only [hev, ↓reduceIte, show (k : ℝ) = 2 * (m : ℝ) by rw [hm]; push_cast; ring,
      foldToUnit_add_two_mul_int]
    by_cases hσ : σ = 1 <;> simp only [hσ, ↓reduceIte, foldToUnit_neg]
  · have hodd : ¬ Even k := Int.not_even_iff_odd.mpr ⟨m, hm⟩
    simp only [hodd, ↓reduceIte, show (k : ℝ) = 1 + 2 * (m : ℝ) by rw [hm]; push_cast; ring,
      ← add_assoc, foldToUnit_add_two_mul_int, foldToUnit_add_one]
    by_cases hσ : σ = 1 <;> simp only [hσ, ↓reduceIte, foldToUnit_neg]

/-- Fiber equivalence of `torusToStrip` under `stripDeckSubgroup`. -/
theorem torusToStrip_eq_iff (p q : ℝ × ℝ) :
    torusToStrip p = torusToStrip q ↔ ∃ g ∈ stripDeckSubgroup, torusDeckAct g p = q := by
  refine ⟨fun heq ↦ ?_, fun ⟨g, hg, h⟩ ↦ h ▸ by
    rw [torusToStrip_torusDeckAct, show (stripSumHom g).toAdd = 0 by
      rw [mem_stripDeckSubgroup_iff] at hg; simpa [stripSumHom_apply, toAdd_mul] using hg,
      glideAct_zero]⟩
  have h1 : foldToUnit (p.2 - p.1) = foldToUnit (q.2 - q.1) := by
    simpa [torusToStrip_fst_val] using congrArg (fun x : MobiusStrip ↦ (x.1 : ℝ)) heq
  have h2 : p.1 + p.2 = q.1 + q.2 := by simpa [torusToStrip_snd] using congrArg Prod.snd heq
  obtain ⟨b, k, hk⟩ := (foldToUnit_eq_iff (p.2 - p.1) (q.2 - q.1)).mp h1
  have hne : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by decide
  refine ⟨⟨(Multiplicative.ofAdd (-k), Multiplicative.ofAdd k),
      if b then 1 else Equiv.swap 0 1⟩, (mem_stripDeckSubgroup_iff _).mpr (by simp), ?_⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hk
    rw [torusDeckAct_apply]
    simp only [Bool.false_eq_true, ↓reduceIte, hne, toAdd_ofAdd, Int.cast_neg]
    exact Prod.ext (by linarith) (by linarith)
  · simp only [↓reduceIte] at hk
    rw [torusDeckAct_apply]
    simp only [↓reduceIte, toAdd_ofAdd, Int.cast_neg]
    exact Prod.ext (by linarith) (by linarith)

/-- Equivariance of `torusCovering` under `torusDeckAct g`. -/
@[simp, grind =]
theorem torusCovering_torusDeckAct (g : TorusDeckGroup) (p : ℝ × ℝ) :
    torusCovering (torusDeckAct g p) =
      if g.right = 1 then torusCovering p else (torusCovering p).swap := by
  rw [torusCovering_apply, torusDeckAct_apply]
  split_ifs <;> simp only [torusCovering_apply, Prod.swap, circleCovering_add_int]

/-! ### 3. Quotient to $\mathrm{Exp}_2(S^1)$, Homeomorphism with $M$, and Boundary -/

/-- Canonical quotient map $q \colon S^1 \times S^1 \to \mathrm{Exp}_2(S^1)$. -/
def circleProdToFiniteSubsets (z : Circle × Circle) : FiniteSubsets Circle 2 :=
  Sym2.homeomorphFiniteSubsetsTwo Circle s(z.1, z.2)
/-- Definitional unfolding of `PaperLib.LowDimTopology.circleProdToFiniteSubsets`. -/
theorem circleProdToFiniteSubsets_def : circleProdToFiniteSubsets =
    fun z : Circle × Circle ↦ Sym2.homeomorphFiniteSubsetsTwo Circle s(z.1, z.2) := by rfl
/-- Pointwise formula for `PaperLib.LowDimTopology.circleProdToFiniteSubsets`. -/
theorem circleProdToFiniteSubsets_apply (z : Circle × Circle) :
    circleProdToFiniteSubsets z = Sym2.homeomorphFiniteSubsetsTwo Circle s(z.1, z.2) := by rfl
/-- Underlying set of `circleProdToFiniteSubsets z` in `Circle`. -/
@[simp, grind =]
theorem coe_circleProdToFiniteSubsets (z : Circle × Circle) :
    (circleProdToFiniteSubsets z : Set Circle) = {z.1, z.2} := by
  rw [circleProdToFiniteSubsets_apply, Sym2.coe_homeomorphFiniteSubsetsTwo_mk]
/-- `circleProdToFiniteSubsets` is invariant under swapping coordinates. -/
@[simp, grind =]
theorem circleProdToFiniteSubsets_swap (z : Circle × Circle) :
    circleProdToFiniteSubsets z.swap = circleProdToFiniteSubsets z := by
  rw [circleProdToFiniteSubsets_apply, circleProdToFiniteSubsets_apply, Prod.swap, Sym2.eq_swap]
/-- Fiber equivalence characterization for `circleProdToFiniteSubsets`. -/
theorem circleProdToFiniteSubsets_eq_iff (z w : Circle × Circle) :
    circleProdToFiniteSubsets z = circleProdToFiniteSubsets w ↔ w = z ∨ w = z.swap := by
  rw [circleProdToFiniteSubsets_apply, circleProdToFiniteSubsets_apply,
    (Sym2.homeomorphFiniteSubsetsTwo Circle).injective.eq_iff, Sym2.eq_iff]
  simp only [Prod.ext_iff, Prod.fst_swap, Prod.snd_swap]; tauto
/-- `circleProdToFiniteSubsets ∘ torusCovering` is invariant under the $G$-deck action. -/
theorem circleProdToFiniteSubsets_torusCovering_torusDeckAct (g : TorusDeckGroup) (p : ℝ × ℝ) :
    circleProdToFiniteSubsets (torusCovering (torusDeckAct g p)) =
      circleProdToFiniteSubsets (torusCovering p) := by
  rw [torusCovering_torusDeckAct]; split_ifs <;> simp

private def finTwoCircleHomeomorphProd : (Fin 2 → Circle) ≃ₜ Circle × Circle where
  toFun x := (x 0, x 1); invFun z := ![z.1, z.2]
  left_inv x := funext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1)
  continuous_invFun := continuous_pi fun i ↦ by
    fin_cases i <;> [exact continuous_fst; exact continuous_snd]

private lemma circleProdToFiniteSubsets_eq_ofFn_comp :
    circleProdToFiniteSubsets =
      FiniteSubsets.ofFn (by decide : 1 ≤ 2) ∘ finTwoCircleHomeomorphProd.symm := by
  funext ⟨z₁, z₂⟩; apply FiniteSubsets.coe_injective
  have hsymm : finTwoCircleHomeomorphProd.symm (z₁, z₂) = ![z₁, z₂] := by rfl
  rw [coe_circleProdToFiniteSubsets, Function.comp_apply, hsymm, FiniteSubsets.coe_ofFn]
  ext a; simp [or_comm]

/-- `circleProdToFiniteSubsets` is continuous. -/
@[continuity, fun_prop]
theorem continuous_circleProdToFiniteSubsets : Continuous circleProdToFiniteSubsets := by
  rw [circleProdToFiniteSubsets_eq_ofFn_comp]
  exact (FiniteSubsets.continuous_ofFn (by decide : 1 ≤ 2)).comp
    finTwoCircleHomeomorphProd.symm.continuous
/-- `circleProdToFiniteSubsets : Circle × Circle → FiniteSubsets Circle 2` is a quotient map. -/
theorem isQuotientMap_circleProdToFiniteSubsets :
    Topology.IsQuotientMap circleProdToFiniteSubsets := by
  rw [circleProdToFiniteSubsets_eq_ofFn_comp]
  exact (FiniteSubsets.isQuotientMap_ofFn (X := Circle) (by decide : 1 ≤ 2)).comp
    finTwoCircleHomeomorphProd.symm.isQuotientMap

/-- Fiber equivalence of `circleProdToFiniteSubsets ∘ torusCovering` with
`TorusDeckGroup`-orbits. -/
theorem circleProdToFiniteSubsets_torusCovering_eq_iff (p q : ℝ × ℝ) :
    circleProdToFiniteSubsets (torusCovering p) = circleProdToFiniteSubsets (torusCovering q) ↔
      ∃ g : TorusDeckGroup, torusDeckAct g p = q := by
  refine ⟨fun heq ↦ ?_, fun ⟨g, h⟩ ↦ h ▸
    (circleProdToFiniteSubsets_torusCovering_torusDeckAct g p).symm⟩
  rw [circleProdToFiniteSubsets_eq_iff] at heq; rcases heq with h | h
  · obtain ⟨k₁, k₂, hq⟩ := (torusCovering_eq_iff p q).mp h.symm
    exact ⟨⟨(Multiplicative.ofAdd k₁, Multiplicative.ofAdd k₂), 1⟩,
      by simp [torusDeckAct_apply, hq]⟩
  · have hswap : torusCovering p.swap = (torusCovering p).swap := by
      simp [torusCovering_apply, Prod.swap]
    obtain ⟨k₁, k₂, hq⟩ := (torusCovering_eq_iff p.swap q).mp (hswap.symm ▸ h.symm)
    have hne : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by decide
    exact ⟨⟨(Multiplicative.ofAdd k₁, Multiplicative.ofAdd k₂), Equiv.swap 0 1⟩,
      by simp [torusDeckAct_apply, hne, hq]⟩

/-- Fiber equivalence of `MobiusBand.proj ∘ torusToStrip` with `TorusDeckGroup`-orbits. -/
theorem mobiusProj_comp_torusToStrip_eq_iff (p q : ℝ × ℝ) :
    MobiusBand.proj (torusToStrip p) = MobiusBand.proj (torusToStrip q) ↔
      ∃ g : TorusDeckGroup, torusDeckAct g p = q := by
  refine ⟨fun heq ↦ ?_, fun ⟨g, h⟩ ↦ h ▸ by
    rw [torusToStrip_torusDeckAct, MobiusBand.proj_glideAct]⟩
  obtain ⟨k, hk⟩ := (MobiusBand.proj_eq_proj_iff (torusToStrip p) (torusToStrip q)).mp heq
  let g₀ : TorusDeckGroup := ⟨(1, Multiplicative.ofAdd k), 1⟩
  have hstrip : torusToStrip (torusDeckAct g₀ p) = torusToStrip q := by
    rw [torusToStrip_torusDeckAct, show (stripSumHom g₀).toAdd = k by simp [g₀], hk]
  obtain ⟨n, -, hn⟩ := (torusToStrip_eq_iff (torusDeckAct g₀ p) q).mp hstrip
  exact ⟨n * g₀, by rw [torusDeckAct_mul, hn]⟩

private lemma isQuotientMap_circleTwoCov :
    Topology.IsQuotientMap (circleProdToFiniteSubsets ∘ torusCovering) :=
  isQuotientMap_circleProdToFiniteSubsets.comp isQuotientMap_torusCovering
private lemma isQuotientMap_mobiusStripCov :
    Topology.IsQuotientMap (MobiusBand.proj ∘ torusToStrip) :=
  MobiusBand.isQuotientMap_proj.comp isQuotientMap_torusToStrip
private def circleTwoToMobiusFun (w : FiniteSubsets Circle 2) : MobiusBand :=
  MobiusBand.proj (torusToStrip (Function.surjInv isQuotientMap_circleTwoCov.surjective w))
private def mobiusToCircleTwoFun (x : MobiusBand) : FiniteSubsets Circle 2 :=
  circleProdToFiniteSubsets
    (torusCovering (Function.surjInv isQuotientMap_mobiusStripCov.surjective x))

private lemma circleTwoToMobiusFun_comp :
    circleTwoToMobiusFun ∘ (circleProdToFiniteSubsets ∘ torusCovering) =
      MobiusBand.proj ∘ torusToStrip := by
  funext p; change MobiusBand.proj (torusToStrip
    (Function.surjInv isQuotientMap_circleTwoCov.surjective _)) = MobiusBand.proj (torusToStrip p)
  rw [mobiusProj_comp_torusToStrip_eq_iff, ← circleProdToFiniteSubsets_torusCovering_eq_iff]
  exact Function.surjInv_eq isQuotientMap_circleTwoCov.surjective _

private lemma mobiusToCircleTwoFun_comp :
    mobiusToCircleTwoFun ∘ (MobiusBand.proj ∘ torusToStrip) =
      circleProdToFiniteSubsets ∘ torusCovering := by
  funext p; change circleProdToFiniteSubsets (torusCovering
    (Function.surjInv isQuotientMap_mobiusStripCov.surjective _)) =
      circleProdToFiniteSubsets (torusCovering p)
  rw [circleProdToFiniteSubsets_torusCovering_eq_iff, ← mobiusProj_comp_torusToStrip_eq_iff]
  exact Function.surjInv_eq isQuotientMap_mobiusStripCov.surjective _

/-- Morton's homeomorphism $\mathrm{Exp}_2(S^1) \simeq_t M$. -/
def circleTwoHomeomorphMobius : FiniteSubsets Circle 2 ≃ₜ MobiusBand where
  toFun := circleTwoToMobiusFun; invFun := mobiusToCircleTwoFun
  left_inv w := by
    obtain ⟨p, rfl⟩ := isQuotientMap_circleTwoCov.surjective w
    exact (congrArg mobiusToCircleTwoFun (congrFun circleTwoToMobiusFun_comp p)).trans
      (congrFun mobiusToCircleTwoFun_comp p)
  right_inv x := by
    obtain ⟨p, rfl⟩ := isQuotientMap_mobiusStripCov.surjective x
    exact (congrArg circleTwoToMobiusFun (congrFun mobiusToCircleTwoFun_comp p)).trans
      (congrFun circleTwoToMobiusFun_comp p)
  continuous_toFun := by
    rw [isQuotientMap_circleTwoCov.continuous_iff, circleTwoToMobiusFun_comp]
    exact MobiusBand.continuous_proj.comp continuous_torusToStrip
  continuous_invFun := by
    rw [isQuotientMap_mobiusStripCov.continuous_iff, mobiusToCircleTwoFun_comp]
    exact continuous_circleProdToFiniteSubsets.comp continuous_torusCovering

/-- Pointwise Morton commutative square. -/
@[simp, grind =]
theorem circleTwoHomeomorphMobius_torusCovering (p : ℝ × ℝ) :
    circleTwoHomeomorphMobius (circleProdToFiniteSubsets (torusCovering p)) =
      MobiusBand.proj (torusToStrip p) := congrFun circleTwoToMobiusFun_comp p
/-- Pointwise Morton square characterization of `circleTwoHomeomorphMobius`. -/
theorem circleTwoHomeomorphMobius_eq (p : ℝ × ℝ) :
    circleTwoHomeomorphMobius (circleProdToFiniteSubsets (torusCovering p)) =
      MobiusBand.proj (torusToStrip p) :=
  circleTwoHomeomorphMobius_torusCovering p
/-- Morton's commutative square at the function-composition level. -/
theorem morton_commutative_square :
    MobiusBand.proj ∘ torusToStrip =
      circleTwoHomeomorphMobius ∘ circleProdToFiniteSubsets ∘ torusCovering :=
  circleTwoToMobiusFun_comp.symm
/-- Inverse evaluation of `circleTwoHomeomorphMobius` on a projected strip point. -/
@[simp, grind =]
theorem circleTwoHomeomorphMobius_symm_proj (p : ℝ × ℝ) :
    circleTwoHomeomorphMobius.symm (MobiusBand.proj (torusToStrip p)) =
      circleProdToFiniteSubsets (torusCovering p) := congrFun mobiusToCircleTwoFun_comp p

/-- The universal covering map `MobiusStrip → FiniteSubsets Circle 2`. -/
def stripToCircleTwo (q : MobiusStrip) : FiniteSubsets Circle 2 :=
  circleTwoHomeomorphMobius.symm (MobiusBand.proj q)
/-- Definitional unfolding of `PaperLib.LowDimTopology.stripToCircleTwo`. -/
theorem stripToCircleTwo_def :
    stripToCircleTwo = circleTwoHomeomorphMobius.symm ∘ MobiusBand.proj := by rfl
/-- Explicit evaluation of `stripToCircleTwo` via `stripSection`. -/
@[simp, grind =]
theorem stripToCircleTwo_apply (q : MobiusStrip) :
    stripToCircleTwo q = circleProdToFiniteSubsets (torusCovering (stripSection q)) := by
  change circleTwoHomeomorphMobius.symm (MobiusBand.proj q) = _
  conv_lhs => rw [← torusToStrip_stripSection q]
  exact circleTwoHomeomorphMobius_symm_proj (stripSection q)
/-- `stripToCircleTwo ∘ torusToStrip = circleProdToFiniteSubsets ∘ torusCovering`. -/
theorem stripToCircleTwo_comp_torusToStrip :
    stripToCircleTwo ∘ torusToStrip = circleProdToFiniteSubsets ∘ torusCovering :=
  funext circleTwoHomeomorphMobius_symm_proj
/-- `stripToCircleTwo : MobiusStrip → FiniteSubsets Circle 2` is a covering map. -/
theorem isCoveringMap_stripToCircleTwo : IsCoveringMap stripToCircleTwo := by
  rw [stripToCircleTwo_def]
  exact MobiusBand.isCoveringMap_proj.homeomorph_comp circleTwoHomeomorphMobius.symm
/-- `stripToCircleTwo` is surjective. -/
theorem stripToCircleTwo_surjective : Function.Surjective stripToCircleTwo :=
  circleTwoHomeomorphMobius.symm.surjective.comp MobiusBand.proj_surjective
/-- `stripToCircleTwo : MobiusStrip → FiniteSubsets Circle 2` is a quotient map. -/
theorem isQuotientMap_stripToCircleTwo : Topology.IsQuotientMap stripToCircleTwo :=
  isCoveringMap_stripToCircleTwo.isQuotientMap stripToCircleTwo_surjective

end PaperLib.LowDimTopology

section
open TopologicalSpace.FiniteSubsets

namespace PaperLib.TopologicalSpace.FiniteSubsets

/-- In degree `2`, `(openStratum X 2)ᶜ` is the range of `FiniteSubsets.singleton`. -/
theorem compl_openStratum_two (X : Type*) :
    (openStratum X 2)ᶜ = Set.range (singleton (X := X) (by decide : 1 ≤ 2)) := by
  ext A; simp only [Set.mem_compl_iff, mem_openStratum_iff, Set.mem_range]
  refine ⟨fun hne ↦ ?_, fun ⟨x, hx⟩ ↦ by rw [← hx, coe_singleton, Set.ncard_singleton]; omega⟩
  have hlt : (A : Set X).ncard < 2 := lt_of_le_of_ne A.ncard_le hne
  have h1 : (A : Set X).ncard = 1 := by have := A.one_le_ncard; omega
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp h1; exact ⟨x, coe_injective hx.symm⟩
/-- In degree `2`, `openStratum X 2` is the complement of the singleton range. -/
theorem openStratum_two_eq_compl_range_singleton (X : Type*) :
    openStratum X 2 = (Set.range (singleton (X := X) (by decide : 1 ≤ 2)))ᶜ := by
  rw [← compl_openStratum_two, compl_compl]

end PaperLib.TopologicalSpace.FiniteSubsets

end

namespace PaperLib.LowDimTopology

/-- `circleTwoHomeomorphMobius.symm` sends `MobiusBand.boundaryPoint v` to
`{Circle.exp (π * v)}`. -/
@[simp, grind =]
theorem circleTwoHomeomorphMobius_symm_boundaryPoint (v : ℝ) :
    circleTwoHomeomorphMobius.symm (MobiusBand.boundaryPoint v) =
      FiniteSubsets.singleton (by decide : 1 ≤ 2) (Circle.exp (Real.pi * v)) := by
  rw [MobiusBand.boundaryPoint_def]; change stripToCircleTwo (⟨0, le_rfl, zero_le_one⟩, v) = _
  rw [stripToCircleTwo_apply]; apply FiniteSubsets.coe_injective
  rw [coe_circleProdToFiniteSubsets, torusCovering_apply, stripSection_apply,
    FiniteSubsets.coe_singleton, sub_zero, add_zero, circleCovering_apply,
    show 2 * Real.pi * (v / 2) = Real.pi * v by ring]; ext z; simp

/-- `circleTwoHomeomorphMobius` maps `{z}` into `(𝓡∂ 2).boundary MobiusBand`, and
`MobiusBand.boundaryHomeomorphCircle` recovers `z`. -/
theorem boundaryHomeomorphCircle_circleTwoHomeomorphMobius (z : Circle) :
    ∃ hmem : (𝓡∂ 2).IsBoundaryPoint
        (circleTwoHomeomorphMobius (FiniteSubsets.singleton (by decide : 1 ≤ 2) z)),
      MobiusBand.boundaryHomeomorphCircle
        ⟨circleTwoHomeomorphMobius (FiniteSubsets.singleton (by decide : 1 ≤ 2) z), hmem⟩ = z := by
  obtain ⟨t, ht⟩ := circleCovering_surjective z
  have hz : Circle.exp (Real.pi * (2 * t)) = z := by rw [← ht, circleCovering_apply]; congr 1; ring
  have heq : circleTwoHomeomorphMobius (FiniteSubsets.singleton (by decide : 1 ≤ 2) z) =
      MobiusBand.boundaryPoint (2 * t) := circleTwoHomeomorphMobius.symm.injective (by
    rw [circleTwoHomeomorphMobius.symm_apply_apply,
      circleTwoHomeomorphMobius_symm_boundaryPoint, hz])
  have hmem : (𝓡∂ 2).IsBoundaryPoint
      (circleTwoHomeomorphMobius (FiniteSubsets.singleton (by decide : 1 ≤ 2) z)) :=
    heq ▸ MobiusBand.isBoundaryPoint_boundaryPoint (2 * t)
  refine ⟨hmem, ?_⟩
  rw [show (⟨circleTwoHomeomorphMobius (FiniteSubsets.singleton (by decide : 1 ≤ 2) z), hmem⟩ :
      (𝓡∂ 2).boundary MobiusBand) =
      ⟨MobiusBand.boundaryPoint (2 * t), MobiusBand.isBoundaryPoint_boundaryPoint (2 * t)⟩
    from Subtype.ext heq, MobiusBand.boundaryHomeomorphCircle_boundaryPoint, hz]

/-- Under `circleTwoHomeomorphMobius.symm`, the manifold boundary equals the singleton range. -/
theorem circleTwoHomeomorphMobius_symm_image_boundary :
    circleTwoHomeomorphMobius.symm '' (𝓡∂ 2).boundary MobiusBand =
      Set.range (FiniteSubsets.singleton (X := Circle) (by decide : 1 ≤ 2)) := by
  ext w; constructor
  · rintro ⟨x, hx, rfl⟩; obtain ⟨v, rfl⟩ := (MobiusBand.isBoundaryPoint_iff x).mp hx
    rw [← MobiusBand.boundaryPoint_def, circleTwoHomeomorphMobius_symm_boundaryPoint]
    exact ⟨Circle.exp (Real.pi * v), rfl⟩
  · rintro ⟨z, rfl⟩; obtain ⟨hmem, -⟩ := boundaryHomeomorphCircle_circleTwoHomeomorphMobius z
    exact ⟨circleTwoHomeomorphMobius (FiniteSubsets.singleton (by decide : 1 ≤ 2) z), hmem,
      circleTwoHomeomorphMobius.symm_apply_apply _⟩

/-- Under `circleTwoHomeomorphMobius.symm`, the manifold boundary equals
`(openStratum Circle 2)ᶜ`. -/
theorem circleTwoHomeomorphMobius_symm_image_boundary_eq_compl :
    circleTwoHomeomorphMobius.symm '' (𝓡∂ 2).boundary MobiusBand =
      (FiniteSubsets.openStratum Circle 2)ᶜ := by
  rw [circleTwoHomeomorphMobius_symm_image_boundary,
    PaperLib.TopologicalSpace.FiniteSubsets.compl_openStratum_two]
/-- The image of `Set.diagonal Circle` under `circleProdToFiniteSubsets` equals the singleton
range. -/
theorem circleProdToFiniteSubsets_image_diagonal :
    circleProdToFiniteSubsets '' Set.diagonal Circle =
      Set.range (FiniteSubsets.singleton (X := Circle) (by decide : 1 ≤ 2)) := by
  ext w; simp only [Set.mem_image, Set.mem_diagonal_iff, Set.mem_range, Prod.exists]
  exact ⟨fun ⟨z₁, _, h12, hq⟩ ↦ ⟨z₁, FiniteSubsets.coe_injective (by
      rw [← hq, coe_circleProdToFiniteSubsets, h12, Set.pair_eq_singleton,
        FiniteSubsets.coe_singleton])⟩,
    fun ⟨z, hz⟩ ↦ ⟨z, z, rfl, FiniteSubsets.coe_injective (by
      rw [← hz, coe_circleProdToFiniteSubsets, Set.pair_eq_singleton,
        FiniteSubsets.coe_singleton])⟩⟩
/-- Under `circleTwoHomeomorphMobius.symm`, the manifold boundary equals
`circleProdToFiniteSubsets '' Set.diagonal Circle`. -/
theorem circleTwoHomeomorphMobius_symm_image_boundary_eq_image_diagonal :
    circleTwoHomeomorphMobius.symm '' (𝓡∂ 2).boundary MobiusBand =
      circleProdToFiniteSubsets '' Set.diagonal Circle := by
  rw [circleTwoHomeomorphMobius_symm_image_boundary, circleProdToFiniteSubsets_image_diagonal]
/-- Under `circleTwoHomeomorphMobius.symm`, the manifold interior equals
`FiniteSubsets.openStratum Circle 2`. -/
theorem circleTwoHomeomorphMobius_symm_image_interior :
    circleTwoHomeomorphMobius.symm '' (𝓡∂ 2).interior MobiusBand =
      FiniteSubsets.openStratum Circle 2 := by
  have hint_compl : (𝓡∂ 2).interior MobiusBand = ((𝓡∂ 2).boundary MobiusBand)ᶜ := by
    ext x; exact (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x
  rw [hint_compl, Homeomorph.image_compl, circleTwoHomeomorphMobius_symm_image_boundary_eq_compl,
    compl_compl]

/-! ### 4. Local Sections, Product Charts, and Compatible Atlases -/

/-- Half-space chart on `FiniteSubsets Circle 2` via `MobiusBand.stripChartFalse`. -/
def circleTwoHalfChartFalse (v₀ : ℝ) :
    OpenPartialHomeomorph (FiniteSubsets Circle 2) (EuclideanHalfSpace 2) :=
  circleTwoHomeomorphMobius.toOpenPartialHomeomorph.trans (MobiusBand.stripChartFalse v₀)
/-- Definitional unfolding of `PaperLib.LowDimTopology.circleTwoHalfChartFalse`. -/
theorem circleTwoHalfChartFalse_def (v₀ : ℝ) : circleTwoHalfChartFalse v₀ =
    circleTwoHomeomorphMobius.toOpenPartialHomeomorph.trans (MobiusBand.stripChartFalse v₀) := by
  rfl
/-- Pointwise evaluation of `circleTwoHalfChartFalse v₀`. -/
@[simp, grind =]
theorem circleTwoHalfChartFalse_apply (v₀ : ℝ) (w : FiniteSubsets Circle 2) :
    circleTwoHalfChartFalse v₀ w =
      MobiusBand.stripChartFalse v₀ (circleTwoHomeomorphMobius w) := by rfl
/-- Source of `circleTwoHalfChartFalse v₀`. -/
theorem circleTwoHalfChartFalse_source (v₀ : ℝ) : (circleTwoHalfChartFalse v₀).source =
    circleTwoHomeomorphMobius ⁻¹' (MobiusBand.stripChartFalse v₀).source := by
  ext w; simp [circleTwoHalfChartFalse]

/-- Half-space chart on `FiniteSubsets Circle 2` via `MobiusBand.stripChartTrue`. -/
def circleTwoHalfChartTrue (v₀ : ℝ) :
    OpenPartialHomeomorph (FiniteSubsets Circle 2) (EuclideanHalfSpace 2) :=
  circleTwoHomeomorphMobius.toOpenPartialHomeomorph.trans (MobiusBand.stripChartTrue v₀)
/-- Definitional unfolding of `PaperLib.LowDimTopology.circleTwoHalfChartTrue`. -/
theorem circleTwoHalfChartTrue_def (v₀ : ℝ) : circleTwoHalfChartTrue v₀ =
    circleTwoHomeomorphMobius.toOpenPartialHomeomorph.trans (MobiusBand.stripChartTrue v₀) := by
  rfl
/-- Pointwise evaluation of `circleTwoHalfChartTrue v₀`. -/
@[simp, grind =]
theorem circleTwoHalfChartTrue_apply (v₀ : ℝ) (w : FiniteSubsets Circle 2) :
    circleTwoHalfChartTrue v₀ w =
      MobiusBand.stripChartTrue v₀ (circleTwoHomeomorphMobius w) := by rfl
/-- Source of `circleTwoHalfChartTrue v₀`. -/
theorem circleTwoHalfChartTrue_source (v₀ : ℝ) : (circleTwoHalfChartTrue v₀).source =
    circleTwoHomeomorphMobius ⁻¹' (MobiusBand.stripChartTrue v₀).source := by
  ext w; simp [circleTwoHalfChartTrue]

/-- Every `w : FiniteSubsets Circle 2` admits an open neighborhood `W` and an embedding
`φ : W → ℝ × ℝ` inverting `circleProdToFiniteSubsets ∘ torusCovering`. -/
theorem prop_q_local_invert (w : FiniteSubsets Circle 2) :
    ∃ (W : Set (FiniteSubsets Circle 2)) (_ : IsOpen W) (_ : w ∈ W) (φ : W → ℝ × ℝ),
      IsEmbedding φ ∧ (circleProdToFiniteSubsets ∘ torusCovering) ∘ φ = Subtype.val := by
  let x : MobiusBand := circleTwoHomeomorphMobius w
  obtain ⟨_, V, hxV, hVo, _, H, hH⟩ := MobiusBand.isCoveringMap_proj x
  obtain ⟨p₀, hp₀⟩ := MobiusBand.proj_surjective x
  let sMob : V → MobiusStrip := fun v ↦ (H.symm (v, ⟨p₀, hp₀⟩)).1
  have hsMob_cont : Continuous sMob :=
    continuous_subtype_val.comp (H.symm.continuous.comp (continuous_id.prodMk continuous_const))
  have hsMob_proj : ∀ v : V, MobiusBand.proj (sMob v) = v.1 := fun v ↦ by
    have heq := hH (H.symm (v, ⟨p₀, hp₀⟩)); rw [H.apply_symm_apply] at heq; exact heq.symm
  let W : Set (FiniteSubsets Circle 2) := circleTwoHomeomorphMobius ⁻¹' V
  let φ : W → ℝ × ℝ := fun w' ↦ stripSection (sMob ⟨circleTwoHomeomorphMobius w'.1, w'.2⟩)
  have hφ_cont : Continuous φ := continuous_stripSection.comp
    (hsMob_cont.comp (circleTwoHomeomorphMobius.continuous.subtype_map fun _ h ↦ h))
  have hφ_sec : (circleProdToFiniteSubsets ∘ torusCovering) ∘ φ = Subtype.val := by
    funext w'; have hcomp := congrFun morton_commutative_square (φ w')
    dsimp only [Function.comp_apply, φ] at hcomp ⊢
    rw [torusToStrip_stripSection, hsMob_proj] at hcomp
    exact circleTwoHomeomorphMobius.injective hcomp.symm
  exact ⟨W, hVo.preimage circleTwoHomeomorphMobius.continuous, hxV, φ,
    IsEmbedding.of_comp hφ_cont (continuous_circleProdToFiniteSubsets.comp continuous_torusCovering)
      (by rw [hφ_sec]; exact IsEmbedding.subtypeVal), hφ_sec⟩

private lemma dense_Ioo_unit :
    Dense (Subtype.val ⁻¹' Set.Ioo (0 : ℝ) 1 : Set (Set.Icc (0 : ℝ) 1)) := by
  refine Metric.dense_iff.mpr fun x r hr ↦ ?_
  let δ := min r 1 / 4; have hx := x.2
  let t : ℝ := if (x.1 : ℝ) < 1 / 2 then (x.1 : ℝ) + δ else (x.1 : ℝ) - δ
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp [t, δ]; split_ifs <;> constructor <;>
      linarith [lt_min hr one_pos, min_le_right r 1, hx.1, hx.2]
  exact ⟨⟨t, ht.1.le, ht.2.le⟩, Metric.mem_ball.mpr (by
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]; dsimp [t, δ]; split_ifs <;> constructor <;>
      linarith [lt_min hr one_pos, min_le_left r 1, hx.1, hx.2]), ht⟩

private lemma dense_openStratum_circle_two : Dense (FiniteSubsets.openStratum Circle 2) := by
  have hmob : Dense ((𝓡∂ 2).interior MobiusBand) := fun y ↦ by
    obtain ⟨q, rfl⟩ := MobiusBand.proj_surjective y
    refine closure_mono ?_ (image_closure_subset_closure_image MobiusBand.continuous_proj
      ⟨q, (dense_Ioo_unit.prod dense_univ) q, rfl⟩)
    rintro _ ⟨r, ⟨hr1, -⟩, rfl⟩
    exact (MobiusBand.isInteriorPoint_iff _).mpr ⟨r.1, hr1, r.1.2, r.2,
      congrArg MobiusBand.proj (Prod.ext (Subtype.eta _ _) rfl)⟩
  intro w; obtain ⟨x, hx⟩ := circleTwoHomeomorphMobius.symm.surjective w
  rw [← hx, ← circleTwoHomeomorphMobius_symm_image_interior]
  exact image_closure_subset_closure_image circleTwoHomeomorphMobius.symm.continuous
    ⟨x, hmob x, rfl⟩

private lemma exists_connected_open_interior_dense_nhds
    (U : Set (FiniteSubsets Circle 2)) (hUo : IsOpen U) {w : FiniteSubsets Circle 2} (hw : w ∈ U) :
    ∃ W : Set (FiniteSubsets Circle 2), IsOpen W ∧ w ∈ W ∧ W ⊆ U ∧
      IsPreconnected (W ∩ FiniteSubsets.openStratum Circle 2) ∧
      W ⊆ closure (W ∩ FiniteSubsets.openStratum Circle 2) := by
  obtain ⟨p, hp⟩ := MobiusBand.proj_surjective (circleTwoHomeomorphMobius w)
  obtain ⟨A, B, hAo, hBo, hpA, hpB, hAB⟩ := isOpen_prod_iff.mp
    ((circleTwoHomeomorphMobius.isOpenMap _ hUo).preimage MobiusBand.continuous_proj)
    p.1 p.2 ⟨w, hw, hp.symm⟩
  obtain ⟨ε₁, _, hA_ball⟩ := Metric.isOpen_iff.mp hAo p.1 hpA
  obtain ⟨ε₂, _, hB_ball⟩ := Metric.isOpen_iff.mp hBo p.2 hpB
  let I₁ : Set (Set.Icc (0 : ℝ) 1) := Subtype.val ⁻¹' Set.Ioo ((p.1 : ℝ) - ε₁) ((p.1 : ℝ) + ε₁)
  let I₂ : Set ℝ := Set.Ioo (p.2 - ε₂) (p.2 + ε₂)
  have hS_sub : (I₁ ×ˢ I₂ : Set MobiusStrip) ⊆
      MobiusBand.proj ⁻¹' (circleTwoHomeomorphMobius '' U) := (Set.prod_mono
    (fun u hu ↦ hA_ball (Metric.mem_ball.mpr (by
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)))
    (fun v hv ↦ hB_ball (Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hv.1], by linarith [hv.2]⟩)))).trans hAB
  let V_sub : Set MobiusBand := MobiusBand.proj '' (I₁ ×ˢ I₂)
  let I₁_int : Set (Set.Icc (0 : ℝ) 1) := I₁ ∩ Subtype.val ⁻¹' Set.Ioo (0 : ℝ) 1
  have hI₁_int_pre : IsPreconnected I₁_int := by
    have heq : (Subtype.val '' I₁_int : Set ℝ) =
        Set.Ioo (max ((p.1 : ℝ) - ε₁) 0) (min ((p.1 : ℝ) + ε₁) 1) := by
      rw [← Set.Ioo_inter_Ioo]; ext u
      simp only [I₁_int, I₁, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Subtype.exists]
      exact ⟨fun ⟨_, _, h, rfl⟩ ↦ h, fun h ↦ ⟨u, ⟨h.2.1.le, h.2.2.le⟩, h, rfl⟩⟩
    exact IsEmbedding.subtypeVal.isPreconnected_image.mp (heq ▸ (convex_Ioo _ _).isPreconnected)
  have hV_int_eq : V_sub ∩ (𝓡∂ 2).interior MobiusBand = MobiusBand.proj '' (I₁_int ×ˢ I₂) := by
    ext y; constructor
    · rintro ⟨⟨q, hqS, rfl⟩, hqint⟩
      obtain ⟨u, huIoo, huIcc, v, hv⟩ := (MobiusBand.isInteriorPoint_iff _).mp hqint
      obtain ⟨k, hk⟩ := (MobiusBand.proj_eq_proj_iff (⟨u, huIcc⟩, v) q).mp hv.symm
      have hfst : (q.1 : ℝ) = if Even k then u else 1 - u := by
        simpa [glideAct_fst_val] using congrArg (fun r : MobiusStrip ↦ (r.1 : ℝ)) hk.symm
      have hq1 : (q.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
        rw [hfst]; split_ifs <;> [exact huIoo; exact ⟨by linarith [huIoo.2], by linarith [huIoo.1]⟩]
      exact ⟨q, ⟨⟨hqS.1, hq1⟩, hqS.2⟩, rfl⟩
    · rintro ⟨q, ⟨⟨hqI₁, hq1⟩, hqI₂⟩, rfl⟩
      exact ⟨⟨q, ⟨hqI₁, hqI₂⟩, rfl⟩, (MobiusBand.isInteriorPoint_iff _).mpr
        ⟨q.1, hq1, q.1.2, q.2, congrArg MobiusBand.proj (Prod.ext (Subtype.eta _ _) rfl)⟩⟩
  let W : Set (FiniteSubsets Circle 2) := circleTwoHomeomorphMobius ⁻¹' V_sub
  have hWo : IsOpen W := (MobiusBand.isOpenMap_proj _
    ((isOpen_Ioo.preimage continuous_subtype_val).prod isOpen_Ioo)).preimage
    circleTwoHomeomorphMobius.continuous
  refine ⟨W, hWo, ⟨p, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, hp⟩, ?_, ?_, ?_⟩
  · intro z hz; obtain ⟨z', hz', hz'eq⟩ := (Set.image_subset_iff.mpr hS_sub) hz
    rwa [← circleTwoHomeomorphMobius.injective hz'eq]
  · have himg : circleTwoHomeomorphMobius '' (W ∩ FiniteSubsets.openStratum Circle 2) =
        V_sub ∩ (𝓡∂ 2).interior MobiusBand := by
      rw [Set.image_inter circleTwoHomeomorphMobius.injective,
        Set.image_preimage_eq _ circleTwoHomeomorphMobius.surjective,
        ← circleTwoHomeomorphMobius_symm_image_interior]
      ext y; simp [circleTwoHomeomorphMobius.apply_symm_apply]
    rw [← (circleTwoHomeomorphMobius.isEmbedding.isInducing).isPreconnected_image, himg, hV_int_eq]
    exact (hI₁_int_pre.prod (convex_Ioo _ _).isPreconnected).image
      MobiusBand.proj MobiusBand.continuous_proj.continuousOn
  · exact fun z hz ↦ by
      simpa [Set.inter_comm] using hWo.closure_inter ⟨dense_openStratum_circle_two z, hz⟩

private lemma eq_on_preconnected_of_int {α : Type*} [TopologicalSpace α] {s : Set α}
    (hs : IsPreconnected s) {f : α → ℝ} (hf : ContinuousOn f s)
    (hint : ∀ a ∈ s, ∃ k : ℤ, f a = k) {a b : α} (ha : a ∈ s) (hb : b ∈ s) :
    f a = f b := by
  by_contra hne; have hpre : IsPreconnected (f '' s) := hs.image f hf
  obtain ⟨k, hk⟩ := hint a ha; obtain ⟨m, hm⟩ := hint b hb
  have hkm : k ≠ m := fun h ↦ hne (by rw [hk, hm, h])
  have hhalf : ∀ {p q : ℤ}, p < q → (p : ℝ) ∈ f '' s → (q : ℝ) ∈ f '' s → False := by
    intro p q hpq hp hq
    have hstep : (p : ℝ) + 1 ≤ q := by exact_mod_cast Int.add_one_le_of_lt hpq
    have hmid : (p : ℝ) + 1 / 2 ∈ Set.Icc (p : ℝ) q := ⟨by linarith, by linarith⟩
    obtain ⟨c, hc, hfc⟩ := (hpre.Icc_subset hp hq) hmid; obtain ⟨n, hn⟩ := hint c hc
    have hcast : ((2 * n : ℤ) : ℝ) = ((2 * p + 1 : ℤ) : ℝ) := by push_cast; linarith
    have h2 : (2 * n : ℤ) = 2 * p + 1 := Int.cast_injective hcast; omega
  rcases lt_or_gt_of_ne hkm with hlt | hlt
  · exact hhalf hlt ⟨a, ha, hk⟩ ⟨b, hb, hm⟩
  · exact hhalf hlt ⟨b, hb, hm⟩ ⟨a, ha, hk⟩

/-- Transition compatibility for local sections: around any `w ∈ W₁ ∩ W₂`, two continuous
sections `φ₁, φ₂` differ locally by a fixed `g : TorusDeckGroup` (`ℤ² ⋊ S₂`). -/
theorem prop_q_local_invert_transition
    {W₁ W₂ : Set (FiniteSubsets Circle 2)} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    {φ₁ : W₁ → ℝ × ℝ} {φ₂ : W₂ → ℝ × ℝ} (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂)
    (hsec₁ : (circleProdToFiniteSubsets ∘ torusCovering) ∘ φ₁ = Subtype.val)
    (hsec₂ : (circleProdToFiniteSubsets ∘ torusCovering) ∘ φ₂ = Subtype.val)
    {w : FiniteSubsets Circle 2} (hw₁ : w ∈ W₁) (hw₂ : w ∈ W₂) :
    ∃ (U : Set (FiniteSubsets Circle 2)) (_ : IsOpen U) (_ : w ∈ U)
      (hU₁ : U ⊆ W₁) (hU₂ : U ⊆ W₂) (g : TorusDeckGroup),
      ∀ u (hu : u ∈ U), φ₂ ⟨u, hU₂ hu⟩ = torusDeckAct g (φ₁ ⟨u, hU₁ hu⟩) := by
  classical
  obtain ⟨U, hUo, hwU, hUW, hpre, hdense⟩ :=
    exists_connected_open_interior_dense_nhds (W₁ ∩ W₂) (hW₁.inter hW₂) ⟨hw₁, hw₂⟩
  have hU₁ : U ⊆ W₁ := hUW.trans Set.inter_subset_left
  have hU₂ : U ⊆ W₂ := hUW.trans Set.inter_subset_right
  let U₀ : Set (FiniteSubsets Circle 2) := U ∩ FiniteSubsets.openStratum Circle 2
  obtain ⟨u₀, hu₀⟩ := dense_openStratum_circle_two.inter_open_nonempty U hUo ⟨w, hwU⟩
  let ψ₁ : U → Circle × Circle := fun u ↦ torusCovering (φ₁ ⟨u.1, hU₁ u.2⟩)
  let ψ₂ : U → Circle × Circle := fun u ↦ torusCovering (φ₂ ⟨u.1, hU₂ u.2⟩)
  have hψ₁ : Continuous ψ₁ :=
    continuous_torusCovering.comp (hφ₁.comp (continuous_id.subtype_map hU₁))
  have hψ₂ : Continuous ψ₂ :=
    continuous_torusCovering.comp (hφ₂.comp (continuous_id.subtype_map hU₂))
  let S₀ : Set U := Subtype.val ⁻¹' U₀
  have hS₀_pre : IsPreconnected S₀ := by
    rw [← (IsEmbedding.subtypeVal.isPreconnected_image), Set.image_preimage_eq_inter_range,
      Subtype.range_coe, Set.inter_eq_left.mpr Set.inter_subset_left]; exact hpre
  let A : Set U := {u : U | ψ₂ u = ψ₁ u}; let B : Set U := {u : U | ψ₂ u = (ψ₁ u).swap}
  have hS₀_sub : S₀ ⊆ A ∪ B := fun u _ ↦ (circleProdToFiniteSubsets_eq_iff (ψ₁ u) (ψ₂ u)).mp
    ((congrFun hsec₁ ⟨u.1, hU₁ u.2⟩).trans (congrFun hsec₂ ⟨u.1, hU₂ u.2⟩).symm)
  have hdisj : S₀ ∩ (A ∩ B) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; rintro u ⟨huS₀, huA, huB⟩
    have h12 : (ψ₁ u).1 = (ψ₁ u).2 := congrArg Prod.fst (huA.symm.trans huB)
    have hq1 : circleProdToFiniteSubsets (ψ₁ u) = u.1 := congrFun hsec₁ ⟨u.1, hU₁ u.2⟩
    have hcard : (u.1 : Set Circle).ncard = 2 := (FiniteSubsets.mem_openStratum_iff).mp huS₀.2
    rw [← hq1, coe_circleProdToFiniteSubsets, h12, Set.pair_eq_singleton,
      Set.ncard_singleton] at hcard; omega
  have hchoice : S₀ ⊆ A ∨ S₀ ⊆ B := isPreconnected_iff_subset_of_disjoint_closed.mp hS₀_pre A B
    (isClosed_eq hψ₂ hψ₁) (isClosed_eq hψ₂ (continuous_swap.comp hψ₁)) hS₀_sub hdisj
  let σ : Equiv.Perm (Fin 2) := if S₀ ⊆ A then 1 else Equiv.swap 0 1
  have hσ_eq : ∀ u ∈ S₀, ψ₂ u = if σ = 1 then ψ₁ u else (ψ₁ u).swap := fun u hu ↦ by
    have hne : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by decide
    by_cases hA : S₀ ⊆ A <;> simp only [σ, hA, ↓reduceIte, hne]
    · exact hA hu
    · exact (hchoice.resolve_left hA) hu
  let swapReal : ℝ × ℝ → ℝ × ℝ := fun p ↦ if σ = 1 then p else p.swap
  have hswapReal_cont : Continuous swapReal := by
    dsimp [swapReal]; split_ifs <;> [exact continuous_id; exact continuous_swap]
  let d : U → ℝ × ℝ := fun u ↦ φ₂ ⟨u.1, hU₂ u.2⟩ - swapReal (φ₁ ⟨u.1, hU₁ u.2⟩)
  have hd_cont : Continuous d := (hφ₂.comp (continuous_id.subtype_map hU₂)).sub
    (hswapReal_cont.comp (hφ₁.comp (continuous_id.subtype_map hU₁)))
  have hd_int : ∀ u ∈ S₀, ∃ k₁ k₂ : ℤ, d u = ((k₁ : ℝ), (k₂ : ℝ)) := fun u hu ↦ by
    have htor : torusCovering (swapReal (φ₁ ⟨u.1, hU₁ u.2⟩)) =
        if σ = 1 then ψ₁ u else (ψ₁ u).swap := by
      dsimp [swapReal, ψ₁]; split_ifs <;> [rfl; simp [torusCovering_apply, Prod.swap]]
    obtain ⟨k₁, k₂, hq⟩ := (torusCovering_eq_iff _ _).mp (htor.trans (hσ_eq u hu).symm)
    exact ⟨k₁, k₂, by ext <;> dsimp [d] <;> linarith [congrArg Prod.fst hq, congrArg Prod.snd hq]⟩
  obtain ⟨k₁, k₂, hk₀⟩ := hd_int ⟨u₀, hu₀.1⟩ hu₀
  let g : TorusDeckGroup := ⟨(Multiplicative.ofAdd k₁, Multiplicative.ofAdd k₂), σ⟩
  have hg_S₀ : ∀ u ∈ S₀, φ₂ ⟨u.1, hU₂ u.2⟩ = torusDeckAct g (φ₁ ⟨u.1, hU₁ u.2⟩) := fun u hu ↦ by
    have h1 : (d u).1 = k₁ := (eq_on_preconnected_of_int hS₀_pre
      (continuous_fst.comp hd_cont).continuousOn
      (fun v hv ↦ let ⟨m₁, _, hdm⟩ := hd_int v hv; ⟨m₁, congrArg Prod.fst hdm⟩) hu hu₀).trans
      (congrArg Prod.fst hk₀)
    have h2 : (d u).2 = k₂ := (eq_on_preconnected_of_int hS₀_pre
      (continuous_snd.comp hd_cont).continuousOn
      (fun v hv ↦ let ⟨_, m₂, hdm⟩ := hd_int v hv; ⟨m₂, congrArg Prod.snd hdm⟩) hu hu₀).trans
      (congrArg Prod.snd hk₀)
    rcases eq_or_ne σ 1 with hσ | hσ <;>
      simp only [d, swapReal, g, torusDeckAct_apply, hσ, ↓reduceIte, toAdd_ofAdd,
        Prod.fst_sub, Prod.snd_sub, Prod.fst_swap, Prod.snd_swap] at h1 h2 ⊢ <;>
      exact Prod.ext (by linarith) (by linarith)
  have hS₀_dense : Dense S₀ := by
    rw [dense_iff_inter_open]; rintro V hVo ⟨u, huV⟩
    obtain ⟨_, ⟨z', hz'V, rfl⟩, hzU₀⟩ := mem_closure_iff.mp (hdense u.2)
      (Subtype.val '' V) (hUo.isOpenEmbedding_subtypeVal.isOpenMap _ hVo) ⟨u, huV, rfl⟩
    exact ⟨z', hz'V, hzU₀⟩
  have hclosed : IsClosed {u : U | φ₂ ⟨u.1, hU₂ u.2⟩ = torusDeckAct g (φ₁ ⟨u.1, hU₁ u.2⟩)} :=
    isClosed_eq (hφ₂.comp (continuous_id.subtype_map hU₂))
      ((torusDeckAct_continuous g).comp (hφ₁.comp (continuous_id.subtype_map hU₁)))
  exact ⟨U, hUo, hwU, hU₁, hU₂, g, fun u hu ↦ (hclosed.closure_subset_iff.mpr hg_S₀)
    (by rw [hS₀_dense.closure_eq]; exact Set.mem_univ (⟨u, hu⟩ : U))⟩

/-- When two local sections `φ₁, φ₂` factor through `stripSection`, any transition on
`U ⊆ W₁ ∩ W₂` is a glide reflection `stripSection ∘ glideAct k ∘ torusToStrip`. -/
theorem prop_q_local_invert_strip_transition
    {W₁ W₂ : Set (FiniteSubsets Circle 2)} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    {φ₁ : W₁ → ℝ × ℝ} {φ₂ : W₂ → ℝ × ℝ} (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂)
    (hstrip₁ : ∀ u : W₁, ∃ q : MobiusStrip, φ₁ u = stripSection q ∧
      MobiusBand.proj q = circleTwoHomeomorphMobius u.1)
    (hstrip₂ : ∀ u : W₂, ∃ q : MobiusStrip, φ₂ u = stripSection q ∧
      MobiusBand.proj q = circleTwoHomeomorphMobius u.1)
    {w : FiniteSubsets Circle 2} (hw₁ : w ∈ W₁) (hw₂ : w ∈ W₂) :
    ∃ (U : Set (FiniteSubsets Circle 2)) (_ : IsOpen U) (_ : w ∈ U)
      (hU₁ : U ⊆ W₁) (hU₂ : U ⊆ W₂) (k : ℤ),
      ∀ u (hu : u ∈ U),
        φ₂ ⟨u, hU₂ hu⟩ = stripSection (glideAct k (torusToStrip (φ₁ ⟨u, hU₁ hu⟩))) := by
  have mk_sec {W : Set (FiniteSubsets Circle 2)} {φ : W → ℝ × ℝ}
      (hs : ∀ u : W, ∃ q : MobiusStrip, φ u = stripSection q ∧
        MobiusBand.proj q = circleTwoHomeomorphMobius u.1) :
      (circleProdToFiniteSubsets ∘ torusCovering) ∘ φ = Subtype.val := by
    funext u; obtain ⟨q, hq, hproj⟩ := hs u; dsimp only [Function.comp_apply]
    rw [hq, ← stripToCircleTwo_apply, stripToCircleTwo, hproj,
      circleTwoHomeomorphMobius.symm_apply_apply]
  obtain ⟨U, hUo, hwU, hU₁, hU₂, g, hg⟩ :=
    prop_q_local_invert_transition hW₁ hW₂ hφ₁ hφ₂ (mk_sec hstrip₁) (mk_sec hstrip₂) hw₁ hw₂
  refine ⟨U, hUo, hwU, hU₁, hU₂, (stripSumHom g).toAdd, fun u hu ↦ ?_⟩
  obtain ⟨q₂, hq₂, -⟩ := hstrip₂ ⟨u, hU₂ hu⟩
  have htor : torusToStrip (φ₂ ⟨u, hU₂ hu⟩) = q₂ := by rw [hq₂, torusToStrip_stripSection]
  rw [hq₂, ← htor, hg u hu, torusToStrip_torusDeckAct]

/-- Corollary of `prop_q_local_invert`: `ψ := torusCovering ∘ φ : W → Circle × Circle` is a
topological embedding locally inverting `circleProdToFiniteSubsets`. -/
theorem cor_q_local_invert
    {W : Set (FiniteSubsets Circle 2)} {φ : W → ℝ × ℝ} (hφ : Continuous φ)
    (hsec : (circleProdToFiniteSubsets ∘ torusCovering) ∘ φ = Subtype.val) :
    IsEmbedding (torusCovering ∘ φ) ∧
      circleProdToFiniteSubsets ∘ (torusCovering ∘ φ) = Subtype.val := by
  refine ⟨IsEmbedding.of_comp (continuous_torusCovering.comp hφ)
      continuous_circleProdToFiniteSubsets ?_, by rw [← Function.comp_assoc]; exact hsec⟩
  rw [← Function.comp_assoc, hsec]; exact IsEmbedding.subtypeVal

private noncomputable def circleAngleFun (x₀ : ℝ) (z : Circle) : ℝ := by
  classical
  exact if hz : ∃ t ∈ Set.Ioo (x₀ - 1 / 2) (x₀ + 1 / 2), circleCovering t = z
    then hz.choose else x₀

private lemma circleAngleFun_eq {x₀ t : ℝ} (ht : t ∈ Set.Ioo (x₀ - 1 / 2) (x₀ + 1 / 2)) :
    circleAngleFun x₀ (circleCovering t) = t := by
  classical
  have hz : ∃ s ∈ Set.Ioo (x₀ - 1 / 2) (x₀ + 1 / 2), circleCovering s = circleCovering t :=
    ⟨t, ht, rfl⟩
  dsimp only [circleAngleFun]; simp only [hz, ↓reduceDIte]
  exact circleCovering_injOn_Ioo x₀ hz.choose_spec.1 ht hz.choose_spec.2

/-- Local inverse chart `θ_{x₀} : U_{x₀} ≃ₜ (x₀ - 1/2, x₀ + 1/2)` of `circleCovering`. -/
def circleAngleChart (x₀ : ℝ) : OpenPartialHomeomorph Circle ℝ where
  source := circleCovering '' Set.Ioo (x₀ - 1 / 2) (x₀ + 1 / 2)
  target := Set.Ioo (x₀ - 1 / 2) (x₀ + 1 / 2)
  toFun := circleAngleFun x₀; invFun := circleCovering
  map_source' := by rintro z ⟨t, ht, rfl⟩; rwa [circleAngleFun_eq ht]
  map_target' t ht := ⟨t, ht, rfl⟩
  left_inv' := by rintro z ⟨t, ht, rfl⟩; rw [circleAngleFun_eq ht]
  right_inv' _ ht := circleAngleFun_eq ht
  open_source := isCoveringMap_circleCovering.isOpenMap _ isOpen_Ioo; open_target := isOpen_Ioo
  continuousOn_toFun := by
    rw [continuousOn_open_iff (isCoveringMap_circleCovering.isOpenMap _ isOpen_Ioo)]
    intro U hU
    have heq : (circleCovering '' Set.Ioo (x₀ - 1 / 2) (x₀ + 1 / 2)) ∩ (circleAngleFun x₀) ⁻¹' U =
        circleCovering '' (Set.Ioo (x₀ - 1 / 2) (x₀ + 1 / 2) ∩ U) := by
      ext z; constructor
      · rintro ⟨⟨t, ht, rfl⟩, h⟩
        exact ⟨t, ⟨ht, by rwa [Set.mem_preimage, circleAngleFun_eq ht] at h⟩, rfl⟩
      · rintro ⟨t, ⟨ht, h⟩, rfl⟩
        exact ⟨⟨t, ht, rfl⟩, by simpa [circleAngleFun_eq ht] using h⟩
    rw [heq]; exact isCoveringMap_circleCovering.isOpenMap _ (isOpen_Ioo.inter hU)
  continuousOn_invFun := continuous_circleCovering.continuousOn
/-- Source set of `circleAngleChart x₀`. -/
theorem circleAngleChart_source (x₀ : ℝ) :
    (circleAngleChart x₀).source = circleCovering '' Set.Ioo (x₀ - 1 / 2) (x₀ + 1 / 2) := by rfl
/-- Target set of `circleAngleChart x₀`. -/
theorem circleAngleChart_target (x₀ : ℝ) :
    (circleAngleChart x₀).target = Set.Ioo (x₀ - 1 / 2) (x₀ + 1 / 2) := by rfl
/-- Source and target characterization of `circleAngleChart x₀`. -/
theorem circleAngleChart_eq (x₀ : ℝ) :
    (circleAngleChart x₀).source = circleCovering '' Set.Ioo (x₀ - 1 / 2) (x₀ + 1 / 2) ∧
      (circleAngleChart x₀).target = Set.Ioo (x₀ - 1 / 2) (x₀ + 1 / 2) := by
  exact ⟨rfl, rfl⟩
/-- Evaluation of `circleAngleChart x₀` on `circleCovering t` inside `(x₀ - 1/2, x₀ + 1/2)`. -/
theorem circleAngleChart_apply_circleCovering {x₀ t : ℝ}
    (ht : t ∈ Set.Ioo (x₀ - 1 / 2) (x₀ + 1 / 2)) :
    circleAngleChart x₀ (circleCovering t) = t := (circleAngleChart x₀).right_inv ht
/-- Inverse evaluation of `circleAngleChart x₀`. -/
@[simp, grind =]
theorem circleAngleChart_symm_apply (x₀ t : ℝ) :
    (circleAngleChart x₀).symm t = circleCovering t := by rfl

/-- Product chart `(θ_a × θ_b)` on `Circle × Circle` inverting `torusCovering`. -/
def torusRectChart (a b : ℝ) : OpenPartialHomeomorph (Circle × Circle) (ℝ × ℝ) :=
  (circleAngleChart a).prod (circleAngleChart b)
/-- Definitional unfolding of `PaperLib.LowDimTopology.torusRectChart`. -/
theorem torusRectChart_def (a b : ℝ) :
    torusRectChart a b = (circleAngleChart a).prod (circleAngleChart b) := by rfl
/-- Source set of `torusRectChart a b`. -/
theorem torusRectChart_source (a b : ℝ) : (torusRectChart a b).source =
    (circleAngleChart a).source ×ˢ (circleAngleChart b).source := by rfl
/-- Target set of `torusRectChart a b`. -/
theorem torusRectChart_target (a b : ℝ) : (torusRectChart a b).target =
    Set.Ioo (a - 1 / 2) (a + 1 / 2) ×ˢ Set.Ioo (b - 1 / 2) (b + 1 / 2) := by rfl
/-- Evaluation of `torusRectChart a b` on `torusCovering p` inside the unit square. -/
theorem torusRectChart_apply_torusCovering {a b : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ Set.Ioo (a - 1 / 2) (a + 1 / 2) ×ˢ Set.Ioo (b - 1 / 2) (b + 1 / 2)) :
    torusRectChart a b (torusCovering p) = p := (torusRectChart a b).right_inv hp
/-- Inverse evaluation of `torusRectChart a b`. -/
@[simp, grind =]
theorem torusRectChart_symm_apply (a b : ℝ) (p : ℝ × ℝ) :
    (torusRectChart a b).symm p = torusCovering p := by rfl

/-- Compatibility of `prop_q_local_invert` and `cor_q_local_invert` with `torusRectChart a b`
and local factoring of symmetric maps on `Circle × Circle`. -/
theorem prop_mobius_atlas
    {W₀ : Set (FiniteSubsets Circle 2)} (hW₀ : IsOpen W₀) {w : FiniteSubsets Circle 2}
    (hw₀ : w ∈ W₀) {φ₀ : W₀ → ℝ × ℝ} (hφ₀ : Continuous φ₀)
    (hsec₀ : (circleProdToFiniteSubsets ∘ torusCovering) ∘ φ₀ = Subtype.val) :
    let a := (φ₀ ⟨w, hw₀⟩).1; let b := (φ₀ ⟨w, hw₀⟩).2
    ∃ (W : Set (FiniteSubsets Circle 2)) (_ : IsOpen W) (_ : w ∈ W) (hWW₀ : W ⊆ W₀),
      let φ : W → ℝ × ℝ := fun w' ↦ φ₀ ⟨w'.1, hWW₀ w'.2⟩
      let ψ : W → Circle × Circle := torusCovering ∘ φ
      IsEmbedding φ ∧ IsEmbedding ψ ∧
        (∀ w' : W, ψ w' ∈ (torusRectChart a b).source) ∧
        (∀ w' : W, torusRectChart a b (ψ w') = φ w') ∧
        (∀ {Y : Type*} (f : Circle × Circle → Y),
          (∀ z : Circle × Circle, f z.swap = f z) →
          ∃! fBar : FiniteSubsets Circle 2 → Y,
            fBar ∘ circleProdToFiniteSubsets = f ∧
              ∀ w' : W, fBar w'.1 = f ((torusRectChart a b).symm (φ w'))) := by
  dsimp only; let a : ℝ := (φ₀ ⟨w, hw₀⟩).1; let b : ℝ := (φ₀ ⟨w, hw₀⟩).2
  let S : Set (ℝ × ℝ) := (torusRectChart a b).target
  let W : Set (FiniteSubsets Circle 2) := Subtype.val '' (φ₀ ⁻¹' S)
  have hWo : IsOpen W :=
    hW₀.isOpenEmbedding_subtypeVal.isOpenMap _ ((torusRectChart a b).open_target.preimage hφ₀)
  have hwW : w ∈ W := ⟨⟨w, hw₀⟩, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩
  have hWW₀ : W ⊆ W₀ := by rintro z ⟨⟨z', hz'⟩, -, rfl⟩; exact hz'
  let φ : W → ℝ × ℝ := fun w' ↦ φ₀ ⟨w'.1, hWW₀ w'.2⟩
  let ψ : W → Circle × Circle := torusCovering ∘ φ
  have hφ_cont : Continuous φ := hφ₀.comp (continuous_id.subtype_map hWW₀)
  have hφ_mem : ∀ w' : W, φ w' ∈ S := by rintro ⟨z, ⟨⟨z', hz'⟩, hz'S, rfl⟩⟩; exact hz'S
  have hsec : (circleProdToFiniteSubsets ∘ torusCovering) ∘ φ = Subtype.val := by
    funext w'; exact congrFun hsec₀ ⟨w'.1, hWW₀ w'.2⟩
  refine ⟨W, hWo, hwW, hWW₀,
    IsEmbedding.of_comp hφ_cont (continuous_circleProdToFiniteSubsets.comp continuous_torusCovering)
      (by rw [hsec]; exact IsEmbedding.subtypeVal),
    (cor_q_local_invert hφ_cont hsec).1, fun w' ↦ by
      simpa [ψ, torusRectChart_symm_apply] using (torusRectChart a b).map_target (hφ_mem w'),
    fun w' ↦ (torusRectChart a b).right_inv (hφ_mem w'), fun {Y} f hsymm ↦ ?_⟩
  let fBar : FiniteSubsets Circle 2 → Y :=
    fun z ↦ f (Function.surjInv isQuotientMap_circleProdToFiniteSubsets.surjective z)
  have hfBar_comp : fBar ∘ circleProdToFiniteSubsets = f := by
    funext z; dsimp only [Function.comp_apply, fBar]
    have hfib := Function.surjInv_eq isQuotientMap_circleProdToFiniteSubsets.surjective
      (circleProdToFiniteSubsets z)
    rcases (circleProdToFiniteSubsets_eq_iff z _).mp hfib.symm with h | h <;> simp [h, hsymm]
  refine ⟨fBar, ⟨hfBar_comp, fun w' ↦ ?_⟩, fun g ⟨hg, _⟩ ↦ ?_⟩
  · rw [torusRectChart_symm_apply]
    exact (congrArg fBar (congrFun hsec w').symm).trans (congrFun hfBar_comp (torusCovering (φ w')))
  · funext z; obtain ⟨p, rfl⟩ := isQuotientMap_circleProdToFiniteSubsets.surjective z
    exact (congrFun hg p).trans (congrFun hfBar_comp p).symm

/-- For a symmetric map `f : Circle × Circle → Y`, `Continuous fBar ↔ Continuous f`. -/
theorem continuous_factored_iff_of_symmetric {Y : Type*} [TopologicalSpace Y]
    {f : Circle × Circle → Y} {fBar : FiniteSubsets Circle 2 → Y}
    (hcomp : fBar ∘ circleProdToFiniteSubsets = f) : Continuous fBar ↔ Continuous f := by
  rw [← hcomp]; exact isQuotientMap_circleProdToFiniteSubsets.continuous_iff (g := fBar)

/-- Compatibility between local `stripSection`-coordinates `φ` and transferred Möbius
half-space charts `circleTwoHalfChartFalse` / `circleTwoHalfChartTrue`. -/
theorem prop_mobius_atlas_halfChart_compat {v₀ : ℝ}
    {w : FiniteSubsets Circle 2} {q : MobiusStrip} {p : ℝ × ℝ}
    (hp : p = stripSection q) (hproj : MobiusBand.proj q = circleTwoHomeomorphMobius w)
    (hv : q.2 ∈ Set.Ioo (v₀ - 1 / 3) (v₀ + 1 / 3)) :
    ((q.1 : ℝ) < 2 / 3 → circleTwoHalfChartFalse v₀ w =
      ⟨WithLp.toLp 2 ![p.2 - p.1, p.1 + p.2], by
        have : p.2 - p.1 = (q.1 : ℝ) := by rw [hp, stripSection_apply]; ring
        simpa [this] using q.1.2.1⟩) ∧
    (1 / 3 < (q.1 : ℝ) → circleTwoHalfChartTrue v₀ w =
      ⟨WithLp.toLp 2 ![1 - (p.2 - p.1), p.1 + p.2], by
        have : p.2 - p.1 = (q.1 : ℝ) := by rw [hp, stripSection_apply]; ring
        simpa [this] using sub_nonneg.mpr q.1.2.2⟩) := by
  have h1 : p.2 - p.1 = (q.1 : ℝ) := by rw [hp, stripSection_apply]; ring
  have h2 : p.1 + p.2 = q.2 := by rw [hp, stripSection_apply]; ring
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · rw [circleTwoHalfChartFalse_apply, ← hproj, MobiusBand.stripChartFalse_apply hu hv]
    apply Subtype.ext; ext i; fin_cases i <;> simp [h1, h2]
  · rw [circleTwoHalfChartTrue_apply, ← hproj, MobiusBand.stripChartTrue_apply hu hv]
    apply Subtype.ext; ext i; fin_cases i <;> simp [h1, h2]

/-! ### 5. Positive and Negative Non-Vacuity Witnesses -/

/-- The antipodal pair `{1, -1} : FiniteSubsets Circle 2`. -/
def antipodalPairCircle : FiniteSubsets Circle 2 := circleProdToFiniteSubsets (1, -1)
/-- Definitional unfolding of `PaperLib.LowDimTopology.antipodalPairCircle`. -/
theorem antipodalPairCircle_def : antipodalPairCircle = circleProdToFiniteSubsets (1, -1) := by rfl
/-- Underlying set of `antipodalPairCircle` is `{(1 : Circle), -1}`. -/
@[simp, grind =]
theorem coe_antipodalPairCircle : (antipodalPairCircle : Set Circle) = {(1 : Circle), -1} :=
  coe_circleProdToFiniteSubsets (1, -1)
/-- Positive witness: `{1, -1}` lies in `FiniteSubsets.openStratum Circle 2`. -/
theorem antipodalPairCircle_mem_openStratum :
    antipodalPairCircle ∈ FiniteSubsets.openStratum Circle 2 := by
  rw [FiniteSubsets.mem_openStratum_iff, coe_antipodalPairCircle]
  exact Set.ncard_pair fun h ↦ by have hcoe := congrArg Subtype.val h; norm_num at hcoe
/-- `circleTwoHomeomorphMobius` sends `{1, -1}` to `MobiusBand.core (1/2)`. -/
theorem circleTwoHomeomorphMobius_antipodalPairCircle :
    circleTwoHomeomorphMobius antipodalPairCircle = MobiusBand.core (1 / 2) := by
  have htor : torusCovering (0, 1 / 2) = ((1 : Circle), -1) := by
    rw [torusCovering_apply, circleCovering_zero, circleCovering_half]
  have hstrip : torusToStrip (0, 1 / 2) = (⟨1 / 2, by norm_num, by norm_num⟩, 1 / 2) :=
    Prod.ext (Subtype.ext (by rw [torusToStrip_fst_val]; norm_num [foldToUnit_eq_self]))
      (by rw [torusToStrip_snd]; norm_num)
  rw [antipodalPairCircle_def, ← htor, circleTwoHomeomorphMobius_torusCovering, hstrip,
    MobiusBand.core_def]
/-- Positive witness: `{1, -1}` maps to a manifold interior point of `MobiusBand`. -/
theorem isInteriorPoint_circleTwoHomeomorphMobius_antipodalPairCircle :
    (𝓡∂ 2).IsInteriorPoint (circleTwoHomeomorphMobius antipodalPairCircle) := by
  rw [circleTwoHomeomorphMobius_antipodalPairCircle]; exact MobiusBand.isInteriorPoint_core (1 / 2)
/-- `circleTwoHomeomorphMobius` sends `{1}` to `MobiusBand.boundaryPoint 0`. -/
theorem circleTwoHomeomorphMobius_singleton_one :
    circleTwoHomeomorphMobius (FiniteSubsets.singleton (by decide : 1 ≤ 2) (1 : Circle)) =
      MobiusBand.boundaryPoint 0 :=
  circleTwoHomeomorphMobius.symm.injective (by
    rw [circleTwoHomeomorphMobius.symm_apply_apply,
      circleTwoHomeomorphMobius_symm_boundaryPoint]; simp)
/-- Negative boundary witness: `{1}` maps to a manifold boundary point of `MobiusBand`. -/
theorem isBoundaryPoint_circleTwoHomeomorphMobius_singleton_one :
    (𝓡∂ 2).IsBoundaryPoint
      (circleTwoHomeomorphMobius (FiniteSubsets.singleton (by decide : 1 ≤ 2) (1 : Circle))) := by
  rw [circleTwoHomeomorphMobius_singleton_one]; exact MobiusBand.isBoundaryPoint_boundaryPoint 0
/-- Negative stratum witness: `{1}` does not belong to `FiniteSubsets.openStratum Circle 2`. -/
theorem singleton_one_notMem_openStratum :
    FiniteSubsets.singleton (by decide : 1 ≤ 2) (1 : Circle) ∉
      FiniteSubsets.openStratum Circle 2 := by
  rw [FiniteSubsets.mem_openStratum_iff, FiniteSubsets.coe_singleton, Set.ncard_singleton]; omega
/-- Bundled non-vacuity, interior/boundary separation, and $S_2$-identification witnesses. -/
private theorem circleTwoHomeomorphMobius_witnesses :
    antipodalPairCircle ∈ FiniteSubsets.openStratum Circle 2 ∧
      (𝓡∂ 2).IsInteriorPoint (circleTwoHomeomorphMobius antipodalPairCircle) ∧
      FiniteSubsets.singleton (by decide : 1 ≤ 2) (1 : Circle) ∉
        FiniteSubsets.openStratum Circle 2 ∧
      (𝓡∂ 2).IsBoundaryPoint
        (circleTwoHomeomorphMobius (FiniteSubsets.singleton (by decide : 1 ≤ 2) (1 : Circle))) ∧
      ((1 : Circle), (-1 : Circle)) ≠ (-1, 1) ∧
      circleProdToFiniteSubsets (1, -1) = circleProdToFiniteSubsets (-1, 1) ∧
      FiniteSubsets.singleton (by decide : 1 ≤ 2) (1 : Circle) ≠
        FiniteSubsets.singleton (by decide : 1 ≤ 2) (-1 : Circle) := by
  have hne : (1 : Circle) ≠ -1 := fun h ↦ by
    have hcoe := congrArg Subtype.val h; norm_num at hcoe
  refine ⟨antipodalPairCircle_mem_openStratum,
    isInteriorPoint_circleTwoHomeomorphMobius_antipodalPairCircle,
    singleton_one_notMem_openStratum, isBoundaryPoint_circleTwoHomeomorphMobius_singleton_one,
    fun h ↦ hne (congrArg Prod.fst h), (circleProdToFiniteSubsets_swap (1, -1)).symm,
    fun h ↦ hne (FiniteSubsets.singleton_injective (by decide : 1 ≤ 2) h)⟩

end PaperLib.LowDimTopology

end
