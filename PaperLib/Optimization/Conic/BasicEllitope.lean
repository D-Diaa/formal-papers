module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Basic.Real.Pointwise
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Basic Ellitopes, Support Functions, and Polar Ellitopic Norms

This module develops foundational convex-geometric tools for ellitopic conic optimization and
semidefinite relaxations under standard Lean axioms:

1. **Coordinate support functions** (`Optimization.dotSupport`): the support function
   $\phi_G(z) = \sup_{g \in G} z^\top g$ of a set $G \subseteq \mathbb{R}^\iota$, with
   monotonicity, positive homogeneity, subadditivity, convexity, Lipschitz continuity, attainment
   on compact sets, and evaluation on the unit hypercube $[0, 1]^\iota$.
2. **Basic ellitopes and polar norms** (`Optimization.BasicEllitope`): centrally symmetric compact
   convex bodies $E = \{x \in \mathbb{R}^n : \exists t \in \mathcal{T},\, \forall k,\,
   x^\top T_k x \le t_k\}$ parameterized by positive semidefinite matrices $T_k \succeq 0$ with
   $\sum_k T_k \succ 0$ and a compact convex monotone set $\mathcal{T} \subseteq \mathbb{R}_+^K$
   with nonempty interior. We establish compactness, convexity, symmetry, zero-in-interior, dual
   quadratic bounds, coercivity of $\phi_{\mathcal{T}}$, the polar norm
   `BasicEllitope.dualNorm`, and canonical realizations (`ellipsoidIntersection`, `euclideanBall`,
   `unitBox`, and `lpBall` for $2 \le p$).

## Main declarations

- **Coordinate support functions (`Optimization`)**: `Optimization.dotSupport`,
  `Optimization.dotSupport_def`, `Optimization.bddAbove_image_dotProduct_of_isCompact`,
  `Optimization.le_dotSupport`, `Optimization.le_dotSupport_of_isCompact`,
  `Optimization.dotSupport_le`, `Optimization.dotSupport_le_iff`,
  `Optimization.dotSupport_le_iff_of_isCompact`, `Optimization.dotSupport_zero_right`,
  `Optimization.dotSupport_nonneg_of_zero_mem`, `Optimization.dotSupport_smul_nonneg`,
  `Optimization.dotSupport_add_le`, `Optimization.convexOn_dotSupport`,
  `Optimization.exists_lipschitzWith_dotSupport`, `Optimization.continuous_dotSupport`,
  `Optimization.dotSupport_mono_of_nonneg`, `Optimization.exists_eq_dotSupport`,
  `Optimization.dotSupport_Icc_zero_one`.
- **Basic ellitopes and polar norms (`Optimization`)**: `Optimization.BasicEllitope`,
  `Optimization.BasicEllitope.carrier`, `Optimization.BasicEllitope.carrier_def`,
  `Optimization.BasicEllitope.mem_carrier_iff`, `Optimization.BasicEllitope.tSet_nonempty`,
  `Optimization.BasicEllitope.zero_mem_tSet`, `Optimization.BasicEllitope.exists_pos_mem_tSet`,
  `Optimization.BasicEllitope.zero_mem_carrier`, `Optimization.BasicEllitope.carrier_nonempty`,
  `Optimization.BasicEllitope.neg_mem_carrier`, `Optimization.BasicEllitope.convex_carrier`,
  `Optimization.BasicEllitope.isClosed_carrier`, `Optimization.BasicEllitope.isBounded_carrier`,
  `Optimization.BasicEllitope.isCompact_carrier`,
  `Optimization.BasicEllitope.zero_mem_interior_carrier`,
  `Optimization.BasicEllitope.interior_carrier_nonempty`,
  `Optimization.BasicEllitope.quad_sum_le_dotSupport`,
  `Optimization.BasicEllitope.sum_smul_posSemidef`,
  `Optimization.BasicEllitope.sum_smul_posDef_of_pos`,
  `Optimization.BasicEllitope.dotSupport_tSet_nonneg`,
  `Optimization.BasicEllitope.exists_pos_mul_sum_le_dotSupport_tSet`,
  `Optimization.BasicEllitope.dualNorm`, `Optimization.BasicEllitope.dualNorm_def`,
  `Optimization.BasicEllitope.dualNorm_nonneg`, `Optimization.BasicEllitope.dualNorm_zero`,
  `Optimization.BasicEllitope.dualNorm_neg`, `Optimization.BasicEllitope.dualNorm_smul`,
  `Optimization.BasicEllitope.dualNorm_add_le`, `Optimization.BasicEllitope.dualNorm_eq_zero_iff`,
  `Optimization.BasicEllitope.dotProduct_le_dualNorm`,
  `Optimization.BasicEllitope.exists_mem_carrier_dotProduct_eq_dualNorm`,
  `Optimization.BasicEllitope.dualNorm_le_iff`, `Optimization.BasicEllitope.continuous_dualNorm`,
  `Optimization.BasicEllitope.measurable_dualNorm`,
  `Optimization.BasicEllitope.ellipsoidIntersection`,
  `Optimization.BasicEllitope.ellipsoidIntersection_T`,
  `Optimization.BasicEllitope.ellipsoidIntersection_tSet`,
  `Optimization.BasicEllitope.mem_carrier_ellipsoidIntersection_iff`,
  `Optimization.BasicEllitope.euclideanBall`, `Optimization.BasicEllitope.euclideanBall_T`,
  `Optimization.BasicEllitope.euclideanBall_tSet`,
  `Optimization.BasicEllitope.mem_carrier_euclideanBall_iff`,
  `Optimization.BasicEllitope.dualNorm_euclideanBall`, `Optimization.BasicEllitope.unitBox`,
  `Optimization.BasicEllitope.unitBox_T`, `Optimization.BasicEllitope.unitBox_tSet`,
  `Optimization.BasicEllitope.mem_carrier_unitBox_iff`,
  `Optimization.BasicEllitope.dualNorm_unitBox`, `Optimization.BasicEllitope.lpBall`,
  `Optimization.BasicEllitope.lpBall_T`, `Optimization.BasicEllitope.lpBall_tSet`,
  `Optimization.BasicEllitope.mem_carrier_lpBall_iff`.
-/

public section

open Set Metric
open scoped Matrix Pointwise

namespace Optimization

/-! ### 1. Support Function on Finite-Dimensional Coordinate Spaces -/

section DotSupport

variable {ι : Type*} [Fintype ι]

/-- The support function $\phi_G(z) = \sup_{g \in G} z^\top g$ of a set `G ⊆ (ι → ℝ)` evaluated
at `z : ι → ℝ`. -/
noncomputable def dotSupport (G : Set (ι → ℝ)) (z : ι → ℝ) : ℝ :=
  sSup ((fun g ↦ z ⬝ᵥ g) '' G)

/-- Definitional unfolding of `Optimization.dotSupport`. -/
theorem dotSupport_def (G : Set (ι → ℝ)) (z : ι → ℝ) :
    dotSupport G z = sSup ((fun g ↦ z ⬝ᵥ g) '' G) := by rfl

private lemma continuous_dotProduct_left (z : ι → ℝ) :
    Continuous (fun g : ι → ℝ ↦ z ⬝ᵥ g) := by
  change Continuous (fun g : ι → ℝ ↦ ∑ i : ι, z i * g i)
  fun_prop

/-- If `G` is compact, then the image of `G` under `g ↦ z ⬝ᵥ g` is bounded above. -/
theorem bddAbove_image_dotProduct_of_isCompact {G : Set (ι → ℝ)} (hG : IsCompact G)
    (z : ι → ℝ) : BddAbove ((fun g ↦ z ⬝ᵥ g) '' G) :=
  (hG.image (continuous_dotProduct_left z)).bddAbove

/-- Any element `g ∈ G` satisfies `z ⬝ᵥ g ≤ dotSupport G z` when the linear image is bounded
above. -/
theorem le_dotSupport {G : Set (ι → ℝ)} {z g : ι → ℝ} (hg : g ∈ G)
    (hbdd : BddAbove ((fun g ↦ z ⬝ᵥ g) '' G)) : z ⬝ᵥ g ≤ dotSupport G z :=
  le_csSup hbdd ⟨g, hg, rfl⟩

/-- Any element `g ∈ G` of a compact set `G` satisfies `z ⬝ᵥ g ≤ dotSupport G z`. -/
theorem le_dotSupport_of_isCompact {G : Set (ι → ℝ)} {z g : ι → ℝ} (hG : IsCompact G)
    (hg : g ∈ G) : z ⬝ᵥ g ≤ dotSupport G z :=
  le_dotSupport hg (bddAbove_image_dotProduct_of_isCompact hG z)

/-- Upper bound for `dotSupport G z` on a nonempty set `G`. -/
theorem dotSupport_le {G : Set (ι → ℝ)} {z : ι → ℝ} {c : ℝ} (hG : G.Nonempty)
    (h : ∀ g ∈ G, z ⬝ᵥ g ≤ c) : dotSupport G z ≤ c :=
  csSup_le (hG.image _) fun _ ⟨g, hg, heq⟩ ↦ heq ▸ h g hg

/-- Characterization of upper bounds on `dotSupport G z` when `G` is nonempty and the linear image
is bounded above. -/
theorem dotSupport_le_iff {G : Set (ι → ℝ)} {z : ι → ℝ} {c : ℝ} (hG : G.Nonempty)
    (hbdd : BddAbove ((fun g ↦ z ⬝ᵥ g) '' G)) :
    dotSupport G z ≤ c ↔ ∀ g ∈ G, z ⬝ᵥ g ≤ c :=
  ⟨fun h _ hg ↦ (le_dotSupport hg hbdd).trans h, dotSupport_le hG⟩

/-- Characterization of upper bounds on `dotSupport G z` for a compact nonempty set `G`. -/
theorem dotSupport_le_iff_of_isCompact {G : Set (ι → ℝ)} {z : ι → ℝ} {c : ℝ}
    (hG : IsCompact G) (hne : G.Nonempty) :
    dotSupport G z ≤ c ↔ ∀ g ∈ G, z ⬝ᵥ g ≤ c :=
  dotSupport_le_iff hne (bddAbove_image_dotProduct_of_isCompact hG z)

/-- The support function of any nonempty set vanishes at `0`. -/
theorem dotSupport_zero_right {G : Set (ι → ℝ)} (hG : G.Nonempty) : dotSupport G 0 = 0 := by
  have himg : ((fun g : ι → ℝ ↦ (0 : ι → ℝ) ⬝ᵥ g) '' G) = {0} := by
    ext r
    simp only [zero_dotProduct, mem_image, mem_singleton_iff]
    exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ hG.imp fun _ hg ↦ ⟨hg, hr.symm⟩⟩
  rw [dotSupport_def, himg, csSup_singleton]

/-- If `0 ∈ G` and the linear image is bounded above, then `dotSupport G z ≥ 0`. -/
theorem dotSupport_nonneg_of_zero_mem {G : Set (ι → ℝ)} {z : ι → ℝ} (h0 : (0 : ι → ℝ) ∈ G)
    (hbdd : BddAbove ((fun g ↦ z ⬝ᵥ g) '' G)) : 0 ≤ dotSupport G z := by
  simpa only [dotProduct_zero] using le_dotSupport h0 hbdd

/-- Positive homogeneity of the support function: `dotSupport G (c • z) = c * dotSupport G z`
for `0 ≤ c`. -/
theorem dotSupport_smul_nonneg (G : Set (ι → ℝ)) (z : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    dotSupport G (c • z) = c * dotSupport G z := by
  have himg : ((fun g : ι → ℝ ↦ (c • z) ⬝ᵥ g) '' G) = c • ((fun g : ι → ℝ ↦ z ⬝ᵥ g) '' G) := by
    ext r; simp only [mem_image, mem_smul_set, smul_eq_mul, smul_dotProduct]
    exact ⟨fun ⟨g, hg, hr⟩ ↦ ⟨z ⬝ᵥ g, ⟨g, hg, rfl⟩, hr⟩,
      fun ⟨_, ⟨g, hg, h1⟩, h2⟩ ↦ ⟨g, hg, h1.symm ▸ h2⟩⟩
  rw [dotSupport_def, dotSupport_def, himg, Real.sSup_smul_of_nonneg hc, smul_eq_mul]

/-- Subadditivity of the support function on a nonempty set with bounded linear images. -/
theorem dotSupport_add_le {G : Set (ι → ℝ)} {z₁ z₂ : ι → ℝ} (hG : G.Nonempty)
    (h1 : BddAbove ((fun g ↦ z₁ ⬝ᵥ g) '' G)) (h2 : BddAbove ((fun g ↦ z₂ ⬝ᵥ g) '' G)) :
    dotSupport G (z₁ + z₂) ≤ dotSupport G z₁ + dotSupport G z₂ := by
  refine dotSupport_le hG fun g hg ↦ ?_
  rw [add_dotProduct]; exact add_le_add (le_dotSupport hg h1) (le_dotSupport hg h2)

/-- The support function of a compact nonempty set is convex on all of `ι → ℝ`. -/
theorem convexOn_dotSupport {G : Set (ι → ℝ)} (hG : IsCompact G) (hne : G.Nonempty) :
    ConvexOn ℝ Set.univ (dotSupport G) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb _ ↦ ?_⟩
  have hle := dotSupport_add_le hne
    (bddAbove_image_dotProduct_of_isCompact hG (a • z₁))
    (bddAbove_image_dotProduct_of_isCompact hG (b • z₂))
  simpa only [dotSupport_smul_nonneg G z₁ ha, dotSupport_smul_nonneg G z₂ hb, smul_eq_mul] using
    hle

/-- The support function of a compact nonempty set is globally Lipschitz. -/
theorem exists_lipschitzWith_dotSupport {G : Set (ι → ℝ)} (hG : IsCompact G)
    (hne : G.Nonempty) : ∃ K : NNReal, LipschitzWith K (dotSupport G) := by
  obtain ⟨R, hR⟩ := hG.isBounded.exists_norm_le
  let C : ℝ := (Fintype.card ι : ℝ) * max R 0
  have hC : 0 ≤ C := by positivity
  have hdiff : ∀ z₁ z₂ : ι → ℝ, dotSupport G z₁ - dotSupport G z₂ ≤ C * ‖z₁ - z₂‖ := by
    intro z₁ z₂; rw [sub_le_iff_le_add']
    refine dotSupport_le hne fun g hg ↦ ?_
    have hsplit : z₁ ⬝ᵥ g = z₂ ⬝ᵥ g + (z₁ - z₂) ⬝ᵥ g := by rw [sub_dotProduct]; ring
    rw [hsplit]; refine add_le_add (le_dotSupport_of_isCompact hG hg) ?_
    calc (z₁ - z₂) ⬝ᵥ g = ∑ i : ι, (z₁ - z₂) i * g i := rfl
      _ ≤ ∑ i : ι, |(z₁ - z₂) i| * |g i| :=
            Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ ∑ _i : ι, ‖z₁ - z₂‖ * max R 0 := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul ?_ ?_ (abs_nonneg _) (norm_nonneg _)
            · simpa only [Real.norm_eq_abs] using norm_le_pi_norm (z₁ - z₂) i
            · have hg_i : |g i| ≤ ‖g‖ := by
                simpa only [Real.norm_eq_abs] using norm_le_pi_norm g i
              exact (hg_i.trans (hR g hg)).trans (le_max_left R 0)
      _ = C * ‖z₁ - z₂‖ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  let K : NNReal := ⟨C, hC⟩
  refine ⟨K, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm, abs_le, show (K : ℝ) = C from rfl]
  refine ⟨?_, hdiff z₁ z₂⟩
  have h21 := hdiff z₂ z₁; rw [norm_sub_rev] at h21; linarith

/-- The support function of a compact nonempty set is continuous. -/
theorem continuous_dotSupport {G : Set (ι → ℝ)} (hG : IsCompact G) (hne : G.Nonempty) :
    Continuous (dotSupport G) := by
  obtain ⟨_, hlip⟩ := exists_lipschitzWith_dotSupport hG hne
  exact hlip.continuous

/-- Monotonicity of `dotSupport G` when `G` is compact, nonempty, and contained in the nonnegative
orthant. -/
theorem dotSupport_mono_of_nonneg {G : Set (ι → ℝ)} (hG : IsCompact G) (hne : G.Nonempty)
    (hnn : G ⊆ {g | ∀ i, 0 ≤ g i}) {z₁ z₂ : ι → ℝ} (hz : z₁ ≤ z₂) :
    dotSupport G z₁ ≤ dotSupport G z₂ := by
  refine dotSupport_le hne fun g hg ↦ ?_
  calc z₁ ⬝ᵥ g = ∑ i, z₁ i * g i := rfl
    _ ≤ ∑ i, z₂ i * g i :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hz i) (hnn hg i)
    _ ≤ dotSupport G z₂ := le_dotSupport_of_isCompact hG hg

/-- The support function of a compact nonempty set is attained at a point of `G`. -/
theorem exists_eq_dotSupport {G : Set (ι → ℝ)} (hG : IsCompact G) (hne : G.Nonempty)
    (z : ι → ℝ) : ∃ g ∈ G, z ⬝ᵥ g = dotSupport G z := by
  obtain ⟨g, hg, hmax⟩ := hG.exists_isMaxOn hne (continuous_dotProduct_left z).continuousOn
  exact ⟨g, hg, le_antisymm (le_dotSupport_of_isCompact hG hg)
    (dotSupport_le hne fun _ hg' ↦ hmax hg')⟩

/-- On the unit hypercube `[0, 1]^ι`, the support function of a nonnegative vector `z` equals
`∑ i, z i`. -/
theorem dotSupport_Icc_zero_one {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i) :
    dotSupport {g : ι → ℝ | ∀ i, g i ∈ Set.Icc (0 : ℝ) 1} z = ∑ i, z i := by
  let G : Set (ι → ℝ) := {g : ι → ℝ | ∀ i, g i ∈ Set.Icc (0 : ℝ) 1}
  have h1 : (fun _ : ι ↦ (1 : ℝ)) ∈ G := fun _ ↦ ⟨zero_le_one, le_rfl⟩
  have hle : ∀ g ∈ G, z ⬝ᵥ g ≤ ∑ i, z i := fun g hg ↦ by
    calc z ⬝ᵥ g = ∑ i, z i * g i := rfl
      _ ≤ ∑ i, z i * 1 := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hg i).2 (hz i)
      _ = ∑ i, z i := by simp only [mul_one]
  refine le_antisymm (dotSupport_le ⟨_, h1⟩ hle) ?_
  have hbdd : BddAbove ((fun g ↦ z ⬝ᵥ g) '' G) :=
    ⟨∑ i, z i, fun _ ⟨g, hg, hr⟩ ↦ hr ▸ hle g hg⟩
  simpa only [dotProduct, mul_one] using le_dotSupport h1 hbdd

end DotSupport

/-! ### 2. Basic Ellitopes and Polar Ellitopic Norms -/

/-- A basic ellitope in `n → ℝ` parameterized by a finite family `T : K → Matrix n n ℝ` of
positive semidefinite matrices with positive definite sum `∑ k, T k` and a compact convex
monotone parameter set `tSet ⊆ (K → ℝ)` in the nonnegative orthant with nonempty interior. -/
@[ext] structure BasicEllitope (n K : Type*) [Fintype n] [Fintype K] where
  /-- Positive semidefinite quadratic-form matrices defining the ellitope. -/
  T : K → Matrix n n ℝ
  /-- Each quadratic-form matrix `T k` is positive semidefinite. -/
  posSemidef : ∀ k, (T k).PosSemidef
  /-- The sum `∑ k, T k` is positive definite, ensuring boundedness of the ellitope. -/
  sum_posDef : (∑ k, T k).PosDef
  /-- The parameter set `tSet ⊆ (K → ℝ)` constraining the quadratic forms. -/
  tSet : Set (K → ℝ)
  /-- Every parameter vector `t ∈ tSet` is coordinatewise nonnegative. -/
  tSet_nonneg : ∀ t ∈ tSet, ∀ k, 0 ≤ t k
  /-- The parameter set `tSet` is convex. -/
  tSet_convex : Convex ℝ tSet
  /-- The parameter set `tSet` is compact. -/
  tSet_compact : IsCompact tSet
  /-- Downward monotonicity of `tSet` in the nonnegative orthant. -/
  tSet_monotone : ∀ t t', (∀ k, 0 ≤ t k) → (∀ k, t k ≤ t' k) → t' ∈ tSet → t ∈ tSet
  /-- The parameter set `tSet` has nonempty interior. -/
  tSet_interior_nonempty : (interior tSet).Nonempty

namespace BasicEllitope

section Core

variable {n K : Type*} [Fintype n] [Fintype K]

/-- The carrier set `{x : n → ℝ | ∃ t ∈ E.tSet, ∀ k, x ⬝ᵥ E.T k *ᵥ x ≤ t k}` of a basic
ellitope `E`. -/
def carrier (E : BasicEllitope n K) : Set (n → ℝ) :=
  {x | ∃ t ∈ E.tSet, ∀ k, x ⬝ᵥ E.T k *ᵥ x ≤ t k}

/-- Definitional unfolding of `BasicEllitope.carrier`. -/
theorem carrier_def (E : BasicEllitope n K) :
    E.carrier = {x | ∃ t ∈ E.tSet, ∀ k, x ⬝ᵥ E.T k *ᵥ x ≤ t k} := by rfl

/-- Membership characterization for `BasicEllitope.carrier`. -/
theorem mem_carrier_iff (E : BasicEllitope n K) (x : n → ℝ) :
    x ∈ E.carrier ↔ ∃ t ∈ E.tSet, ∀ k, x ⬝ᵥ E.T k *ᵥ x ≤ t k := Iff.rfl

/-- The parameter set `E.tSet` of a basic ellitope is nonempty. -/
theorem tSet_nonempty (E : BasicEllitope n K) : E.tSet.Nonempty :=
  E.tSet_interior_nonempty.mono interior_subset

/-- The zero parameter vector `0` belongs to `E.tSet`. -/
theorem zero_mem_tSet (E : BasicEllitope n K) : (0 : K → ℝ) ∈ E.tSet := by
  obtain ⟨t', ht'⟩ := E.tSet_nonempty
  exact E.tSet_monotone 0 t' (fun _ ↦ le_rfl) (E.tSet_nonneg t' ht') ht'

/-- Every basic ellitope parameter set contains a positive constant vector `fun _ ↦ r`. -/
theorem exists_pos_mem_tSet (E : BasicEllitope n K) :
    ∃ r > 0, (fun _ : K ↦ r) ∈ E.tSet := by
  obtain ⟨t₀, ht₀⟩ := E.tSet_interior_nonempty
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ht₀)
  let t₁ : K → ℝ := fun k ↦ t₀ k + ε / 2
  have ht₁_ball : t₁ ∈ Metric.ball t₀ ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro k
    rw [Real.dist_eq, show t₁ k - t₀ k = ε / 2 by simp only [t₁]; ring, abs_of_pos (half_pos hε)]
    linarith
  have ht₀_nn : ∀ k, 0 ≤ t₀ k := E.tSet_nonneg t₀ (interior_subset ht₀)
  refine ⟨ε / 2, half_pos hε,
    E.tSet_monotone (fun _ ↦ ε / 2) t₁ (fun _ ↦ (half_pos hε).le) ?_ (hball ht₁_ball)⟩
  intro k; dsimp only [t₁]; linarith [ht₀_nn k]

/-- The origin `0` belongs to the carrier of every basic ellitope. -/
theorem zero_mem_carrier (E : BasicEllitope n K) : (0 : n → ℝ) ∈ E.carrier :=
  ⟨0, E.zero_mem_tSet, fun k ↦ by simp⟩

/-- The carrier of every basic ellitope is nonempty. -/
theorem carrier_nonempty (E : BasicEllitope n K) : E.carrier.Nonempty :=
  ⟨0, E.zero_mem_carrier⟩

/-- Basic ellitopes are centrally symmetric: `x ∈ E.carrier → -x ∈ E.carrier`. -/
theorem neg_mem_carrier (E : BasicEllitope n K) {x : n → ℝ} (hx : x ∈ E.carrier) :
    -x ∈ E.carrier := by
  obtain ⟨t, ht, hle⟩ := hx
  exact ⟨t, ht, fun k ↦ by
    simpa only [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg] using hle k⟩

private lemma quad_convex_comb_le {A : Matrix n n ℝ} (hA : A.PosSemidef) (x y : n → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a • x + b • y) ⬝ᵥ A *ᵥ (a • x + b • y) ≤ a * (x ⬝ᵥ A *ᵥ x) + b * (y ⬝ᵥ A *ᵥ y) := by
  have hsymm : y ⬝ᵥ A *ᵥ x = x ⬝ᵥ A *ᵥ y := by
    have hT : Aᵀ = A := by simpa [Matrix.IsHermitian] using hA.isHermitian
    calc y ⬝ᵥ A *ᵥ x = y ᵥ* A ⬝ᵥ x := Matrix.dotProduct_mulVec y A x
      _ = Aᵀ *ᵥ y ⬝ᵥ x := by rw [Matrix.mulVec_transpose]
      _ = A *ᵥ y ⬝ᵥ x := by rw [hT]
      _ = x ⬝ᵥ A *ᵥ y := dotProduct_comm _ _
  have hdiff_nn : 0 ≤ (x - y) ⬝ᵥ A *ᵥ (x - y) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (x - y)
  have hexp1 : (a • x + b • y) ⬝ᵥ A *ᵥ (a • x + b • y) =
      a ^ 2 * (x ⬝ᵥ A *ᵥ x) + 2 * a * b * (x ⬝ᵥ A *ᵥ y) + b ^ 2 * (y ⬝ᵥ A *ᵥ y) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hsymm]; ring
  have hexp2 : (x - y) ⬝ᵥ A *ᵥ (x - y) =
      x ⬝ᵥ A *ᵥ x - 2 * (x ⬝ᵥ A *ᵥ y) + y ⬝ᵥ A *ᵥ y := by
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hsymm]; ring
  have hid : a * (x ⬝ᵥ A *ᵥ x) + b * (y ⬝ᵥ A *ᵥ y) -
      (a • x + b • y) ⬝ᵥ A *ᵥ (a • x + b • y) = a * b * ((x - y) ⬝ᵥ A *ᵥ (x - y)) := by
    rw [hexp1, hexp2]; have ha' : a = 1 - b := by linarith
    subst ha'; ring
  linarith [mul_nonneg (mul_nonneg ha hb) hdiff_nn]

/-- The carrier of every basic ellitope is convex. -/
theorem convex_carrier (E : BasicEllitope n K) : Convex ℝ E.carrier := by
  intro x hx y hy a b ha hb hab
  obtain ⟨tx, htx, hle_x⟩ := hx
  obtain ⟨ty, hty, hle_y⟩ := hy
  refine ⟨a • tx + b • ty, E.tSet_convex htx hty ha hb hab, fun k ↦ ?_⟩
  calc (a • x + b • y) ⬝ᵥ E.T k *ᵥ (a • x + b • y)
      ≤ a * (x ⬝ᵥ E.T k *ᵥ x) + b * (y ⬝ᵥ E.T k *ᵥ y) :=
        quad_convex_comb_le (E.posSemidef k) x y ha hb hab
    _ ≤ a * tx k + b * ty k :=
        add_le_add (mul_le_mul_of_nonneg_left (hle_x k) ha)
          (mul_le_mul_of_nonneg_left (hle_y k) hb)
    _ = (a • tx + b • ty) k := rfl

private lemma continuous_quadForm (A : Matrix n n ℝ) :
    Continuous (fun x : n → ℝ ↦ x ⬝ᵥ A *ᵥ x) := by
  change Continuous (fun x : n → ℝ ↦ ∑ i : n, x i * ∑ j : n, A i j * x j)
  fun_prop

/-- The carrier of every basic ellitope is closed. -/
theorem isClosed_carrier (E : BasicEllitope n K) : IsClosed E.carrier := by
  let _ : CompactSpace E.tSet := isCompact_iff_compactSpace.mp E.tSet_compact
  let S : Set ((n → ℝ) × E.tSet) := ⋂ k : K, {p | p.1 ⬝ᵥ E.T k *ᵥ p.1 ≤ p.2.1 k}
  have hS : IsClosed S := isClosed_iInter fun k ↦
    isClosed_le ((continuous_quadForm (E.T k)).comp continuous_fst)
      ((continuous_apply k).comp (continuous_subtype_val.comp continuous_snd))
  have himg : Prod.fst '' S = E.carrier := by
    ext x
    simp only [S, mem_image, mem_iInter, Set.mem_ofPred_eq, Prod.exists, Subtype.exists,
      mem_carrier_iff]
    exact ⟨fun ⟨_, t, ht, hle, hEq⟩ ↦ hEq ▸ ⟨t, ht, hle⟩,
      fun ⟨t, ht, hle⟩ ↦ ⟨x, t, ht, hle, rfl⟩⟩
  rw [← himg]
  exact isClosedMap_fst_of_compactSpace S hS

private lemma exists_pos_quad_lower_bound {A : Matrix n n ℝ} (hA : A.PosDef) :
    ∃ c > 0, ∀ x : n → ℝ, c * ‖x‖ ^ 2 ≤ x ⬝ᵥ A *ᵥ x := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨1, zero_lt_one, fun x ↦ by simp [Subsingleton.elim x 0]⟩
  · have hsphere_ne : (Metric.sphere (0 : n → ℝ) 1).Nonempty := by
      refine ⟨fun _ ↦ 1, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, Pi.norm_def]
      have hsup : (Finset.univ.sup fun _ : n ↦ (1 : NNReal)) = 1 :=
        Finset.sup_const Finset.univ_nonempty (1 : NNReal)
      simp [hsup]
    obtain ⟨y₀, hy₀, hmin⟩ := (isCompact_sphere (0 : n → ℝ) 1).exists_isMinOn hsphere_ne
      (continuous_quadForm A).continuousOn
    have hc : 0 < y₀ ⬝ᵥ A *ᵥ y₀ := by
      simpa only [star_trivial] using
        hA.dotProduct_mulVec_pos (ne_zero_of_mem_sphere one_ne_zero ⟨y₀, hy₀⟩)
    refine ⟨y₀ ⬝ᵥ A *ᵥ y₀, hc, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hy_mem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : n → ℝ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
      have hle : y₀ ⬝ᵥ A *ᵥ y₀ ≤ (‖x‖ ^ 2)⁻¹ * (x ⬝ᵥ A *ᵥ x) := by
        have h : y₀ ⬝ᵥ A *ᵥ y₀ ≤ (‖x‖⁻¹ • x) ⬝ᵥ A *ᵥ (‖x‖⁻¹ • x) := hmin hy_mem
        have hscale : (‖x‖⁻¹ • x) ⬝ᵥ A *ᵥ (‖x‖⁻¹ • x) = (‖x‖ ^ 2)⁻¹ * (x ⬝ᵥ A *ᵥ x) := by
          simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
          field_simp
        rwa [hscale] at h
      have hsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hnx
      calc (y₀ ⬝ᵥ A *ᵥ y₀) * ‖x‖ ^ 2
          ≤ ((‖x‖ ^ 2)⁻¹ * (x ⬝ᵥ A *ᵥ x)) * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hle hsq.le
        _ = x ⬝ᵥ A *ᵥ x := by field_simp

/-- The carrier of every basic ellitope is bounded. -/
theorem isBounded_carrier (E : BasicEllitope n K) : Bornology.IsBounded E.carrier := by
  obtain ⟨c, hc, hlow⟩ := exists_pos_quad_lower_bound E.sum_posDef
  obtain ⟨R, hR⟩ := E.tSet_compact.isBounded.exists_norm_le
  let M : ℝ := (Fintype.card K : ℝ) * max R 0
  have hM : 0 ≤ M := by positivity
  rw [Metric.isBounded_iff_subset_closedBall (0 : n → ℝ)]
  refine ⟨√(M / c), fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨t, ht, hle⟩ := hx
  have hsum_le : x ⬝ᵥ (∑ k, E.T k) *ᵥ x ≤ M := by
    calc x ⬝ᵥ (∑ k, E.T k) *ᵥ x
        = ∑ k, x ⬝ᵥ E.T k *ᵥ x := by simp only [Matrix.sum_mulVec, dotProduct_sum]
      _ ≤ ∑ k, t k := Finset.sum_le_sum fun k _ ↦ hle k
      _ ≤ ∑ _k : K, max R 0 := Finset.sum_le_sum fun k _ ↦
          ((le_abs_self (t k)).trans_eq (Real.norm_eq_abs _).symm).trans
            ((norm_le_pi_norm t k).trans ((hR t ht).trans (le_max_left R 0)))
      _ = M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq : ‖x‖ ^ 2 ≤ M / c := by rw [le_div_iff₀ hc]; linarith [hlow x, hsum_le]
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rwa [Real.sq_sqrt (div_nonneg hM hc.le)]

/-- The carrier of every basic ellitope is compact. -/
theorem isCompact_carrier (E : BasicEllitope n K) : IsCompact E.carrier :=
  Metric.isCompact_of_isClosed_isBounded E.isClosed_carrier E.isBounded_carrier

/-- The origin `0` lies in the interior of every basic ellitope. -/
theorem zero_mem_interior_carrier (E : BasicEllitope n K) :
    (0 : n → ℝ) ∈ interior E.carrier := by
  obtain ⟨r, hr, hr_mem⟩ := E.exists_pos_mem_tSet
  let U : Set (n → ℝ) := ⋂ k : K, {x | x ⬝ᵥ E.T k *ᵥ x < r}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun k ↦
    isOpen_lt (continuous_quadForm (E.T k)) continuous_const
  exact mem_interior.mpr ⟨U, fun _ hx ↦ ⟨fun _ ↦ r, hr_mem, fun k ↦ (mem_iInter.mp hx k).le⟩,
    hU_open, mem_iInter.mpr fun k ↦ by simpa using hr⟩

/-- Every basic ellitope has nonempty interior. -/
theorem interior_carrier_nonempty (E : BasicEllitope n K) : (interior E.carrier).Nonempty :=
  ⟨0, E.zero_mem_interior_carrier⟩

/-- Dual quadratic bound on a basic ellitope: for every `x ∈ E.carrier` and nonnegative multiplier
vector `μ : K → ℝ`, `x ⬝ᵥ (∑ k, μ k • E.T k) *ᵥ x ≤ dotSupport E.tSet μ`. -/
theorem quad_sum_le_dotSupport (E : BasicEllitope n K) {x : n → ℝ} (hx : x ∈ E.carrier)
    {μ : K → ℝ} (hμ : ∀ k, 0 ≤ μ k) :
    x ⬝ᵥ (∑ k, μ k • E.T k) *ᵥ x ≤ dotSupport E.tSet μ := by
  obtain ⟨t, ht, hle⟩ := hx
  calc x ⬝ᵥ (∑ k, μ k • E.T k) *ᵥ x
      = ∑ k, μ k * (x ⬝ᵥ E.T k *ᵥ x) := by
        simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
          smul_eq_mul]
    _ ≤ ∑ k, μ k * t k := Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hle k) (hμ k)
    _ = μ ⬝ᵥ t := rfl
    _ ≤ dotSupport E.tSet μ := le_dotSupport_of_isCompact E.tSet_compact ht

/-- Any nonnegative linear combination `∑ k, μ k • E.T k` is positive semidefinite. -/
theorem sum_smul_posSemidef (E : BasicEllitope n K) {μ : K → ℝ} (hμ : ∀ k, 0 ≤ μ k) :
    (∑ k, μ k • E.T k).PosSemidef :=
  Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero
    fun k _ ↦ (E.posSemidef k).smul (hμ k)

/-- Any strictly positive linear combination `∑ k, μ k • E.T k` is positive definite. -/
theorem sum_smul_posDef_of_pos (E : BasicEllitope n K) {μ : K → ℝ} (hμ : ∀ k, 0 < μ k) :
    (∑ k, μ k • E.T k).PosDef := by
  rcases isEmpty_or_nonempty K with hK | hK
  · simpa only [Finset.univ_eq_empty, Finset.sum_empty] using E.sum_posDef
  · let m : ℝ := Finset.univ.inf' Finset.univ_nonempty μ
    have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hμ k
    have hdecomp : ∑ k, μ k • E.T k = m • (∑ k, E.T k) + ∑ k, (μ k - m) • E.T k := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← add_smul, add_sub_cancel]
    rw [hdecomp]
    exact (E.sum_posDef.smul hm_pos).add_posSemidef
      (E.sum_smul_posSemidef fun k ↦ sub_nonneg.mpr (Finset.inf'_le μ (Finset.mem_univ k)))

/-- The support function of `E.tSet` is nonnegative everywhere. -/
theorem dotSupport_tSet_nonneg (E : BasicEllitope n K) (μ : K → ℝ) :
    0 ≤ dotSupport E.tSet μ :=
  dotSupport_nonneg_of_zero_mem E.zero_mem_tSet
    (bddAbove_image_dotProduct_of_isCompact E.tSet_compact μ)

/-- Coercivity of `dotSupport E.tSet`: there exists `r > 0` such that
`r * ∑ k, μ k ≤ dotSupport E.tSet μ` for every `μ : K → ℝ` (in particular yielding $\ell_1$
coercivity on the nonnegative orthant). -/
theorem exists_pos_mul_sum_le_dotSupport_tSet (E : BasicEllitope n K) :
    ∃ r > 0, ∀ μ : K → ℝ, r * ∑ k, μ k ≤ dotSupport E.tSet μ := by
  obtain ⟨r, hr, hr_mem⟩ := E.exists_pos_mem_tSet
  refine ⟨r, hr, fun μ ↦ ?_⟩
  have hdot : μ ⬝ᵥ (fun _ : K ↦ r) = r * ∑ k, μ k := by
    rw [dotProduct, ← Finset.sum_mul, mul_comm]
  exact hdot ▸ le_dotSupport_of_isCompact E.tSet_compact hr_mem

end Core

/-! ### 3. Polar / Dual Ellitopic Norm -/

section DualNorm

variable {ν L : Type*} [Fintype ν] [Fintype L]

/-- The dual (polar) norm `w ↦ sup_{x ∈ Bstar.carrier} w ⬝ᵥ x` induced by a basic ellitope
`Bstar`. -/
noncomputable def dualNorm (Bstar : BasicEllitope ν L) (w : ν → ℝ) : ℝ :=
  dotSupport Bstar.carrier w

/-- Definitional unfolding of `BasicEllitope.dualNorm`. -/
theorem dualNorm_def (Bstar : BasicEllitope ν L) (w : ν → ℝ) :
    Bstar.dualNorm w = dotSupport Bstar.carrier w := by rfl

/-- The dual ellitopic norm is nonnegative. -/
theorem dualNorm_nonneg (Bstar : BasicEllitope ν L) (w : ν → ℝ) : 0 ≤ Bstar.dualNorm w :=
  dotSupport_nonneg_of_zero_mem Bstar.zero_mem_carrier
    (bddAbove_image_dotProduct_of_isCompact Bstar.isCompact_carrier w)

/-- The dual ellitopic norm of `0` is `0`. -/
@[simp, grind =]
theorem dualNorm_zero (Bstar : BasicEllitope ν L) : Bstar.dualNorm 0 = 0 :=
  dotSupport_zero_right Bstar.carrier_nonempty

/-- The dual ellitopic norm is even: `Bstar.dualNorm (-w) = Bstar.dualNorm w`. -/
@[simp, grind =]
theorem dualNorm_neg (Bstar : BasicEllitope ν L) (w : ν → ℝ) :
    Bstar.dualNorm (-w) = Bstar.dualNorm w := by
  have himg : ((fun x : ν → ℝ ↦ (-w) ⬝ᵥ x) '' Bstar.carrier) =
      ((fun x : ν → ℝ ↦ w ⬝ᵥ x) '' Bstar.carrier) := by
    ext r
    simp only [mem_image, neg_dotProduct]
    exact ⟨fun ⟨x, hx, hr⟩ ↦ ⟨-x, Bstar.neg_mem_carrier hx, by rwa [dotProduct_neg]⟩,
      fun ⟨x, hx, hr⟩ ↦ ⟨-x, Bstar.neg_mem_carrier hx, by rwa [dotProduct_neg, neg_neg]⟩⟩
  rw [dualNorm_def, dualNorm_def, dotSupport_def, dotSupport_def, himg]

/-- Absolute homogeneity of the dual ellitopic norm:
`Bstar.dualNorm (c • w) = |c| * Bstar.dualNorm w`. -/
theorem dualNorm_smul (Bstar : BasicEllitope ν L) (c : ℝ) (w : ν → ℝ) :
    Bstar.dualNorm (c • w) = |c| * Bstar.dualNorm w := by
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc, dualNorm_def, dualNorm_def, dotSupport_smul_nonneg _ _ hc]
  · have hneg : c • w = (-c) • (-w) := by rw [smul_neg, neg_smul, neg_neg]
    rw [hneg, abs_of_nonpos hc, dualNorm_def, dotSupport_smul_nonneg _ _ (neg_nonneg.mpr hc),
      ← dualNorm_def, Bstar.dualNorm_neg]

/-- Triangle inequality for the dual ellitopic norm. -/
theorem dualNorm_add_le (Bstar : BasicEllitope ν L) (w₁ w₂ : ν → ℝ) :
    Bstar.dualNorm (w₁ + w₂) ≤ Bstar.dualNorm w₁ + Bstar.dualNorm w₂ :=
  dotSupport_add_le Bstar.carrier_nonempty
    (bddAbove_image_dotProduct_of_isCompact Bstar.isCompact_carrier w₁)
    (bddAbove_image_dotProduct_of_isCompact Bstar.isCompact_carrier w₂)

/-- Every vector `x ∈ Bstar.carrier` satisfies `w ⬝ᵥ x ≤ Bstar.dualNorm w`. -/
theorem dotProduct_le_dualNorm (Bstar : BasicEllitope ν L) (w : ν → ℝ) {x : ν → ℝ}
    (hx : x ∈ Bstar.carrier) : w ⬝ᵥ x ≤ Bstar.dualNorm w :=
  le_dotSupport_of_isCompact Bstar.isCompact_carrier hx

/-- Attainment of `Bstar.dualNorm w` at a point of `Bstar.carrier`. -/
theorem exists_mem_carrier_dotProduct_eq_dualNorm (Bstar : BasicEllitope ν L) (w : ν → ℝ) :
    ∃ x ∈ Bstar.carrier, w ⬝ᵥ x = Bstar.dualNorm w :=
  exists_eq_dotSupport Bstar.isCompact_carrier Bstar.carrier_nonempty w

/-- Upper-bound characterization for `Bstar.dualNorm w`. -/
theorem dualNorm_le_iff (Bstar : BasicEllitope ν L) (w : ν → ℝ) (c : ℝ) :
    Bstar.dualNorm w ≤ c ↔ ∀ x ∈ Bstar.carrier, w ⬝ᵥ x ≤ c :=
  dotSupport_le_iff_of_isCompact Bstar.isCompact_carrier Bstar.carrier_nonempty

/-- Positive definiteness of the dual ellitopic norm: `Bstar.dualNorm w = 0 ↔ w = 0`. -/
@[simp]
theorem dualNorm_eq_zero_iff (Bstar : BasicEllitope ν L) (w : ν → ℝ) :
    Bstar.dualNorm w = 0 ↔ w = 0 := by
  classical
  refine ⟨fun h0 ↦ ?_, fun h ↦ by rw [h, Bstar.dualNorm_zero]⟩
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp Bstar.zero_mem_interior_carrier)
  let x : ν → ℝ := fun i ↦ if 0 ≤ w i then δ / 2 else -(δ / 2)
  have hx : x ∈ Bstar.carrier := hball <| by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro i
    rw [Real.dist_eq, Pi.zero_apply, sub_zero]
    by_cases hwi : 0 ≤ w i
    · simp only [x, hwi, ite_true, abs_of_pos (half_pos hδ)]; linarith
    · simp only [x, hwi, ite_false, abs_neg, abs_of_pos (half_pos hδ)]; linarith
  have hdot : w ⬝ᵥ x = (δ / 2) * ∑ i, |w i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hwi : 0 ≤ w i
    · simp only [x, hwi, ite_true, abs_of_nonneg hwi]; ring
    · simp only [x, hwi, ite_false, abs_of_neg (lt_of_not_ge hwi)]; ring
  have hle : (δ / 2) * ∑ i, |w i| ≤ 0 := by
    rw [← hdot, ← h0]; exact Bstar.dotProduct_le_dualNorm w hx
  have hsum0 : ∑ i, |w i| = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle (half_pos hδ))
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  funext i
  exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hsum0 i
    (Finset.mem_univ i))

/-- The dual ellitopic norm is continuous. -/
theorem continuous_dualNorm (Bstar : BasicEllitope ν L) : Continuous Bstar.dualNorm :=
  continuous_dotSupport Bstar.isCompact_carrier Bstar.carrier_nonempty

/-- The dual ellitopic norm is Borel measurable. -/
theorem measurable_dualNorm (Bstar : BasicEllitope ν L) : Measurable Bstar.dualNorm :=
  Bstar.continuous_dualNorm.measurable

end DualNorm

/-! ### 4. Concrete Basic Ellitope Constructions and Non-Vacuity Witnesses -/

section Examples

/-- Intersection of ellipsoids `{x | ∀ k, x ⬝ᵥ T k *ᵥ x ≤ 1}` realized as a `BasicEllitope` with
unit-hypercube parameter set `tSet = {t | ∀ k, t k ∈ [0, 1]}`. -/
def ellipsoidIntersection {n K : Type*} [Fintype n] [Fintype K]
    (T : K → Matrix n n ℝ) (hpsd : ∀ k, (T k).PosSemidef) (hpd : (∑ k, T k).PosDef) :
    BasicEllitope n K where
  T := T
  posSemidef := hpsd
  sum_posDef := hpd
  tSet := {t : K → ℝ | ∀ k, t k ∈ Set.Icc (0 : ℝ) 1}
  tSet_nonneg := fun _ ht k ↦ (ht k).1
  tSet_convex := by
    have heq : {t : K → ℝ | ∀ k, t k ∈ Set.Icc (0 : ℝ) 1} =
        Set.univ.pi fun _ : K ↦ Set.Icc (0 : ℝ) 1 := by
      ext t; exact ⟨fun h k _ ↦ h k, fun h k ↦ h k (Set.mem_univ k)⟩
    rw [heq]; exact convex_pi fun _ _ ↦ convex_Icc 0 1
  tSet_compact := by
    have heq : {t : K → ℝ | ∀ k, t k ∈ Set.Icc (0 : ℝ) 1} =
        Set.univ.pi fun _ : K ↦ Set.Icc (0 : ℝ) 1 := by
      ext t; exact ⟨fun h k _ ↦ h k, fun h k ↦ h k (Set.mem_univ k)⟩
    rw [heq]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  tSet_monotone := fun _ _ ht hle ht' k ↦ ⟨ht k, (hle k).trans (ht' k).2⟩
  tSet_interior_nonempty := by
    refine ⟨fun _ ↦ (1 / 2 : ℝ), mem_interior.mpr ⟨Metric.ball (fun _ ↦ 1 / 2) (1 / 2), ?_,
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
    intro t ht k
    have hk := (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp (Metric.mem_ball.mp ht) k
    rw [Real.dist_eq, abs_lt] at hk
    exact ⟨by linarith, by linarith⟩

/-- Matrix family projection for `BasicEllitope.ellipsoidIntersection`. -/
@[simp] theorem ellipsoidIntersection_T {n K : Type*} [Fintype n] [Fintype K]
    (T : K → Matrix n n ℝ) (hpsd : ∀ k, (T k).PosSemidef) (hpd : (∑ k, T k).PosDef) :
    (ellipsoidIntersection T hpsd hpd).T = T := by rfl

/-- Parameter-set projection for `BasicEllitope.ellipsoidIntersection`. -/
@[simp] theorem ellipsoidIntersection_tSet {n K : Type*} [Fintype n] [Fintype K]
    (T : K → Matrix n n ℝ) (hpsd : ∀ k, (T k).PosSemidef) (hpd : (∑ k, T k).PosDef) :
    (ellipsoidIntersection T hpsd hpd).tSet = {t | ∀ k, t k ∈ Set.Icc 0 1} := by rfl

/-- Membership characterization for `BasicEllitope.ellipsoidIntersection`. -/
@[grind =] theorem mem_carrier_ellipsoidIntersection_iff {n K : Type*} [Fintype n] [Fintype K]
    (T : K → Matrix n n ℝ) (hpsd : ∀ k, (T k).PosSemidef) (hpd : (∑ k, T k).PosDef) (x : n → ℝ) :
    x ∈ (ellipsoidIntersection T hpsd hpd).carrier ↔ ∀ k, x ⬝ᵥ T k *ᵥ x ≤ 1 :=
  ⟨fun ⟨_, ht, hle⟩ k ↦ (hle k).trans (ht k).2,
    fun h ↦ ⟨fun _ ↦ 1, fun _ ↦ ⟨zero_le_one, le_rfl⟩, h⟩⟩

/-- The closed Euclidean unit ball `{x : n → ℝ | ∑ i, (x i)^2 ≤ 1}` realized as a basic ellitope
with `K = Fin 1` and `T 0 = 1`. -/
def euclideanBall (n : Type*) [Fintype n] [DecidableEq n] : BasicEllitope n (Fin 1) :=
  ellipsoidIntersection (fun _ : Fin 1 ↦ (1 : Matrix n n ℝ)) (fun _ ↦ Matrix.PosSemidef.one)
    (by simpa only [Fin.sum_univ_one] using (Matrix.PosDef.one : (1 : Matrix n n ℝ).PosDef))

/-- Matrix family projection for `BasicEllitope.euclideanBall`. -/
@[simp] theorem euclideanBall_T (n : Type*) [Fintype n] [DecidableEq n] (k : Fin 1) :
    (euclideanBall n).T k = 1 := by rfl

/-- Parameter-set projection for `BasicEllitope.euclideanBall`. -/
@[simp] theorem euclideanBall_tSet (n : Type*) [Fintype n] [DecidableEq n] :
    (euclideanBall n).tSet = {t | ∀ k, t k ∈ Set.Icc 0 1} := by rfl

/-- Membership characterization for `BasicEllitope.euclideanBall`. -/
@[grind =] theorem mem_carrier_euclideanBall_iff {n : Type*} [Fintype n] [DecidableEq n]
    (x : n → ℝ) : x ∈ (euclideanBall n).carrier ↔ ∑ i, (x i) ^ 2 ≤ 1 := by
  rw [euclideanBall, mem_carrier_ellipsoidIntersection_iff]
  simp only [Fin.forall_fin_one, Matrix.one_mulVec, dotProduct, sq]

/-- The dual norm of the Euclidean unit ball is the Euclidean 2-norm `√(∑ i, (w i)^2)`. -/
theorem dualNorm_euclideanBall {n : Type*} [Fintype n] [DecidableEq n] (w : n → ℝ) :
    (euclideanBall n).dualNorm w = √(∑ i, (w i) ^ 2) := by
  set r : ℝ := √(∑ i, (w i) ^ 2)
  have hsum_nn : 0 ≤ ∑ i, (w i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  refine le_antisymm ?_ ?_
  · rw [dualNorm_le_iff]
    intro x hx
    rw [mem_carrier_euclideanBall_iff] at hx
    have hsq : (w ⬝ᵥ x) ^ 2 ≤ r ^ 2 := by
      calc (w ⬝ᵥ x) ^ 2
          ≤ (∑ i, (w i) ^ 2) * (∑ i, (x i) ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w x
        _ ≤ (∑ i, (w i) ^ 2) * 1 := mul_le_mul_of_nonneg_left hx hsum_nn
        _ = r ^ 2 := by rw [mul_one, Real.sq_sqrt hsum_nn]
    exact (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (w ⬝ᵥ x)]) hr_nn).2
  · by_cases hr0 : r = 0
    · rw [hr0]; exact (euclideanBall n).dualNorm_nonneg w
    · have hsum_ne : ∑ i, (w i) ^ 2 ≠ 0 := fun h0 ↦ hr0 (by simp [r, h0])
      let x : n → ℝ := r⁻¹ • w
      have hx : x ∈ (euclideanBall n).carrier := by
        rw [mem_carrier_euclideanBall_iff]
        have hcalc : ∑ i, (x i) ^ 2 = (r ^ 2)⁻¹ * ∑ i, (w i) ^ 2 := by
          simp only [x, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow]
        rw [hcalc, Real.sq_sqrt hsum_nn, inv_mul_cancel₀ hsum_ne]
      have hdot : w ⬝ᵥ x = r := by
        calc w ⬝ᵥ x = r⁻¹ * (w ⬝ᵥ w) := by simp only [x, dotProduct_smul, smul_eq_mul]
          _ = r⁻¹ * r ^ 2 := by
              rw [show w ⬝ᵥ w = ∑ i, (w i) ^ 2 by simp only [dotProduct, sq],
                Real.sq_sqrt hsum_nn]
          _ = r := by field_simp
      exact hdot ▸ (euclideanBall n).dotProduct_le_dualNorm w hx

private lemma single_one_quad {n : Type*} [Fintype n] [DecidableEq n] (k : n) (x : n → ℝ) :
    x ⬝ᵥ Matrix.single k k (1 : ℝ) *ᵥ x = (x k) ^ 2 := by
  have hmul : Matrix.single k k (1 : ℝ) *ᵥ x = fun i ↦ if i = k then x k else 0 := by
    ext i; rw [Matrix.mulVec, dotProduct]
    by_cases hik : i = k
    · subst hik; simp only [ite_true]
      rw [Finset.sum_eq_single i]
      · simp [Matrix.single]
      · intro j _ hji; simp [Matrix.single, Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp only [hik, ite_false]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [Matrix.single, Ne.symm hik]
  rw [hmul, dotProduct, Finset.sum_eq_single k]
  · simp [sq]
  · intro i _ hik; simp [hik]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma single_one_posSemidef {n : Type*} [Finite n] [DecidableEq n] (k : n) :
    (Matrix.single k k (1 : ℝ)).PosSemidef := by
  let _ := Fintype.ofFinite n
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.single, Matrix.of_apply]
    by_cases h : k = i ∧ k = j
    · simp [h.1]
    · have h' : ¬(k = j ∧ k = i) := fun hji ↦ h ⟨hji.2, hji.1⟩
      simp [h, h']
  · simpa only [star_trivial, single_one_quad] using sq_nonneg (x k)

private lemma sum_single_one_posDef (n : Type*) [Fintype n] [DecidableEq n] :
    (∑ k : n, Matrix.single k k (1 : ℝ)).PosDef := by
  have hsum : ∑ k : n, Matrix.single k k (1 : ℝ) = (1 : Matrix n n ℝ) := by
    ext i j; rw [Matrix.sum_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp only [ite_true]
      rw [Finset.sum_eq_single i]
      · simp [Matrix.single]
      · intro k _ hki; simp [Matrix.single, hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp only [hij, ite_false]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [Matrix.single, Matrix.of_apply]
      have hne : ¬(k = i ∧ k = j) := by rintro ⟨rfl, rfl⟩; exact hij rfl
      simp [hne]
  rw [hsum]; exact Matrix.PosDef.one

/-- The unit hypercube (box) `{x : n → ℝ | ∀ i, |x i| ≤ 1}` realized as a basic ellitope with
`K = n` and `T k = Matrix.single k k 1`. -/
def unitBox (n : Type*) [Fintype n] [DecidableEq n] : BasicEllitope n n :=
  ellipsoidIntersection (fun k : n ↦ Matrix.single k k (1 : ℝ))
    single_one_posSemidef (sum_single_one_posDef n)

/-- Matrix family projection for `BasicEllitope.unitBox`. -/
@[simp] theorem unitBox_T (n : Type*) [Fintype n] [DecidableEq n] (k : n) :
    (unitBox n).T k = Matrix.single k k 1 := by rfl

/-- Parameter-set projection for `BasicEllitope.unitBox`. -/
@[simp] theorem unitBox_tSet (n : Type*) [Fintype n] [DecidableEq n] :
    (unitBox n).tSet = {t | ∀ k, t k ∈ Set.Icc 0 1} := by rfl

/-- Membership characterization for `BasicEllitope.unitBox`. -/
@[grind =] theorem mem_carrier_unitBox_iff {n : Type*} [Fintype n] [DecidableEq n] (x : n → ℝ) :
    x ∈ (unitBox n).carrier ↔ ∀ i, |x i| ≤ 1 := by
  rw [unitBox, mem_carrier_ellipsoidIntersection_iff]
  exact forall_congr' fun k ↦ by rw [single_one_quad, sq_le_one_iff_abs_le_one]

/-- The dual norm of the unit box `[-1, 1]^n` is the coordinate $\ell_1$ norm `∑ i, |w i|`. -/
theorem dualNorm_unitBox {n : Type*} [Fintype n] [DecidableEq n] (w : n → ℝ) :
    (unitBox n).dualNorm w = ∑ i, |w i| := by
  classical
  refine le_antisymm ?_ ?_
  · rw [dualNorm_le_iff]; intro x hx; rw [mem_carrier_unitBox_iff] at hx
    calc w ⬝ᵥ x = ∑ i, w i * x i := rfl
      _ ≤ ∑ i, |w i| * |x i| :=
            Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ ∑ i, |w i| * 1 := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)
      _ = ∑ i, |w i| := by simp only [mul_one]
  · let x : n → ℝ := fun i ↦ if 0 ≤ w i then 1 else -1
    have hx : x ∈ (unitBox n).carrier := by
      rw [mem_carrier_unitBox_iff]; intro i; by_cases hwi : 0 ≤ w i <;> simp [x, hwi]
    have hdot : w ⬝ᵥ x = ∑ i, |w i| := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hwi : 0 ≤ w i
      · simp [x, hwi, abs_of_nonneg hwi]
      · simp [x, hwi, abs_of_neg (lt_of_not_ge hwi)]
    exact hdot ▸ (unitBox n).dotProduct_le_dualNorm w hx

/-- The closed coordinate $\ell_p$ unit ball `{x : n → ℝ | ∑ k, |x k| ^ p ≤ 1}` for `2 ≤ p`,
realized as a basic ellitope with `K = n`, `T k = Matrix.single k k 1`, and parameter set
`{t : n → ℝ | (∀ k, 0 ≤ t k) ∧ ∑ k, (t k) ^ (p / 2) ≤ 1}`. -/
noncomputable def lpBall (n : Type*) [Fintype n] [DecidableEq n] (p : ℝ) (hp : 2 ≤ p) :
    BasicEllitope n n where
  T := fun k : n ↦ Matrix.single k k (1 : ℝ)
  posSemidef := single_one_posSemidef
  sum_posDef := sum_single_one_posDef n
  tSet := {t : n → ℝ | (∀ k, 0 ≤ t k) ∧ ∑ k, (t k) ^ (p / 2) ≤ 1}
  tSet_nonneg := fun _ ht k ↦ ht.1 k
  tSet_convex := by
    intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    refine ⟨fun k ↦ add_nonneg (mul_nonneg ha (ht₁.1 k)) (mul_nonneg hb (ht₂.1 k)), ?_⟩
    have hconv := convexOn_rpow (by linarith : (1 : ℝ) ≤ p / 2)
    calc ∑ k : n, ((a • t₁ + b • t₂) k) ^ (p / 2)
        ≤ ∑ k : n, (a * (t₁ k) ^ (p / 2) + b * (t₂ k) ^ (p / 2)) :=
          Finset.sum_le_sum fun k _ ↦ by
            simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
              hconv.2 (ht₁.1 k) (ht₂.1 k) ha hb hab
      _ = a * (∑ k : n, (t₁ k) ^ (p / 2)) + b * (∑ k : n, (t₂ k) ^ (p / 2)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left ht₁.2 ha) (mul_le_mul_of_nonneg_left ht₂.2 hb)
      _ = 1 := by linarith
  tSet_compact := by
    have hq_pos : 0 < p / 2 := by linarith
    have hclosed : IsClosed {t : n → ℝ | (∀ k, 0 ≤ t k) ∧ ∑ k, (t k) ^ (p / 2) ≤ 1} := by
      have h1 : IsClosed {t : n → ℝ | ∀ k, 0 ≤ t k} := by
        have heq : {t : n → ℝ | ∀ k, 0 ≤ t k} = ⋂ k : n, {t | 0 ≤ t k} := by ext t; simp
        rw [heq]; exact isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k)
      have h2 : IsClosed {t : n → ℝ | ∑ k, (t k) ^ (p / 2) ≤ 1} :=
        isClosed_le (by fun_prop) continuous_const
      exact h1.inter h2
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : n ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1))
      hclosed fun t ht k _ ↦ ⟨ht.1 k, ?_⟩
    have htk_pow : (t k) ^ (p / 2) ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (ht.1 j) _)
        (Finset.mem_univ k)).trans ht.2
    by_contra hgt; push Not at hgt; linarith [Real.one_lt_rpow hgt hq_pos]
  tSet_monotone := fun _ _ ht hle ht' ↦
    ⟨ht, (Finset.sum_le_sum fun k _ ↦
      Real.rpow_le_rpow (ht k) (hle k) (by linarith)).trans ht'.2⟩
  tSet_interior_nonempty := by
    let N : ℝ := (Fintype.card n : ℝ) + 1
    have hN1 : 1 ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card n)]
    have hN_pos : 0 < N := by linarith
    have hε : 0 < (2 * N)⁻¹ := by positivity
    refine ⟨fun _ ↦ (2 * N)⁻¹, mem_interior.mpr ⟨Metric.ball (fun _ ↦ (2 * N)⁻¹) (2 * N)⁻¹, ?_,
      Metric.isOpen_ball, Metric.mem_ball_self hε⟩⟩
    intro t ht
    have hball : ∀ k : n, 0 < t k ∧ t k ≤ N⁻¹ := fun k ↦ by
      have hk := (dist_pi_lt_iff hε).mp (Metric.mem_ball.mp ht) k
      rw [Real.dist_eq, abs_lt] at hk
      refine ⟨by linarith, ?_⟩
      have h2 : (2 * N)⁻¹ + (2 * N)⁻¹ = N⁻¹ := by field_simp; ring
      linarith
    have hN_inv_pos : 0 < N⁻¹ := inv_pos.mpr hN_pos
    refine ⟨fun k ↦ (hball k).1.le, ?_⟩
    calc ∑ k : n, (t k) ^ (p / 2)
        ≤ ∑ _k : n, (N⁻¹) ^ (p / 2) :=
          Finset.sum_le_sum fun k _ ↦
            Real.rpow_le_rpow (hball k).1.le (hball k).2 (by linarith)
      _ ≤ ∑ _k : n, N⁻¹ := Finset.sum_le_sum fun _ _ ↦ by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hN_inv_pos
            (inv_le_one_of_one_le₀ hN1) (by linarith : 1 ≤ p / 2)
      _ = (Fintype.card n : ℝ) * N⁻¹ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ N * N⁻¹ := mul_le_mul_of_nonneg_right (by simp [N]) hN_inv_pos.le
      _ = 1 := mul_inv_cancel₀ hN_pos.ne'

/-- Matrix family projection for `BasicEllitope.lpBall`. -/
@[simp] theorem lpBall_T (n : Type*) [Fintype n] [DecidableEq n] (p : ℝ) (hp : 2 ≤ p) (k : n) :
    (lpBall n p hp).T k = Matrix.single k k 1 := by rfl

/-- Parameter-set projection for `BasicEllitope.lpBall`. -/
@[simp] theorem lpBall_tSet (n : Type*) [Fintype n] [DecidableEq n] (p : ℝ) (hp : 2 ≤ p) :
    (lpBall n p hp).tSet = {t : n → ℝ | (∀ k, 0 ≤ t k) ∧ ∑ k, (t k) ^ (p / 2) ≤ 1} := by rfl

private lemma sq_rpow_half {p : ℝ} (x : ℝ) : ((x ^ 2) ^ (p / 2)) = |x| ^ p := by
  calc (x ^ 2) ^ (p / 2)
      = (|x| ^ (2 : ℝ)) ^ (p / 2) := by rw [← sq_abs, Real.rpow_two]
    _ = |x| ^ (2 * (p / 2)) := (Real.rpow_mul (abs_nonneg x) 2 (p / 2)).symm
    _ = |x| ^ p := by ring_nf

/-- Membership characterization for `BasicEllitope.lpBall`: the carrier of `lpBall n p hp`
(`2 ≤ p`) is `{x : n → ℝ | ∑ k, |x k| ^ p ≤ 1}`. -/
@[grind =] theorem mem_carrier_lpBall_iff {n : Type*} [Fintype n] [DecidableEq n] {p : ℝ}
    (hp : 2 ≤ p) (x : n → ℝ) :
    x ∈ (lpBall n p hp).carrier ↔ ∑ k, |x k| ^ p ≤ 1 := by
  rw [mem_carrier_iff, lpBall_tSet]
  refine ⟨fun ⟨t, ht, hle⟩ ↦ ?_, fun hsum ↦ ?_⟩
  · calc ∑ k : n, |x k| ^ p
        = ∑ k : n, ((x k) ^ 2) ^ (p / 2) :=
          Finset.sum_congr rfl fun k _ ↦ (sq_rpow_half (x k)).symm
      _ ≤ ∑ k : n, (t k) ^ (p / 2) := by
          refine Finset.sum_le_sum fun k _ ↦
            Real.rpow_le_rpow (sq_nonneg (x k)) ?_ (by linarith)
          have hk := hle k
          rwa [lpBall_T, single_one_quad] at hk
      _ ≤ 1 := ht.2
  · refine ⟨fun k ↦ (x k) ^ 2, ⟨fun k ↦ sq_nonneg (x k), ?_⟩, fun k ↦ ?_⟩
    · simpa only [sq_rpow_half] using hsum
    · rw [lpBall_T, single_one_quad]

end Examples

end BasicEllitope

end Optimization
