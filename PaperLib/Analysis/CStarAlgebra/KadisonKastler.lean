module

public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Normed.Field.Basic

/-!
# Kadison--Kastler Distance for Subspaces and $C^*$-Subalgebras

This module formalizes the **Kadison--Kastler distance** between subspaces of a seminormed space
and between $C^*$-subalgebras of a unital $C^*$-algebra, introduced by R. V. Kadison and
D. Kastler in *Perturbations of von Neumann algebras. I. Stability of type*, Amer. J. Math. 94
(1972), 38--54, Definition A.

For a submodule $Y \subseteq X$ of a seminormed space $X$, its closed unit ball is
$Y_1 := Y \cap \overline{B}_X(0, 1)$, and the Kadison--Kastler distance between two submodules
$Y, Z \subseteq X$ is the Hausdorff distance
\[
  d_{\mathrm{KK}}(Y, Z) := d_H(Y_1, Z_1)
  = \max\Bigl(\sup_{y \in Y_1} d(y, Z_1),\; \sup_{z \in Z_1} d(z, Y_1)\Bigr).
\]
This distance always lies in $[0, 1]$, defines an extended-free pseudometric on all submodules of
$X$ (and a genuine metric on closed submodules over a nontrivially normed field), coincides with
equality of closures over any real normed field algebra (such as $\mathbb{R}$ or $\mathbb{C}$),
and is invariant under linear isometries and unitary conjugation in unital $C^*$-algebras.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Submodule.closedUnitBall`, `Submodule.closedUnitBall_def`, `Submodule.mem_closedUnitBall_iff`,
  `Submodule.zero_mem_closedUnitBall`, `Submodule.closedUnitBall_nonempty`,
  `Submodule.isBounded_closedUnitBall`, `Submodule.isClosed_closedUnitBall`,
  `Submodule.closedUnitBall_mono`, `Submodule.closure_closedUnitBall`,
  `Submodule.closedUnitBall_map_linearIsometry`: closed unit ball $Y_1$ of a submodule and its
  topological and isometric properties.
- `Submodule.kadisonKastlerDist`, `Submodule.kadisonKastlerDist_def`,
  `Submodule.kadisonKastlerDist_nonneg`, `Submodule.kadisonKastlerDist_le_one`,
  `Submodule.kadisonKastlerDist_self`, `Submodule.kadisonKastlerDist_comm`,
  `Submodule.kadisonKastlerDist_triangle`,
  `Submodule.infDist_closedUnitBall_le_kadisonKastlerDist`,
  `Submodule.kadisonKastlerDist_le_iff`,
  `Submodule.kadisonKastlerDist_le_of_forall_exists_dist_le`,
  `Submodule.exists_dist_lt_of_kadisonKastlerDist_lt`,
  `Submodule.kadisonKastlerDist_eq_max_sSup`: definition, pseudometric axioms, $[0, 1]$ range,
  and $\sup$-$\inf$ characterization.
- `Submodule.kadisonKastlerDist_topologicalClosure_left`,
  `Submodule.kadisonKastlerDist_topologicalClosure_right`,
  `Submodule.kadisonKastlerDist_topologicalClosure`,
  `Submodule.kadisonKastlerDist_eq_zero_iff_closure_eq`,
  `Submodule.kadisonKastlerDist_eq_zero_iff`: closure invariance and definiteness on closed
  submodules.
- `Submodule.kadisonKastlerDist_map_linearIsometry`,
  `Submodule.kadisonKastlerDist_map_linearIsometryEquiv`,
  `Submodule.unitaryConjLinearIsometryEquiv`,
  `Submodule.unitaryConjLinearIsometryEquiv_apply`,
  `Submodule.unitaryConjLinearIsometryEquiv_symm_apply`,
  `Submodule.unitaryConjLinearIsometryEquiv_toLinearMap`,
  `Submodule.kadisonKastlerDist_conj_unitary`,
  `Submodule.kadisonKastlerDist_starSubalgebra_conj_unitary`: invariance under linear isometries
  and unitary conjugation in unital $C^*$-algebras.
- `Submodule.kadisonKastlerDist_span_inl_inr_complexProd`,
  `Submodule.kadisonKastlerDist_span_inl_self_complexProd`,
  `Submodule.kadisonKastlerDist_span_inl_tilted_complexProd`: concrete witnesses on
  $\mathbb{C} \times \mathbb{C}$ achieving every value in $[0, 1]$.
-/

public section

namespace Submodule

section ClosedUnitBall

variable {𝕜 X : Type*} [Semiring 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]

/-- The closed unit ball $Y_1 = \{y \in Y : \|y\| \le 1\}$ of a submodule $Y$ of a seminormed
space. -/
noncomputable def closedUnitBall (Y : Submodule 𝕜 X) : Set X :=
  (Y : Set X) ∩ Metric.closedBall 0 1

/-- Definitional unfolding of `Submodule.closedUnitBall`. -/
theorem closedUnitBall_def (Y : Submodule 𝕜 X) :
    Y.closedUnitBall = (Y : Set X) ∩ Metric.closedBall 0 1 := by
  rfl

/-- Membership characterization for the closed unit ball of a submodule. -/
@[simp, grind =]
theorem mem_closedUnitBall_iff {Y : Submodule 𝕜 X} {x : X} :
    x ∈ Y.closedUnitBall ↔ x ∈ Y ∧ ‖x‖ ≤ 1 := by
  simp [closedUnitBall_def]

/-- Zero lies in the closed unit ball of every submodule. -/
theorem zero_mem_closedUnitBall (Y : Submodule 𝕜 X) : (0 : X) ∈ Y.closedUnitBall := by
  simp

/-- The closed unit ball of any submodule is nonempty. -/
theorem closedUnitBall_nonempty (Y : Submodule 𝕜 X) : Y.closedUnitBall.Nonempty :=
  ⟨0, Y.zero_mem_closedUnitBall⟩

/-- The closed unit ball of any submodule is bounded. -/
theorem isBounded_closedUnitBall (Y : Submodule 𝕜 X) : Bornology.IsBounded Y.closedUnitBall :=
  Metric.isBounded_closedBall.subset Set.inter_subset_right

/-- The closed unit ball of a closed submodule is closed. -/
theorem isClosed_closedUnitBall {Y : Submodule 𝕜 X} (hY : IsClosed (Y : Set X)) :
    IsClosed Y.closedUnitBall :=
  hY.inter Metric.isClosed_closedBall

/-- Monotonicity of closed unit balls under submodule inclusion. -/
theorem closedUnitBall_mono {Y Z : Submodule 𝕜 X} (h : Y ≤ Z) :
    Y.closedUnitBall ⊆ Z.closedUnitBall :=
  Set.inter_subset_inter_left _ h

/-- A linear isometry maps the closed unit ball of a submodule onto the closed unit ball of its
image. -/
theorem closedUnitBall_map_linearIsometry {X' : Type*} [SeminormedAddCommGroup X'] [Module 𝕜 X']
    (f : X →ₗᵢ[𝕜] X') (Y : Submodule 𝕜 X) :
    (Y.map f.toLinearMap).closedUnitBall = f '' Y.closedUnitBall := by
  ext x'
  simp only [mem_closedUnitBall_iff, Submodule.mem_map, LinearIsometry.coe_toLinearMap,
    Set.mem_image]
  constructor
  · rintro ⟨⟨x, hxY, rfl⟩, hx'⟩
    exact ⟨x, ⟨hxY, by simpa [f.norm_map] using hx'⟩, rfl⟩
  · rintro ⟨x, ⟨hxY, hx⟩, rfl⟩
    exact ⟨⟨x, hxY, rfl⟩, by simpa [f.norm_map] using hx⟩

end ClosedUnitBall

section ClosureClosedUnitBall

/-- Over any normed field containing $\mathbb{R}$ as a normed subalgebra (in particular
$\mathbb{R}$ or $\mathbb{C}$), the closure of the closed unit ball of a submodule equals the
closed unit ball of its topological closure. -/
theorem closure_closedUnitBall {𝕜 X : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (Y : Submodule 𝕜 X) :
    closure Y.closedUnitBall = (Y.topologicalClosure : Set X) ∩ Metric.closedBall 0 1 := by
  apply Set.Subset.antisymm
  · rw [closedUnitBall_def]
    refine closure_minimal (Set.inter_subset_inter_left _ subset_closure) ?_
    exact isClosed_closure.inter Metric.isClosed_closedBall
  · rintro x ⟨hx_cl, hx_ball⟩
    rw [mem_closedBall_zero_iff] at hx_ball
    rw [Submodule.topologicalClosure_coe] at hx_cl
    rw [Metric.mem_closure_iff]
    intro ε hε
    set s : ℝ := min (1 / 2) (ε / (4 * (‖x‖ + 1))) with hs_def
    have hden : 0 < 4 * (‖x‖ + 1) := by positivity
    have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hε hden)
    have hs_le_half : s ≤ 1 / 2 := min_le_left _ _
    have hs_le_eps : s ≤ ε / (4 * (‖x‖ + 1)) := min_le_right _ _
    set t : ℝ := 1 - s with ht_def
    have ht_pos : 0 < t := by linarith
    have ht_lt_one : t < 1 := by linarith
    set δ : ℝ := min (ε / 2) s with hδ_def
    have hδ_pos : 0 < δ := lt_min (half_pos hε) hs_pos
    rcases Metric.mem_closure_iff.mp hx_cl δ hδ_pos with ⟨y, hyY, hxy⟩
    refine ⟨algebraMap ℝ 𝕜 t • y, ?_, ?_⟩
    · rw [mem_closedUnitBall_iff]
      refine ⟨Y.smul_mem _ hyY, ?_⟩
      rw [norm_smul, norm_algebraMap', Real.norm_eq_abs, abs_of_pos ht_pos]
      have hy_norm : ‖y‖ ≤ 1 + s := by
        have h1 : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
          simpa [sub_add_cancel] using norm_add_le (y - x) x
        have h2 : ‖y - x‖ ≤ s := by
          rw [← dist_eq_norm, dist_comm]
          exact hxy.le.trans (min_le_right _ _)
        linarith
      calc
        t * ‖y‖ ≤ t * (1 + s) := mul_le_mul_of_nonneg_left hy_norm ht_pos.le
        _ = 1 - s ^ 2 := by rw [ht_def]; ring
        _ ≤ 1 := by nlinarith
    · have hdecomp :
          x - algebraMap ℝ 𝕜 t • y =
            algebraMap ℝ 𝕜 (1 - t) • x + algebraMap ℝ 𝕜 t • (x - y) := by
        rw [map_sub (algebraMap ℝ 𝕜) 1 t, map_one, sub_smul, one_smul, smul_sub,
          sub_add_sub_cancel]
      rw [dist_eq_norm, hdecomp]
      have h1 : ‖algebraMap ℝ 𝕜 (1 - t) • x‖ ≤ ε / 4 := by
        rw [norm_smul, norm_algebraMap', Real.norm_eq_abs,
          show 1 - t = s by rw [ht_def]; ring, abs_of_pos hs_pos]
        have hmul : s * (‖x‖ + 1) ≤ ε / 4 := by
          have := mul_le_mul_of_nonneg_right hs_le_eps (show 0 ≤ ‖x‖ + 1 by positivity)
          have hcancel : ε / (4 * (‖x‖ + 1)) * (‖x‖ + 1) = ε / 4 := by
            field_simp
          linarith
        nlinarith [norm_nonneg x]
      have h2 : ‖algebraMap ℝ 𝕜 t • (x - y)‖ < ε / 2 := by
        rw [norm_smul, norm_algebraMap', Real.norm_eq_abs, abs_of_pos ht_pos, ← dist_eq_norm]
        have hxy_lt : dist x y < ε / 2 := lt_of_lt_of_le hxy (min_le_left _ _)
        calc
          t * dist x y ≤ 1 * dist x y := mul_le_mul_of_nonneg_right ht_lt_one.le dist_nonneg
          _ = dist x y := one_mul _
          _ < ε / 2 := hxy_lt
      calc
        ‖algebraMap ℝ 𝕜 (1 - t) • x + algebraMap ℝ 𝕜 t • (x - y)‖
            ≤ ‖algebraMap ℝ 𝕜 (1 - t) • x‖ + ‖algebraMap ℝ 𝕜 t • (x - y)‖ := norm_add_le _ _
        _ < ε / 4 + ε / 2 := by linarith
        _ < ε := by linarith

end ClosureClosedUnitBall

section KadisonKastlerDist

variable {𝕜 X : Type*} [Semiring 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]

/-- The **Kadison--Kastler distance** between two submodules $Y, Z$ of a seminormed space,
defined as the Hausdorff distance between their closed unit balls $Y_1$ and $Z_1$. -/
noncomputable def kadisonKastlerDist (Y Z : Submodule 𝕜 X) : ℝ :=
  Metric.hausdorffDist Y.closedUnitBall Z.closedUnitBall

/-- Definitional unfolding of `Submodule.kadisonKastlerDist`. -/
theorem kadisonKastlerDist_def (Y Z : Submodule 𝕜 X) :
    kadisonKastlerDist Y Z = Metric.hausdorffDist Y.closedUnitBall Z.closedUnitBall := by
  rfl

private lemma hausdorffEDist_closedUnitBall_ne_top (Y Z : Submodule 𝕜 X) :
    Metric.hausdorffEDist Y.closedUnitBall Z.closedUnitBall ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded Y.closedUnitBall_nonempty
    Z.closedUnitBall_nonempty Y.isBounded_closedUnitBall Z.isBounded_closedUnitBall

/-- The Kadison--Kastler distance is nonnegative. -/
theorem kadisonKastlerDist_nonneg (Y Z : Submodule 𝕜 X) : 0 ≤ kadisonKastlerDist Y Z :=
  Metric.hausdorffDist_nonneg

/-- The Kadison--Kastler distance between any two submodules is at most $1$ (since $0$ lies in
every closed unit ball). -/
theorem kadisonKastlerDist_le_one (Y Z : Submodule 𝕜 X) : kadisonKastlerDist Y Z ≤ 1 := by
  rw [kadisonKastlerDist_def]
  refine Metric.hausdorffDist_le_of_mem_dist zero_le_one ?_ ?_
  · intro y hy
    refine ⟨0, Z.zero_mem_closedUnitBall, ?_⟩
    rw [dist_zero_right]
    exact (mem_closedUnitBall_iff.mp hy).2
  · intro z hz
    refine ⟨0, Y.zero_mem_closedUnitBall, ?_⟩
    rw [dist_zero_right]
    exact (mem_closedUnitBall_iff.mp hz).2

/-- The Kadison--Kastler distance from a submodule to itself is zero. -/
@[simp]
theorem kadisonKastlerDist_self (Y : Submodule 𝕜 X) : kadisonKastlerDist Y Y = 0 :=
  Metric.hausdorffDist_self_zero

/-- Symmetry of the Kadison--Kastler distance. -/
theorem kadisonKastlerDist_comm (Y Z : Submodule 𝕜 X) :
    kadisonKastlerDist Y Z = kadisonKastlerDist Z Y :=
  Metric.hausdorffDist_comm

/-- Triangle inequality for the Kadison--Kastler distance. -/
theorem kadisonKastlerDist_triangle (Y Z W : Submodule 𝕜 X) :
    kadisonKastlerDist Y W ≤ kadisonKastlerDist Y Z + kadisonKastlerDist Z W :=
  Metric.hausdorffDist_triangle (hausdorffEDist_closedUnitBall_ne_top Y Z)

/-- The distance from any point of $Y_1$ to $Z_1$ is bounded above by the Kadison--Kastler
distance $d_{\mathrm{KK}}(Y, Z)$. -/
theorem infDist_closedUnitBall_le_kadisonKastlerDist {Y Z : Submodule 𝕜 X} {y : X}
    (hy : y ∈ Y.closedUnitBall) :
    Metric.infDist y Z.closedUnitBall ≤ kadisonKastlerDist Y Z :=
  Metric.infDist_le_hausdorffDist_of_mem hy (hausdorffEDist_closedUnitBall_ne_top Y Z)

/-- Upper-bound characterization of the Kadison--Kastler distance in terms of point-to-ball
distances. -/
theorem kadisonKastlerDist_le_iff {Y Z : Submodule 𝕜 X} {r : ℝ} (hr : 0 ≤ r) :
    kadisonKastlerDist Y Z ≤ r ↔
      (∀ y ∈ Y.closedUnitBall, Metric.infDist y Z.closedUnitBall ≤ r) ∧
      (∀ z ∈ Z.closedUnitBall, Metric.infDist z Y.closedUnitBall ≤ r) := by
  constructor
  · intro h
    refine ⟨fun y hy ↦ (infDist_closedUnitBall_le_kadisonKastlerDist hy).trans h, fun z hz ↦ ?_⟩
    exact (infDist_closedUnitBall_le_kadisonKastlerDist hz).trans
      ((kadisonKastlerDist_comm Z Y).trans_le h)
  · rintro ⟨hYZ, hZY⟩
    exact Metric.hausdorffDist_le_of_infDist hr hYZ hZY

/-- Witness criterion for an upper bound on the Kadison--Kastler distance. -/
theorem kadisonKastlerDist_le_of_forall_exists_dist_le {Y Z : Submodule 𝕜 X} {r : ℝ} (hr : 0 ≤ r)
    (hYZ : ∀ y ∈ Y.closedUnitBall, ∃ z ∈ Z.closedUnitBall, dist y z ≤ r)
    (hZY : ∀ z ∈ Z.closedUnitBall, ∃ y ∈ Y.closedUnitBall, dist z y ≤ r) :
    kadisonKastlerDist Y Z ≤ r :=
  Metric.hausdorffDist_le_of_mem_dist hr hYZ hZY

/-- If $d_{\mathrm{KK}}(Y, Z) < r$, then every point of $Y_1$ lies within distance $< r$ of some
point of $Z_1$. -/
theorem exists_dist_lt_of_kadisonKastlerDist_lt {Y Z : Submodule 𝕜 X} {y : X} {r : ℝ}
    (hy : y ∈ Y.closedUnitBall) (h : kadisonKastlerDist Y Z < r) :
    ∃ z ∈ Z.closedUnitBall, dist y z < r :=
  Metric.exists_dist_lt_of_hausdorffDist_lt hy h (hausdorffEDist_closedUnitBall_ne_top Y Z)

/-- The classical Kadison--Kastler formula expressing $d_{\mathrm{KK}}(Y, Z)$ as the maximum of
the two one-sided suprema of point-to-unit-ball distances. -/
theorem kadisonKastlerDist_eq_max_sSup (Y Z : Submodule 𝕜 X) :
    kadisonKastlerDist Y Z =
      max (sSup ((fun y ↦ Metric.infDist y Z.closedUnitBall) '' Y.closedUnitBall))
        (sSup ((fun z ↦ Metric.infDist z Y.closedUnitBall) '' Z.closedUnitBall)) := by
  set S₁ : Set ℝ := (fun y ↦ Metric.infDist y Z.closedUnitBall) '' Y.closedUnitBall
  set S₂ : Set ℝ := (fun z ↦ Metric.infDist z Y.closedUnitBall) '' Z.closedUnitBall
  have hS₁_ne : S₁.Nonempty := Y.closedUnitBall_nonempty.image _
  have hS₂_ne : S₂.Nonempty := Z.closedUnitBall_nonempty.image _
  have hS₁_bdd : BddAbove S₁ := by
    refine ⟨kadisonKastlerDist Y Z, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact infDist_closedUnitBall_le_kadisonKastlerDist hy
  have hS₂_bdd : BddAbove S₂ := by
    refine ⟨kadisonKastlerDist Y Z, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [kadisonKastlerDist_comm]
    exact infDist_closedUnitBall_le_kadisonKastlerDist hz
  apply le_antisymm
  · have hM_nonneg : 0 ≤ max (sSup S₁) (sSup S₂) := by
      refine le_trans (Metric.infDist_nonneg (x := (0 : X)) (s := Z.closedUnitBall)) ?_
      exact le_trans (le_csSup hS₁_bdd ⟨0, Y.zero_mem_closedUnitBall, rfl⟩) (le_max_left _ _)
    rw [kadisonKastlerDist_le_iff hM_nonneg]
    refine ⟨fun y hy ↦ ?_, fun z hz ↦ ?_⟩
    · exact le_trans (le_csSup hS₁_bdd ⟨y, hy, rfl⟩) (le_max_left _ _)
    · exact le_trans (le_csSup hS₂_bdd ⟨z, hz, rfl⟩) (le_max_right _ _)
  · refine max_le ?_ ?_
    · refine csSup_le hS₁_ne ?_
      rintro _ ⟨y, hy, rfl⟩
      exact infDist_closedUnitBall_le_kadisonKastlerDist hy
    · refine csSup_le hS₂_ne ?_
      rintro _ ⟨z, hz, rfl⟩
      rw [kadisonKastlerDist_comm]
      exact infDist_closedUnitBall_le_kadisonKastlerDist hz

end KadisonKastlerDist

section ClosureAndDefiniteness

private lemma le_of_closedUnitBall_subset {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {Y Z : Submodule 𝕜 X}
    (h : Y.closedUnitBall ⊆ Z.closedUnitBall) : Y ≤ Z := by
  intro x hxY
  rcases NormedField.exists_lt_norm 𝕜 ‖x‖ with ⟨a, ha⟩
  have ha_pos : 0 < ‖a‖ := lt_of_le_of_lt (norm_nonneg x) ha
  have ha_ne : a ≠ 0 := norm_pos_iff.mp ha_pos
  have hax : a⁻¹ • x ∈ Y.closedUnitBall := by
    rw [mem_closedUnitBall_iff]
    refine ⟨Y.smul_mem _ hxY, ?_⟩
    rw [norm_smul, norm_inv, ← div_eq_inv_mul, div_le_one ha_pos]
    exact ha.le
  have haxZ : a⁻¹ • x ∈ Z := (mem_closedUnitBall_iff.mp (h hax)).1
  have := Z.smul_mem a haxZ
  rwa [smul_inv_smul₀ ha_ne] at this

/-- Two closed submodules over a nontrivially normed field have Kadison--Kastler distance zero if
and only if they are equal. -/
theorem kadisonKastlerDist_eq_zero_iff {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {Y Z : Submodule 𝕜 X}
    (hY : IsClosed (Y : Set X)) (hZ : IsClosed (Z : Set X)) :
    kadisonKastlerDist Y Z = 0 ↔ Y = Z := by
  rw [kadisonKastlerDist_def,
    IsClosed.hausdorffDist_zero_iff_eq (Y.isClosed_closedUnitBall hY)
      (Z.isClosed_closedUnitBall hZ) (hausdorffEDist_closedUnitBall_ne_top Y Z)]
  constructor
  · intro h
    exact le_antisymm (le_of_closedUnitBall_subset h.subset)
      (le_of_closedUnitBall_subset h.symm.subset)
  · rintro rfl
    rfl

/-- Replacing the left argument by its topological closure preserves the Kadison--Kastler
distance. -/
theorem kadisonKastlerDist_topologicalClosure_left {𝕜 X : Type*} [NormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (Y Z : Submodule 𝕜 X) :
    kadisonKastlerDist Y.topologicalClosure Z = kadisonKastlerDist Y Z := by
  rw [kadisonKastlerDist_def, kadisonKastlerDist_def, closedUnitBall_def,
    ← closure_closedUnitBall, Metric.hausdorffDist_closure₁]

/-- Replacing the right argument by its topological closure preserves the Kadison--Kastler
distance. -/
theorem kadisonKastlerDist_topologicalClosure_right {𝕜 X : Type*} [NormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (Y Z : Submodule 𝕜 X) :
    kadisonKastlerDist Y Z.topologicalClosure = kadisonKastlerDist Y Z := by
  rw [kadisonKastlerDist_comm, kadisonKastlerDist_topologicalClosure_left,
    kadisonKastlerDist_comm]

/-- Replacing both arguments by their topological closures preserves the Kadison--Kastler
distance. -/
theorem kadisonKastlerDist_topologicalClosure {𝕜 X : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (Y Z : Submodule 𝕜 X) :
    kadisonKastlerDist Y.topologicalClosure Z.topologicalClosure = kadisonKastlerDist Y Z := by
  rw [kadisonKastlerDist_topologicalClosure_left, kadisonKastlerDist_topologicalClosure_right]

/-- Over a normed field containing $\mathbb{R}$ as a normed subalgebra, two submodules have
Kadison--Kastler distance zero if and only if they have the same topological closure. -/
theorem kadisonKastlerDist_eq_zero_iff_closure_eq {𝕜 X : Type*} [NormedField 𝕜]
    [NormedAlgebra ℝ 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (Y Z : Submodule 𝕜 X) :
    kadisonKastlerDist Y Z = 0 ↔ closure (Y : Set X) = closure (Z : Set X) := by
  let _ : NontriviallyNormedField 𝕜 :=
    { toNormedField := inferInstance
      non_trivial := ⟨algebraMap ℝ 𝕜 2, by rw [norm_algebraMap']; norm_num⟩ }
  rw [← kadisonKastlerDist_topologicalClosure,
    kadisonKastlerDist_eq_zero_iff Y.isClosed_topologicalClosure Z.isClosed_topologicalClosure,
    ← SetLike.coe_set_eq, Submodule.topologicalClosure_coe, Submodule.topologicalClosure_coe]

end ClosureAndDefiniteness

section IsometryAndUnitaryInvariance

/-- A linear isometry preserves the Kadison--Kastler distance between submodules. -/
theorem kadisonKastlerDist_map_linearIsometry {𝕜 X X' : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup X'] [Module 𝕜 X] [Module 𝕜 X']
    (f : X →ₗᵢ[𝕜] X') (Y Z : Submodule 𝕜 X) :
    kadisonKastlerDist (Y.map f.toLinearMap) (Z.map f.toLinearMap) = kadisonKastlerDist Y Z := by
  rw [kadisonKastlerDist_def, kadisonKastlerDist_def, closedUnitBall_map_linearIsometry,
    closedUnitBall_map_linearIsometry, Metric.hausdorffDist_image f.isometry]

/-- A linear isometry equivalence preserves the Kadison--Kastler distance between submodules. -/
theorem kadisonKastlerDist_map_linearIsometryEquiv {𝕜 X X' : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup X'] [Module 𝕜 X] [Module 𝕜 X']
    (f : X ≃ₗᵢ[𝕜] X') (Y Z : Submodule 𝕜 X) :
    kadisonKastlerDist (Y.map f.toLinearMap) (Z.map f.toLinearMap) = kadisonKastlerDist Y Z :=
  kadisonKastlerDist_map_linearIsometry f.toLinearIsometry Y Z

/-- Unitary conjugation $x \mapsto u x u^*$ on a unital $C^*$-algebra as a $\mathbb{C}$-linear
isometry equivalence. -/
noncomputable def unitaryConjLinearIsometryEquiv {A : Type*} [CStarAlgebra A] (u : unitary A) :
    A ≃ₗᵢ[ℂ] A where
  toLinearEquiv := (Unitary.conjStarAlgAut ℂ A u).toAlgEquiv.toLinearEquiv
  norm_map' x := by
    change ‖(u : A) * x * (star u : A)‖ = ‖x‖
    rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

/-- Evaluation formula for `Submodule.unitaryConjLinearIsometryEquiv`. -/
@[simp, grind =]
theorem unitaryConjLinearIsometryEquiv_apply {A : Type*} [CStarAlgebra A] (u : unitary A)
    (x : A) :
    unitaryConjLinearIsometryEquiv u x = (u : A) * x * star (u : A) := by
  rfl

/-- Inverse evaluation formula for `Submodule.unitaryConjLinearIsometryEquiv`. -/
@[simp, grind =]
theorem unitaryConjLinearIsometryEquiv_symm_apply {A : Type*} [CStarAlgebra A] (u : unitary A)
    (x : A) :
    (unitaryConjLinearIsometryEquiv u).symm x = star (u : A) * x * (u : A) := by
  rfl

/-- Underlying linear map of `Submodule.unitaryConjLinearIsometryEquiv`. -/
theorem unitaryConjLinearIsometryEquiv_toLinearMap {A : Type*} [CStarAlgebra A] (u : unitary A) :
    (unitaryConjLinearIsometryEquiv u).toLinearMap =
      (Unitary.conjStarAlgAut ℂ A u).toAlgEquiv.toLinearMap := by
  rfl

/-- Unitary conjugation preserves the Kadison--Kastler distance between $\mathbb{C}$-subspaces of
a unital $C^*$-algebra. -/
theorem kadisonKastlerDist_conj_unitary {A : Type*} [CStarAlgebra A] (u : unitary A)
    (Y Z : Submodule ℂ A) :
    kadisonKastlerDist
      (Y.map (Unitary.conjStarAlgAut ℂ A u).toAlgEquiv.toLinearMap)
      (Z.map (Unitary.conjStarAlgAut ℂ A u).toAlgEquiv.toLinearMap) =
    kadisonKastlerDist Y Z := by
  simpa only [unitaryConjLinearIsometryEquiv_toLinearMap] using
    kadisonKastlerDist_map_linearIsometryEquiv (unitaryConjLinearIsometryEquiv u) Y Z

/-- Unitary conjugation preserves the Kadison--Kastler distance between $*$-subalgebras of a
unital $C^*$-algebra. -/
theorem kadisonKastlerDist_starSubalgebra_conj_unitary {A : Type*} [CStarAlgebra A]
    (u : unitary A) (B C : StarSubalgebra ℂ A) :
    kadisonKastlerDist
      (B.map (Unitary.conjStarAlgAut ℂ A u).toStarAlgHom).toSubmodule
      (C.map (Unitary.conjStarAlgAut ℂ A u).toStarAlgHom).toSubmodule =
    kadisonKastlerDist B.toSubmodule C.toSubmodule := by
  have hmap (S : StarSubalgebra ℂ A) :
      (S.map (Unitary.conjStarAlgAut ℂ A u).toStarAlgHom).toSubmodule =
        S.toSubmodule.map (Unitary.conjStarAlgAut ℂ A u).toAlgEquiv.toLinearMap := by
    ext x
    change x ∈ S.map (Unitary.conjStarAlgAut ℂ A u).toStarAlgHom ↔
      x ∈ S.toSubmodule.map (Unitary.conjStarAlgAut ℂ A u).toAlgEquiv.toLinearMap
    simp only [StarSubalgebra.mem_map, Submodule.mem_map]
    rfl
  rw [hmap B, hmap C, kadisonKastlerDist_conj_unitary]

end IsometryAndUnitaryInvariance

section ConcreteWitnesses

/-- Non-degenerate concrete witness on $\mathbb{C} \times \mathbb{C}$: the two coordinate axes
$\mathrm{span}_{\mathbb{C}}\{(1, 0)\}$ and $\mathrm{span}_{\mathbb{C}}\{(0, 1)\}$ have
Kadison--Kastler distance $1$. -/
theorem kadisonKastlerDist_span_inl_inr_complexProd :
    kadisonKastlerDist
      (Submodule.span ℂ {((1 : ℂ), (0 : ℂ))})
      (Submodule.span ℂ {((0 : ℂ), (1 : ℂ))}) = 1 := by
  apply le_antisymm (kadisonKastlerDist_le_one _ _)
  have hmem : ((1 : ℂ), (0 : ℂ)) ∈ (Submodule.span ℂ {((1 : ℂ), (0 : ℂ))}).closedUnitBall := by
    rw [mem_closedUnitBall_iff]
    exact ⟨Submodule.subset_span rfl, by simp [Prod.norm_def]⟩
  refine le_trans ?_ (infDist_closedUnitBall_le_kadisonKastlerDist hmem)
  rw [Metric.le_infDist (Submodule.closedUnitBall_nonempty _)]
  intro z hz
  rcases Submodule.mem_span_singleton.mp (mem_closedUnitBall_iff.mp hz).1 with ⟨c, rfl⟩
  rw [dist_eq_norm, Prod.norm_def]
  simp

/-- Concrete witness on $\mathbb{C} \times \mathbb{C}$: the coordinate axis
$\mathrm{span}_{\mathbb{C}}\{(1, 0)\}$ is at Kadison--Kastler distance $0$ from itself. -/
theorem kadisonKastlerDist_span_inl_self_complexProd :
    kadisonKastlerDist
      (Submodule.span ℂ {((1 : ℂ), (0 : ℂ))})
      (Submodule.span ℂ {((1 : ℂ), (0 : ℂ))}) = 0 :=
  kadisonKastlerDist_self _

/-- Parametric concrete witness on $\mathbb{C} \times \mathbb{C}$: for every $r \in [0, 1]$, the
lines $\mathrm{span}_{\mathbb{C}}\{(1, 0)\}$ and $\mathrm{span}_{\mathbb{C}}\{(1, r)\}$ have
Kadison--Kastler distance $r$, showing that the distance attains every value in $[0, 1]$. -/
theorem kadisonKastlerDist_span_inl_tilted_complexProd {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    kadisonKastlerDist
      (Submodule.span ℂ {((1 : ℂ), (0 : ℂ))})
      (Submodule.span ℂ {((1 : ℂ), (r : ℂ))}) = r := by
  apply le_antisymm
  · refine kadisonKastlerDist_le_of_forall_exists_dist_le hr0 ?_ ?_
    · intro y hy
      rcases mem_closedUnitBall_iff.mp hy with ⟨hy_span, hy_norm⟩
      rcases Submodule.mem_span_singleton.mp hy_span with ⟨c, rfl⟩
      have hc : ‖c‖ ≤ 1 := by simpa [Prod.norm_def] using hy_norm
      refine ⟨c • ((1 : ℂ), (r : ℂ)), ?_, ?_⟩
      · rw [mem_closedUnitBall_iff]
        refine ⟨Submodule.smul_mem _ c (Submodule.subset_span rfl), ?_⟩
        rw [Prod.norm_def]
        simp only [Prod.smul_mk, smul_eq_mul, mul_one, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hr0, sup_le_iff]
        exact ⟨hc, by nlinarith [norm_nonneg c]⟩
      · rw [dist_eq_norm, Prod.norm_def]
        simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_sub_mk, sub_self,
          zero_sub, norm_zero, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hr0, sup_le_iff]
        exact ⟨hr0, by nlinarith [norm_nonneg c]⟩
    · intro z hz
      rcases mem_closedUnitBall_iff.mp hz with ⟨hz_span, hz_norm⟩
      rcases Submodule.mem_span_singleton.mp hz_span with ⟨c, rfl⟩
      have hc : ‖c‖ ≤ 1 := by
        rw [Prod.norm_def] at hz_norm
        simp only [Prod.smul_mk, smul_eq_mul, mul_one, sup_le_iff] at hz_norm
        exact hz_norm.1
      refine ⟨c • ((1 : ℂ), (0 : ℂ)), ?_, ?_⟩
      · rw [mem_closedUnitBall_iff]
        refine ⟨Submodule.smul_mem _ c (Submodule.subset_span rfl), ?_⟩
        simpa [Prod.norm_def] using hc
      · rw [dist_eq_norm, Prod.norm_def]
        simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_sub_mk, sub_self,
          sub_zero, norm_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
          sup_le_iff]
        exact ⟨hr0, by nlinarith [norm_nonneg c]⟩
  · rw [kadisonKastlerDist_comm]
    have hmem : ((1 : ℂ), (r : ℂ)) ∈ (Submodule.span ℂ {((1 : ℂ), (r : ℂ))}).closedUnitBall := by
      rw [mem_closedUnitBall_iff]
      refine ⟨Submodule.subset_span rfl, ?_⟩
      rw [Prod.norm_def]
      simp [abs_of_nonneg hr0, hr1]
    refine le_trans ?_ (infDist_closedUnitBall_le_kadisonKastlerDist hmem)
    rw [Metric.le_infDist (Submodule.closedUnitBall_nonempty _)]
    intro y hy
    rcases Submodule.mem_span_singleton.mp (mem_closedUnitBall_iff.mp hy).1 with ⟨c, rfl⟩
    rw [dist_eq_norm, Prod.norm_def]
    simp [abs_of_nonneg hr0]

end ConcreteWitnesses

end Submodule
