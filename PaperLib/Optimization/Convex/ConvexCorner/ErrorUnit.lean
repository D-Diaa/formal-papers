/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Convex.ConvexCorner.Basic
public import Mathlib.Analysis.Convex.EGauge
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import TauCeti.Analysis.Convex.StdSimplex

/-!
# Orthant Error Units, Simplex Support Gaps, and Gauge Infimal Convolution

Reusable convex-analytic infrastructure on $\mathbb{R}_+^V$: downward-closed sets and closures,
probability/subprobability simplices, compact support-function calculus, simplex containment,
error units, direction scores, support excess, extended-gauge sublevels, infimal-convolution
error-unit distances, direction optimality certificates, and canonical $L^2$/$L^\infty$ units.

## Main declarations

All declarations live in `namespace PaperLib.Optimization.ConvexCorner`.

* `PaperLib.Optimization.ConvexCorner.nonnegOrthant`,
  `PaperLib.Optimization.ConvexCorner.IsDownwardClosedOnOrthant`,
  `PaperLib.Optimization.ConvexCorner.downwardClosure`,
  `PaperLib.Optimization.ConvexCorner.downwardClosure_subset_iff`,
  `PaperLib.Optimization.ConvexCorner.isCompact_downwardClosure`,
  `PaperLib.Optimization.ConvexCorner.probSimplex`,
  `PaperLib.Optimization.ConvexCorner.subprobSimplex`: orthant, downward closure, and simplices.
* `PaperLib.Optimization.ConvexCorner.exists_mem_cornerSupportFun_eq_of_isCompact`,
  `PaperLib.Optimization.ConvexCorner.cornerSupportFun_add_set`,
  `PaperLib.Optimization.ConvexCorner.cornerSupportFun_smul_set_of_nonneg`,
  `PaperLib.Optimization.ConvexCorner.continuous_cornerSupportFun_of_isCompact`,
  `PaperLib.Optimization.ConvexCorner.cornerSupportFun_downwardClosure`,
  `PaperLib.Optimization.ConvexCorner.add_smul_self_eq_of_convex`,
  `PaperLib.Optimization.ConvexCorner.subset_iff_forall_probSimplex_cornerSupportFun_le`,
  and `not_subset_of_not_isDownwardClosedOnOrthant_probSimplex_support_le`: compact
  support-function calculus and simplex containment with sharpness witness.
* `PaperLib.Optimization.ConvexCorner.IsErrorUnit`,
  `PaperLib.Optimization.ConvexCorner.IsErrorUnit.exists_pos_le_cornerSupportFun_probSimplex`,
  `forall_probSimplex_cornerSupportFun_pos_iff_exists_smul_subprobSimplex_subset`,
  `PaperLib.Optimization.ConvexCorner.directionScore`,
  `PaperLib.Optimization.ConvexCorner.supportExcess`,
  `PaperLib.Optimization.ConvexCorner.subset_add_smul_iff_forall_directionScore_le`,
  `PaperLib.Optimization.ConvexCorner.isLeast_enlargement_supportExcess`,
  `PaperLib.Optimization.ConvexCorner.supportExcess_eq_zero_iff_subset`: error units and
  enlargement containment.
* `PaperLib.Optimization.ConvexCorner.setOf_egauge_le_ofReal`,
  `PaperLib.Optimization.ConvexCorner.egauge_toReal_eq_gauge_of_isErrorUnit`,
  `PaperLib.Optimization.ConvexCorner.errorUnitDist`,
  `PaperLib.Optimization.ConvexCorner.exists_mem_egauge_sub_eq_errorUnitDist`,
  `PaperLib.Optimization.ConvexCorner.iInf_egauge_sub_eq_errorUnitDist`,
  `PaperLib.Optimization.ConvexCorner.mem_add_smul_iff_errorUnitDist_le`,
  `PaperLib.Optimization.ConvexCorner.lipschitzWith_errorUnitDist`,
  `PaperLib.Optimization.ConvexCorner.supportExcess_eq_sSup_errorUnitDist`,
  `PaperLib.Optimization.ConvexCorner.errorUnitDist_self_eq_max_gauge_sub_one`,
  `PaperLib.Optimization.ConvexCorner.gauge_eq_sSup_probSimplex_div_cornerSupportFun`,
  `PaperLib.Optimization.ConvexCorner.direction_optimality_certificate`: gauge sublevels,
  infimal-convolution distance, directed Hausdorff identity, self-gauge duality, and optimality
  certificates.
* `PaperLib.Optimization.ConvexCorner.l2ErrorUnit`,
  `PaperLib.Optimization.ConvexCorner.isErrorUnit_l2ErrorUnit`,
  `PaperLib.Optimization.ConvexCorner.egauge_l2ErrorUnit`,
  `PaperLib.Optimization.ConvexCorner.cornerSupportFun_l2ErrorUnit`,
  `PaperLib.Optimization.ConvexCorner.isErrorUnit_unitCube`,
  `PaperLib.Optimization.ConvexCorner.egauge_unitCube`,
  `PaperLib.Optimization.ConvexCorner.cornerSupportFun_unitCube_of_nonneg`,
  `PaperLib.Optimization.ConvexCorner.exists_nearest_le_sup_of_isDownwardClosedOnOrthant`,
  `PaperLib.Optimization.ConvexCorner.errorUnitDist_unitCube_eq_infDist`,
  `PaperLib.Optimization.ConvexCorner.exists_nearest_le_euclidean_of_isDownwardClosedOnOrthant`,
  `PaperLib.Optimization.ConvexCorner.errorUnitDist_l2ErrorUnit_eq_infDist`: canonical
  $L^2$/$L^\infty$ error units.

## References

* M. Grötschel, L. Lovász, A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*,
  Springer-Verlag, Berlin (1993), DOI: `10.1007/978-3-642-78240-4`.
* R. T. Rockafellar, *Convex Analysis*, Princeton University Press (1970),
  DOI: `10.1515/9781400873173`.
* D. R. Fulkerson, *Blocking and anti-blocking pairs of polyhedra*, Mathematical Programming 1
  (1971), 168–194, DOI: `10.1007/bf01584085`.
* I. Csiszár, J. Körner, L. Lovász, K. Marton, G. Simonyi, *Entropy splitting for antiblocking
  corners and perfect graphs*, Combinatorica 10 (1990), 27–40, DOI: `10.1007/bf02122693`.
-/

public section

open Filter Set Topology
open scoped Pointwise NNReal ENNReal

namespace PaperLib.Optimization.ConvexCorner

section OrthantAndDownwardClosure

/-- The nonnegative orthant $\{x \in \mathbb{R}^V \mid \forall i,\ 0 \le x_i\}$. -/
@[expose] def nonnegOrthant (V : Type*) : Set (V → ℝ) := {x | ∀ i, 0 ≤ x i}

theorem nonnegOrthant_def (V : Type*) : nonnegOrthant V = {x | ∀ i, 0 ≤ x i} := rfl

@[grind =] theorem mem_nonnegOrthant_iff {V : Type*} {x : V → ℝ} :
    x ∈ nonnegOrthant V ↔ ∀ i, 0 ≤ x i := Iff.rfl

/-- The nonnegative orthant is closed in `V → ℝ`. -/
theorem isClosed_nonnegOrthant (V : Type*) : IsClosed (nonnegOrthant V) := by
  rw [show nonnegOrthant V = ⋂ i : V, {x : V → ℝ | 0 ≤ x i} by
    ext x; simp [mem_nonnegOrthant_iff]]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)

/-- The nonnegative orthant is convex over $\mathbb{R}$. -/
theorem convex_nonnegOrthant (V : Type*) : Convex ℝ (nonnegOrthant V) :=
  fun _ hx _ hy _ _ ha hb _ i ↦ add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

/-- The zero vector belongs to `nonnegOrthant V`. -/
theorem zero_mem_nonnegOrthant (V : Type*) : (0 : V → ℝ) ∈ nonnegOrthant V := fun _ ↦ le_rfl

/-- `nonnegOrthant V` is closed under addition. -/
theorem add_mem_nonnegOrthant {V : Type*} {x y : V → ℝ}
    (hx : x ∈ nonnegOrthant V) (hy : y ∈ nonnegOrthant V) : x + y ∈ nonnegOrthant V :=
  fun i ↦ add_nonneg (hx i) (hy i)

/-- `nonnegOrthant V` is closed under nonnegative scaling. -/
theorem smul_mem_nonnegOrthant {V : Type*} {c : ℝ} {x : V → ℝ}
    (hc : 0 ≤ c) (hx : x ∈ nonnegOrthant V) : c • x ∈ nonnegOrthant V :=
  fun i ↦ mul_nonneg hc (hx i)

/-- A subset $X \subseteq \mathbb{R}^V$ is *downward-closed on the nonnegative orthant* if
$X \subseteq \mathbb{R}_+^V$ and $x \in X$, $0 \le y \le x$ imply $y \in X$. -/
@[expose] def IsDownwardClosedOnOrthant {V : Type*} (X : Set (V → ℝ)) : Prop :=
  X ⊆ nonnegOrthant V ∧ ∀ x ∈ X, ∀ y : V → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ x i) → y ∈ X

theorem isDownwardClosedOnOrthant_def {V : Type*} (X : Set (V → ℝ)) :
    IsDownwardClosedOnOrthant X ↔
      X ⊆ nonnegOrthant V ∧ ∀ x ∈ X, ∀ y : V → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ x i) → y ∈ X := Iff.rfl

@[grind =] theorem isDownwardClosedOnOrthant_iff {V : Type*} {X : Set (V → ℝ)} :
    IsDownwardClosedOnOrthant X ↔
      X ⊆ nonnegOrthant V ∧ ∀ x ∈ X, ∀ y : V → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ x i) → y ∈ X := Iff.rfl

theorem IsDownwardClosedOnOrthant.subset_nonnegOrthant {V : Type*} {X : Set (V → ℝ)}
    (hX : IsDownwardClosedOnOrthant X) : X ⊆ nonnegOrthant V := hX.1

theorem IsDownwardClosedOnOrthant.nonneg {V : Type*} {X : Set (V → ℝ)}
    (hX : IsDownwardClosedOnOrthant X) {x : V → ℝ} (hx : x ∈ X) : ∀ i, 0 ≤ x i := hX.1 hx

theorem IsDownwardClosedOnOrthant.down_closed {V : Type*} {X : Set (V → ℝ)}
    (hX : IsDownwardClosedOnOrthant X) {x : V → ℝ} (hx : x ∈ X) {y : V → ℝ}
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ x i) : y ∈ X := hX.2 x hx y hy

/-- Every nonempty downward-closed subset on the orthant contains `0`. -/
theorem IsDownwardClosedOnOrthant.zero_mem {V : Type*} {X : Set (V → ℝ)}
    (hX : IsDownwardClosedOnOrthant X) (hne : X.Nonempty) : (0 : V → ℝ) ∈ X :=
  let ⟨_, hx⟩ := hne; hX.down_closed hx fun i ↦ ⟨le_rfl, hX.nonneg hx i⟩

/-- Binary intersection preserves `IsDownwardClosedOnOrthant`. -/
theorem IsDownwardClosedOnOrthant.inter {V : Type*} {X Y : Set (V → ℝ)}
    (hX : IsDownwardClosedOnOrthant X) (hY : IsDownwardClosedOnOrthant Y) :
    IsDownwardClosedOnOrthant (X ∩ Y) :=
  ⟨fun _ hx ↦ hX.1 hx.1, fun _ hx _ hy ↦ ⟨hX.down_closed hx.1 hy, hY.down_closed hx.2 hy⟩⟩

/-- Downward-closedness on the orthant is preserved under Minkowski addition. -/
theorem IsDownwardClosedOnOrthant.add {V : Type*} {X Y : Set (V → ℝ)}
    (hX : IsDownwardClosedOnOrthant X) (hY : IsDownwardClosedOnOrthant Y) :
    IsDownwardClosedOnOrthant (X + Y) := by
  refine ⟨by rintro _ ⟨x, hx, y, hy, rfl⟩; exact add_mem_nonnegOrthant (hX.1 hx) (hY.1 hy), ?_⟩
  rintro _ ⟨x, hx, y, hy, rfl⟩ w hw
  refine ⟨fun i ↦ min (w i) (x i),
    hX.down_closed hx fun i ↦ ⟨le_min (hw i).1 (hX.nonneg hx i), min_le_right _ _⟩,
    fun i ↦ w i - min (w i) (x i), hY.down_closed hy fun i ↦ ⟨sub_nonneg.2 (min_le_left _ _), ?_⟩,
    funext fun i ↦ add_sub_cancel _ _⟩
  rcases le_total (w i) (x i) with hwx | hxw
  · simp [min_eq_left hwx, hY.nonneg hy i]
  · simp only [min_eq_right hxw]; have hle := (hw i).2; simp only [Pi.add_apply] at hle; linarith

/-- Downward-closedness on the orthant is preserved under nonnegative scaling. -/
theorem IsDownwardClosedOnOrthant.smul {V : Type*} {X : Set (V → ℝ)}
    (hX : IsDownwardClosedOnOrthant X) {c : ℝ} (hc : 0 ≤ c) :
    IsDownwardClosedOnOrthant (c • X) := by
  refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact smul_mem_nonnegOrthant hc (hX.1 hx), ?_⟩
  rintro _ ⟨x, hx, rfl⟩ y hy
  rcases hc.eq_or_lt with rfl | hc_pos
  · exact ⟨x, hx, funext fun i ↦ by
      have h1 := (hy i).1; have h2 := (hy i).2; simp only [zero_smul, Pi.zero_apply] at h2 ⊢
      linarith⟩
  · refine ⟨c⁻¹ • y, hX.down_closed hx fun i ↦ ⟨mul_nonneg (inv_nonneg.2 hc_pos.le) (hy i).1,
      (mul_le_mul_of_nonneg_left (hy i).2 (inv_nonneg.2 hc_pos.le)).trans_eq
        (inv_mul_cancel_left₀ hc_pos.ne' (x i))⟩,
      by ext i; simp [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hc_pos.ne']⟩

/-- Every convex corner is downward-closed on the nonnegative orthant. -/
theorem IsConvexCorner.isDownwardClosedOnOrthant {V : Type*} {C : Set (V → ℝ)}
    (hC : IsConvexCorner C) : IsDownwardClosedOnOrthant C := ⟨hC.nonneg, hC.down_closed⟩

/-- The unit cube $[0, 1]^V$ is downward-closed on the nonnegative orthant. -/
theorem isDownwardClosedOnOrthant_unitCube (V : Type*) :
    IsDownwardClosedOnOrthant (unitCube V) := (isConvexCorner_unitCube V).isDownwardClosedOnOrthant

/-- Non-vacuity witness: `[0, 1]^2` is downward-closed on the nonnegative orthant. -/
theorem isDownwardClosedOnOrthant_unitCube_fin_two :
    IsDownwardClosedOnOrthant (unitCube (Fin 2)) := isDownwardClosedOnOrthant_unitCube (Fin 2)

/-- Non-tautology witness: `{(1, 1)}` in `Fin 2 → ℝ` is not downward-closed on the orthant. -/
theorem not_isDownwardClosedOnOrthant_singleton_one :
    ¬ IsDownwardClosedOnOrthant ({(fun _ : Fin 2 ↦ (1 : ℝ))} : Set (Fin 2 → ℝ)) := fun h ↦ by
  have h00 := congrFun (Set.mem_singleton_iff.1 (h.zero_mem ⟨fun _ ↦ 1, Set.mem_singleton _⟩)) 0
  norm_num at h00

/-- The *downward closure* of $X \subseteq \mathbb{R}^V$ in $\mathbb{R}_+^V$:
$\{y \in \mathbb{R}_+^V \mid \exists x \in X,\ \forall i,\ y_i \le x_i\}$. -/
@[expose] def downwardClosure {V : Type*} (X : Set (V → ℝ)) : Set (V → ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ ∃ x ∈ X, ∀ i, y i ≤ x i}

theorem downwardClosure_def {V : Type*} (X : Set (V → ℝ)) :
    downwardClosure X = {y | (∀ i, 0 ≤ y i) ∧ ∃ x ∈ X, ∀ i, y i ≤ x i} := rfl

@[grind =] theorem mem_downwardClosure_iff {V : Type*} {X : Set (V → ℝ)} {y : V → ℝ} :
    y ∈ downwardClosure X ↔ (∀ i, 0 ≤ y i) ∧ ∃ x ∈ X, ∀ i, y i ≤ x i := Iff.rfl

/-- Every subset of `nonnegOrthant V` is contained in its downward closure. -/
theorem subset_downwardClosure {V : Type*} {X : Set (V → ℝ)} (hX : X ⊆ nonnegOrthant V) :
    X ⊆ downwardClosure X := fun x hx ↦ ⟨hX hx, x, hx, fun _ ↦ le_rfl⟩

/-- Monotonicity of `downwardClosure` with respect to set inclusion. -/
theorem downwardClosure_mono {V : Type*} {X Y : Set (V → ℝ)} (h : X ⊆ Y) :
    downwardClosure X ⊆ downwardClosure Y := fun _ ⟨hy0, x, hx, hyx⟩ ↦ ⟨hy0, x, h hx, hyx⟩

/-- `downwardClosure X` is always downward-closed on the nonnegative orthant. -/
theorem isDownwardClosedOnOrthant_downwardClosure {V : Type*} (X : Set (V → ℝ)) :
    IsDownwardClosedOnOrthant (downwardClosure X) :=
  ⟨fun _ hy ↦ hy.1, fun _ ⟨_, x, hx, hyx⟩ _ hz ↦
    ⟨fun i ↦ (hz i).1, x, hx, fun i ↦ (hz i).2.trans (hyx i)⟩⟩

/-- `downwardClosure` fixes every set satisfying `IsDownwardClosedOnOrthant`. -/
theorem downwardClosure_eq_self_of_isDownwardClosedOnOrthant {V : Type*} {X : Set (V → ℝ)}
    (hX : IsDownwardClosedOnOrthant X) : downwardClosure X = X :=
  Subset.antisymm (fun _ ⟨hy0, _, hx, hyx⟩ ↦ hX.down_closed hx fun i ↦ ⟨hy0 i, hyx i⟩)
    (subset_downwardClosure hX.subset_nonnegOrthant)

/-- **Galois connection**: for $X \subseteq \mathbb{R}_+^V$ and downward-closed
$S \subseteq \mathbb{R}_+^V$, `downwardClosure X ⊆ S ↔ X ⊆ S`. -/
theorem downwardClosure_subset_iff {V : Type*} {X S : Set (V → ℝ)}
    (hX : X ⊆ nonnegOrthant V) (hS : IsDownwardClosedOnOrthant S) :
    downwardClosure X ⊆ S ↔ X ⊆ S :=
  ⟨fun h ↦ (subset_downwardClosure hX).trans h, fun h ↦
    (downwardClosure_mono h).trans (downwardClosure_eq_self_of_isDownwardClosedOnOrthant hS).subset⟩

/-- The downward closure of a convex set is convex. -/
theorem convex_downwardClosure {V : Type*} {X : Set (V → ℝ)} (hX : Convex ℝ X) :
    Convex ℝ (downwardClosure X) := by
  rintro y₁ ⟨hy₁, x₁, hx₁, hle₁⟩ y₂ ⟨hy₂, x₂, hx₂, hle₂⟩ a b ha hb hab
  exact ⟨fun i ↦ add_nonneg (mul_nonneg ha (hy₁ i)) (mul_nonneg hb (hy₂ i)),
    a • x₁ + b • x₂, hX hx₁ hx₂ ha hb hab, fun i ↦
      add_le_add (mul_le_mul_of_nonneg_left (hle₁ i) ha) (mul_le_mul_of_nonneg_left (hle₂ i) hb)⟩

/-- The downward closure of a compact subset of $\mathbb{R}_+^V$ is compact. -/
theorem isCompact_downwardClosure {V : Type*} {X : Set (V → ℝ)}
    (hX : IsCompact X) (hX_nn : X ⊆ nonnegOrthant V) : IsCompact (downwardClosure X) := by
  classical
  let φ : (V → ℝ) × (V → ℝ) → (V → ℝ) := fun p i ↦ p.2 i * p.1 i
  have himg : φ '' (X ×ˢ unitCube V) = downwardClosure X := by
    ext y; refine ⟨by rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩; exact
      ⟨fun i ↦ mul_nonneg (mem_unitCube_iff.1 ht i).1 (hX_nn hx i), x, hx, fun i ↦ by
        simpa using mul_le_mul_of_nonneg_right (mem_unitCube_iff.1 ht i).2 (hX_nn hx i)⟩, ?_⟩
    rintro ⟨hy0, x, hx, hyx⟩
    refine ⟨(x, fun i ↦ if x i = 0 then 0 else y i / x i), ⟨hx, mem_unitCube_iff.2 fun i ↦ ?_⟩,
      funext fun i ↦ ?_⟩
    · dsimp only
      split_ifs with h0
      · exact ⟨le_rfl, zero_le_one⟩
      · have hxpos := lt_of_le_of_ne (hX_nn hx i) (Ne.symm h0)
        exact ⟨div_nonneg (hy0 i) hxpos.le, (div_le_one hxpos).2 (hyx i)⟩
    · simp only [φ]; split_ifs with h0
      · rw [zero_mul]; exact (le_antisymm ((hyx i).trans_eq h0) (hy0 i)).symm
      · exact div_mul_cancel₀ (y i) h0
  rw [← himg]; exact (hX.prod (isCompact_unitCube V)).image (continuous_pi fun i ↦
    ((continuous_apply i).comp continuous_snd).mul ((continuous_apply i).comp continuous_fst))

/-- Minkowski addition of two nonnegative multiples of a convex set merges the scalars. -/
theorem add_smul_self_eq_of_convex {V : Type*} {S : Set (V → ℝ)} (hS : Convex ℝ S)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a • S + b • S = (a + b) • S := (hS.add_smul ha hb).symm

/-- Sublevel characterization of `egauge ℝ≥0 E`: for compact convex $E \subseteq \mathbb{R}^V$
containing `0` and $\varepsilon \ge 0$, $\{z \mid \gamma_E(z) \le \varepsilon\} = \varepsilon E$. -/
theorem setOf_egauge_le_ofReal {V : Type*} {E : Set (V → ℝ)}
    (hE_comp : IsCompact E) (hE_conv : Convex ℝ E) (hE0 : (0 : V → ℝ) ∈ E)
    {ε : ℝ} (hε : 0 ≤ ε) : {z : V → ℝ | egauge ℝ≥0 E z ≤ ENNReal.ofReal ε} = ε • E := by
  ext z; simp only [Set.mem_ofPred_eq]; refine ⟨fun hle ↦ ?_, ?_⟩
  swap
  · rintro ⟨e, he, rfl⟩
    change egauge ℝ≥0 E ((⟨ε, hε⟩ : ℝ≥0) • e) ≤ ENNReal.ofReal ε
    refine (egauge_le_of_mem_smul (𝕜 := ℝ≥0) (c := ⟨ε, hε⟩) ⟨e, he, rfl⟩).trans_eq ?_
    rw [ENNReal.ofReal_eq_coe_nnreal hε]; rfl
  have hex : ∀ n : ℕ, ∃ e ∈ E, (ε + 1 / ((n : ℝ) + 1)) • e = z := fun n ↦ by
    set lam : ℝ := ε + 1 / ((n : ℝ) + 1); have hlam_pos : 0 < lam := by positivity
    obtain ⟨c, ⟨e, he, rfl⟩, hc_lt⟩ := egauge_lt_iff.1 (hle.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hlam_pos).2 (lt_add_of_pos_right ε (by positivity))))
    have hc_le : (c : ℝ) ≤ lam :=
      ((ENNReal.ofReal_lt_ofReal_iff hlam_pos).1 (ENNReal.ofReal_coe_nnreal ▸
        (by simpa [eNorm] using hc_lt : ((c : ℝ≥0) : ℝ≥0∞) < ENNReal.ofReal lam))).le
    exact ⟨((c : ℝ) / lam) • e, hE_conv.smul_mem_of_zero_mem hE0 he
      ⟨div_nonneg c.coe_nonneg hlam_pos.le, (div_le_one hlam_pos).2 hc_le⟩,
      by rw [smul_smul, mul_div_cancel₀ _ hlam_pos.ne']; rfl⟩
  choose e he_mem he_eq using hex
  rcases hε.eq_or_lt with rfl | hε_pos
  · refine ⟨0, hE0, (zero_smul ℝ (0 : V → ℝ)).trans (funext fun i ↦
      eq_of_abs_sub_le_all fun δ hδ ↦ ?_)⟩
    obtain ⟨R, hR⟩ := (hE_comp.image (continuous_apply i)).isBounded.subset_closedBall 0
    obtain ⟨n, hn⟩ := exists_nat_gt (max R 0 / δ)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have he_le : |e n i| ≤ R := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hR ⟨e n, he_mem n, rfl⟩
    have heR : |e n i| ≤ max R 0 := he_le.trans (le_max_left R 0)
    have hzi : z i = (1 / ((n : ℝ) + 1)) * e n i := by
      simpa [Pi.smul_apply, smul_eq_mul] using (congrFun (he_eq n) i).symm
    rw [Pi.zero_apply, zero_sub, abs_neg, hzi, abs_mul, abs_of_pos (one_div_pos.2 hn_pos)]
    exact (mul_le_mul_of_nonneg_left heR (by positivity)).trans ((one_div_mul_eq_div _ _).trans_le
      ((div_le_iff₀ hn_pos).2 (by linarith [(div_lt_iff₀ hδ).1 hn])))
  · have hden : Tendsto (fun n : ℕ ↦ ε + 1 / ((n : ℝ) + 1)) atTop (𝓝 ε) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := ε)).add tendsto_one_div_add_atTop_nhds_zero_nat
    have htend : Tendsto (fun n : ℕ ↦ (ε / (ε + 1 / ((n : ℝ) + 1))) • z) atTop (𝓝 z) :=
      tendsto_pi_nhds.2 fun i ↦ by simpa [div_self hε_pos.ne'] using
        ((tendsto_const_nhds (x := ε)).div hden hε_pos.ne').mul_const (z i)
    refine (hE_comp.image (continuous_const_smul ε)).isClosed.mem_of_tendsto htend
      (Filter.Eventually.of_forall fun n ↦ ⟨e n, he_mem n, ?_⟩)
    rw [← he_eq n, smul_smul, div_mul_cancel₀ _ (by positivity : ε + 1 / ((n : ℝ) + 1) ≠ 0)]

private lemma egauge_le_ofReal_iff_mem_smul {V : Type*} {E : Set (V → ℝ)}
    (hE_comp : IsCompact E) (hE_conv : Convex ℝ E) (hE0 : (0 : V → ℝ) ∈ E)
    {z : V → ℝ} {ε : ℝ} (hε : 0 ≤ ε) :
    egauge ℝ≥0 E z ≤ ENNReal.ofReal ε ↔ z ∈ ε • E :=
  Set.ext_iff.1 (setOf_egauge_le_ofReal hE_comp hE_conv hE0 hε) z

/-- Outside the nonnegative orthant, the extended gauge of any $E \subseteq \mathbb{R}_+^V$
equals `⊤`. -/
theorem egauge_eq_top_of_notMem_nonnegOrthant {V : Type*} {E : Set (V → ℝ)}
    (hE_nn : E ⊆ nonnegOrthant V) {z : V → ℝ} (hz : z ∉ nonnegOrthant V) :
    egauge ℝ≥0 E z = ⊤ :=
  egauge_eq_top.2 fun c ⟨_, he, hce⟩ ↦ hz (hce ▸ smul_mem_nonnegOrthant c.coe_nonneg (hE_nn he))

private lemma egauge_eq_ofReal_of_le_iff {V : Type*} {E : Set (V → ℝ)} {z : V → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hiff : ∀ ε : ℝ, 0 ≤ ε → (egauge ℝ≥0 E z ≤ ENNReal.ofReal ε ↔ r ≤ ε)) :
    egauge ℝ≥0 E z = ENNReal.ofReal r := by
  have hle := (hiff r hr).2 le_rfl
  have hne := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  exact le_antisymm hle ((ENNReal.ofReal_toReal hne).symm ▸ ENNReal.ofReal_le_ofReal
    ((hiff _ ENNReal.toReal_nonneg).1 (by rw [ENNReal.ofReal_toReal hne])))

/-- Extended gauge of `unitCube V` outside $\mathbb{R}_+^V$ equals `⊤`. -/
theorem egauge_unitCube_of_notMem {V : Type*} {z : V → ℝ} (hz : z ∉ nonnegOrthant V) :
    egauge ℝ≥0 (unitCube V) z = ⊤ :=
  egauge_eq_top_of_notMem_nonnegOrthant (isDownwardClosedOnOrthant_unitCube V).1 hz

end OrthantAndDownwardClosure

section Simplices

/-- The probability simplex $\triangle_V := \{w \in \mathbb{R}_+^V \mid \sum_i w_i = 1\}$. -/
@[expose] def probSimplex (V : Type*) [Fintype V] : Set (V → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

/-- The subprobability simplex
$\triangle_V^\le := \{p \in \mathbb{R}_+^V \mid \sum_i p_i \le 1\}$. -/
@[expose] def subprobSimplex (V : Type*) [Fintype V] : Set (V → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i ≤ 1}

variable {V : Type*} [Fintype V]

theorem probSimplex_def : probSimplex V = {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := rfl

@[grind =] theorem mem_probSimplex_iff {w : V → ℝ} :
    w ∈ probSimplex V ↔ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 := Iff.rfl

theorem subprobSimplex_def : subprobSimplex V = {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i ≤ 1} := rfl

@[grind =] theorem mem_subprobSimplex_iff {p : V → ℝ} :
    p ∈ subprobSimplex V ↔ (∀ i, 0 ≤ p i) ∧ ∑ i, p i ≤ 1 := Iff.rfl

/-- Bridge between `probSimplex V` and the weight vectors of `Convexity.StdSimplex ℝ V`. -/
theorem probSimplex_eq_range_stdSimplex_weights :
    probSimplex V = Set.range (fun t : Convexity.StdSimplex ℝ V ↦ ⇑t.weights) := by
  ext w; rw [mem_probSimplex_iff, Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]

/-- The probability simplex $\triangle_V$ is compact. -/
theorem isCompact_probSimplex : IsCompact (probSimplex V) := by
  rw [probSimplex_eq_range_stdSimplex_weights]
  exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ V).continuous

/-- The probability simplex $\triangle_V$ is convex. -/
theorem convex_probSimplex : Convex ℝ (probSimplex V) := by
  rw [probSimplex_eq_range_stdSimplex_weights]
  exact Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ V

/-- Standard basis vectors belong to `probSimplex V`. -/
theorem single_mem_probSimplex [DecidableEq V] (i : V) : Pi.single i (1 : ℝ) ∈ probSimplex V :=
  ⟨fun j ↦ by rcases eq_or_ne j i with rfl | h <;> simp [*], by simp⟩

/-- Standard basis vectors belong to `subprobSimplex V`. -/
theorem single_mem_subprobSimplex [DecidableEq V] (i : V) :
    Pi.single i (1 : ℝ) ∈ subprobSimplex V :=
  ⟨(single_mem_probSimplex i).1, (single_mem_probSimplex i).2.le⟩

/-- On a nonempty finite index type, `probSimplex V` is nonempty. -/
theorem probSimplex_nonempty [Nonempty V] : (probSimplex V).Nonempty := by
  classical obtain ⟨i₀⟩ := ‹Nonempty V›; exact ⟨Pi.single i₀ (1 : ℝ), single_mem_probSimplex i₀⟩

/-- `probSimplex V` is contained in `subprobSimplex V`. -/
theorem probSimplex_subset_subprobSimplex : probSimplex V ⊆ subprobSimplex V :=
  fun _ hw ↦ ⟨hw.1, hw.2.le⟩

/-- `subprobSimplex V` is contained in `unitCube V`. -/
theorem subprobSimplex_subset_unitCube : subprobSimplex V ⊆ unitCube V := fun _ hp ↦
  mem_unitCube_iff.2 fun i ↦
    ⟨hp.1 i, (Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ i)).trans hp.2⟩

/-- `probSimplex V` is contained in `unitCube V`. -/
theorem probSimplex_subset_unitCube : probSimplex V ⊆ unitCube V :=
  probSimplex_subset_subprobSimplex.trans subprobSimplex_subset_unitCube

/-- The zero vector belongs to `subprobSimplex V`. -/
theorem zero_mem_subprobSimplex : (0 : V → ℝ) ∈ subprobSimplex V := ⟨fun _ ↦ le_rfl, by simp⟩

/-- The subprobability simplex $\triangle_V^\le$ is compact. -/
theorem isCompact_subprobSimplex : IsCompact (subprobSimplex V) :=
  (isCompact_unitCube V).of_isClosed_subset ((isClosed_nonnegOrthant V).inter
    (isClosed_le (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const))
    subprobSimplex_subset_unitCube

/-- The subprobability simplex $\triangle_V^\le$ is convex. -/
theorem convex_subprobSimplex : Convex ℝ (subprobSimplex V) := fun p hp q hq a b ha hb hab ↦
  ⟨fun i ↦ add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), by
    have hsum : ∑ i, (a • p + b • q) i = a * ∑ i, p i + b * ∑ i, q i := by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left hp.2 ha, mul_le_mul_of_nonneg_left hq.2 hb]⟩

/-- The subprobability simplex $\triangle_V^\le$ is downward-closed on $\mathbb{R}_+^V$. -/
theorem isDownwardClosedOnOrthant_subprobSimplex :
    IsDownwardClosedOnOrthant (subprobSimplex V) :=
  ⟨fun _ hp ↦ hp.1, fun _ hp _ hy ↦
    ⟨fun i ↦ (hy i).1, (Finset.sum_le_sum fun i _ ↦ (hy i).2).trans hp.2⟩⟩

private lemma exists_pos_of_mem_probSimplex {w : V → ℝ} (hw : w ∈ probSimplex V) :
    ∃ i : V, 0 < w i := by
  by_contra hall; push Not at hall
  linarith [hw.2, Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) ↦ le_antisymm (hall i) (hw.1 i)]

end Simplices

section CompactSupportAndContainment

variable {V : Type*} [Fintype V]

private lemma exists_isMaxOn_eq_csSup {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) {f : α → ℝ} (hf : ContinuousOn f K) :
    ∃ x ∈ K, IsMaxOn f K x ∧ f x = sSup (f '' K) := by
  obtain ⟨x, hx, hmax⟩ := hK_comp.exists_isMaxOn hK_ne hf
  exact ⟨x, hx, hmax, le_antisymm
    (le_csSup (hK_comp.image_of_continuousOn hf).bddAbove ⟨x, hx, rfl⟩)
    (csSup_le (hK_ne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy))⟩

private lemma lipschitzWith_of_sub_le {α : Type*} [PseudoMetricSpace α] {f : α → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hbound : ∀ x y, f x - f y ≤ K * dist x y) :
    LipschitzWith (⟨K, hK⟩ : ℝ≥0) f :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, abs_le]; have hyx := dist_comm y x ▸ hbound y x
    exact ⟨by change -(K * dist x y) ≤ _; linarith, hbound x y⟩

private lemma inner_sum_sub_le_dist {w x y : V → ℝ} (hw : w ∈ probSimplex V) :
    ∑ i, w i * x i - ∑ i, w i * y i ≤ dist x y := by
  calc ∑ i, w i * x i - ∑ i, w i * y i = ∑ i, w i * (x i - y i) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i, w i * dist x y := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (Real.dist_eq (x i) (y i) ▸ dist_le_pi_dist x y i)) (hw.1 i)
    _ = dist x y := by rw [← Finset.sum_mul, hw.2, one_mul]

private lemma continuous_inner_sum (w : V → ℝ) : Continuous (fun x : V → ℝ ↦ ∑ i, w i * x i) :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)

private lemma bddAbove_inner_sum_image {A : Set (V → ℝ)} (hA : IsCompact A) (w : V → ℝ) :
    BddAbove ((fun x : V → ℝ ↦ ∑ i, w i * x i) '' A) :=
  (hA.image (continuous_inner_sum w)).bddAbove

/-- The support function of a nonempty compact set is attained at some point of the set. -/
theorem exists_mem_cornerSupportFun_eq_of_isCompact {A : Set (V → ℝ)}
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A) (w : V → ℝ) :
    ∃ x ∈ A, ∑ i, w i * x i = cornerSupportFun A w :=
  let ⟨x, hx, _, heq⟩ := exists_isMaxOn_eq_csSup hA_ne hA_comp (continuous_inner_sum w).continuousOn
  ⟨x, hx, heq⟩

/-- Every element of a compact set bounds `cornerSupportFun` from below. -/
theorem le_cornerSupportFun_of_isCompact {A : Set (V → ℝ)} (hA_comp : IsCompact A)
    {x : V → ℝ} (hx : x ∈ A) (w : V → ℝ) : ∑ i, w i * x i ≤ cornerSupportFun A w :=
  le_csSup (bddAbove_inner_sum_image hA_comp w) ⟨x, hx, rfl⟩

/-- Upper-bound characterization of `cornerSupportFun` for a nonempty compact set. -/
theorem cornerSupportFun_le_iff_of_isCompact {A : Set (V → ℝ)}
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A) {w : V → ℝ} {r : ℝ} :
    cornerSupportFun A w ≤ r ↔ ∀ x ∈ A, ∑ i, w i * x i ≤ r := by
  rw [cornerSupportFun_def, csSup_le_iff (bddAbove_inner_sum_image hA_comp w) (hA_ne.image _)]
  exact ⟨fun h x hx ↦ h _ ⟨x, hx, rfl⟩, by rintro h _ ⟨x, hx, rfl⟩; exact h x hx⟩

@[simp] theorem cornerSupportFun_singleton (x w : V → ℝ) :
    cornerSupportFun {x} w = ∑ i, w i * x i := by
  rw [cornerSupportFun_def, Set.image_singleton, csSup_singleton]

/-- Set-inclusion monotonicity of `cornerSupportFun` for nonempty `A` and compact `B`. -/
theorem cornerSupportFun_mono_set {A B : Set (V → ℝ)}
    (hA_ne : A.Nonempty) (hB_comp : IsCompact B) (hAB : A ⊆ B) (w : V → ℝ) :
    cornerSupportFun A w ≤ cornerSupportFun B w :=
  csSup_le_csSup (bddAbove_inner_sum_image hB_comp w) (hA_ne.image _) (Set.image_mono hAB)

/-- Additivity of `cornerSupportFun` under Minkowski addition of nonempty compact sets. -/
theorem cornerSupportFun_add_set {A B : Set (V → ℝ)}
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A)
    (hB_ne : B.Nonempty) (hB_comp : IsCompact B) (w : V → ℝ) :
    cornerSupportFun (A + B) w = cornerSupportFun A w + cornerSupportFun B w := by
  obtain ⟨a, ha, ha_eq⟩ := exists_mem_cornerSupportFun_eq_of_isCompact hA_ne hA_comp w
  obtain ⟨b, hb, hb_eq⟩ := exists_mem_cornerSupportFun_eq_of_isCompact hB_ne hB_comp w
  have hsum : ∀ x y : V → ℝ, ∑ i, w i * (x + y) i = ∑ i, w i * x i + ∑ i, w i * y i :=
    fun _ _ ↦ by simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  refine le_antisymm ?_ ?_
  · refine (cornerSupportFun_le_iff_of_isCompact (hA_ne.add hB_ne) (hA_comp.add hB_comp)).2 ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [hsum]
    exact add_le_add (le_cornerSupportFun_of_isCompact hA_comp hx w)
      (le_cornerSupportFun_of_isCompact hB_comp hy w)
  · rw [← ha_eq, ← hb_eq, ← hsum]
    exact le_cornerSupportFun_of_isCompact (hA_comp.add hB_comp) (Set.add_mem_add ha hb) w

/-- Positive homogeneity of `cornerSupportFun` under nonnegative scaling of the set. -/
theorem cornerSupportFun_smul_set_of_nonneg {A : Set (V → ℝ)}
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A) {c : ℝ} (hc : 0 ≤ c) (w : V → ℝ) :
    cornerSupportFun (c • A) w = c * cornerSupportFun A w := by
  obtain ⟨a, ha, ha_eq⟩ := exists_mem_cornerSupportFun_eq_of_isCompact hA_ne hA_comp w
  have hmul : ∀ x : V → ℝ, ∑ i, w i * (c • x) i = c * ∑ i, w i * x i := fun _ ↦ by
    simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  refine le_antisymm ?_ ?_
  · refine (cornerSupportFun_le_iff_of_isCompact hA_ne.smul_set
      (hA_comp.image (continuous_const_smul c))).2 ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [hmul]
    exact mul_le_mul_of_nonneg_left (le_cornerSupportFun_of_isCompact hA_comp hx w) hc
  · rw [← ha_eq, ← hmul]
    exact le_cornerSupportFun_of_isCompact
      (hA_comp.image (continuous_const_smul c)) (Set.smul_mem_smul_set ha) w

/-- Positive homogeneity of `cornerSupportFun` in the weight vector for nonempty compact `A`. -/
theorem cornerSupportFun_smul_of_isCompact {A : Set (V → ℝ)}
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A) {c : ℝ} (hc : 0 ≤ c) (w : V → ℝ) :
    cornerSupportFun A (c • w) = c * cornerSupportFun A w := by
  obtain ⟨a, ha, ha_eq⟩ := exists_mem_cornerSupportFun_eq_of_isCompact hA_ne hA_comp w
  have hmul : ∀ x : V → ℝ, ∑ i, (c • w) i * x i = c * ∑ i, w i * x i := fun _ ↦ by
    simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  refine le_antisymm ((cornerSupportFun_le_iff_of_isCompact hA_ne hA_comp).2 fun x hx ↦
      hmul x ▸ mul_le_mul_of_nonneg_left (le_cornerSupportFun_of_isCompact hA_comp hx w) hc)
    (by rw [← ha_eq, ← hmul]; exact le_cornerSupportFun_of_isCompact hA_comp ha (c • w))

/-- The support function of a nonempty compact set is continuous. -/
theorem continuous_cornerSupportFun_of_isCompact {A : Set (V → ℝ)}
    (hA_ne : A.Nonempty) (hA_comp : IsCompact A) : Continuous (cornerSupportFun A) := by
  obtain ⟨R, hR⟩ := hA_comp.isBounded.subset_closedBall (0 : V → ℝ)
  refine (lipschitzWith_of_sub_le (K := (Fintype.card V : ℝ) * max R 0) (by positivity)
    fun w₁ w₂ ↦ ?_).continuous
  obtain ⟨x, hx, hx_eq⟩ := exists_mem_cornerSupportFun_eq_of_isCompact hA_ne hA_comp w₁
  have hx_le : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  have hx_norm : ‖x‖ ≤ max R 0 := hx_le.trans (le_max_left _ _)
  calc cornerSupportFun A w₁ - cornerSupportFun A w₂
      ≤ ∑ i, w₁ i * x i - ∑ i, w₂ i * x i := by
        linarith [le_cornerSupportFun_of_isCompact hA_comp hx w₂]
    _ = ∑ i, (w₁ i - w₂ i) * x i := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ _i : V, dist w₁ w₂ * max R 0 := Finset.sum_le_sum fun i _ ↦
        ((le_abs_self _).trans_eq (abs_mul _ _)).trans (mul_le_mul
          (Real.dist_eq (w₁ i) (w₂ i) ▸ dist_le_pi_dist w₁ w₂ i)
          ((Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i).trans hx_norm) (abs_nonneg _) dist_nonneg)
    _ = (Fintype.card V : ℝ) * max R 0 * dist w₁ w₂ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Taking the downward closure preserves `cornerSupportFun` in nonnegative directions. -/
theorem cornerSupportFun_downwardClosure {X : Set (V → ℝ)}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hX_nn : X ⊆ nonnegOrthant V)
    {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) :
    cornerSupportFun (downwardClosure X) w = cornerSupportFun X w := by
  have hdc_comp := isCompact_downwardClosure hX_comp hX_nn
  refine le_antisymm ((cornerSupportFun_le_iff_of_isCompact
    (hX_ne.mono (subset_downwardClosure hX_nn)) hdc_comp).2 fun _ ⟨_, _, hx, hyx⟩ ↦
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hyx i) (hw i)).trans
        (le_cornerSupportFun_of_isCompact hX_comp hx w))
    (cornerSupportFun_mono_set hX_ne hdc_comp (subset_downwardClosure hX_nn) w)

private lemma isMinOn_sq_sum_inner_nonpos {B : Set (V → ℝ)} (hB_conv : Convex ℝ B)
    {x q : V → ℝ} (hqB : q ∈ B) (hmin : IsMinOn (fun b ↦ ∑ i, (x i - b i) ^ 2) B q)
    {b : V → ℝ} (hb : b ∈ B) : ∑ i, (x i - q i) * (b i - q i) ≤ 0 := by
  set p := ∑ i, (x i - q i) * (b i - q i); set Q := ∑ i, (b i - q i) ^ 2
  by_contra hp_pos; push Not at hp_pos
  have hQ_pos : 0 < Q := by
    by_contra hQ0; push Not at hQ0
    have hb_eq : ∀ i, b i - q i = 0 := fun i ↦ sq_eq_zero_iff.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).1
        (le_antisymm hQ0 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) i (Finset.mem_univ i))
    linarith [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) ↦
      show (x i - q i) * (b i - q i) = 0 by rw [hb_eq i, mul_zero]]
  set t := min 1 (p / Q); have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hp_pos hQ_pos)
  have hle : ∑ i, (x i - q i) ^ 2 ≤ ∑ i, (x i - ((1 - t) • q + t • b) i) ^ 2 :=
    hmin (hB_conv hqB hb (sub_nonneg.2 (min_le_left _ _)) ht_pos.le (sub_add_cancel 1 t))
  have hident : ∑ i, (x i - ((1 - t) • q + t • b) i) ^ 2 =
      (∑ i, (x i - q i) ^ 2) - 2 * t * p + t ^ 2 * Q := by
    simp only [p, Q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have htQ : t * Q ≤ p := (mul_le_mul_of_nonneg_right (min_le_right 1 (p / Q)) hQ_pos.le).trans_eq
    (div_mul_cancel₀ p hQ_pos.ne')
  nlinarith [mul_le_mul_of_nonneg_left htQ ht_pos.le]

private lemma sq_sub_min_le (a b : ℝ) : (a - min b a) ^ 2 ≤ (a - b) ^ 2 := by
  rcases le_total b a with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _

/-- **Simplex support-function containment characterization**: for nonempty compact convex
downward-closed $B \subseteq \mathbb{R}_+^V$ and nonempty compact $U \subseteq \mathbb{R}_+^V$,
$U \subseteq B$ iff $\sigma_U(w) \le \sigma_B(w)$ for all $w \in \triangle_V$. -/
theorem subset_iff_forall_probSimplex_cornerSupportFun_le {B U : Set (V → ℝ)}
    (hB_ne : B.Nonempty) (hB_comp : IsCompact B) (hB_conv : Convex ℝ B)
    (hB_down : IsDownwardClosedOnOrthant B)
    (hU_ne : U.Nonempty) (hU_comp : IsCompact U) (hU_nn : U ⊆ nonnegOrthant V) :
    U ⊆ B ↔ ∀ w ∈ probSimplex V, cornerSupportFun U w ≤ cornerSupportFun B w := by
  refine ⟨fun hUB w _ ↦ cornerSupportFun_mono_set hU_ne hB_comp hUB w, fun hsupp x hx ↦ ?_⟩
  by_contra hxB
  have hcont : Continuous (fun b : V → ℝ ↦ ∑ i : V, (x i - b i) ^ 2) :=
    continuous_finsetSum Finset.univ fun i _ ↦ (continuous_const.sub (continuous_apply i)).pow 2
  obtain ⟨q, hqB, hmin⟩ := hB_comp.exists_isMinOn hB_ne hcont.continuousOn
  have hq_le : ∀ i, q i ≤ x i := fun i ↦ by
    by_contra hgt; push Not at hgt
    have hsq_le : ∑ j : V, (x j - q j) ^ 2 ≤ ∑ j : V, (x j - min (q j) (x j)) ^ 2 :=
      hmin (hB_down.down_closed hqB (y := fun j ↦ min (q j) (x j)) fun j ↦
        ⟨le_min (hB_down.nonneg hqB j) (hU_nn hx j), min_le_left _ _⟩)
    have hstrict : (x i - min (q i) (x i)) ^ 2 < (x i - q i) ^ 2 := by
      rw [min_eq_right hgt.le, sub_self, zero_pow two_ne_zero]
      exact sq_pos_of_ne_zero (sub_ne_zero.2 hgt.ne)
    linarith [Finset.sum_lt_sum (fun j _ ↦ sq_sub_min_le (x j) (q j))
      ⟨i, Finset.mem_univ i, hstrict⟩]
  obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < x i - q i := by
    by_contra hall; push Not at hall
    exact hxB ((funext fun i ↦ le_antisymm (sub_nonpos.1 (hall i)) (hq_le i) : x = q) ▸ hqB)
  set S := ∑ i, (x i - q i)
  have hS_pos : 0 < S :=
    Finset.sum_pos' (fun i _ ↦ sub_nonneg.2 (hq_le i)) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  let w : V → ℝ := fun i ↦ (x i - q i) / S
  have hw : w ∈ probSimplex V := ⟨fun i ↦ div_nonneg (sub_nonneg.2 (hq_le i)) hS_pos.le, by
    simp only [w, ← Finset.sum_div]; exact div_self hS_pos.ne'⟩
  have hB_le : cornerSupportFun B w ≤ ∑ i, w i * q i :=
    (cornerSupportFun_le_iff_of_isCompact hB_ne hB_comp).2 fun b hb ↦ by
      have hdiff : ∑ i, w i * b i - ∑ i, w i * q i = (∑ i, (x i - q i) * (b i - q i)) / S := by
        rw [← Finset.sum_sub_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [w]; ring
      linarith [div_nonpos_of_nonpos_of_nonneg (isMinOn_sq_sum_inner_nonpos hB_conv hqB hmin hb)
        hS_pos.le]
  have hstrict_gap : ∑ i, w i * q i < ∑ i, w i * x i := by
    have hsq_pos : 0 < ∑ i, (x i - q i) ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos hi₀⟩
    have hdiff : ∑ i, w i * x i - ∑ i, w i * q i = (∑ i, (x i - q i) ^ 2) / S := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [w]; ring
    linarith [div_pos hsq_pos hS_pos]
  linarith [le_cornerSupportFun_of_isCompact hU_comp hx w, hsupp w hw]

/-- Hypothesis-sharpness witness: without downward-closedness of $B$, simplex support dominance
$\sigma_U \le \sigma_B$ on $\triangle_2$ does not imply $U \subseteq B$. -/
theorem not_subset_of_not_isDownwardClosedOnOrthant_probSimplex_support_le :
    ∃ (B U : Set (Fin 2 → ℝ)),
      B.Nonempty ∧ IsCompact B ∧ Convex ℝ B ∧ B ⊆ nonnegOrthant (Fin 2) ∧
      U.Nonempty ∧ IsCompact U ∧ U ⊆ nonnegOrthant (Fin 2) ∧
      ¬ IsDownwardClosedOnOrthant B ∧
      (∀ w ∈ probSimplex (Fin 2), cornerSupportFun U w ≤ cornerSupportFun B w) ∧ ¬ U ⊆ B := by
  refine ⟨{fun _ ↦ (1 : ℝ)}, {(0 : Fin 2 → ℝ)},
    Set.singleton_nonempty _, isCompact_singleton, convex_singleton _,
    fun _ hx ↦ by rw [Set.mem_singleton_iff.1 hx]; exact fun _ ↦ zero_le_one,
    Set.singleton_nonempty _, isCompact_singleton,
    fun _ hx ↦ by rw [Set.mem_singleton_iff.1 hx]; exact zero_mem_nonnegOrthant _,
    not_isDownwardClosedOnOrthant_singleton_one, fun w hw ↦ by simp [hw.2], fun hsub ↦ ?_⟩
  have h00 := congrFun (Set.mem_singleton_iff.1 (hsub (Set.mem_singleton (0 : Fin 2 → ℝ)))) 0
  norm_num at h00

end CompactSupportAndContainment

section ErrorUnitAndExcess

variable {V : Type*} [Fintype V]

/-- An *error unit* in $\mathbb{R}_+^V$ is a nonempty, compact, convex, downward-closed subset
$E \subseteq \mathbb{R}_+^V$ with $\sigma_E(w) > 0$ for all $w \in \triangle_V$. -/
@[expose] def IsErrorUnit (E : Set (V → ℝ)) : Prop :=
  E.Nonempty ∧ IsCompact E ∧ Convex ℝ E ∧ IsDownwardClosedOnOrthant E ∧
    ∀ w ∈ probSimplex V, 0 < cornerSupportFun E w

theorem isErrorUnit_def (E : Set (V → ℝ)) :
    IsErrorUnit E ↔ E.Nonempty ∧ IsCompact E ∧ Convex ℝ E ∧ IsDownwardClosedOnOrthant E ∧
      ∀ w ∈ probSimplex V, 0 < cornerSupportFun E w := Iff.rfl

@[grind =] theorem isErrorUnit_iff {E : Set (V → ℝ)} :
    IsErrorUnit E ↔ E.Nonempty ∧ IsCompact E ∧ Convex ℝ E ∧ IsDownwardClosedOnOrthant E ∧
      ∀ w ∈ probSimplex V, 0 < cornerSupportFun E w := Iff.rfl

theorem IsErrorUnit.nonempty {E : Set (V → ℝ)} (hE : IsErrorUnit E) : E.Nonempty := hE.1

theorem IsErrorUnit.isCompact {E : Set (V → ℝ)} (hE : IsErrorUnit E) : IsCompact E := hE.2.1

theorem IsErrorUnit.convex {E : Set (V → ℝ)} (hE : IsErrorUnit E) : Convex ℝ E := hE.2.2.1

theorem IsErrorUnit.isDownwardClosedOnOrthant {E : Set (V → ℝ)} (hE : IsErrorUnit E) :
    IsDownwardClosedOnOrthant E := hE.2.2.2.1

theorem IsErrorUnit.cornerSupportFun_pos {E : Set (V → ℝ)} (hE : IsErrorUnit E) :
    ∀ w ∈ probSimplex V, 0 < cornerSupportFun E w := hE.2.2.2.2

theorem IsErrorUnit.zero_mem {E : Set (V → ℝ)} (hE : IsErrorUnit E) : (0 : V → ℝ) ∈ E :=
  hE.isDownwardClosedOnOrthant.zero_mem hE.nonempty

theorem IsErrorUnit.subset_nonnegOrthant {E : Set (V → ℝ)} (hE : IsErrorUnit E) :
    E ⊆ nonnegOrthant V := hE.isDownwardClosedOnOrthant.subset_nonnegOrthant

/-- On a nonempty finite `V`, the support function of an error unit admits a uniform positive
lower bound on $\triangle_V$. -/
theorem IsErrorUnit.exists_pos_le_cornerSupportFun_probSimplex [Nonempty V]
    {E : Set (V → ℝ)} (hE : IsErrorUnit E) :
    ∃ μ > (0 : ℝ), ∀ w ∈ probSimplex V, μ ≤ cornerSupportFun E w := by
  obtain ⟨w₀, hw₀, hmin⟩ := isCompact_probSimplex.exists_isMinOn probSimplex_nonempty
    (continuous_cornerSupportFun_of_isCompact hE.nonempty hE.isCompact).continuousOn
  exact ⟨cornerSupportFun E w₀, hE.cornerSupportFun_pos w₀ hw₀, fun _ hw ↦ hmin hw⟩

/-- Positivity characterization: for downward-closed compact convex $S \subseteq \mathbb{R}_+^V$,
$\sigma_S > 0$ on $\triangle_V$ iff $\rho \triangle_V^\le \subseteq S$ for some $\rho > 0$. -/
theorem forall_probSimplex_cornerSupportFun_pos_iff_exists_smul_subprobSimplex_subset [Nonempty V]
    {S : Set (V → ℝ)} (hS_ne : S.Nonempty) (hS_comp : IsCompact S)
    (hS_conv : Convex ℝ S) (hS_down : IsDownwardClosedOnOrthant S) :
    (∀ w ∈ probSimplex V, 0 < cornerSupportFun S w) ↔
      ∃ ρ > (0 : ℝ), ρ • subprobSimplex V ⊆ S := by
  classical
  constructor
  · intro hpos
    have hcoord : ∀ i : V, ∃ r : ℝ, 0 < r ∧ r • (Pi.single i (1 : ℝ) : V → ℝ) ∈ S := fun i ↦ by
      obtain ⟨x, hxS, hx_eq⟩ :=
        exists_mem_cornerSupportFun_eq_of_isCompact hS_ne hS_comp (Pi.single i (1 : ℝ))
      have hsum : ∑ j, (Pi.single i (1 : ℝ) : V → ℝ) j * x j = x i := by simp [Pi.single_apply]
      refine ⟨x i, by linarith [hpos _ (single_mem_probSimplex i)],
        hS_down.down_closed hxS fun j ↦ ?_⟩
      rcases eq_or_ne j i with rfl | hji <;> simp [*, hS_down.nonneg hxS j]
    choose r hr_pos hr_mem using hcoord
    let ρ := Finset.univ.inf' Finset.univ_nonempty r
    have hρ_pos : 0 < ρ := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ hr_pos i
    have hρ_single : ∀ i : V, ρ • (Pi.single i (1 : ℝ) : V → ℝ) ∈ S := fun i ↦
      hS_down.down_closed (hr_mem i) fun j ↦ by
        rcases eq_or_ne j i with rfl | hji
        · simpa using And.intro hρ_pos.le (Finset.inf'_le r (Finset.mem_univ j))
        · simp [Pi.single_eq_of_ne hji]
    refine ⟨ρ, hρ_pos, ?_⟩; rintro _ ⟨p, hp, rfl⟩
    set s := ∑ i, p i
    rcases (Finset.sum_nonneg fun i _ ↦ hp.1 i : 0 ≤ s).eq_or_lt with hs0 | hs_pos
    · have hp0 : p = 0 := funext fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hp.1 j).1 hs0.symm i (Finset.mem_univ i)
      dsimp only; rw [hp0, smul_zero]; exact hS_down.zero_mem hS_ne
    · have hq_sum : ∑ i, (s⁻¹ • p) i = 1 := by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; exact inv_mul_cancel₀ hs_pos.ne'
      have hcomb : ρ • (s⁻¹ • p) ∈ S := by
        rw [show ρ • (s⁻¹ • p) = ∑ i : V, (s⁻¹ • p) i • (ρ • (Pi.single i (1 : ℝ) : V → ℝ)) by
          ext j; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_comm]]
        exact hS_conv.sum_mem (fun i _ ↦ mul_nonneg (inv_nonneg.2 hs_pos.le) (hp.1 i)) hq_sum
          fun i _ ↦ hρ_single i
      refine hS_down.down_closed hcomb fun i ↦ ⟨mul_nonneg hρ_pos.le (hp.1 i), ?_⟩
      simpa [Pi.smul_apply, smul_eq_mul] using mul_le_mul_of_nonneg_left
        (by simpa using mul_le_mul_of_nonneg_right ((one_le_inv₀ hs_pos).2 hp.2) (hp.1 i)) hρ_pos.le
  · rintro ⟨ρ, hρ_pos, hsub⟩ w hw
    obtain ⟨i₀, hi₀⟩ := exists_pos_of_mem_probSimplex hw
    have hmem := hsub ⟨Pi.single i₀ (1 : ℝ), single_mem_subprobSimplex i₀, rfl⟩
    have hval : ∑ i, w i * (ρ • (Pi.single i₀ (1 : ℝ) : V → ℝ)) i = ρ * w i₀ := by
      simp [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_comm]
    linarith [mul_pos hρ_pos hi₀, le_cornerSupportFun_of_isCompact hS_comp hmem w]

/-- Non-tautology witness: `{0}` in `Fin 2 → ℝ` is not an error unit. -/
theorem not_isErrorUnit_singleton_zero : ¬ IsErrorUnit ({(0 : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) := by
  intro hE
  have hpos := hE.cornerSupportFun_pos (Pi.single 0 (1 : ℝ)) (single_mem_probSimplex 0)
  simp at hpos

/-- The *direction score* $v_E(w) := (\sigma_U(w) - \sigma_S(w)) / \sigma_E(w)$. -/
@[expose] noncomputable def directionScore (E U S : Set (V → ℝ)) (w : V → ℝ) : ℝ :=
  (cornerSupportFun U w - cornerSupportFun S w) / cornerSupportFun E w

theorem directionScore_def (E U S : Set (V → ℝ)) (w : V → ℝ) :
    directionScore E U S w =
      (cornerSupportFun U w - cornerSupportFun S w) / cornerSupportFun E w := rfl

@[simp, grind =] theorem directionScore_apply (E U S : Set (V → ℝ)) (w : V → ℝ) :
    directionScore E U S w =
      (cornerSupportFun U w - cornerSupportFun S w) / cornerSupportFun E w := rfl

/-- Scale invariance of `directionScore` under positive rescaling of the direction vector. -/
theorem directionScore_smul_pos {E U S : Set (V → ℝ)}
    (hE_ne : E.Nonempty) (hE_comp : IsCompact E) (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hS_ne : S.Nonempty) (hS_comp : IsCompact S) {c : ℝ} (hc : 0 < c) (w : V → ℝ) :
    directionScore E U S (c • w) = directionScore E U S w := by
  rw [directionScore_def, directionScore_def,
    cornerSupportFun_smul_of_isCompact hU_ne hU_comp hc.le,
    cornerSupportFun_smul_of_isCompact hS_ne hS_comp hc.le,
    cornerSupportFun_smul_of_isCompact hE_ne hE_comp hc.le, ← mul_sub, mul_div_mul_left _ _ hc.ne']

/-- The *support excess* $V_E(U, S) := \max(\sup_{w \in \triangle_V} v_E(w), 0)$. -/
@[expose] noncomputable def supportExcess (E U S : Set (V → ℝ)) : ℝ :=
  max (sSup (directionScore E U S '' probSimplex V)) 0

theorem supportExcess_def (E U S : Set (V → ℝ)) :
    supportExcess E U S = max (sSup (directionScore E U S '' probSimplex V)) 0 := rfl

/-- `supportExcess E U S` is always nonnegative. -/
theorem supportExcess_nonneg (E U S : Set (V → ℝ)) : 0 ≤ supportExcess E U S := le_max_right _ _

/-- Continuity of `directionScore E U S` on `probSimplex V`. -/
theorem continuousOn_directionScore_probSimplex {E U S : Set (V → ℝ)}
    (hE : IsErrorUnit E) (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hS_ne : S.Nonempty) (hS_comp : IsCompact S) :
    ContinuousOn (directionScore E U S) (probSimplex V) :=
  ((continuous_cornerSupportFun_of_isCompact hU_ne hU_comp).sub
      (continuous_cornerSupportFun_of_isCompact hS_ne hS_comp)).continuousOn.div
    (continuous_cornerSupportFun_of_isCompact hE.nonempty hE.isCompact).continuousOn
    fun w hw ↦ (hE.cornerSupportFun_pos w hw).ne'

/-- Attainment of the supremum of `directionScore E U S` on $\triangle_V$. -/
theorem exists_mem_probSimplex_directionScore_eq [Nonempty V] {E U S : Set (V → ℝ)}
    (hE : IsErrorUnit E) (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hS_ne : S.Nonempty) (hS_comp : IsCompact S) :
    ∃ w ∈ probSimplex V, IsMaxOn (directionScore E U S) (probSimplex V) w ∧
      directionScore E U S w = sSup (directionScore E U S '' probSimplex V) :=
  exists_isMaxOn_eq_csSup probSimplex_nonempty isCompact_probSimplex
    (continuousOn_directionScore_probSimplex hE hU_ne hU_comp hS_ne hS_comp)

/-- Every simplex direction score is bounded above by `supportExcess E U S`. -/
theorem directionScore_le_supportExcess [Nonempty V] {E U S : Set (V → ℝ)}
    (hE : IsErrorUnit E) (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hS_ne : S.Nonempty) (hS_comp : IsCompact S) {w : V → ℝ} (hw : w ∈ probSimplex V) :
    directionScore E U S w ≤ supportExcess E U S :=
  let ⟨_, _, hmax, heq⟩ := exists_mem_probSimplex_directionScore_eq hE hU_ne hU_comp hS_ne hS_comp
  (hmax hw).trans (heq.trans_le (le_max_left _ _))

/-- Upper-bound characterization of `supportExcess E U S` for $\varepsilon \ge 0$. -/
theorem supportExcess_le_iff [Nonempty V] {E U S : Set (V → ℝ)}
    (hE : IsErrorUnit E) (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hS_ne : S.Nonempty) (hS_comp : IsCompact S) {ε : ℝ} (hε : 0 ≤ ε) :
    supportExcess E U S ≤ ε ↔ ∀ w ∈ probSimplex V, directionScore E U S w ≤ ε :=
  let ⟨w₀, hw₀, _, heq⟩ := exists_mem_probSimplex_directionScore_eq hE hU_ne hU_comp hS_ne hS_comp
  ⟨fun h _ hw ↦ (directionScore_le_supportExcess hE hU_ne hU_comp hS_ne hS_comp hw).trans h,
    fun h ↦ max_le (heq ▸ h w₀ hw₀) hε⟩

/-- **Enlargement containment characterization**: for $\varepsilon \ge 0$,
$U \subseteq S + \varepsilon E$ iff $v_E(w) \le \varepsilon$ for all $w \in \triangle_V$. -/
theorem subset_add_smul_iff_forall_directionScore_le {E U S : Set (V → ℝ)}
    (hE : IsErrorUnit E) (hS_ne : S.Nonempty) (hS_comp : IsCompact S) (hS_conv : Convex ℝ S)
    (hS_down : IsDownwardClosedOnOrthant S) (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hU_nn : U ⊆ nonnegOrthant V) {ε : ℝ} (hε : 0 ≤ ε) :
    U ⊆ S + ε • E ↔ ∀ w ∈ probSimplex V, directionScore E U S w ≤ ε := by
  rw [subset_iff_forall_probSimplex_cornerSupportFun_le (hS_ne.add hE.nonempty.smul_set)
    (hS_comp.add (hE.isCompact.image (continuous_const_smul ε))) (hS_conv.add (hE.convex.smul ε))
    (hS_down.add (hE.isDownwardClosedOnOrthant.smul hε)) hU_ne hU_comp hU_nn]
  refine forall₂_congr fun w hw ↦ ?_
  rw [cornerSupportFun_add_set hS_ne hS_comp hE.nonempty.smul_set
      (hE.isCompact.image (continuous_const_smul ε)),
    cornerSupportFun_smul_set_of_nonneg hE.nonempty hE.isCompact hε,
    directionScore_def, div_le_iff₀ (hE.cornerSupportFun_pos w hw)]
  constructor <;> intro h <;> linarith

/-- Equivalence between $U \subseteq S + \varepsilon E$ and $V_E(U, S) \le \varepsilon$. -/
theorem subset_add_smul_iff_supportExcess_le [Nonempty V] {E U S : Set (V → ℝ)}
    (hE : IsErrorUnit E) (hS_ne : S.Nonempty) (hS_comp : IsCompact S) (hS_conv : Convex ℝ S)
    (hS_down : IsDownwardClosedOnOrthant S) (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hU_nn : U ⊆ nonnegOrthant V) {ε : ℝ} (hε : 0 ≤ ε) :
    U ⊆ S + ε • E ↔ supportExcess E U S ≤ ε :=
  (subset_add_smul_iff_forall_directionScore_le hE hS_ne hS_comp hS_conv hS_down
    hU_ne hU_comp hU_nn hε).trans (supportExcess_le_iff hE hU_ne hU_comp hS_ne hS_comp hε).symm

/-- `supportExcess E U S` attains $U \subseteq S + V_E(U, S) E$. -/
theorem subset_add_supportExcess_smul [Nonempty V] {E U S : Set (V → ℝ)}
    (hE : IsErrorUnit E) (hS_ne : S.Nonempty) (hS_comp : IsCompact S) (hS_conv : Convex ℝ S)
    (hS_down : IsDownwardClosedOnOrthant S) (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hU_nn : U ⊆ nonnegOrthant V) : U ⊆ S + supportExcess E U S • E :=
  (subset_add_smul_iff_supportExcess_le hE hS_ne hS_comp hS_conv hS_down
    hU_ne hU_comp hU_nn (supportExcess_nonneg E U S)).2 le_rfl

/-- `supportExcess E U S` is the least $\varepsilon \ge 0$ with $U \subseteq S + \varepsilon E$. -/
theorem isLeast_enlargement_supportExcess [Nonempty V] {E U S : Set (V → ℝ)}
    (hE : IsErrorUnit E) (hS_ne : S.Nonempty) (hS_comp : IsCompact S) (hS_conv : Convex ℝ S)
    (hS_down : IsDownwardClosedOnOrthant S) (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hU_nn : U ⊆ nonnegOrthant V) :
    IsLeast {ε : ℝ | 0 ≤ ε ∧ U ⊆ S + ε • E} (supportExcess E U S) :=
  ⟨⟨supportExcess_nonneg E U S,
      subset_add_supportExcess_smul hE hS_ne hS_comp hS_conv hS_down hU_ne hU_comp hU_nn⟩,
    fun _ ⟨hε, hsub⟩ ↦ (subset_add_smul_iff_supportExcess_le hE hS_ne hS_comp hS_conv hS_down
      hU_ne hU_comp hU_nn hε).1 hsub⟩

/-- Infimum formulation of the enlargement containment theorem. -/
theorem sInf_enlargement_eq_supportExcess [Nonempty V] {E U S : Set (V → ℝ)}
    (hE : IsErrorUnit E) (hS_ne : S.Nonempty) (hS_comp : IsCompact S) (hS_conv : Convex ℝ S)
    (hS_down : IsDownwardClosedOnOrthant S) (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hU_nn : U ⊆ nonnegOrthant V) :
    sInf {ε : ℝ | 0 ≤ ε ∧ U ⊆ S + ε • E} = supportExcess E U S :=
  (isLeast_enlargement_supportExcess hE hS_ne hS_comp hS_conv hS_down hU_ne hU_comp hU_nn).csInf_eq

/-- Zero-excess safety characterization: $V_E(U, S) = 0$ if and only if $U \subseteq S$. -/
theorem supportExcess_eq_zero_iff_subset [Nonempty V] {E U S : Set (V → ℝ)}
    (hE : IsErrorUnit E) (hS_ne : S.Nonempty) (hS_comp : IsCompact S) (hS_conv : Convex ℝ S)
    (hS_down : IsDownwardClosedOnOrthant S) (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hU_nn : U ⊆ nonnegOrthant V) : supportExcess E U S = 0 ↔ U ⊆ S := by
  have h0 : S + (0 : ℝ) • E = S := by simp [zero_smul_set hE.nonempty]
  conv_rhs => rw [← h0]
  rw [subset_add_smul_iff_supportExcess_le hE hS_ne hS_comp hS_conv hS_down
    hU_ne hU_comp hU_nn le_rfl]
  exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (supportExcess_nonneg E U S)⟩

end ErrorUnitAndExcess

section GaugeAndInfimalConvolution

variable {V : Type*} [Fintype V]

/-- For an error unit $E$ on nonempty finite `V`, `egauge ℝ≥0 E` is finite on $\mathbb{R}_+^V$. -/
theorem egauge_ne_top_of_mem_nonnegOrthant [Nonempty V] {E : Set (V → ℝ)} (hE : IsErrorUnit E)
    {x : V → ℝ} (hx : x ∈ nonnegOrthant V) : egauge ℝ≥0 E x ≠ ⊤ := by
  obtain ⟨ρ, hρ_pos, hsub⟩ :=
    (forall_probSimplex_cornerSupportFun_pos_iff_exists_smul_subprobSimplex_subset
      hE.nonempty hE.isCompact hE.convex hE.isDownwardClosedOnOrthant).1 hE.cornerSupportFun_pos
  set s := ∑ i, x i; have hs_nn : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ hx i
  have hp : (s + 1)⁻¹ • x ∈ subprobSimplex V := ⟨fun i ↦ mul_nonneg (inv_nonneg.2 (by linarith))
    (hx i), by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
               rw [inv_mul_le_iff₀ (by linarith : (0 : ℝ) < s + 1), mul_one]; linarith⟩
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((egauge_le_ofReal_iff_mem_smul hE.isCompact hE.convex hE.zero_mem
      (by positivity : 0 ≤ (s + 1) / ρ)).2
      ⟨ρ • ((s + 1)⁻¹ • x), hsub ⟨_, hp, rfl⟩, funext fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hρ_pos.ne', (by linarith : s + 1 ≠ 0)]⟩)

/-- Agreement between `egauge ℝ≥0 E` and Mathlib's `gauge E` on $\mathbb{R}_+^V$ for error
units $E$. -/
theorem egauge_toReal_eq_gauge_of_isErrorUnit [Nonempty V] {E : Set (V → ℝ)} (hE : IsErrorUnit E)
    {x : V → ℝ} (hx : x ∈ nonnegOrthant V) : (egauge ℝ≥0 E x).toReal = gauge E x := by
  set r := (egauge ℝ≥0 E x).toReal
  have hof : ENNReal.ofReal r = egauge ℝ≥0 E x :=
    ENNReal.ofReal_toReal (egauge_ne_top_of_mem_nonnegOrthant hE hx)
  have hmem_of : ∀ {t : ℝ}, 0 ≤ t → r ≤ t → x ∈ t • E := fun ht hrt ↦
    (egauge_le_ofReal_iff_mem_smul hE.isCompact hE.convex hE.zero_mem ht).1
      (hof ▸ ENNReal.ofReal_le_ofReal hrt)
  exact le_antisymm (le_csInf ⟨r + 1, by linarith [ENNReal.toReal_nonneg (a := egauge ℝ≥0 E x)],
      hmem_of (by linarith [ENNReal.toReal_nonneg (a := egauge ℝ≥0 E x)]) (by linarith)⟩
      fun t ⟨ht_pos, ht_mem⟩ ↦ (ENNReal.ofReal_le_ofReal_iff ht_pos.le).1 (hof.trans_le
        ((egauge_le_ofReal_iff_mem_smul hE.isCompact hE.convex hE.zero_mem ht_pos.le).2 ht_mem)))
    (le_of_forall_pos_le_add fun δ hδ ↦ gauge_le_of_mem
      (by linarith [ENNReal.toReal_nonneg (a := egauge ℝ≥0 E x)])
      (hmem_of (by linarith [ENNReal.toReal_nonneg (a := egauge ℝ≥0 E x)]) (by linarith)))

/-- The *error-unit distance* from $x \in \mathbb{R}^V$ to $S$ relative to error unit $E$:
$d_E(x) := \max(\sup_{w \in \triangle_V} (\sum_i w_i x_i - \sigma_S(w)) / \sigma_E(w), 0)$. -/
@[expose] noncomputable def errorUnitDist (E S : Set (V → ℝ)) (x : V → ℝ) : ℝ :=
  max (sSup ((fun w : V → ℝ ↦ ((∑ i, w i * x i) - cornerSupportFun S w) /
    cornerSupportFun E w) '' probSimplex V)) 0

theorem errorUnitDist_def (E S : Set (V → ℝ)) (x : V → ℝ) :
    errorUnitDist E S x = max (sSup ((fun w : V → ℝ ↦ ((∑ i, w i * x i) - cornerSupportFun S w) /
      cornerSupportFun E w) '' probSimplex V)) 0 := rfl

/-- `errorUnitDist E S x` coincides with `supportExcess E {x} S`. -/
theorem errorUnitDist_eq_supportExcess_singleton (E S : Set (V → ℝ)) (x : V → ℝ) :
    errorUnitDist E S x = supportExcess E {x} S := by
  rw [errorUnitDist_def, supportExcess_def]; congr 2; ext r; simp

/-- `errorUnitDist E S x` is always nonnegative. -/
theorem errorUnitDist_nonneg (E S : Set (V → ℝ)) (x : V → ℝ) : 0 ≤ errorUnitDist E S x :=
  le_max_right _ _

/-- Sublevel characterization of `errorUnitDist`: for $x \in \mathbb{R}_+^V$ and
$\varepsilon \ge 0$, $x \in S + \varepsilon E$ iff $d_E(x) \le \varepsilon$. -/
theorem mem_add_smul_iff_errorUnitDist_le [Nonempty V] {E S : Set (V → ℝ)}
    (hE : IsErrorUnit E) (hS_ne : S.Nonempty) (hS_comp : IsCompact S) (hS_conv : Convex ℝ S)
    (hS_down : IsDownwardClosedOnOrthant S) {x : V → ℝ} (hx : x ∈ nonnegOrthant V)
    {ε : ℝ} (hε : 0 ≤ ε) : x ∈ S + ε • E ↔ errorUnitDist E S x ≤ ε := by
  rw [errorUnitDist_eq_supportExcess_singleton, ← Set.singleton_subset_iff]
  exact subset_add_smul_iff_supportExcess_le hE hS_ne hS_comp hS_conv hS_down
    (Set.singleton_nonempty x) isCompact_singleton (Set.singleton_subset_iff.2 hx) hε

/-- **Infimal-convolution attainment**: for $x \in \mathbb{R}_+^V$, there exists $q \in S$
achieving $\gamma_E(x - q) = d_E(x)$. -/
theorem exists_mem_egauge_sub_eq_errorUnitDist [Nonempty V] {E S : Set (V → ℝ)}
    (hE : IsErrorUnit E) (hS_ne : S.Nonempty) (hS_comp : IsCompact S) (hS_conv : Convex ℝ S)
    (hS_down : IsDownwardClosedOnOrthant S) {x : V → ℝ} (hx : x ∈ nonnegOrthant V) :
    ∃ q ∈ S, egauge ℝ≥0 E (x - q) = ENNReal.ofReal (errorUnitDist E S x) := by
  obtain ⟨q, hqS, z, hzE, hqz⟩ := (mem_add_smul_iff_errorUnitDist_le hE hS_ne hS_comp hS_conv
    hS_down hx (errorUnitDist_nonneg E S x)).2 le_rfl
  refine ⟨q, hqS, le_antisymm
    ((egauge_le_ofReal_iff_mem_smul hE.isCompact hE.convex hE.zero_mem
      (errorUnitDist_nonneg E S x)).2
      ((show x - q = z by rw [← hqz, add_sub_cancel_left]) ▸ hzE))
    (le_egauge_iff.2 fun c hc ↦ (ENNReal.ofReal_le_ofReal
      ((mem_add_smul_iff_errorUnitDist_le hE hS_ne hS_comp hS_conv hS_down hx c.coe_nonneg).1
        ⟨q, hqS, x - q, hc, add_sub_cancel q x⟩)).trans_eq ENNReal.ofReal_coe_nnreal)⟩

/-- **Infimal-convolution identity**: for $x \in \mathbb{R}_+^V$,
$\inf_{q \in S} \gamma_E(x - q) = d_E(x)$. -/
theorem iInf_egauge_sub_eq_errorUnitDist [Nonempty V] {E S : Set (V → ℝ)}
    (hE : IsErrorUnit E) (hS_ne : S.Nonempty) (hS_comp : IsCompact S) (hS_conv : Convex ℝ S)
    (hS_down : IsDownwardClosedOnOrthant S) {x : V → ℝ} (hx : x ∈ nonnegOrthant V) :
    (⨅ q ∈ S, egauge ℝ≥0 E (x - q)) = ENNReal.ofReal (errorUnitDist E S x) := by
  obtain ⟨q₀, hq₀S, hq₀_eq⟩ :=
    exists_mem_egauge_sub_eq_errorUnitDist hE hS_ne hS_comp hS_conv hS_down hx
  exact le_antisymm (hq₀_eq ▸ iInf₂_le q₀ hq₀S) (le_iInf₂ fun q hq ↦ le_egauge_iff.2 fun c hc ↦
    (ENNReal.ofReal_le_ofReal
      ((mem_add_smul_iff_errorUnitDist_le hE hS_ne hS_comp hS_conv hS_down hx c.coe_nonneg).1
        ⟨q, hq, x - q, hc, add_sub_cancel q x⟩)).trans_eq ENNReal.ofReal_coe_nnreal)

/-- Attainment of the dual supremum in `errorUnitDist E S x` on $\triangle_V$. -/
theorem exists_mem_probSimplex_errorUnitDist_dual_eq [Nonempty V] {E S : Set (V → ℝ)}
    (hE : IsErrorUnit E) (hS_ne : S.Nonempty) (hS_comp : IsCompact S) (x : V → ℝ) :
    ∃ w ∈ probSimplex V,
      ((∑ i, w i * x i) - cornerSupportFun S w) / cornerSupportFun E w =
        sSup ((fun u : V → ℝ ↦ ((∑ i, u i * x i) - cornerSupportFun S u) /
          cornerSupportFun E u) '' probSimplex V) := by
  obtain ⟨w, hw, _, heq⟩ := exists_mem_probSimplex_directionScore_eq hE
    (Set.singleton_nonempty x) isCompact_singleton hS_ne hS_comp
  have hfun : directionScore E {x} S =
      fun u : V → ℝ ↦ ((∑ i, u i * x i) - cornerSupportFun S u) / cornerSupportFun E u := by
    ext u; simp
  rw [hfun] at heq
  exact ⟨w, hw, heq⟩

/-- `errorUnitDist E S` is Lipschitz with constant `μ⁻¹` whenever `μ > 0` bounds
`cornerSupportFun E` below on $\triangle_V$. -/
theorem lipschitzWith_errorUnitDist [Nonempty V] {E S : Set (V → ℝ)}
    (hE : IsErrorUnit E) (hS_ne : S.Nonempty) (hS_comp : IsCompact S)
    {μ : ℝ} (hμ : 0 < μ) (hμ_le : ∀ w ∈ probSimplex V, μ ≤ cornerSupportFun E w) :
    LipschitzWith (⟨μ⁻¹, inv_nonneg.2 hμ.le⟩ : ℝ≥0) (errorUnitDist E S) := by
  refine lipschitzWith_of_sub_le (inv_nonneg.2 hμ.le) fun x y ↦ ?_
  obtain ⟨w, hw, hw_eq⟩ := exists_mem_probSimplex_errorUnitDist_dual_eq hE hS_ne hS_comp x
  have hEy_le : ((∑ i, w i * y i) - cornerSupportFun S w) / cornerSupportFun E w ≤
      errorUnitDist E S y := by
    rw [errorUnitDist_eq_supportExcess_singleton]
    simpa only [directionScore_apply, cornerSupportFun_singleton] using
      directionScore_le_supportExcess hE (Set.singleton_nonempty y) isCompact_singleton
        hS_ne hS_comp hw
  have hratio : ((∑ i, w i * x i) - cornerSupportFun S w) / cornerSupportFun E w -
      ((∑ i, w i * y i) - cornerSupportFun S w) / cornerSupportFun E w ≤ μ⁻¹ * dist x y := by
    rw [← sub_div, show (∑ i, w i * x i) - cornerSupportFun S w -
        ((∑ i, w i * y i) - cornerSupportFun S w) = ∑ i, w i * x i - ∑ i, w i * y i by ring]
    exact (div_le_div_of_nonneg_right (inner_sum_sub_le_dist hw)
      (hE.cornerSupportFun_pos w hw).le).trans
        ((div_le_div_of_nonneg_left dist_nonneg hμ (hμ_le w hw)).trans_eq (div_eq_inv_mul _ _))
  rw [errorUnitDist_def, ← hw_eq]
  exact sub_le_iff_le_add'.2 (max_le (by linarith) (by
    linarith [errorUnitDist_nonneg E S y,
      mul_nonneg (inv_nonneg.2 hμ.le) (dist_nonneg (x := x) (y := y))]))

/-- `errorUnitDist E S` is continuous on `V → ℝ`. -/
theorem continuous_errorUnitDist [Nonempty V] {E S : Set (V → ℝ)}
    (hE : IsErrorUnit E) (hS_ne : S.Nonempty) (hS_comp : IsCompact S) :
    Continuous (errorUnitDist E S) :=
  let ⟨_, hμ, hμ_le⟩ := hE.exists_pos_le_cornerSupportFun_probSimplex
  (lipschitzWith_errorUnitDist hE hS_ne hS_comp hμ hμ_le).continuous

/-- **Generalized directed Hausdorff attainment**: `errorUnitDist E S` attains its maximum over a
nonempty compact $U \subseteq \mathbb{R}_+^V$ at value $V_E(U, S)$. -/
theorem exists_isMaxOn_errorUnitDist_eq_supportExcess [Nonempty V] {E U S : Set (V → ℝ)}
    (hE : IsErrorUnit E) (hS_ne : S.Nonempty) (hS_comp : IsCompact S) (hS_conv : Convex ℝ S)
    (hS_down : IsDownwardClosedOnOrthant S) (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hU_nn : U ⊆ nonnegOrthant V) :
    ∃ xStar ∈ U, IsMaxOn (errorUnitDist E S) U xStar ∧
      errorUnitDist E S xStar = supportExcess E U S := by
  obtain ⟨xStar, hxStar, hmax⟩ := hU_comp.exists_isMaxOn hU_ne
    (continuous_errorUnitDist hE hS_ne hS_comp).continuousOn
  exact ⟨xStar, hxStar, hmax, le_antisymm
    ((mem_add_smul_iff_errorUnitDist_le hE hS_ne hS_comp hS_conv hS_down (hU_nn hxStar)
      (supportExcess_nonneg E U S)).1 (subset_add_supportExcess_smul hE hS_ne hS_comp hS_conv
        hS_down hU_ne hU_comp hU_nn hxStar))
    ((subset_add_smul_iff_supportExcess_le hE hS_ne hS_comp hS_conv hS_down hU_ne hU_comp hU_nn
      (errorUnitDist_nonneg E S xStar)).1 fun x hx ↦
        (mem_add_smul_iff_errorUnitDist_le hE hS_ne hS_comp hS_conv hS_down (hU_nn hx)
          (errorUnitDist_nonneg E S xStar)).2 (hmax hx))⟩

/-- **Generalized directed Hausdorff identity**: $V_E(U, S) = \sup_{x \in U} d_E(x)$. -/
theorem supportExcess_eq_sSup_errorUnitDist [Nonempty V] {E U S : Set (V → ℝ)}
    (hE : IsErrorUnit E) (hS_ne : S.Nonempty) (hS_comp : IsCompact S) (hS_conv : Convex ℝ S)
    (hS_down : IsDownwardClosedOnOrthant S) (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hU_nn : U ⊆ nonnegOrthant V) : supportExcess E U S = sSup (errorUnitDist E S '' U) := by
  obtain ⟨xStar, hxStar, hmax, hval⟩ := exists_isMaxOn_errorUnitDist_eq_supportExcess
    hE hS_ne hS_comp hS_conv hS_down hU_ne hU_comp hU_nn
  exact hval.symm.trans (le_antisymm
    (le_csSup (hU_comp.image (continuous_errorUnitDist hE hS_ne hS_comp)).bddAbove
      ⟨xStar, hxStar, rfl⟩)
    (csSup_le (hU_ne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hmax hx)))

/-- Self-gauge error-unit distance identity: for an error unit $S$ and $x \in \mathbb{R}_+^V$,
$d_S(x) = \max(\gamma_S(x) - 1, 0)$. -/
theorem errorUnitDist_self_eq_max_gauge_sub_one [Nonempty V] {S : Set (V → ℝ)}
    (hS : IsErrorUnit S) {x : V → ℝ} (hx : x ∈ nonnegOrthant V) :
    errorUnitDist S S x = max (gauge S x - 1) 0 := by
  have hle_iff : ∀ ε : ℝ, 0 ≤ ε → (errorUnitDist S S x ≤ ε ↔ max (gauge S x - 1) 0 ≤ ε) :=
    fun ε hε ↦ by
      have h1add : S + ε • S = (1 + ε) • S := by
        simpa only [one_smul] using add_smul_self_eq_of_convex hS.convex zero_le_one hε
      rw [← mem_add_smul_iff_errorUnitDist_le hS hS.nonempty hS.isCompact hS.convex
          hS.isDownwardClosedOnOrthant hx hε, h1add,
        ← egauge_le_ofReal_iff_mem_smul hS.isCompact hS.convex hS.zero_mem (by linarith),
        ← ENNReal.ofReal_toReal (egauge_ne_top_of_mem_nonnegOrthant hS hx),
        egauge_toReal_eq_gauge_of_isErrorUnit hS hx, ENNReal.ofReal_le_ofReal_iff (by linarith)]
      exact ⟨fun h ↦ max_le (by linarith) hε, fun h ↦ by linarith [le_max_left (gauge S x - 1) 0]⟩
  exact le_antisymm ((hle_iff _ (le_max_right _ _)).2 le_rfl)
    ((hle_iff _ (errorUnitDist_nonneg S S x)).1 le_rfl)

private lemma errorUnitDist_singleton_zero_eq_gauge [Nonempty V] {S : Set (V → ℝ)}
    (hS : IsErrorUnit S) {x : V → ℝ} (hx : x ∈ nonnegOrthant V) :
    errorUnitDist S {0} x = gauge S x := by
  have h0_down : IsDownwardClosedOnOrthant ({(0 : V → ℝ)} : Set (V → ℝ)) :=
    ⟨fun _ hy ↦ Set.mem_singleton_iff.1 hy ▸ zero_mem_nonnegOrthant V,
      fun _ hy _ hz ↦ Set.mem_singleton_iff.2 (funext fun i ↦
        le_antisymm ((hz i).2.trans_eq (congrFun (Set.mem_singleton_iff.1 hy) i)) (hz i).1)⟩
  obtain ⟨q, hq, hq_eq⟩ := exists_mem_egauge_sub_eq_errorUnitDist hS (Set.singleton_nonempty 0)
    isCompact_singleton (convex_singleton 0) h0_down hx
  rw [Set.mem_singleton_iff.1 hq, sub_zero] at hq_eq
  rw [← egauge_toReal_eq_gauge_of_isErrorUnit hS hx, hq_eq,
    ENNReal.toReal_ofReal (errorUnitDist_nonneg S {0} x)]

/-- Dual attainment for `gauge S` on $\triangle_V$ for an error unit $S$ and
$x \in \mathbb{R}_+^V$. -/
theorem exists_mem_probSimplex_gauge_eq [Nonempty V] {S : Set (V → ℝ)}
    (hS : IsErrorUnit S) {x : V → ℝ} (hx : x ∈ nonnegOrthant V) :
    ∃ w ∈ probSimplex V,
      IsMaxOn (fun u : V → ℝ ↦ (∑ i, u i * x i) / cornerSupportFun S u) (probSimplex V) w ∧
      (∑ i, w i * x i) / cornerSupportFun S w = gauge S x := by
  obtain ⟨w, hw, hmax, heq⟩ := exists_mem_probSimplex_directionScore_eq hS
    (Set.singleton_nonempty x) isCompact_singleton (Set.singleton_nonempty 0) isCompact_singleton
  have hfun : directionScore S {x} {0} =
      fun u : V → ℝ ↦ (∑ i, u i * x i) / cornerSupportFun S u := by ext u; simp
  have hnn : 0 ≤ (∑ i, w i * x i) / cornerSupportFun S w :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw.1 i) (hx i))
      (hS.cornerSupportFun_pos w hw).le
  refine ⟨w, hw, hfun ▸ hmax, ?_⟩
  rw [← errorUnitDist_singleton_zero_eq_gauge hS hx, errorUnitDist_eq_supportExcess_singleton,
    supportExcess_def, ← heq, hfun, max_eq_left hnn]

/-- Dual supremum formula for the gauge of an error unit $S$ on $\mathbb{R}_+^V$:
$\gamma_S(x) = \sup_{w \in \triangle_V} (\sum_i w_i x_i) / \sigma_S(w)$. -/
theorem gauge_eq_sSup_probSimplex_div_cornerSupportFun [Nonempty V] {S : Set (V → ℝ)}
    (hS : IsErrorUnit S) {x : V → ℝ} (hx : x ∈ nonnegOrthant V) :
    gauge S x =
      sSup ((fun w : V → ℝ ↦ (∑ i, w i * x i) / cornerSupportFun S w) '' probSimplex V) := by
  obtain ⟨w, hw, hmax, heq⟩ := exists_mem_probSimplex_gauge_eq hS hx
  exact heq.symm.trans (le_antisymm
    (le_csSup ⟨_, by rintro _ ⟨u, hu, rfl⟩; exact hmax hu⟩ ⟨w, hw, rfl⟩)
    (csSup_le (probSimplex_nonempty.image _) (by rintro _ ⟨u, hu, rfl⟩; exact hmax hu)))

/-- Continuity of `gauge S` on $\mathbb{R}_+^V$ for every error unit $S$. -/
theorem continuousOn_gauge_nonnegOrthant [Nonempty V] {S : Set (V → ℝ)}
    (hS : IsErrorUnit S) : ContinuousOn (gauge S) (nonnegOrthant V) :=
  (continuous_errorUnitDist hS (Set.singleton_nonempty 0) isCompact_singleton).continuousOn.congr
    fun _ hx ↦ (errorUnitDist_singleton_zero_eq_gauge hS hx).symm

/-- **Direction optimality certificate**: if $x^\star \in U$ maximizes $d_E$ on $U$ and
$w \in \triangle_V$ satisfies $d_E(x^\star)\,\sigma_E(w) \le \sum_i w_i x^\star_i - \sigma_S(w)$,
then $\sigma_U(w) = \sum_i w_i x^\star_i$, the certificate holds with equality, and $w$ maximizes
$v_E$ on $\triangle_V$ with value $V_E(U, S)$. -/
theorem direction_optimality_certificate [Nonempty V] {E U S : Set (V → ℝ)}
    (hE : IsErrorUnit E) (hS_ne : S.Nonempty) (hS_comp : IsCompact S) (hS_conv : Convex ℝ S)
    (hS_down : IsDownwardClosedOnOrthant S) (hU_ne : U.Nonempty) (hU_comp : IsCompact U)
    (hU_nn : U ⊆ nonnegOrthant V) {xStar w : V → ℝ} (hxStar : xStar ∈ U)
    (hmax : IsMaxOn (errorUnitDist E S) U xStar) (hw : w ∈ probSimplex V)
    (hcert : errorUnitDist E S xStar * cornerSupportFun E w ≤
      (∑ i, w i * xStar i) - cornerSupportFun S w) :
    cornerSupportFun U w = ∑ i, w i * xStar i ∧
      (∑ i, w i * xStar i) - cornerSupportFun S w =
        errorUnitDist E S xStar * cornerSupportFun E w ∧
      directionScore E U S w = supportExcess E U S ∧
      IsMaxOn (directionScore E U S) (probSimplex V) w := by
  obtain ⟨xOpt, hxOpt, hmaxOpt, hOpt_eq⟩ := exists_isMaxOn_errorUnitDist_eq_supportExcess
    hE hS_ne hS_comp hS_conv hS_down hU_ne hU_comp hU_nn
  have hd_eq : errorUnitDist E S xStar = supportExcess E U S :=
    (le_antisymm (hmaxOpt hxStar) (hmax hxOpt)).trans hOpt_eq
  have hEw_pos := hE.cornerSupportFun_pos w hw
  have h1 := (le_div_iff₀ hEw_pos).2 hcert
  have h2 : ((∑ i, w i * xStar i) - cornerSupportFun S w) / cornerSupportFun E w ≤
      directionScore E U S w := div_le_div_of_nonneg_right
        (by linarith [le_cornerSupportFun_of_isCompact hU_comp hxStar w]) hEw_pos.le
  have h3 := directionScore_le_supportExcess hE hU_ne hU_comp hS_ne hS_comp hw
  have hscore_eq : directionScore E U S w = supportExcess E U S := by linarith
  have hcert_eq := (div_eq_iff hEw_pos.ne').1 (by linarith :
    ((∑ i, w i * xStar i) - cornerSupportFun S w) / cornerSupportFun E w = errorUnitDist E S xStar)
  have hnum_eq := (div_eq_iff hEw_pos.ne').1 hscore_eq
  exact ⟨by rw [hd_eq] at hcert_eq; linarith, hcert_eq, hscore_eq, fun u hu ↦
    (directionScore_le_supportExcess hE hU_ne hU_comp hS_ne hS_comp hu).trans_eq hscore_eq.symm⟩

end GaugeAndInfimalConvolution

section CanonicalErrorUnits

/-- The canonical $L^2$ orthant error unit
$E_2 := \{z \in \mathbb{R}_+^V \mid \sum_i z_i^2 \le 1\}$. -/
@[expose] def l2ErrorUnit (V : Type*) [Fintype V] : Set (V → ℝ) :=
  {z ∈ nonnegOrthant V | ∑ i, (z i) ^ 2 ≤ 1}

variable {V : Type*} [Fintype V]

theorem l2ErrorUnit_def : l2ErrorUnit V = {z ∈ nonnegOrthant V | ∑ i, (z i) ^ 2 ≤ 1} := rfl

@[grind =] theorem mem_l2ErrorUnit_iff {z : V → ℝ} :
    z ∈ l2ErrorUnit V ↔ (∀ i, 0 ≤ z i) ∧ ∑ i, (z i) ^ 2 ≤ 1 := Iff.rfl

/-- `l2ErrorUnit V` is contained in `unitCube V`. -/
theorem l2ErrorUnit_subset_unitCube : l2ErrorUnit V ⊆ unitCube V := fun z hz ↦
  mem_unitCube_iff.2 fun i ↦ ⟨hz.1 i, by
    nlinarith [hz.1 i, (Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j))
      (Finset.mem_univ i)).trans hz.2]⟩

/-- `l2ErrorUnit V` is compact. -/
theorem isCompact_l2ErrorUnit : IsCompact (l2ErrorUnit V) :=
  (isCompact_unitCube V).of_isClosed_subset ((isClosed_nonnegOrthant V).inter
    (isClosed_le (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).pow 2) continuous_const))
    l2ErrorUnit_subset_unitCube

/-- `l2ErrorUnit V` is convex. -/
theorem convex_l2ErrorUnit : Convex ℝ (l2ErrorUnit V) := fun x hx y hy a b ha hb hab ↦
  ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), by
    calc ∑ i, (a * x i + b * y i) ^ 2
        ≤ ∑ i, (a * (x i) ^ 2 + b * (y i) ^ 2) := Finset.sum_le_sum fun i _ ↦ by
          nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i - y i)), hab]
      _ = a * ∑ i, (x i) ^ 2 + b * ∑ i, (y i) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hx.2 ha,
          mul_le_mul_of_nonneg_left hy.2 hb]⟩

/-- `l2ErrorUnit V` is downward-closed on $\mathbb{R}_+^V$. -/
theorem isDownwardClosedOnOrthant_l2ErrorUnit : IsDownwardClosedOnOrthant (l2ErrorUnit V) :=
  ⟨fun _ hz ↦ hz.1, fun _ hz _ hy ↦ ⟨fun i ↦ (hy i).1,
    (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (hy i).1 (hy i).2 2).trans hz.2⟩⟩

/-- Support function of `l2ErrorUnit V` in nonnegative directions:
$\sigma_{E_2}(w) = \sqrt{\sum_i w_i^2}$. -/
theorem cornerSupportFun_l2ErrorUnit {w : V → ℝ} (hw : w ∈ nonnegOrthant V) :
    cornerSupportFun (l2ErrorUnit V) w = Real.sqrt (∑ i, (w i) ^ 2) := by
  have h0 : (0 : V → ℝ) ∈ l2ErrorUnit V := ⟨fun _ ↦ le_rfl, by simp⟩
  refine le_antisymm ((cornerSupportFun_le_iff_of_isCompact ⟨0, h0⟩
    isCompact_l2ErrorUnit).2 fun z hz ↦
      (Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hz.1 i))).symm ▸
        Real.sqrt_le_sqrt ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w z).trans
          (mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hz.2))) ?_
  set S := ∑ i, (w i) ^ 2; have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · rw [← hS0, Real.sqrt_zero]
    simpa using le_cornerSupportFun_of_isCompact isCompact_l2ErrorUnit h0 w
  · set r := Real.sqrt S; have hr_pos : 0 < r := Real.sqrt_pos.2 hS_pos
    have hz : r⁻¹ • w ∈ l2ErrorUnit V := ⟨fun i ↦ mul_nonneg (inv_nonneg.2 hr_pos.le) (hw i), by
      have hsq : ∑ i, (r⁻¹ * w i) ^ 2 = (r ^ 2)⁻¹ * S := by
        simp_rw [mul_pow, ← Finset.mul_sum, inv_pow, S]
      simp only [Pi.smul_apply, smul_eq_mul, hsq, r, Real.sq_sqrt hS_nn,
        inv_mul_cancel₀ hS_pos.ne', le_rfl]⟩
    have hval : ∑ i, w i * (r⁻¹ • w) i = r := by
      have hsum : ∑ i, w i * (r⁻¹ • w) i = r⁻¹ * r ^ 2 := by
        rw [Real.sq_sqrt hS_nn]; simp only [Pi.smul_apply, smul_eq_mul, S, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum]; field_simp [hr_pos.ne']
    exact hval ▸ le_cornerSupportFun_of_isCompact isCompact_l2ErrorUnit hz w

/-- Euclidean-norm form: $\sigma_{E_2}(w) = \|w\|_2$ for $w \in \mathbb{R}_+^V$. -/
theorem cornerSupportFun_l2ErrorUnit_eq_norm {w : V → ℝ} (hw : w ∈ nonnegOrthant V) :
    cornerSupportFun (l2ErrorUnit V) w = ‖(WithLp.equiv 2 (V → ℝ)).symm w‖ := by
  rw [cornerSupportFun_l2ErrorUnit hw, PiLp.norm_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]

/-- The $L^2$ orthant error unit satisfies `IsErrorUnit`. -/
theorem isErrorUnit_l2ErrorUnit : IsErrorUnit (l2ErrorUnit V) :=
  ⟨⟨0, fun _ ↦ le_rfl, by simp⟩, isCompact_l2ErrorUnit, convex_l2ErrorUnit,
    isDownwardClosedOnOrthant_l2ErrorUnit, fun w hw ↦ by
      rw [cornerSupportFun_l2ErrorUnit hw.1, Real.sqrt_pos]
      obtain ⟨i₀, hi₀⟩ := exists_pos_of_mem_probSimplex hw
      exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos hi₀⟩⟩

/-- Extended gauge of `l2ErrorUnit V` on $\mathbb{R}_+^V$:
$\gamma_{E_2}(z) = \sqrt{\sum_i z_i^2}$. -/
theorem egauge_l2ErrorUnit {z : V → ℝ} (hz : z ∈ nonnegOrthant V) :
    egauge ℝ≥0 (l2ErrorUnit V) z = ENNReal.ofReal (Real.sqrt (∑ i, (z i) ^ 2)) := by
  have h0 : (0 : V → ℝ) ∈ l2ErrorUnit V := ⟨fun _ ↦ le_rfl, by simp⟩
  refine egauge_eq_ofReal_of_le_iff (Real.sqrt_nonneg _) fun ε hε ↦ ?_
  rw [egauge_le_ofReal_iff_mem_smul isCompact_l2ErrorUnit convex_l2ErrorUnit h0 hε]
  rcases hε.eq_or_lt with rfl | hε_pos
  · refine ⟨by rintro ⟨_, _, rfl⟩; simp, fun hsq ↦ ⟨0, h0, ?_⟩⟩
    have hsum0 := le_antisymm ((Real.sqrt_le_iff.1 hsq).2.trans_eq (by norm_num))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hz0 : z = 0 := funext fun i ↦ sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg
      fun j _ ↦ sq_nonneg (z j)).1 hsum0 i (Finset.mem_univ i))
    simp [hz0]
  · rw [Set.mem_smul_set_iff_inv_smul_mem₀ hε_pos.ne', mem_l2ErrorUnit_iff,
      Real.sqrt_le_left hε_pos.le]
    have hsum_eq : ∑ i, (ε⁻¹ * z i) ^ 2 = (∑ i, (z i) ^ 2) / ε ^ 2 := by
      simp_rw [mul_pow, ← Finset.mul_sum, inv_pow, div_eq_inv_mul]
    simp only [Pi.smul_apply, smul_eq_mul, hsum_eq, div_le_one (sq_pos_of_pos hε_pos)]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ mul_nonneg (inv_nonneg.2 hε_pos.le) (hz i), h⟩⟩

/-- Extended gauge of `l2ErrorUnit V` outside $\mathbb{R}_+^V$ equals `⊤`. -/
theorem egauge_l2ErrorUnit_of_notMem {z : V → ℝ} (hz : z ∉ nonnegOrthant V) :
    egauge ℝ≥0 (l2ErrorUnit V) z = ⊤ :=
  egauge_eq_top_of_notMem_nonnegOrthant isDownwardClosedOnOrthant_l2ErrorUnit.1 hz

/-- Support function of $[0, 1]^V$ in nonnegative directions:
$\sigma_{[0, 1]^V}(w) = \sum_i w_i$. -/
theorem cornerSupportFun_unitCube_of_nonneg {w : V → ℝ} (hw : w ∈ nonnegOrthant V) :
    cornerSupportFun (unitCube V) w = ∑ i, w i := by
  have h1 : (fun _ : V ↦ (1 : ℝ)) ∈ unitCube V := mem_unitCube_iff.2 fun _ ↦ ⟨zero_le_one, le_rfl⟩
  refine le_antisymm ?_ ?_
  · refine (cornerSupportFun_le_iff_of_isCompact (isConvexCorner_unitCube V).nonempty
      (isCompact_unitCube V)).2 fun x hx ↦ Finset.sum_le_sum fun i _ ↦ ?_
    simpa using mul_le_mul_of_nonneg_left (mem_unitCube_iff.1 hx i).2 (hw i)
  · simpa using le_cornerSupportFun_of_isCompact (isCompact_unitCube V) h1 w

/-- On `probSimplex V`, the support function of `unitCube V` is identically `1`. -/
theorem cornerSupportFun_unitCube_of_mem_probSimplex {w : V → ℝ} (hw : w ∈ probSimplex V) :
    cornerSupportFun (unitCube V) w = 1 := (cornerSupportFun_unitCube_of_nonneg hw.1).trans hw.2

/-- The unit cube $[0, 1]^V$ is an error unit. -/
theorem isErrorUnit_unitCube : IsErrorUnit (unitCube V) :=
  ⟨(isConvexCorner_unitCube V).nonempty, isCompact_unitCube V, convex_unitCube V,
    isDownwardClosedOnOrthant_unitCube V, fun _ hw ↦ by
      rw [cornerSupportFun_unitCube_of_mem_probSimplex hw]; exact zero_lt_one⟩

/-- Non-vacuity witness: `[0, 1]^2` in `Fin 2 → ℝ` is an error unit. -/
theorem isErrorUnit_unitCube_fin_two : IsErrorUnit (unitCube (Fin 2)) := isErrorUnit_unitCube

/-- On `probSimplex V`, `directionScore (unitCube V) U S` equals the unnormalized support gap. -/
theorem directionScore_unitCube_of_mem_probSimplex {U S : Set (V → ℝ)}
    {w : V → ℝ} (hw : w ∈ probSimplex V) :
    directionScore (unitCube V) U S w = cornerSupportFun U w - cornerSupportFun S w := by
  rw [directionScore_def, cornerSupportFun_unitCube_of_mem_probSimplex hw, div_one]

/-- Extended gauge of `unitCube V` on $\mathbb{R}_+^V$: $\gamma_{[0, 1]^V}(z) = \|z\|_\infty$. -/
theorem egauge_unitCube {z : V → ℝ} (hz : z ∈ nonnegOrthant V) :
    egauge ℝ≥0 (unitCube V) z = ENNReal.ofReal ‖z‖ := by
  have h0 : (0 : V → ℝ) ∈ unitCube V := (isConvexCorner_unitCube V).zero_mem
  refine egauge_eq_ofReal_of_le_iff (norm_nonneg z) fun ε hε ↦ ?_
  rw [egauge_le_ofReal_iff_mem_smul (isCompact_unitCube V) (convex_unitCube V) h0 hε,
    pi_norm_le_iff_of_nonneg hε]
  rcases hε.eq_or_lt with rfl | hε_pos
  · refine ⟨by rintro ⟨_, _, rfl⟩ i; simp, fun hle ↦ ⟨0, h0, funext fun i ↦ ?_⟩⟩
    have hi := hle i; rw [Real.norm_eq_abs, abs_of_nonneg (hz i)] at hi
    simp [le_antisymm hi (hz i)]
  · rw [Set.mem_smul_set_iff_inv_smul_mem₀ hε_pos.ne', mem_unitCube_iff]
    refine forall_congr' fun i ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (hz i),
      inv_mul_le_iff₀ hε_pos, mul_one]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨mul_nonneg (inv_nonneg.2 hε_pos.le) (hz i), h⟩⟩

/-- **Coordinatewise-clamping $L^\infty$ nearest-point existence**: for nonempty compact
downward-closed $S \subseteq \mathbb{R}_+^V$ and $x \in \mathbb{R}_+^V$, there exists a sup-norm
nearest point $q \in S$ with $q \le x$ coordinatewise. -/
theorem exists_nearest_le_sup_of_isDownwardClosedOnOrthant {S : Set (V → ℝ)}
    (hS_ne : S.Nonempty) (hS_comp : IsCompact S) (hS_down : IsDownwardClosedOnOrthant S)
    {x : V → ℝ} (hx : x ∈ nonnegOrthant V) :
    ∃ q ∈ S, (∀ i, q i ≤ x i) ∧ ‖x - q‖ = Metric.infDist x S := by
  obtain ⟨s₀, hs₀, hdist⟩ := hS_comp.exists_infDist_eq_dist hS_ne x
  let q : V → ℝ := fun i ↦ min (s₀ i) (x i)
  have hqS : q ∈ S := hS_down.down_closed hs₀ fun i ↦
    ⟨le_min (hS_down.nonneg hs₀ i) (hx i), min_le_left _ _⟩
  have hnorm_le : ‖x - q‖ ≤ ‖x - s₀‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦
    (by simp only [q, Pi.sub_apply, Real.norm_eq_abs]
        rcases le_total (s₀ i) (x i) with h | h
        · rw [min_eq_left h]
        · rw [min_eq_right h, sub_self, abs_zero]; exact abs_nonneg _ :
      ‖(x - q) i‖ ≤ ‖(x - s₀) i‖).trans (norm_le_pi_norm (x - s₀) i)
  exact ⟨q, hqS, fun i ↦ min_le_right _ _, le_antisymm (by rw [hdist, dist_eq_norm]; exact hnorm_le)
    (by rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hqS)⟩

/-- **Coordinatewise-clamping $L^2$ nearest-point existence**: for nonempty compact
downward-closed $S \subseteq \mathbb{R}_+^V$ and $x \in \mathbb{R}_+^V$, there exists a
Euclidean nearest point $q \in S$ with $q \le x$ coordinatewise. -/
theorem exists_nearest_le_euclidean_of_isDownwardClosedOnOrthant {S : Set (V → ℝ)}
    (hS_ne : S.Nonempty) (hS_comp : IsCompact S) (hS_down : IsDownwardClosedOnOrthant S)
    {x : V → ℝ} (hx : x ∈ nonnegOrthant V) :
    let toEuc := (WithLp.equiv 2 (V → ℝ)).symm
    ∃ q ∈ S, (∀ i, q i ≤ x i) ∧
      dist (toEuc x) (toEuc q) = Metric.infDist (toEuc x) (toEuc '' S) := by
  let toEuc := (WithLp.equiv 2 (V → ℝ)).symm
  obtain ⟨_, ⟨s₀, hs₀, rfl⟩, hdist⟩ :=
    (hS_comp.image (PiLp.continuous_toLp 2 fun _ : V ↦ ℝ)).exists_infDist_eq_dist
      (hS_ne.image toEuc) (toEuc x)
  let q : V → ℝ := fun i ↦ min (s₀ i) (x i)
  have hqS : q ∈ S := hS_down.down_closed hs₀ fun i ↦
    ⟨le_min (hS_down.nonneg hs₀ i) (hx i), min_le_left _ _⟩
  have hdist_le : dist (toEuc x) (toEuc q) ≤ dist (toEuc x) (toEuc s₀) := by
    rw [PiLp.dist_eq_of_L2, PiLp.dist_eq_of_L2]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ by
      simpa only [toEuc, WithLp.equiv_symm_apply, PiLp.toLp_apply, q, Real.dist_eq, sq_abs] using
        sq_sub_min_le (x i) (s₀ i))
  exact ⟨q, hqS, fun i ↦ min_le_right _ _,
    le_antisymm (hdist ▸ hdist_le) (Metric.infDist_le_dist_of_mem ⟨q, hqS, rfl⟩)⟩

private lemma errorUnitDist_eq_of_clamped [Nonempty V] {E S : Set (V → ℝ)}
    (hE : IsErrorUnit E) (hS_ne : S.Nonempty) (hS_comp : IsCompact S) (hS_conv : Convex ℝ S)
    (hS_down : IsDownwardClosedOnOrthant S) {x : V → ℝ} (hx : x ∈ nonnegOrthant V) {d : ℝ}
    (hd : 0 ≤ d) (hupper : ∃ q ∈ S, egauge ℝ≥0 E (x - q) ≤ ENNReal.ofReal d)
    (hlower : ∀ q ∈ S, ENNReal.ofReal d ≤ egauge ℝ≥0 E (x - q)) : errorUnitDist E S x = d := by
  have hinf := iInf_egauge_sub_eq_errorUnitDist hE hS_ne hS_comp hS_conv hS_down hx
  obtain ⟨q₀, hq₀S, hq₀_le⟩ := hupper
  exact le_antisymm ((ENNReal.ofReal_le_ofReal_iff hd).1 (hinf ▸ (iInf₂_le q₀ hq₀S).trans hq₀_le))
    ((ENNReal.ofReal_le_ofReal_iff (errorUnitDist_nonneg _ _ _)).1 (hinf ▸ le_iInf₂ hlower))

/-- **One-sided $L^\infty$ reduction**: $d_{[0, 1]^V}(x) = \mathrm{dist}_\infty(x, S)$ for
nonempty compact convex downward-closed $S \subseteq \mathbb{R}_+^V$ and
$x \in \mathbb{R}_+^V$. -/
theorem errorUnitDist_unitCube_eq_infDist [Nonempty V] {S : Set (V → ℝ)}
    (hS_ne : S.Nonempty) (hS_comp : IsCompact S) (hS_conv : Convex ℝ S)
    (hS_down : IsDownwardClosedOnOrthant S) {x : V → ℝ} (hx : x ∈ nonnegOrthant V) :
    errorUnitDist (unitCube V) S x = Metric.infDist x S := by
  obtain ⟨q₀, hq₀S, hq₀_le, hq₀_norm⟩ :=
    exists_nearest_le_sup_of_isDownwardClosedOnOrthant hS_ne hS_comp hS_down hx
  refine errorUnitDist_eq_of_clamped isErrorUnit_unitCube hS_ne hS_comp hS_conv hS_down hx
    Metric.infDist_nonneg
    ⟨q₀, hq₀S, by rw [egauge_unitCube (z := x - q₀) fun i ↦ sub_nonneg.2 (hq₀_le i), hq₀_norm]⟩
    fun q hq ↦ ?_
  by_cases hsub : x - q ∈ nonnegOrthant V
  · rw [egauge_unitCube hsub]
    exact ENNReal.ofReal_le_ofReal (dist_eq_norm x q ▸ Metric.infDist_le_dist_of_mem hq)
  · rw [egauge_unitCube_of_notMem hsub]; exact le_top

/-- **One-sided $L^2$ reduction**: $d_{E_2}(x) = \mathrm{dist}_2(x, S)$ for nonempty compact
convex downward-closed $S \subseteq \mathbb{R}_+^V$ and $x \in \mathbb{R}_+^V$. -/
theorem errorUnitDist_l2ErrorUnit_eq_infDist [Nonempty V] {S : Set (V → ℝ)}
    (hS_ne : S.Nonempty) (hS_comp : IsCompact S) (hS_conv : Convex ℝ S)
    (hS_down : IsDownwardClosedOnOrthant S) {x : V → ℝ} (hx : x ∈ nonnegOrthant V) :
    let toEuc := (WithLp.equiv 2 (V → ℝ)).symm
    errorUnitDist (l2ErrorUnit V) S x = Metric.infDist (toEuc x) (toEuc '' S) := by
  let toEuc := (WithLp.equiv 2 (V → ℝ)).symm
  obtain ⟨q₀, hq₀S, hq₀_le, hq₀_dist⟩ :=
    exists_nearest_le_euclidean_of_isDownwardClosedOnOrthant hS_ne hS_comp hS_down hx
  have hsqrt_dist : ∀ q : V → ℝ, Real.sqrt (∑ i, ((x - q) i) ^ 2) = dist (toEuc x) (toEuc q) :=
    fun q ↦ by
      rw [PiLp.dist_eq_of_L2]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [toEuc, WithLp.equiv_symm_apply, PiLp.toLp_apply, Real.dist_eq, sq_abs]
  refine errorUnitDist_eq_of_clamped isErrorUnit_l2ErrorUnit hS_ne hS_comp hS_conv hS_down hx
    Metric.infDist_nonneg
    ⟨q₀, hq₀S, by
      rw [egauge_l2ErrorUnit (z := x - q₀) fun i ↦ sub_nonneg.2 (hq₀_le i),
        hsqrt_dist q₀, hq₀_dist]⟩ fun q hq ↦ ?_
  by_cases hsub : x - q ∈ nonnegOrthant V
  · rw [egauge_l2ErrorUnit hsub, hsqrt_dist q]
    exact ENNReal.ofReal_le_ofReal (Metric.infDist_le_dist_of_mem ⟨q, hq, rfl⟩)
  · rw [egauge_l2ErrorUnit_of_notMem hsub]; exact le_top

end CanonicalErrorUnits

end PaperLib.Optimization.ConvexCorner
