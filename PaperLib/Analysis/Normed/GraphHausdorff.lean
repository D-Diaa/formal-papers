module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Minkowski-Ball Hausdorff Distance and Linear Graph Subspaces in $L^2$ Products

This module develops two general metric-analytic tools for comparing linear and bounded graph
manifolds inside $L^2$ Banach-space products under standard Lean axioms:

1. **Minkowski-ball Hausdorff distance** (`PaperLib.Metric.minkowskiHausdorffDist`): for subsets
   `A, B` of a seminormed additive commutative group `X`, the infimum of radii `r ≥ 0` such that
   `A ⊆ B + B_r(0)` and `B ⊆ A + B_r(0)`. Pointwise addition with the open `r`-ball around `0`
   equals `Metric.thickening r`, and on nonempty bounded subsets
   `PaperLib.Metric.minkowskiHausdorffDist` coincides with Mathlib's `Metric.hausdorffDist`.
2. **Linear first-coordinate graph subspaces in `WithLp 2 (U × V)`**
   (`PaperLib.Submodule.fstGraphL2`, `PaperLib.Submodule.fstGraphL2Equiv`): for a continuous linear
   operator `L : V →L[ℝ] U`, the closed graph subspace `{(u, v) | u = L v}` equipped with the
   product `L²` norm, its canonical topological linear isomorphism with `V`, quantitative
   `O(‖L₁ - L₂‖ * M)` Lipschitz Hausdorff bounds over bounded parameter sets and on closed-ball
   intersections `∩ Metric.closedBall 0 M`, and matching positive lower bounds and global
   unboundedness (`Metric.hausdorffEDist = ⊤`) for distinct scalar multiples of the identity on any
   nontrivial normed space.

## Main definitions

- `PaperLib.Metric.minkowskiHausdorffDist`: Minkowski-ball Hausdorff distance between subsets of a
  seminormed additive commutative group.
- `PaperLib.Submodule.fstGraphL2`: closed linear first-coordinate graph subspace
  `{(u, v) | u = L v}` in `WithLp 2 (U × V)`.
- `PaperLib.Submodule.fstGraphL2Equiv`: canonical continuous linear equivalence
  `V ≃L[ℝ] PaperLib.Submodule.fstGraphL2 L`.

## Main results

- `PaperLib.Metric.minkowskiHausdorffDist_def`, `PaperLib.Metric.mem_add_ball_zero_iff`,
  `PaperLib.Metric.add_ball_zero_eq_thickening`, `PaperLib.Metric.subset_add_ball_zero_iff`:
  equivalence between `B + Metric.ball 0 r` and `Metric.thickening r B`.
- `PaperLib.Metric.minkowskiHausdorffDist_nonneg`, `PaperLib.Metric.minkowskiHausdorffDist_comm`,
  `PaperLib.Metric.minkowskiHausdorffDist_self`,
  `PaperLib.Metric.minkowskiHausdorffDist_le_of_subset`,
  `PaperLib.Metric.exists_pos_subset_add_ball_zero`,
  `PaperLib.Metric.minkowskiHausdorffDist_eq_hausdorffDist`,
  `PaperLib.Metric.minkowskiHausdorffDist_triangle`: metric properties and agreement with
  `Metric.hausdorffDist` on nonempty bounded sets.
- `PaperLib.Submodule.coe_fstGraphL2`, `PaperLib.Submodule.mem_fstGraphL2_iff`,
  `PaperLib.Submodule.toLp_mem_fstGraphL2_iff`, `PaperLib.Submodule.toLp_graph_mem_fstGraphL2`,
  `PaperLib.Submodule.isClosed_fstGraphL2`, `PaperLib.Submodule.norm_le_norm_toLp_graph`,
  `PaperLib.Submodule.norm_toLp_graph_le`, `PaperLib.Submodule.fstGraphL2Equiv_apply`,
  `PaperLib.Submodule.coe_fstGraphL2Equiv_apply`, `PaperLib.Submodule.fstGraphL2Equiv_symm_apply`:
  membership, closedness, norm bounds, and equivalence API for `PaperLib.Submodule.fstGraphL2`.
- `PaperLib.Submodule.dist_toLp_graph`, `PaperLib.Submodule.image_toLp_graph_nonempty`,
  `PaperLib.Submodule.isBounded_image_toLp_graph`,
  `PaperLib.Submodule.isBounded_image_toLp_graph_of_norm_le`,
  `PaperLib.Submodule.hausdorffDist_image_toLp_graph_le`,
  `PaperLib.Submodule.minkowskiHausdorffDist_image_toLp_graph_le`,
  `PaperLib.Submodule.fstGraphL2_inter_closedBall_nonempty`,
  `PaperLib.Submodule.isBounded_fstGraphL2_inter_closedBall`,
  `PaperLib.Submodule.hausdorffDist_fstGraphL2_inter_closedBall_le`,
  `PaperLib.Submodule.minkowskiHausdorffDist_fstGraphL2_inter_closedBall_le`,
  `PaperLib.Submodule.fstGraphL2_eq_setOf_linear`, `PaperLib.Submodule.norm_smul_id_sub_smul_id_le`,
  `PaperLib.Submodule.hausdorffDist_fstGraphL2_smul_id_inter_closedBall_le`,
  `PaperLib.Submodule.minkowskiHausdorffDist_fstGraphL2_smul_id_inter_closedBall_le`:
  linear-equation representation and quantitative Lipschitz Hausdorff bounds on bounded subsets and
  closed balls.
- `PaperLib.Submodule.le_dist_toLp_smul_of_mem_fstGraphL2`,
  `PaperLib.Submodule.le_infEDist_toLp_smul_fstGraphL2`,
  `PaperLib.Submodule.le_hausdorffDist_fstGraphL2_smul_id_inter_closedBall`,
  `PaperLib.Submodule.le_minkowskiHausdorffDist_fstGraphL2_smul_id_inter_closedBall`,
  `PaperLib.Submodule.hausdorffDist_fstGraphL2_smul_id_inter_closedBall_pos`,
  `PaperLib.Submodule.minkowskiHausdorffDist_fstGraphL2_smul_id_inter_closedBall_pos`,
  `PaperLib.Submodule.le_hausdorffDist_fstGraphL2_zero_inter_closedBall`,
  `PaperLib.Submodule.hausdorffDist_fstGraphL2_zero_inter_closedBall_pos`,
  `PaperLib.Submodule.hausdorffEDist_fstGraphL2_smul_id_eq_top`,
  `PaperLib.Submodule.not_fstGraphL2_smul_id_subset_add_ball_zero`: quantitative positive lower
  bounds on bounded balls and unbounded global separation (`Metric.hausdorffEDist = ⊤`).

## References

- D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics, vol. 33, American Mathematical Society, 2001, `doi:10.1090/gsm/033`.
- J. Heinonen, *Lectures on Analysis on Metric Spaces*, Springer, 2001,
  `ISBN 0-387-95104-0`, `doi:10.1007/978-1-4613-0131-8`.
- L. Ambrosio, N. Fusco, and D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, `ISBN 9780198502456`,
  `doi:10.1093/oso/9780198502456.001.0001`.
- D. R. Adams and L. I. Hedberg, *Function Spaces and Potential Theory*, Grundlehren der
  mathematischen Wissenschaften, vol. 314, Springer, 1996, `doi:10.1007/978-3-662-03282-4`.
-/

public section

open Set Bornology
open scoped ENNReal NNReal Pointwise

namespace PaperLib

/-! ### 1. Minkowski-ball Hausdorff distance -/

namespace Metric

section SeminormedAddCommGroup

variable {X : Type*} [SeminormedAddCommGroup X]

/-- Minkowski-ball Hausdorff distance between subsets `A` and `B` of a seminormed additive
commutative group `X`, defined as the infimum of radii `r ≥ 0` such that
`A ⊆ B + Metric.ball 0 r` and `B ⊆ A + Metric.ball 0 r`. -/
noncomputable def minkowskiHausdorffDist (A B : Set X) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ A ⊆ B + _root_.Metric.ball (0 : X) r ∧ B ⊆ A + _root_.Metric.ball (0 : X) r}

/-- Unfolding equation for `PaperLib.Metric.minkowskiHausdorffDist`. -/
theorem minkowskiHausdorffDist_def (A B : Set X) :
    minkowskiHausdorffDist A B =
      sInf {r : ℝ | 0 ≤ r ∧ A ⊆ B + _root_.Metric.ball (0 : X) r ∧
        B ⊆ A + _root_.Metric.ball (0 : X) r} := by
  rfl

/-- A point `x` belongs to the Minkowski sum `B + Metric.ball 0 r` if and only if there exists
`y ∈ B` within distance `r` of `x`. -/
theorem mem_add_ball_zero_iff {B : Set X} {x : X} {r : ℝ} :
    x ∈ B + _root_.Metric.ball (0 : X) r ↔ ∃ y ∈ B, dist x y < r := by
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    refine ⟨y, hy, ?_⟩
    simpa [dist_eq_norm] using mem_ball_zero_iff.mp hz
  · rintro ⟨y, hy, hxy⟩
    refine ⟨y, hy, x - y, ?_, add_sub_cancel y x⟩
    simpa [dist_eq_norm] using hxy

/-- Pointwise addition with the open `r`-ball around `0` coincides with `Metric.thickening r`. -/
theorem add_ball_zero_eq_thickening (B : Set X) (r : ℝ) :
    B + _root_.Metric.ball (0 : X) r = _root_.Metric.thickening r B := by
  ext x
  rw [mem_add_ball_zero_iff, _root_.Metric.mem_thickening_iff]

/-- Inclusion into `B + Metric.ball 0 r` is equivalent to inclusion into
`Metric.thickening r B`. -/
theorem subset_add_ball_zero_iff {A B : Set X} {r : ℝ} :
    A ⊆ B + _root_.Metric.ball (0 : X) r ↔ A ⊆ _root_.Metric.thickening r B := by
  rw [add_ball_zero_eq_thickening]

private lemma bddBelow_minkowskiHausdorffSet (A B : Set X) :
    BddBelow {r : ℝ | 0 ≤ r ∧ A ⊆ B + _root_.Metric.ball (0 : X) r ∧
      B ⊆ A + _root_.Metric.ball (0 : X) r} :=
  ⟨0, fun _ hr ↦ hr.1⟩

/-- `PaperLib.Metric.minkowskiHausdorffDist` is always nonnegative. -/
theorem minkowskiHausdorffDist_nonneg (A B : Set X) :
    0 ≤ minkowskiHausdorffDist A B :=
  Real.sInf_nonneg fun _ hr ↦ hr.1

/-- Symmetry of `PaperLib.Metric.minkowskiHausdorffDist`. -/
theorem minkowskiHausdorffDist_comm (A B : Set X) :
    minkowskiHausdorffDist A B = minkowskiHausdorffDist B A := by
  rw [minkowskiHausdorffDist_def, minkowskiHausdorffDist_def]
  congr 1
  ext r
  exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨h0, h2, h1⟩, fun ⟨h0, h1, h2⟩ ↦ ⟨h0, h2, h1⟩⟩

/-- Upper bound for `PaperLib.Metric.minkowskiHausdorffDist` from mutual `r`-ball inclusions. -/
theorem minkowskiHausdorffDist_le_of_subset {A B : Set X} {r : ℝ} (hr : 0 ≤ r)
    (hAB : A ⊆ B + _root_.Metric.ball (0 : X) r) (hBA : B ⊆ A + _root_.Metric.ball (0 : X) r) :
    minkowskiHausdorffDist A B ≤ r :=
  csInf_le (bddBelow_minkowskiHausdorffSet A B) ⟨hr, hAB, hBA⟩

/-- The Minkowski-ball Hausdorff distance from any set to itself vanishes. -/
@[simp]
theorem minkowskiHausdorffDist_self (A : Set X) :
    minkowskiHausdorffDist A A = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (minkowskiHausdorffDist_nonneg A A)
  rw [zero_add]
  exact minkowskiHausdorffDist_le_of_subset hε.le
    (subset_add_ball_zero_iff.mpr (_root_.Metric.self_subset_thickening hε A))
    (subset_add_ball_zero_iff.mpr (_root_.Metric.self_subset_thickening hε A))

/-- Any two nonempty bounded subsets admit a positive radius `R` for which each is contained in
the Minkowski `R`-ball neighborhood of the other. -/
theorem exists_pos_subset_add_ball_zero {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hbA : IsBounded A) (hbB : IsBounded B) :
    ∃ R > 0, A ⊆ B + _root_.Metric.ball (0 : X) R ∧ B ⊆ A + _root_.Metric.ball (0 : X) R := by
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  have hbu : IsBounded (A ∪ B) := hbA.union hbB
  refine ⟨_root_.Metric.diam (A ∪ B) + 1,
    add_pos_of_nonneg_of_pos _root_.Metric.diam_nonneg zero_lt_one, ?_, ?_⟩
  · intro x hx
    rw [mem_add_ball_zero_iff]
    exact ⟨b₀, hb₀, (_root_.Metric.dist_le_diam_of_mem hbu (subset_union_left hx)
      (subset_union_right hb₀)).trans_lt (lt_add_one _)⟩
  · intro y hy
    rw [mem_add_ball_zero_iff]
    exact ⟨a₀, ha₀, (_root_.Metric.dist_le_diam_of_mem hbu (subset_union_right hy)
      (subset_union_left ha₀)).trans_lt (lt_add_one _)⟩

/-- On nonempty bounded subsets of a seminormed additive commutative group,
`PaperLib.Metric.minkowskiHausdorffDist` coincides with `Metric.hausdorffDist`. -/
theorem minkowskiHausdorffDist_eq_hausdorffDist {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hbA : IsBounded A) (hbB : IsBounded B) :
    minkowskiHausdorffDist A B = _root_.Metric.hausdorffDist A B := by
  have hfin : _root_.Metric.hausdorffEDist A B ≠ ⊤ :=
    _root_.Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB hbA hbB
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hr_nonneg : 0 ≤ _root_.Metric.hausdorffDist A B + ε :=
      add_nonneg _root_.Metric.hausdorffDist_nonneg hε.le
    have hlt : _root_.Metric.hausdorffDist A B < _root_.Metric.hausdorffDist A B + ε :=
      lt_add_of_pos_right _ hε
    refine minkowskiHausdorffDist_le_of_subset hr_nonneg (fun x hx ↦ ?_) (fun y hy ↦ ?_)
    · rw [mem_add_ball_zero_iff]
      exact _root_.Metric.exists_dist_lt_of_hausdorffDist_lt hx hlt hfin
    · rw [mem_add_ball_zero_iff]
      obtain ⟨x, hxA, hxy⟩ := _root_.Metric.exists_dist_lt_of_hausdorffDist_lt' hy hlt hfin
      exact ⟨x, hxA, by rwa [dist_comm]⟩
  · obtain ⟨R, hR_pos, hR_AB, hR_BA⟩ := exists_pos_subset_add_ball_zero hA hB hbA hbB
    refine le_csInf ⟨R, hR_pos.le, hR_AB, hR_BA⟩ fun r ⟨hr, hAB, hBA⟩ ↦ ?_
    refine _root_.Metric.hausdorffDist_le_of_infDist hr (fun x hx ↦ ?_) (fun y hy ↦ ?_)
    · obtain ⟨y, hyB, hxy⟩ := mem_add_ball_zero_iff.mp (hAB hx)
      exact (_root_.Metric.infDist_le_dist_of_mem hyB).trans hxy.le
    · obtain ⟨x, hxA, hyx⟩ := mem_add_ball_zero_iff.mp (hBA hy)
      exact (_root_.Metric.infDist_le_dist_of_mem hxA).trans hyx.le

/-- Triangle inequality for `PaperLib.Metric.minkowskiHausdorffDist` on nonempty bounded
subsets. -/
theorem minkowskiHausdorffDist_triangle {A B C : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hC : C.Nonempty) (hbA : IsBounded A) (hbB : IsBounded B) (hbC : IsBounded C) :
    minkowskiHausdorffDist A C ≤ minkowskiHausdorffDist A B + minkowskiHausdorffDist B C := by
  rw [minkowskiHausdorffDist_eq_hausdorffDist hA hC hbA hbC,
    minkowskiHausdorffDist_eq_hausdorffDist hA hB hbA hbB,
    minkowskiHausdorffDist_eq_hausdorffDist hB hC hbB hbC]
  exact _root_.Metric.hausdorffDist_triangle
    (_root_.Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB hbA hbB)

end SeminormedAddCommGroup

end Metric

/-! ### 2. Linear graph subspaces in `WithLp 2 (U × V)` and Lipschitz Hausdorff bounds -/

namespace Submodule

section GraphSubspace

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The linear first-coordinate graph subspace `{(u, v) | u = L v}` inside the `L²` product space
`WithLp 2 (U × V)` associated to a continuous linear operator `L : V →L[ℝ] U`. -/
def fstGraphL2 (L : V →L[ℝ] U) : _root_.Submodule ℝ (WithLp 2 (U × V)) where
  carrier := {p : WithLp 2 (U × V) | p.ofLp.1 = L p.ofLp.2}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    change p.ofLp.1 + q.ofLp.1 = L (p.ofLp.2 + q.ofLp.2)
    rw [map_add, hp, hq]
  smul_mem' c {p} hp := by
    change c • p.ofLp.1 = L (c • p.ofLp.2)
    rw [map_smul, hp]

/-- Carrier set of `PaperLib.Submodule.fstGraphL2 L`. -/
theorem coe_fstGraphL2 (L : V →L[ℝ] U) :
    (fstGraphL2 L : Set (WithLp 2 (U × V))) = {p : WithLp 2 (U × V) | p.ofLp.1 = L p.ofLp.2} := by
  rfl

/-- Membership characterization for `PaperLib.Submodule.fstGraphL2 L`. -/
@[simp, grind =]
theorem mem_fstGraphL2_iff {L : V →L[ℝ] U} {p : WithLp 2 (U × V)} :
    p ∈ fstGraphL2 L ↔ p.ofLp.1 = L p.ofLp.2 := by
  rfl

/-- Membership characterization for `WithLp.toLp 2 (u, v)` in `PaperLib.Submodule.fstGraphL2 L`. -/
theorem toLp_mem_fstGraphL2_iff {L : V →L[ℝ] U} {u : U} {v : V} :
    WithLp.toLp 2 (u, v) ∈ fstGraphL2 L ↔ u = L v := by
  rfl

/-- Every graph pair `WithLp.toLp 2 (L v, v)` belongs to `PaperLib.Submodule.fstGraphL2 L`. -/
theorem toLp_graph_mem_fstGraphL2 (L : V →L[ℝ] U) (v : V) :
    WithLp.toLp 2 (L v, v) ∈ fstGraphL2 L := by
  rfl

/-- The graph subspace `PaperLib.Submodule.fstGraphL2 L` of a continuous linear operator is closed
in `WithLp 2 (U × V)`. -/
theorem isClosed_fstGraphL2 (L : V →L[ℝ] U) :
    IsClosed (fstGraphL2 L : Set (WithLp 2 (U × V))) :=
  isClosed_eq (WithLp.continuous_fst 2 U V) (L.continuous.comp (WithLp.continuous_snd 2 U V))

/-- The parameter norm `‖v‖` is bounded above by the `L²` graph norm `‖WithLp.toLp 2 (L v, v)‖`. -/
theorem norm_le_norm_toLp_graph (L : V →L[ℝ] U) (v : V) :
    ‖v‖ ≤ ‖WithLp.toLp 2 (L v, v)‖ :=
  WithLp.norm_snd_le U (WithLp.toLp 2 (L v, v))

/-- The `L²` norm of `WithLp.toLp 2 (L v, v)` is at most `√(‖L‖ ^ 2 + 1) * ‖v‖`. -/
theorem norm_toLp_graph_le (L : V →L[ℝ] U) (v : V) :
    ‖WithLp.toLp 2 (L v, v)‖ ≤ Real.sqrt (‖L‖ ^ 2 + 1) * ‖v‖ := by
  calc
    ‖WithLp.toLp 2 (L v, v)‖ = √(‖L v‖ ^ 2 + ‖v‖ ^ 2) := WithLp.prod_norm_eq_of_L2 _
    _ ≤ √((‖L‖ ^ 2 + 1) * ‖v‖ ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      have hLv : ‖L v‖ ^ 2 ≤ (‖L‖ * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm v) 2
      linarith
    _ = √(‖L‖ ^ 2 + 1) * ‖v‖ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg v)]

/-- Canonical continuous linear equivalence `V ≃L[ℝ] PaperLib.Submodule.fstGraphL2 L` sending `v`
to `⟨WithLp.toLp 2 (L v, v), _⟩` with inverse `p ↦ p.1.ofLp.2`. -/
def fstGraphL2Equiv (L : V →L[ℝ] U) : V ≃L[ℝ] fstGraphL2 L where
  toFun v := ⟨WithLp.toLp 2 (L v, v), rfl⟩
  map_add' v₁ v₂ := by
    ext1
    simp [← WithLp.toLp_add]
  map_smul' c v := by
    ext1
    simp [← WithLp.toLp_smul]
  invFun p := p.1.ofLp.2
  left_inv _ := rfl
  right_inv := fun ⟨p, hp⟩ ↦ by
    ext1
    exact WithLp.ofLp_injective 2 (Prod.ext hp.symm rfl)
  continuous_toFun :=
    ((WithLp.prod_continuous_toLp 2 U V).comp (L.continuous.prodMk continuous_id)).subtype_mk _
  continuous_invFun := (WithLp.continuous_snd 2 U V).comp continuous_subtype_val

/-- Application formula for `PaperLib.Submodule.fstGraphL2Equiv`. -/
@[simp, grind =]
theorem fstGraphL2Equiv_apply (L : V →L[ℝ] U) (v : V) :
    fstGraphL2Equiv L v = ⟨WithLp.toLp 2 (L v, v), toLp_graph_mem_fstGraphL2 L v⟩ := by
  rfl

/-- Coercion of `PaperLib.Submodule.fstGraphL2Equiv L v` into `WithLp 2 (U × V)`. -/
theorem coe_fstGraphL2Equiv_apply (L : V →L[ℝ] U) (v : V) :
    (fstGraphL2Equiv L v : WithLp 2 (U × V)) = WithLp.toLp 2 (L v, v) := by
  rfl

/-- Inverse application formula for `PaperLib.Submodule.fstGraphL2Equiv`. -/
@[simp, grind =]
theorem fstGraphL2Equiv_symm_apply (L : V →L[ℝ] U) (p : fstGraphL2 L) :
    (fstGraphL2Equiv L).symm p = p.1.ofLp.2 := by
  rfl

/-- Pointwise `L²` distance between graph points over the same parameter `v : V`. -/
theorem dist_toLp_graph (L₁ L₂ : V →L[ℝ] U) (v : V) :
    dist (WithLp.toLp 2 (L₁ v, v)) (WithLp.toLp 2 (L₂ v, v)) = ‖(L₁ - L₂) v‖ := by
  rw [dist_eq_norm, ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self, ← sub_apply, WithLp.norm_toLp_fst]

/-- The graph image over a nonempty parameter set `S ⊆ V` is nonempty. -/
theorem image_toLp_graph_nonempty (L : V →L[ℝ] U) {S : Set V} (hS : S.Nonempty) :
    ((fun v ↦ WithLp.toLp 2 (L v, v)) '' S).Nonempty :=
  hS.image _

/-- The graph image over a parameter set `S ⊆ V` with `‖v‖ ≤ M` for all `v ∈ S` is bounded. -/
theorem isBounded_image_toLp_graph_of_norm_le (L : V →L[ℝ] U) {S : Set V} {M : ℝ}
    (hM : ∀ v ∈ S, ‖v‖ ≤ M) :
    IsBounded ((fun v ↦ WithLp.toLp 2 (L v, v)) '' S) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨Real.sqrt (‖L‖ ^ 2 + 1) * max M 0, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  exact (norm_toLp_graph_le L v).trans
    (mul_le_mul_of_nonneg_left ((hM v hv).trans (le_max_left M 0)) (Real.sqrt_nonneg _))

/-- The graph image over a bounded parameter set `S ⊆ V` is bounded in `WithLp 2 (U × V)`. -/
theorem isBounded_image_toLp_graph (L : V →L[ℝ] U) {S : Set V} (hbS : IsBounded S) :
    IsBounded ((fun v ↦ WithLp.toLp 2 (L v, v)) '' S) := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbS
  exact isBounded_image_toLp_graph_of_norm_le L hM

/-- Quantitative Lipschitz Hausdorff bound between graphs of `L₁` and `L₂` over a parameter set
`S ⊆ V` bounded in norm by `M ≥ 0`. -/
theorem hausdorffDist_image_toLp_graph_le (L₁ L₂ : V →L[ℝ] U) {S : Set V} {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ v ∈ S, ‖v‖ ≤ M) :
    _root_.Metric.hausdorffDist ((fun v ↦ WithLp.toLp 2 (L₁ v, v)) '' S)
      ((fun v ↦ WithLp.toLp 2 (L₂ v, v)) '' S) ≤ ‖L₁ - L₂‖ * M := by
  refine _root_.Metric.hausdorffDist_le_of_mem_dist (mul_nonneg (norm_nonneg _) hM₀) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨WithLp.toLp 2 (L₂ v, v), mem_image_of_mem _ hv, ?_⟩
    rw [dist_toLp_graph]
    exact ((L₁ - L₂).le_opNorm v).trans (mul_le_mul_of_nonneg_left (hM v hv) (norm_nonneg _))
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨WithLp.toLp 2 (L₁ v, v), mem_image_of_mem _ hv, ?_⟩
    rw [dist_comm, dist_toLp_graph]
    exact ((L₁ - L₂).le_opNorm v).trans (mul_le_mul_of_nonneg_left (hM v hv) (norm_nonneg _))

/-- Quantitative Lipschitz `PaperLib.Metric.minkowskiHausdorffDist` bound between graphs of `L₁`
and `L₂` over a nonempty parameter set `S ⊆ V` bounded in norm by `M`. -/
theorem minkowskiHausdorffDist_image_toLp_graph_le (L₁ L₂ : V →L[ℝ] U) {S : Set V} {M : ℝ}
    (hS : S.Nonempty) (hM : ∀ v ∈ S, ‖v‖ ≤ M) :
    Metric.minkowskiHausdorffDist ((fun v ↦ WithLp.toLp 2 (L₁ v, v)) '' S)
      ((fun v ↦ WithLp.toLp 2 (L₂ v, v)) '' S) ≤ ‖L₁ - L₂‖ * M := by
  have ⟨v₀, hv₀⟩ := hS
  have hM₀ : 0 ≤ M := (norm_nonneg v₀).trans (hM v₀ hv₀)
  rw [Metric.minkowskiHausdorffDist_eq_hausdorffDist
    (image_toLp_graph_nonempty L₁ hS) (image_toLp_graph_nonempty L₂ hS)
    (isBounded_image_toLp_graph_of_norm_le L₁ hM) (isBounded_image_toLp_graph_of_norm_le L₂ hM)]
  exact hausdorffDist_image_toLp_graph_le L₁ L₂ hM₀ hM

/-- For `M ≥ 0`, the intersection of `PaperLib.Submodule.fstGraphL2 L` with
`Metric.closedBall 0 M` contains `0` and is therefore nonempty. -/
theorem fstGraphL2_inter_closedBall_nonempty (L : V →L[ℝ] U) {M : ℝ} (hM : 0 ≤ M) :
    ((fstGraphL2 L : Set (WithLp 2 (U × V))) ∩ _root_.Metric.closedBall 0 M).Nonempty :=
  ⟨0, (fstGraphL2 L).zero_mem, _root_.Metric.mem_closedBall_self hM⟩

/-- The intersection of `PaperLib.Submodule.fstGraphL2 L` with `Metric.closedBall 0 M` is
bounded. -/
theorem isBounded_fstGraphL2_inter_closedBall (L : V →L[ℝ] U) (M : ℝ) :
    IsBounded ((fstGraphL2 L : Set (WithLp 2 (U × V))) ∩ _root_.Metric.closedBall 0 M) :=
  _root_.Metric.isBounded_closedBall.subset inter_subset_right

private lemma exists_mem_fstGraphL2_inter_closedBall_dist_le (L₁ L₂ : V →L[ℝ] U) {M : ℝ}
    (hM : 0 ≤ M) {w : WithLp 2 (U × V)}
    (hw : w ∈ (fstGraphL2 L₁ : Set (WithLp 2 (U × V))) ∩ _root_.Metric.closedBall 0 M) :
    ∃ z' ∈ (fstGraphL2 L₂ : Set (WithLp 2 (U × V))) ∩ _root_.Metric.closedBall 0 M,
      dist w z' ≤ 2 * ‖L₁ - L₂‖ * M := by
  let v : V := w.ofLp.2
  have hw_eq : w = WithLp.toLp 2 (L₁ v, v) :=
    WithLp.ofLp_injective 2 (Prod.ext hw.1 rfl)
  have hw_norm : ‖w‖ ≤ M := mem_closedBall_zero_iff.mp hw.2
  have hv_norm : ‖v‖ ≤ M := (WithLp.norm_snd_le U w).trans hw_norm
  let z : WithLp 2 (U × V) := WithLp.toLp 2 (L₂ v, v)
  have hz_mem : z ∈ fstGraphL2 L₂ := toLp_graph_mem_fstGraphL2 L₂ v
  have hwz : dist w z ≤ ‖L₁ - L₂‖ * M := by
    rw [hw_eq, dist_toLp_graph]
    exact ((L₁ - L₂).le_opNorm v).trans (mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _))
  have hz_norm : ‖z‖ ≤ M + ‖L₁ - L₂‖ * M := by
    calc
      ‖z‖ = dist z 0 := (dist_zero_right z).symm
      _ ≤ dist z w + dist w 0 := dist_triangle z w 0
      _ = ‖w‖ + dist w z := by rw [dist_comm z w, dist_zero_right, add_comm]
      _ ≤ M + ‖L₁ - L₂‖ * M := add_le_add hw_norm hwz
  by_cases hzM : ‖z‖ ≤ M
  · refine ⟨z, ⟨hz_mem, mem_closedBall_zero_iff.mpr hzM⟩, ?_⟩
    have hnonneg : 0 ≤ ‖L₁ - L₂‖ * M := mul_nonneg (norm_nonneg _) hM
    linarith
  · replace hzM : M < ‖z‖ := not_le.mp hzM
    have hz_pos : 0 < ‖z‖ := hM.trans_lt hzM
    let z' : WithLp 2 (U × V) := (M / ‖z‖) • z
    have hz'_mem : z' ∈ fstGraphL2 L₂ := (fstGraphL2 L₂).smul_mem (M / ‖z‖) hz_mem
    have hz'_ball : z' ∈ _root_.Metric.closedBall (0 : WithLp 2 (U × V)) M := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hM hz_pos.le), div_mul_cancel₀ M hz_pos.ne']
    have hzz' : dist z z' ≤ ‖L₁ - L₂‖ * M := by
      have hdiv_lt : M / ‖z‖ < 1 := (div_lt_one hz_pos).mpr hzM
      have hsub_pos : 0 ≤ 1 - M / ‖z‖ := sub_nonneg.mpr hdiv_lt.le
      calc
        dist z z' = ‖(1 : ℝ) • z - (M / ‖z‖) • z‖ := by rw [dist_eq_norm, one_smul]
        _ = ‖(1 - M / ‖z‖) • z‖ := by rw [sub_smul]
        _ = (1 - M / ‖z‖) * ‖z‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsub_pos]
        _ = ‖z‖ - M := by rw [sub_mul, one_mul, div_mul_cancel₀ M hz_pos.ne']
        _ ≤ ‖L₁ - L₂‖ * M := by linarith
    refine ⟨z', ⟨hz'_mem, hz'_ball⟩, ?_⟩
    calc
      dist w z' ≤ dist w z + dist z z' := dist_triangle w z z'
      _ ≤ ‖L₁ - L₂‖ * M + ‖L₁ - L₂‖ * M := add_le_add hwz hzz'
      _ = 2 * ‖L₁ - L₂‖ * M := by ring

/-- Quantitative Lipschitz Hausdorff bound between closed-ball truncations of
`PaperLib.Submodule.fstGraphL2 L₁` and `PaperLib.Submodule.fstGraphL2 L₂` of radius `M ≥ 0`. -/
theorem hausdorffDist_fstGraphL2_inter_closedBall_le (L₁ L₂ : V →L[ℝ] U) {M : ℝ} (hM : 0 ≤ M) :
    _root_.Metric.hausdorffDist
      ((fstGraphL2 L₁ : Set (WithLp 2 (U × V))) ∩ _root_.Metric.closedBall 0 M)
      ((fstGraphL2 L₂ : Set (WithLp 2 (U × V))) ∩ _root_.Metric.closedBall 0 M) ≤
        2 * ‖L₁ - L₂‖ * M := by
  refine _root_.Metric.hausdorffDist_le_of_mem_dist (by positivity)
    (fun w hw ↦ exists_mem_fstGraphL2_inter_closedBall_dist_le L₁ L₂ hM hw)
    (fun w hw ↦ ?_)
  rw [norm_sub_rev L₁ L₂]
  exact exists_mem_fstGraphL2_inter_closedBall_dist_le L₂ L₁ hM hw

/-- Quantitative Lipschitz `PaperLib.Metric.minkowskiHausdorffDist` bound between closed-ball
truncations of `PaperLib.Submodule.fstGraphL2 L₁` and `PaperLib.Submodule.fstGraphL2 L₂` of
radius `M ≥ 0`. -/
theorem minkowskiHausdorffDist_fstGraphL2_inter_closedBall_le (L₁ L₂ : V →L[ℝ] U) {M : ℝ}
    (hM : 0 ≤ M) :
    Metric.minkowskiHausdorffDist
      ((fstGraphL2 L₁ : Set (WithLp 2 (U × V))) ∩ _root_.Metric.closedBall 0 M)
      ((fstGraphL2 L₂ : Set (WithLp 2 (U × V))) ∩ _root_.Metric.closedBall 0 M) ≤
        2 * ‖L₁ - L₂‖ * M := by
  rw [Metric.minkowskiHausdorffDist_eq_hausdorffDist
    (fstGraphL2_inter_closedBall_nonempty L₁ hM) (fstGraphL2_inter_closedBall_nonempty L₂ hM)
    (isBounded_fstGraphL2_inter_closedBall L₁ M) (isBounded_fstGraphL2_inter_closedBall L₂ M)]
  exact hausdorffDist_fstGraphL2_inter_closedBall_le L₁ L₂ hM

end GraphSubspace

section ScalarGraph

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- For `a ≠ 0`, the linear relation `{p : WithLp 2 (H × H) | a • p.ofLp.1 + b • p.ofLp.2 = 0}`
equals the carrier of `PaperLib.Submodule.fstGraphL2 ((-a⁻¹ * b) • ContinuousLinearMap.id ℝ H)`.
-/
theorem fstGraphL2_eq_setOf_linear {a b : ℝ} (ha : a ≠ 0) :
    {p : WithLp 2 (H × H) | a • p.ofLp.1 + b • p.ofLp.2 = 0} =
      (fstGraphL2 ((-a⁻¹ * b) • ContinuousLinearMap.id ℝ H) : Set (WithLp 2 (H × H))) := by
  ext p
  rw [Set.mem_ofPred_eq, SetLike.mem_coe, mem_fstGraphL2_iff, smul_apply,
    ContinuousLinearMap.id_apply]
  constructor
  · intro h
    have h₁ : a • p.ofLp.1 = -(b • p.ofLp.2) := eq_neg_of_add_eq_zero_left h
    calc
      p.ofLp.1 = (a⁻¹ * a) • p.ofLp.1 := by rw [inv_mul_cancel₀ ha, one_smul]
      _ = a⁻¹ • (a • p.ofLp.1) := mul_smul a⁻¹ a _
      _ = a⁻¹ • -(b • p.ofLp.2) := by rw [h₁]
      _ = (-a⁻¹ * b) • p.ofLp.2 := by rw [smul_neg, ← neg_smul, mul_smul]
  · intro h
    rw [h, smul_smul, ← add_smul]
    have hscalar : a * (-a⁻¹ * b) + b = 0 := by
      calc
        a * (-a⁻¹ * b) + b = -(a * a⁻¹) * b + b := by ring
        _ = -1 * b + b := by rw [mul_inv_cancel₀ ha]
        _ = 0 := by ring
    rw [hscalar, zero_smul]

/-- Operator-norm bound `‖c₁ • id - c₂ • id‖ ≤ |c₁ - c₂|` on any real normed space `H`. -/
theorem norm_smul_id_sub_smul_id_le (c₁ c₂ : ℝ) :
    ‖c₁ • ContinuousLinearMap.id ℝ H - c₂ • ContinuousLinearMap.id ℝ H‖ ≤ |c₁ - c₂| := by
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le

/-- Closed-ball Hausdorff bound `≤ 2 * |c₁ - c₂| * M` between scalar-multiple graph subspaces in
`WithLp 2 (H × H)`. -/
theorem hausdorffDist_fstGraphL2_smul_id_inter_closedBall_le (c₁ c₂ : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    _root_.Metric.hausdorffDist
      ((fstGraphL2 (c₁ • ContinuousLinearMap.id ℝ H) : Set (WithLp 2 (H × H))) ∩
        _root_.Metric.closedBall 0 M)
      ((fstGraphL2 (c₂ • ContinuousLinearMap.id ℝ H) : Set (WithLp 2 (H × H))) ∩
        _root_.Metric.closedBall 0 M) ≤
        2 * |c₁ - c₂| * M := by
  refine (hausdorffDist_fstGraphL2_inter_closedBall_le _ _ hM).trans ?_
  have hle := norm_smul_id_sub_smul_id_le (H := H) c₁ c₂
  gcongr

/-- Closed-ball `PaperLib.Metric.minkowskiHausdorffDist` bound `≤ 2 * |c₁ - c₂| * M` between
scalar-multiple graph subspaces in `WithLp 2 (H × H)`. -/
theorem minkowskiHausdorffDist_fstGraphL2_smul_id_inter_closedBall_le (c₁ c₂ : ℝ) {M : ℝ}
    (hM : 0 ≤ M) :
    Metric.minkowskiHausdorffDist
      ((fstGraphL2 (c₁ • ContinuousLinearMap.id ℝ H) : Set (WithLp 2 (H × H))) ∩
        _root_.Metric.closedBall 0 M)
      ((fstGraphL2 (c₂ • ContinuousLinearMap.id ℝ H) : Set (WithLp 2 (H × H))) ∩
        _root_.Metric.closedBall 0 M) ≤
        2 * |c₁ - c₂| * M := by
  rw [Metric.minkowskiHausdorffDist_eq_hausdorffDist
    (fstGraphL2_inter_closedBall_nonempty _ hM) (fstGraphL2_inter_closedBall_nonempty _ hM)
    (isBounded_fstGraphL2_inter_closedBall _ M) (isBounded_fstGraphL2_inter_closedBall _ M)]
  exact hausdorffDist_fstGraphL2_smul_id_inter_closedBall_le c₁ c₂ hM

/-! ### 3. Sharpness, positive lower bounds on balls, and global unboundedness -/

/-- Pointwise distance lower bound from `WithLp.toLp 2 (c₁ • h, h)` to any point `z` in
`PaperLib.Submodule.fstGraphL2 (c₂ • ContinuousLinearMap.id ℝ H)`. -/
theorem le_dist_toLp_smul_of_mem_fstGraphL2 (c₁ c₂ : ℝ) (h : H) {z : WithLp 2 (H × H)}
    (hz : z ∈ fstGraphL2 (c₂ • ContinuousLinearMap.id ℝ H)) :
    |c₁ - c₂| * ‖h‖ / (1 + |c₂|) ≤ dist (WithLp.toLp 2 (c₁ • h, h)) z := by
  let w : WithLp 2 (H × H) := WithLp.toLp 2 (c₁ • h, h)
  let y : H := z.ofLp.2
  have hz_fst : z.ofLp.1 = c₂ • y := hz
  have h₁ : ‖c₁ • h - c₂ • y‖ ≤ dist w z := by
    have hfst : (w - z).fst = c₁ • h - c₂ • y := by
      change c₁ • h - z.ofLp.1 = c₁ • h - c₂ • y
      rw [hz_fst]
    rw [dist_eq_norm, ← hfst]
    exact WithLp.norm_fst_le H (w - z)
  have h₂ : ‖y - h‖ ≤ dist w z := by
    have hsnd : (w - z).snd = h - y := rfl
    rw [norm_sub_rev y h, dist_eq_norm, ← hsnd]
    exact WithLp.norm_snd_le H (w - z)
  have hident : (c₁ - c₂) • h = (c₁ • h - c₂ • y) + c₂ • (y - h) := by
    rw [sub_smul, smul_sub, sub_add_sub_cancel]
  have hpos : 0 < 1 + |c₂| := by positivity
  rw [div_le_iff₀' hpos]
  calc
    |c₁ - c₂| * ‖h‖ = ‖(c₁ - c₂) • h‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ = ‖(c₁ • h - c₂ • y) + c₂ • (y - h)‖ := by rw [hident]
    _ ≤ ‖c₁ • h - c₂ • y‖ + ‖c₂ • (y - h)‖ := norm_add_le _ _
    _ = ‖c₁ • h - c₂ • y‖ + |c₂| * ‖y - h‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ dist w z + |c₂| * dist w z := by gcongr
    _ = (1 + |c₂|) * dist w z := by ring

/-- Extended-real infimum distance lower bound from `WithLp.toLp 2 (c₁ • h, h)` to
`PaperLib.Submodule.fstGraphL2 (c₂ • ContinuousLinearMap.id ℝ H)`. -/
theorem le_infEDist_toLp_smul_fstGraphL2 (c₁ c₂ : ℝ) (h : H) :
    ENNReal.ofReal (|c₁ - c₂| * ‖h‖ / (1 + |c₂|)) ≤
      _root_.Metric.infEDist (WithLp.toLp 2 (c₁ • h, h))
        (fstGraphL2 (c₂ • ContinuousLinearMap.id ℝ H)) := by
  refine _root_.Metric.le_infEDist.mpr fun z hz ↦ ?_
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (le_dist_toLp_smul_of_mem_fstGraphL2 c₁ c₂ h hz)

end ScalarGraph

section NontrivialSharpness

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [Nontrivial H]

/-- Quantitative lower bound for `Metric.hausdorffDist` between closed-ball truncations of
scalar-multiple graph subspaces on any nontrivial real normed space `H`. -/
theorem le_hausdorffDist_fstGraphL2_smul_id_inter_closedBall (c₁ c₂ : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    |c₁ - c₂| * M / (2 * (|c₁| + 1) * (1 + |c₂|)) ≤
      _root_.Metric.hausdorffDist
        ((fstGraphL2 (c₁ • ContinuousLinearMap.id ℝ H) : Set (WithLp 2 (H × H))) ∩
          _root_.Metric.closedBall 0 M)
        ((fstGraphL2 (c₂ • ContinuousLinearMap.id ℝ H) : Set (WithLp 2 (H × H))) ∩
          _root_.Metric.closedBall 0 M) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hc₁_pos : 0 < |c₁| + 1 := by positivity
  let s : ℝ := M / (2 * (|c₁| + 1) * ‖x‖)
  have hs_nonneg : 0 ≤ s := by positivity
  let h : H := s • x
  have hh_norm : ‖h‖ = M / (2 * (|c₁| + 1)) := by
    calc
      ‖h‖ = s * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs_nonneg]
      _ = M / (2 * (|c₁| + 1) * ‖x‖) * ‖x‖ := rfl
      _ = M / (2 * (|c₁| + 1)) := by
        rw [div_mul_eq_mul_div, mul_div_mul_right M _ hx_pos.ne']
  let w : WithLp 2 (H × H) := WithLp.toLp 2 (c₁ • h, h)
  have hw_norm : ‖w‖ ≤ M := by
    have hsplit : w = WithLp.toLp 2 (c₁ • h, (0 : H)) + WithLp.toLp 2 ((0 : H), h) := by
      rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
    calc
      ‖w‖ ≤ ‖WithLp.toLp 2 (c₁ • h, (0 : H))‖ + ‖WithLp.toLp 2 ((0 : H), h)‖ := by
        rw [hsplit]
        exact norm_add_le _ _
      _ = |c₁| * ‖h‖ + ‖h‖ := by
        rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd, norm_smul, Real.norm_eq_abs]
      _ = (|c₁| + 1) * (M / (2 * (|c₁| + 1))) := by rw [hh_norm]; ring
      _ = M / 2 := by field_simp [hc₁_pos.ne']
      _ ≤ M := half_le_self hM
  let B₁ : Set (WithLp 2 (H × H)) :=
    (fstGraphL2 (c₁ • ContinuousLinearMap.id ℝ H) : Set (WithLp 2 (H × H))) ∩
      _root_.Metric.closedBall 0 M
  let B₂ : Set (WithLp 2 (H × H)) :=
    (fstGraphL2 (c₂ • ContinuousLinearMap.id ℝ H) : Set (WithLp 2 (H × H))) ∩
      _root_.Metric.closedBall 0 M
  have hw_mem : w ∈ B₁ := ⟨by simp [w], mem_closedBall_zero_iff.mpr hw_norm⟩
  have hB₁_ne : B₁.Nonempty := ⟨w, hw_mem⟩
  have hB₂_ne : B₂.Nonempty := fstGraphL2_inter_closedBall_nonempty _ hM
  have hfin : _root_.Metric.hausdorffEDist B₁ B₂ ≠ ⊤ :=
    _root_.Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hB₁_ne hB₂_ne
      (isBounded_fstGraphL2_inter_closedBall _ M) (isBounded_fstGraphL2_inter_closedBall _ M)
  have hinf : |c₁ - c₂| * ‖h‖ / (1 + |c₂|) ≤ _root_.Metric.infDist w B₂ :=
    (_root_.Metric.le_infDist hB₂_ne).mpr fun z hz ↦
      le_dist_toLp_smul_of_mem_fstGraphL2 c₁ c₂ h hz.1
  calc
    |c₁ - c₂| * M / (2 * (|c₁| + 1) * (1 + |c₂|)) = |c₁ - c₂| * ‖h‖ / (1 + |c₂|) := by
      rw [hh_norm, ← mul_div_assoc, div_div]
    _ ≤ _root_.Metric.infDist w B₂ := hinf
    _ ≤ _root_.Metric.hausdorffDist B₁ B₂ :=
      _root_.Metric.infDist_le_hausdorffDist_of_mem hw_mem hfin

/-- Quantitative lower bound for `PaperLib.Metric.minkowskiHausdorffDist` between closed-ball
truncations of scalar-multiple graph subspaces on any nontrivial real normed space `H`. -/
theorem le_minkowskiHausdorffDist_fstGraphL2_smul_id_inter_closedBall (c₁ c₂ : ℝ) {M : ℝ}
    (hM : 0 ≤ M) :
    |c₁ - c₂| * M / (2 * (|c₁| + 1) * (1 + |c₂|)) ≤
      Metric.minkowskiHausdorffDist
        ((fstGraphL2 (c₁ • ContinuousLinearMap.id ℝ H) : Set (WithLp 2 (H × H))) ∩
          _root_.Metric.closedBall 0 M)
        ((fstGraphL2 (c₂ • ContinuousLinearMap.id ℝ H) : Set (WithLp 2 (H × H))) ∩
          _root_.Metric.closedBall 0 M) := by
  rw [Metric.minkowskiHausdorffDist_eq_hausdorffDist
    (fstGraphL2_inter_closedBall_nonempty _ hM) (fstGraphL2_inter_closedBall_nonempty _ hM)
    (isBounded_fstGraphL2_inter_closedBall _ M) (isBounded_fstGraphL2_inter_closedBall _ M)]
  exact le_hausdorffDist_fstGraphL2_smul_id_inter_closedBall c₁ c₂ hM

/-- Strict positivity of `Metric.hausdorffDist` between distinct scalar-multiple graph subspaces
truncated to `Metric.closedBall 0 M` for `M > 0`. -/
theorem hausdorffDist_fstGraphL2_smul_id_inter_closedBall_pos {c₁ c₂ M : ℝ} (hc : c₁ ≠ c₂)
    (hM : 0 < M) :
    0 < _root_.Metric.hausdorffDist
      ((fstGraphL2 (c₁ • ContinuousLinearMap.id ℝ H) : Set (WithLp 2 (H × H))) ∩
        _root_.Metric.closedBall 0 M)
      ((fstGraphL2 (c₂ • ContinuousLinearMap.id ℝ H) : Set (WithLp 2 (H × H))) ∩
        _root_.Metric.closedBall 0 M) :=
  lt_of_lt_of_le (div_pos (mul_pos (abs_sub_pos.mpr hc) hM) (by positivity))
    (le_hausdorffDist_fstGraphL2_smul_id_inter_closedBall c₁ c₂ hM.le)

/-- Strict positivity of `PaperLib.Metric.minkowskiHausdorffDist` between distinct scalar-multiple
graph subspaces truncated to `Metric.closedBall 0 M` for `M > 0`. -/
theorem minkowskiHausdorffDist_fstGraphL2_smul_id_inter_closedBall_pos {c₁ c₂ M : ℝ}
    (hc : c₁ ≠ c₂) (hM : 0 < M) :
    0 < Metric.minkowskiHausdorffDist
      ((fstGraphL2 (c₁ • ContinuousLinearMap.id ℝ H) : Set (WithLp 2 (H × H))) ∩
        _root_.Metric.closedBall 0 M)
      ((fstGraphL2 (c₂ • ContinuousLinearMap.id ℝ H) : Set (WithLp 2 (H × H))) ∩
        _root_.Metric.closedBall 0 M) := by
  rw [Metric.minkowskiHausdorffDist_eq_hausdorffDist
    (fstGraphL2_inter_closedBall_nonempty _ hM.le) (fstGraphL2_inter_closedBall_nonempty _ hM.le)
    (isBounded_fstGraphL2_inter_closedBall _ M) (isBounded_fstGraphL2_inter_closedBall _ M)]
  exact hausdorffDist_fstGraphL2_smul_id_inter_closedBall_pos hc hM

/-- Quantitative lower bound for the Hausdorff distance on `Metric.closedBall 0 M` between the
zero-slope subspace `PaperLib.Submodule.fstGraphL2 0 = {p | p.ofLp.1 = 0}` and
`PaperLib.Submodule.fstGraphL2 (c • ContinuousLinearMap.id ℝ H)`. -/
theorem le_hausdorffDist_fstGraphL2_zero_inter_closedBall (c : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    |c| * M / (2 * (1 + |c|)) ≤
      _root_.Metric.hausdorffDist
        ((fstGraphL2 (0 : H →L[ℝ] H) : Set (WithLp 2 (H × H))) ∩ _root_.Metric.closedBall 0 M)
        ((fstGraphL2 (c • ContinuousLinearMap.id ℝ H) : Set (WithLp 2 (H × H))) ∩
          _root_.Metric.closedBall 0 M) := by
  have h := le_hausdorffDist_fstGraphL2_smul_id_inter_closedBall (H := H) 0 c hM
  simpa [zero_smul] using h

/-- For `c ≠ 0` and `M > 0`, the Hausdorff distance on `Metric.closedBall 0 M` between the
zero-slope subspace `PaperLib.Submodule.fstGraphL2 0` and
`PaperLib.Submodule.fstGraphL2 (c • ContinuousLinearMap.id ℝ H)` is strictly positive. -/
theorem hausdorffDist_fstGraphL2_zero_inter_closedBall_pos {c M : ℝ} (hc : c ≠ 0) (hM : 0 < M) :
    0 < _root_.Metric.hausdorffDist
      ((fstGraphL2 (0 : H →L[ℝ] H) : Set (WithLp 2 (H × H))) ∩ _root_.Metric.closedBall 0 M)
      ((fstGraphL2 (c • ContinuousLinearMap.id ℝ H) : Set (WithLp 2 (H × H))) ∩
        _root_.Metric.closedBall 0 M) :=
  lt_of_lt_of_le (div_pos (mul_pos (abs_pos.mpr hc) hM) (by positivity))
    (le_hausdorffDist_fstGraphL2_zero_inter_closedBall c hM.le)

private lemma exists_mem_fstGraphL2_smul_id_dist_ge {c₁ c₂ d : ℝ} (hc : c₁ ≠ c₂) (hd : 0 ≤ d) :
    ∃ h : H, |c₁ - c₂| * ‖h‖ / (1 + |c₂|) = d := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hc_pos : 0 < |c₁ - c₂| := abs_sub_pos.mpr hc
  have hden_pos : 0 < 1 + |c₂| := by positivity
  let R : ℝ := d * (1 + |c₂|) / (|c₁ - c₂| * ‖x‖)
  have hR_nonneg : 0 ≤ R := by positivity
  refine ⟨R • x, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hR_nonneg]
  dsimp only [R]
  field_simp [hc_pos.ne', hx_pos.ne', hden_pos.ne']

/-- **Unbounded sharpness**: on any nontrivial real normed space `H`, distinct scalar-multiple
linear graph subspaces have infinite global Hausdorff edistance (`Metric.hausdorffEDist = ⊤`). -/
theorem hausdorffEDist_fstGraphL2_smul_id_eq_top {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) :
    _root_.Metric.hausdorffEDist
      (fstGraphL2 (c₁ • ContinuousLinearMap.id ℝ H) : Set (WithLp 2 (H × H)))
      (fstGraphL2 (c₂ • ContinuousLinearMap.id ℝ H) : Set (WithLp 2 (H × H))) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  obtain ⟨h, hh_val⟩ := exists_mem_fstGraphL2_smul_id_dist_ge (H := H) hc (NNReal.coe_nonneg r)
  have hw_mem : WithLp.toLp 2 (c₁ • h, h) ∈ fstGraphL2 (c₁ • ContinuousLinearMap.id ℝ H) := by
    simp
  calc
    (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := ENNReal.ofReal_coe_nnreal.symm
    _ = ENNReal.ofReal (|c₁ - c₂| * ‖h‖ / (1 + |c₂|)) := by rw [hh_val]
    _ ≤ _root_.Metric.infEDist (WithLp.toLp 2 (c₁ • h, h))
          (fstGraphL2 (c₂ • ContinuousLinearMap.id ℝ H)) :=
        le_infEDist_toLp_smul_fstGraphL2 c₁ c₂ h
    _ ≤ _root_.Metric.hausdorffEDist
          (fstGraphL2 (c₁ • ContinuousLinearMap.id ℝ H) : Set (WithLp 2 (H × H)))
          (fstGraphL2 (c₂ • ContinuousLinearMap.id ℝ H) : Set (WithLp 2 (H × H))) :=
        _root_.Metric.infEDist_le_hausdorffEDist_of_mem hw_mem

/-- On any nontrivial real normed space `H`, if `c₁ ≠ c₂`, then for every radius `r : ℝ` the
unbounded graph subspace `PaperLib.Submodule.fstGraphL2 (c₁ • ContinuousLinearMap.id ℝ H)` is not
contained in the Minkowski `r`-ball neighborhood of
`PaperLib.Submodule.fstGraphL2 (c₂ • ContinuousLinearMap.id ℝ H)`. -/
theorem not_fstGraphL2_smul_id_subset_add_ball_zero {c₁ c₂ r : ℝ} (hc : c₁ ≠ c₂) :
    ¬ ((fstGraphL2 (c₁ • ContinuousLinearMap.id ℝ H) : Set (WithLp 2 (H × H))) ⊆
      (fstGraphL2 (c₂ • ContinuousLinearMap.id ℝ H) : Set (WithLp 2 (H × H))) +
        _root_.Metric.ball 0 r) := by
  intro hsub
  let r' : ℝ := max r 0 + 1
  have hr'_nonneg : 0 ≤ r' := add_nonneg (le_max_right r 0) zero_le_one
  have hrr' : r < r' := (le_max_left r 0).trans_lt (lt_add_one _)
  obtain ⟨h, hh_val⟩ := exists_mem_fstGraphL2_smul_id_dist_ge (H := H) hc hr'_nonneg
  have hw_mem : WithLp.toLp 2 (c₁ • h, h) ∈
      (fstGraphL2 (c₁ • ContinuousLinearMap.id ℝ H) : Set (WithLp 2 (H × H))) := by
    simp
  obtain ⟨z, hz, hwz⟩ := Metric.mem_add_ball_zero_iff.mp (hsub hw_mem)
  have hle := le_dist_toLp_smul_of_mem_fstGraphL2 c₁ c₂ h hz
  rw [hh_val] at hle
  exact (hwz.trans_le (hrr'.le.trans hle)).false

end NontrivialSharpness

end Submodule

end PaperLib
