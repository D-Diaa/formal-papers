/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.PositivelyHomogeneousGauge
public import PaperLib.Geometry.Convex.Polar
public import TauCeti.Analysis.Convex.Subdifferential

/-!
# Dual Gauges, Restricted Dual Gauges, Projection Operator Gauges, and Polyhedral Subdifferentials

This module develops definite gauges, dual gauges, subspace-restricted dual gauges, operator gauges
of linear endomorphisms, and polyhedral max-linear gauges on finite-dimensional real inner product
spaces, building directly on `Convex.IsGauge`, `InnerProductSpace.oneSidedPolar`,
`Submodule.starProjection`, and `TauCeti.subdifferential`:

1. **Definite gauges `Convex.IsDefiniteGauge`**: positive-definite gauges (`IsGauge p` with
   `p x = 0 → x = 0`), two-sided norm equivalence, continuity, compact sublevel sets, and
   origin-interior unit balls.
2. **Dual gauges `Convex.dualGauge` and gauge subdifferentials**: polar-dual gauge calculus,
   Hölder-type pairing inequality `⟪y, x⟫ ≤ dualGauge p y * p x`, unit-ball polarity
   `{y | dualGauge p y ≤ 1} = InnerProductSpace.oneSidedPolar {x | p x ≤ 1}`, biduality
   `dualGauge (dualGauge p) x = p x`, and exact characterization of `TauCeti.subdifferential`
   of a definite gauge in terms of `dualGauge`.
3. **Restricted dual gauges `Convex.restrictedDualGauge`, minimum extension, and projection
   operator gauges `Convex.operatorGauge`**: subspace-restricted dual gauges, invariance under
   `Submodule.starProjection`, projection-image characterization of the restricted dual unit ball,
   minimum-norm orthogonal extension (`restrictedDualGauge p S y = inf_{ξ ∈ Sᗮ} dualGauge p (y + ξ)`
   with exact attainment), operator gauge calculus, and the projection-norm criterion characterizing
   equality of `dualGauge p` and `restrictedDualGauge p S` on `S` via
   `operatorGauge p S.starProjection = 1`.
4. **Polyhedral max-linear gauges `Convex.polyhedralGauge`**: finite maxima of linear functionals,
   definiteness under `0 ∈ interior (convexHull ℝ (Set.range v))`, polar identification
   `dualGauge (polyhedralGauge v) y ≤ 1 ↔ y ∈ convexHull ℝ (Set.range v)`, active atom sets
   `Convex.activeAtomSet`, and the exact convex-hull subdifferential formula.
5. **Nontrivial witnesses and hypothesis sharpness**: concrete `EuclideanSpace ℝ (Fin 2)` witnesses
   for the $\ell_1$ polyhedral gauge, its $\ell_\infty$ dual, coordinate vs.\ tilted projections
   (with exact operator gauge `6 / 5` and explicit orthogonal minimizer), polyhedral
   subdifferentials, and necessity of `S ≠ ⊥` in the projection-norm criterion.

## Main declarations

* `Convex.IsDefiniteGauge`, `Convex.isDefiniteGauge_def`, `Convex.isDefiniteGauge_iff`,
  `Convex.IsDefiniteGauge.isGauge`, `Convex.IsDefiniteGauge.eq_zero_of_eq_zero`,
  `Convex.IsDefiniteGauge.pos_of_ne_zero`, `Convex.IsDefiniteGauge.eq_zero_iff`,
  `Convex.IsDefiniteGauge.continuous`, `Convex.IsDefiniteGauge.exists_le_mul_norm`,
  `Convex.IsDefiniteGauge.exists_pos_mul_norm_le`, `Convex.IsDefiniteGauge.convex_sublevel`,
  `Convex.IsDefiniteGauge.isClosed_sublevel`, `Convex.IsDefiniteGauge.isCompact_sublevel`,
  `Convex.IsDefiniteGauge.zero_mem_interior_unitBall`, `Convex.norm_isDefiniteGauge`.
* `Convex.dualGauge`, `Convex.dualGauge_def`, `Convex.dualGauge_nonneg`, `Convex.dualGauge_zero`,
  `Convex.le_dualGauge_of_le_one`, `Convex.dualGauge_le_iff`,
  `Convex.exists_mem_unitBall_inner_eq_dualGauge`, `Convex.dualGauge_smul`,
  `Convex.dualGauge_add_le`, `Convex.inner_le_dualGauge_mul`, `Convex.isDefiniteGauge_dualGauge`,
  `Convex.unitBall_dualGauge_eq_oneSidedPolar`, `Convex.dualGauge_dualGauge_eq`,
  `Convex.dualGauge_norm_eq_norm`, `Convex.mem_subdifferential_iff_dualGauge_le_one`,
  `Convex.mem_subdifferential_iff_dualGauge_eq_one`.
* `Convex.restrictedDualGauge`, `Convex.restrictedDualGauge_def`,
  `Convex.restrictedDualGauge_nonneg`, `Convex.restrictedDualGauge_zero`,
  `Convex.restrictedDualGauge_le_dualGauge`, `Convex.le_restrictedDualGauge_of_le_one`,
  `Convex.restrictedDualGauge_le_iff`, `Convex.restrictedDualGauge_smul`,
  `Convex.restrictedDualGauge_add_le`, `Convex.inner_le_restrictedDualGauge_mul`,
  `Convex.restrictedDualGauge_comp_starProjection`,
  `Convex.restrictedDualGauge_eq_zero_iff_of_mem`,
  `Convex.unitBall_restrictedDualGauge_eq_image_starProjection`,
  `Convex.exists_mem_orthogonal_restrictedDualGauge_eq_dualGauge`,
  `Convex.restrictedDualGauge_eq_sInf_dualGauge`.
* `Convex.operatorGauge`, `Convex.operatorGauge_def`, `Convex.operatorGauge_nonneg`,
  `Convex.le_operatorGauge_of_le_one`, `Convex.operatorGauge_le_iff`,
  `Convex.apply_le_operatorGauge_mul`, `Convex.operatorGauge_id_eq_one`,
  `Convex.one_le_operatorGauge_of_isIdem`,
  `Convex.forall_dualGauge_eq_restrictedDualGauge_iff_operatorGauge_le_one`,
  `Convex.forall_dualGauge_eq_restrictedDualGauge_iff_operatorGauge_eq_one`.
* `Convex.polyhedralGauge`, `Convex.polyhedralGauge_def`, `Convex.le_polyhedralGauge`,
  `Convex.polyhedralGauge_le_iff`, `Convex.polyhedralGauge_zero`, `Convex.polyhedralGauge_smul`,
  `Convex.polyhedralGauge_add_le`, `Convex.convexOn_polyhedralGauge`,
  `Convex.isGauge_polyhedralGauge`, `Convex.isDefiniteGauge_polyhedralGauge`,
  `Convex.dualGauge_polyhedralGauge_le_one_iff`, `Convex.activeAtomSet`,
  `Convex.activeAtomSet_def`, `Convex.mem_activeAtomSet_iff`, `Convex.activeAtomSet_nonempty`,
  `Convex.mem_subdifferential_polyhedralGauge_iff`.
* `Convex.exists_dualGauge_polyhedral_witnesses_euclidean_fin_two`,
  `Convex.exists_bot_sharpness_forall_dualGauge_eq_restrictedDualGauge`.
-/

@[expose] public section

namespace Convex

open Set
open scoped RealInnerProductSpace

/-! ### 1. Definite Gauges -/

section DefiniteGaugeAlgebra

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A function `p : E → ℝ` is a *definite gauge* if it is a gauge (`Convex.IsGauge p`) and
vanishes only at the origin (`p x = 0 → x = 0`). -/
def IsDefiniteGauge (p : E → ℝ) : Prop :=
  IsGauge p ∧ ∀ x : E, p x = 0 → x = 0

/-- Definitional unfolding of `Convex.IsDefiniteGauge`. -/
theorem isDefiniteGauge_def (p : E → ℝ) :
    IsDefiniteGauge p = (IsGauge p ∧ ∀ x : E, p x = 0 → x = 0) := rfl

/-- Membership-style characterization of `Convex.IsDefiniteGauge`. -/
@[simp, grind =]
theorem isDefiniteGauge_iff {p : E → ℝ} :
    IsDefiniteGauge p ↔ IsGauge p ∧ ∀ x : E, p x = 0 → x = 0 := Iff.rfl

/-- Every definite gauge is a gauge. -/
theorem IsDefiniteGauge.isGauge {p : E → ℝ} (hp : IsDefiniteGauge p) : IsGauge p := hp.1

/-- A definite gauge vanishes only at `0`. -/
theorem IsDefiniteGauge.eq_zero_of_eq_zero {p : E → ℝ} (hp : IsDefiniteGauge p) {x : E}
    (hx : p x = 0) : x = 0 := hp.2 x hx

/-- A definite gauge is strictly positive away from `0`. -/
theorem IsDefiniteGauge.pos_of_ne_zero {p : E → ℝ} (hp : IsDefiniteGauge p) {x : E}
    (hx : x ≠ 0) : 0 < p x :=
  lt_of_le_of_ne (hp.isGauge.nonneg x) fun h ↦ hx (hp.eq_zero_of_eq_zero h.symm)

/-- For a definite gauge `p`, `p x = 0` holds if and only if `x = 0`. -/
theorem IsDefiniteGauge.eq_zero_iff {p : E → ℝ} (hp : IsDefiniteGauge p) {x : E} :
    p x = 0 ↔ x = 0 :=
  ⟨hp.eq_zero_of_eq_zero, fun h ↦ h ▸ hp.isGauge.map_zero⟩

/-- Sublevel sets `{x | p x ≤ r}` of a definite gauge are convex. -/
theorem IsDefiniteGauge.convex_sublevel {p : E → ℝ} (hp : IsDefiniteGauge p) (r : ℝ) :
    Convex ℝ {x : E | p x ≤ r} := by
  simpa using hp.isGauge.convexOn.convex_le r

private lemma eq_of_isGauge_of_unitBall_eq {p q : E → ℝ} (hp : IsGauge p) (hq : IsGauge q)
    (hball : {x : E | p x ≤ 1} = {x : E | q x ≤ 1}) (x : E) : p x = q x := by
  have hle_iff (t : ℝ) (ht : 0 < t) : p x ≤ t ↔ q x ≤ t := by
    have hmem : t⁻¹ • x ∈ {z : E | p z ≤ 1} ↔ t⁻¹ • x ∈ {z : E | q z ≤ 1} := by rw [hball]
    simpa only [Set.mem_ofPred_eq, hp.posHom x (inv_nonneg.mpr ht.le),
      hq.posHom x (inv_nonneg.mpr ht.le), inv_mul_le_iff₀ ht, mul_one] using hmem
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · exact (hle_iff (q x + ε) (by linarith [hq.nonneg x])).mpr (by linarith)
  · exact (hle_iff (p x + ε) (by linarith [hp.nonneg x])).mp (by linarith)

end DefiniteGaugeAlgebra

section DefiniteGaugeNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On any real normed space, the norm `‖·‖` is a definite gauge. -/
theorem norm_isDefiniteGauge : IsDefiniteGauge (norm : E → ℝ) :=
  ⟨⟨convexOn_univ_norm, norm_nonneg, fun x _ ht ↦ by rw [norm_smul, Real.norm_of_nonneg ht]⟩,
    fun _ hx ↦ norm_eq_zero.mp hx⟩

end DefiniteGaugeNormed

section DefiniteGaugeFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every definite gauge on a finite-dimensional real normed space is continuous. -/
theorem IsDefiniteGauge.continuous {p : E → ℝ} (hp : IsDefiniteGauge p) : Continuous p :=
  hp.isGauge.continuous_of_finiteDimensional

/-- Every definite gauge on a finite-dimensional real normed space satisfies a linear upper bound
`p x ≤ C * ‖x‖` with `C > 0`. -/
theorem IsDefiniteGauge.exists_le_mul_norm {p : E → ℝ} (hp : IsDefiniteGauge p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, p x ≤ C * ‖x‖ := by
  obtain ⟨C, hC⟩ := hp.isGauge.exists_le_mul_norm_of_finiteDimensional
  refine ⟨(C : ℝ) + 1, by positivity, fun x ↦ (hC x).trans ?_⟩
  nlinarith [norm_nonneg x]

/-- Every definite gauge on a finite-dimensional real normed space satisfies a positive lower
bound `c * ‖x‖ ≤ p x` with `c > 0`. -/
theorem IsDefiniteGauge.exists_pos_mul_norm_le {p : E → ℝ} (hp : IsDefiniteGauge p) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ≤ p x := by
  by_cases hne : (Metric.sphere (0 : E) 1).Nonempty
  · obtain ⟨u, hu, hmin⟩ :=
      (isCompact_sphere (0 : E) 1).exists_isMinOn hne hp.continuous.continuousOn
    have hu_norm : ‖u‖ = 1 := by simpa using hu
    have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu_norm; exact zero_ne_one hu_norm
    refine ⟨p u, hp.pos_of_ne_zero hu_ne, fun x ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp [hp.isGauge.map_zero]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hmem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hnx.ne']
      have hle : p u ≤ p (‖x‖⁻¹ • x) := hmin hmem
      rw [hp.isGauge.posHom x (inv_nonneg.mpr hnx.le), le_inv_mul_iff₀ hnx, mul_comm] at hle
      exact hle
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp [hp.isGauge.map_zero]
    · exfalso; refine hne ⟨‖x‖⁻¹ • x, ?_⟩
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Sublevel sets `{x | p x ≤ r}` of a definite gauge on a finite-dimensional real normed space
are closed. -/
theorem IsDefiniteGauge.isClosed_sublevel {p : E → ℝ} (hp : IsDefiniteGauge p) (r : ℝ) :
    IsClosed {x : E | p x ≤ r} :=
  isClosed_le hp.continuous continuous_const

/-- Sublevel sets `{x | p x ≤ r}` of a definite gauge on a finite-dimensional real normed space
are compact. -/
theorem IsDefiniteGauge.isCompact_sublevel {p : E → ℝ} (hp : IsDefiniteGauge p) (r : ℝ) :
    IsCompact {x : E | p x ≤ r} := by
  obtain ⟨c, hc, hle⟩ := hp.exists_pos_mul_norm_le
  refine (isCompact_closedBall (0 : E) (max r 0 / c)).of_isClosed_subset (hp.isClosed_sublevel r)
    fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hc, mul_comm]
  exact (hle x).trans ((Set.mem_ofPred_eq ▸ hx).trans (le_max_left r 0))

/-- The origin `0` lies in the interior of the unit sublevel ball `{x | p x ≤ 1}` of any definite
gauge on a finite-dimensional real normed space. -/
theorem IsDefiniteGauge.zero_mem_interior_unitBall {p : E → ℝ} (hp : IsDefiniteGauge p) :
    (0 : E) ∈ interior {x : E | p x ≤ 1} := by
  obtain ⟨C, hC, hle⟩ := hp.exists_le_mul_norm
  have hsub : Metric.closedBall (0 : E) C⁻¹ ⊆ {x : E | p x ≤ 1} := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact (hle x).trans (by calc C * ‖x‖ ≤ C * C⁻¹ := mul_le_mul_of_nonneg_left hx hC.le
      _ = 1 := mul_inv_cancel₀ hC.ne')
  exact interior_mono hsub (mem_interior_iff_mem_nhds.mpr
    (Metric.closedBall_mem_nhds (0 : E) (inv_pos.mpr hC)))

end DefiniteGaugeFiniteDim

/-! ### 2. Dual Gauges and Subdifferentials of Definite Gauges -/

section DualGaugeBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The dual (polar) gauge `p^∘(y) = sup {⟪y, x⟫ | p x ≤ 1}` of `p : E → ℝ` on a real inner
product space `E`. -/
noncomputable def dualGauge (p : E → ℝ) (y : E) : ℝ :=
  sSup {r : ℝ | ∃ x : E, p x ≤ 1 ∧ r = ⟪y, x⟫}

/-- Definitional unfolding of `Convex.dualGauge`. -/
theorem dualGauge_def (p : E → ℝ) (y : E) :
    dualGauge p y = sSup {r : ℝ | ∃ x : E, p x ≤ 1 ∧ r = ⟪y, x⟫} := rfl

private lemma nonempty_dualGaugeSet {p : E → ℝ} (hp : IsGauge p) (y : E) :
    {r : ℝ | ∃ x : E, p x ≤ 1 ∧ r = ⟪y, x⟫}.Nonempty :=
  ⟨0, 0, by rw [hp.map_zero]; exact zero_le_one, (inner_zero_right y).symm⟩

/-- For any gauge `p`, the dual gauge `dualGauge p y` is nonnegative. -/
theorem dualGauge_nonneg {p : E → ℝ} (hp : IsGauge p) (y : E) : 0 ≤ dualGauge p y := by
  rw [dualGauge_def]
  by_cases hbdd : BddAbove {r : ℝ | ∃ x : E, p x ≤ 1 ∧ r = ⟪y, x⟫}
  · exact le_csSup hbdd ⟨0, by rw [hp.map_zero]; exact zero_le_one, (inner_zero_right y).symm⟩
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Evaluating `dualGauge p` at `0` always yields `0`. -/
@[simp, grind =]
theorem dualGauge_zero (p : E → ℝ) : dualGauge p 0 = 0 := by
  rw [dualGauge_def]
  refine le_antisymm (Real.sSup_nonpos fun r ⟨_, _, hr⟩ ↦ by simp [hr])
    (Real.sSup_nonneg fun r ⟨_, _, hr⟩ ↦ by simp [hr])

end DualGaugeBasic

section DualGaugeFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma bddAbove_dualGaugeSet {p : E → ℝ} (hp : IsDefiniteGauge p) (y : E) :
    BddAbove {r : ℝ | ∃ x : E, p x ≤ 1 ∧ r = ⟪y, x⟫} := by
  obtain ⟨c, hc, hle⟩ := hp.exists_pos_mul_norm_le
  refine ⟨‖y‖ / c, fun r ⟨x, hx, hr⟩ ↦ ?_⟩
  rw [hr, le_div_iff₀ hc]
  have hnx : c * ‖x‖ ≤ 1 := (hle x).trans hx
  calc ⟪y, x⟫ * c ≤ (‖y‖ * ‖x‖) * c := mul_le_mul_of_nonneg_right (real_inner_le_norm y x) hc.le
    _ = ‖y‖ * (c * ‖x‖) := by ring
    _ ≤ ‖y‖ * 1 := mul_le_mul_of_nonneg_left hnx (norm_nonneg y)
    _ = ‖y‖ := mul_one ‖y‖

/-- If `p x ≤ 1`, then `⟪y, x⟫ ≤ dualGauge p y` for any definite gauge `p`. -/
theorem le_dualGauge_of_le_one {p : E → ℝ} (hp : IsDefiniteGauge p) (y : E) {x : E}
    (hx : p x ≤ 1) : ⟪y, x⟫ ≤ dualGauge p y :=
  le_csSup (bddAbove_dualGaugeSet hp y) ⟨x, hx, rfl⟩

/-- Upper-bound characterization of `dualGauge`: for a definite gauge `p`,
`dualGauge p y ≤ t` holds if and only if `⟪y, x⟫ ≤ t` whenever `p x ≤ 1`. -/
theorem dualGauge_le_iff {p : E → ℝ} (hp : IsDefiniteGauge p) {y : E} {t : ℝ} :
    dualGauge p y ≤ t ↔ ∀ x : E, p x ≤ 1 → ⟪y, x⟫ ≤ t := by
  refine ⟨fun h x hx ↦ (le_dualGauge_of_le_one hp y hx).trans h, fun h ↦ ?_⟩
  rw [dualGauge_def]
  exact csSup_le (nonempty_dualGaugeSet hp.isGauge y) fun r ⟨x, hx, hr⟩ ↦ hr ▸ h x hx

/-- For a definite gauge `p`, the supremum defining `dualGauge p y` is attained on
`{x | p x ≤ 1}`. -/
theorem exists_mem_unitBall_inner_eq_dualGauge {p : E → ℝ} (hp : IsDefiniteGauge p) (y : E) :
    ∃ x : E, p x ≤ 1 ∧ ⟪y, x⟫ = dualGauge p y := by
  have hne : {x : E | p x ≤ 1}.Nonempty := ⟨0, by simp [hp.isGauge.map_zero]⟩
  have hcont : Continuous fun x : E ↦ ⟪y, x⟫ := continuous_const.inner continuous_id
  obtain ⟨x, hx, hmax⟩ := (hp.isCompact_sublevel 1).exists_isMaxOn hne hcont.continuousOn
  exact ⟨x, hx, le_antisymm (le_dualGauge_of_le_one hp y hx)
    ((dualGauge_le_iff hp).mpr fun z hz ↦ hmax hz)⟩

/-- Positive homogeneity of `dualGauge p` for a definite gauge `p`. -/
theorem dualGauge_smul {p : E → ℝ} (hp : IsDefiniteGauge p) {t : ℝ} (ht : 0 ≤ t) (y : E) :
    dualGauge p (t • y) = t * dualGauge p y := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [zero_smul, zero_mul, dualGauge_zero]
  · refine le_antisymm ?_ ?_
    · rw [dualGauge_le_iff hp]
      intro x hx
      rw [real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left (le_dualGauge_of_le_one hp y hx) ht_pos.le
    · rw [← le_inv_mul_iff₀ ht_pos, dualGauge_le_iff hp]
      intro x hx
      rw [le_inv_mul_iff₀ ht_pos, ← real_inner_smul_left]
      exact le_dualGauge_of_le_one hp (t • y) hx

/-- Subadditivity of `dualGauge p` for a definite gauge `p`. -/
theorem dualGauge_add_le {p : E → ℝ} (hp : IsDefiniteGauge p) (y₁ y₂ : E) :
    dualGauge p (y₁ + y₂) ≤ dualGauge p y₁ + dualGauge p y₂ := by
  rw [dualGauge_le_iff hp]
  intro x hx
  rw [inner_add_left]
  exact add_le_add (le_dualGauge_of_le_one hp y₁ hx) (le_dualGauge_of_le_one hp y₂ hx)

/-- Dual-gauge pairing inequality: `⟪y, x⟫ ≤ dualGauge p y * p x` for any definite gauge `p`. -/
theorem inner_le_dualGauge_mul {p : E → ℝ} (hp : IsDefiniteGauge p) (y x : E) :
    ⟪y, x⟫ ≤ dualGauge p y * p x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hp.isGauge.map_zero]
  · have hpx : 0 < p x := hp.pos_of_ne_zero hx
    have hu : p ((p x)⁻¹ • x) ≤ 1 := by
      rw [hp.isGauge.posHom x (inv_nonneg.mpr hpx.le), inv_mul_cancel₀ hpx.ne']
    have hle := le_dualGauge_of_le_one hp y hu
    rw [real_inner_smul_right, inv_mul_le_iff₀ hpx, mul_comm] at hle
    exact hle

/-- The dual gauge of a definite gauge on a finite-dimensional real inner product space is again a
definite gauge. -/
theorem isDefiniteGauge_dualGauge {p : E → ℝ} (hp : IsDefiniteGauge p) :
    IsDefiniteGauge (dualGauge p) := by
  refine ⟨⟨⟨convex_univ, fun y₁ _ y₂ _ a b ha hb _ ↦ ?_⟩, dualGauge_nonneg hp.isGauge,
    fun y _ ht ↦ dualGauge_smul hp ht y⟩, fun y hy ↦ ?_⟩
  · calc dualGauge p (a • y₁ + b • y₂)
        ≤ dualGauge p (a • y₁) + dualGauge p (b • y₂) := dualGauge_add_le hp _ _
      _ = a • dualGauge p y₁ + b • dualGauge p y₂ := by
        rw [dualGauge_smul hp ha, dualGauge_smul hp hb, smul_eq_mul, smul_eq_mul]
  · have h := inner_le_dualGauge_mul hp y y
    rw [hy, zero_mul, real_inner_self_eq_norm_sq] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg ‖y‖)))

/-- The unit sublevel ball of `dualGauge p` equals the one-sided polar of the unit sublevel ball
of `p`. -/
theorem unitBall_dualGauge_eq_oneSidedPolar {p : E → ℝ} (hp : IsDefiniteGauge p) :
    {y : E | dualGauge p y ≤ 1} = InnerProductSpace.oneSidedPolar {x : E | p x ≤ 1} := by
  ext y
  rw [Set.mem_ofPred_eq, dualGauge_le_iff hp, InnerProductSpace.mem_oneSidedPolar]
  exact forall₂_congr fun x _ ↦ by rw [real_inner_comm]

/-- **Biduality of definite gauges**: `dualGauge (dualGauge p) x = p x` for every definite gauge `p`
on a finite-dimensional real inner product space. -/
theorem dualGauge_dualGauge_eq {p : E → ℝ} (hp : IsDefiniteGauge p) (x : E) :
    dualGauge (dualGauge p) x = p x := by
  have hdp : IsDefiniteGauge (dualGauge p) := isDefiniteGauge_dualGauge hp
  have hball : {z : E | dualGauge (dualGauge p) z ≤ 1} = {z : E | p z ≤ 1} := by
    rw [unitBall_dualGauge_eq_oneSidedPolar hdp, unitBall_dualGauge_eq_oneSidedPolar hp]
    exact InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex
      (hp.isClosed_sublevel 1) (hp.convex_sublevel 1) (by simp [hp.isGauge.map_zero])
  exact eq_of_isGauge_of_unitBall_eq (isDefiniteGauge_dualGauge hdp).isGauge hp.isGauge hball x

/-- The dual gauge of the Euclidean norm `‖·‖` is itself `‖·‖`. -/
theorem dualGauge_norm_eq_norm (y : E) : dualGauge (norm : E → ℝ) y = ‖y‖ := by
  refine le_antisymm ((dualGauge_le_iff norm_isDefiniteGauge).mpr fun x hx ↦ ?_) ?_
  · calc ⟪y, x⟫ ≤ ‖y‖ * ‖x‖ := real_inner_le_norm y x
      _ ≤ ‖y‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg y)
      _ = ‖y‖ := mul_one ‖y‖
  · rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hu : ‖‖y‖⁻¹ • y‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hny.le), inv_mul_cancel₀ hny.ne']
      have hle := le_dualGauge_of_le_one norm_isDefiniteGauge y hu
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
      have hcalc : ‖y‖⁻¹ * ‖y‖ ^ 2 = ‖y‖ := by field_simp [hny.ne']
      rwa [hcalc] at hle

/-- **Subdifferential characterization of definite gauges**: `y` belongs to the inner-product
subdifferential of a definite gauge `p` at `x` if and only if `p x = ⟪y, x⟫` and
`dualGauge p y ≤ 1`. -/
theorem mem_subdifferential_iff_dualGauge_le_one {p : E → ℝ} (hp : IsDefiniteGauge p)
    {x y : E} :
    y ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (p z : EReal)) x ↔
      p x = ⟪y, x⟫ ∧ dualGauge p y ≤ 1 := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  constructor
  · intro h
    have h0 := h 0
    simp only [zero_sub, innerₗ_apply_apply, inner_neg_left, hp.isGauge.map_zero] at h0
    rw [real_inner_comm y x] at h0
    have h2 := h ((2 : ℝ) • x)
    have h2sub : (2 : ℝ) • x - x = x := by module
    rw [h2sub, innerₗ_apply_apply, real_inner_comm y x,
      hp.isGauge.posHom x (by norm_num : (0 : ℝ) ≤ 2)] at h2
    have heq : p x = ⟪y, x⟫ := by linarith
    refine ⟨heq, (dualGauge_le_iff hp).mpr fun z hz ↦ ?_⟩
    have hsz := h z
    rw [innerₗ_apply_apply, real_inner_comm, inner_sub_right, heq] at hsz
    linarith
  · rintro ⟨heq, hdual⟩ z
    rw [innerₗ_apply_apply, real_inner_comm, inner_sub_right, heq]
    have hpair := inner_le_dualGauge_mul hp y z
    have hmul : dualGauge p y * p z ≤ 1 * p z :=
      mul_le_mul_of_nonneg_right hdual (hp.isGauge.nonneg z)
    linarith

/-- **Subdifferential characterization of definite gauges away from `0`**: for `x ≠ 0`, `y` belongs
to the inner-product subdifferential of a definite gauge `p` at `x` if and only if `p x = ⟪y, x⟫`
and `dualGauge p y = 1`. -/
theorem mem_subdifferential_iff_dualGauge_eq_one {p : E → ℝ} (hp : IsDefiniteGauge p)
    {x y : E} (hx : x ≠ 0) :
    y ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (p z : EReal)) x ↔
      p x = ⟪y, x⟫ ∧ dualGauge p y = 1 := by
  rw [mem_subdifferential_iff_dualGauge_le_one hp]
  refine ⟨fun ⟨heq, hle⟩ ↦ ⟨heq, le_antisymm hle ?_⟩, fun ⟨heq, h1⟩ ↦ ⟨heq, h1.le⟩⟩
  have hpx : 0 < p x := hp.pos_of_ne_zero hx
  have hpair := inner_le_dualGauge_mul hp y x
  rw [← heq] at hpair
  exact le_of_mul_le_mul_right (by rwa [one_mul]) hpx

end DualGaugeFiniteDim

/-! ### 3. Restricted Dual Gauges, Minimum Extension, and Projection Operator Gauges -/

section RestrictedDualGaugeBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The subspace-restricted dual gauge `p_S^∘(y) = sup {⟪y, x⟫ | x ∈ S ∧ p x ≤ 1}` relative to a
subspace `S : Submodule ℝ E`. -/
noncomputable def restrictedDualGauge (p : E → ℝ) (S : Submodule ℝ E) (y : E) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ S, p x ≤ 1 ∧ r = ⟪y, x⟫}

/-- Definitional unfolding of `Convex.restrictedDualGauge`. -/
theorem restrictedDualGauge_def (p : E → ℝ) (S : Submodule ℝ E) (y : E) :
    restrictedDualGauge p S y = sSup {r : ℝ | ∃ x ∈ S, p x ≤ 1 ∧ r = ⟪y, x⟫} := rfl

private lemma nonempty_restrictedDualGaugeSet {p : E → ℝ} (hp : IsGauge p)
    (S : Submodule ℝ E) (y : E) :
    {r : ℝ | ∃ x ∈ S, p x ≤ 1 ∧ r = ⟪y, x⟫}.Nonempty :=
  ⟨0, 0, S.zero_mem, by rw [hp.map_zero]; exact zero_le_one, (inner_zero_right y).symm⟩

/-- For any gauge `p`, the restricted dual gauge `restrictedDualGauge p S y` is nonnegative. -/
theorem restrictedDualGauge_nonneg {p : E → ℝ} (hp : IsGauge p) (S : Submodule ℝ E) (y : E) :
    0 ≤ restrictedDualGauge p S y := by
  rw [restrictedDualGauge_def]
  by_cases hbdd : BddAbove {r : ℝ | ∃ x ∈ S, p x ≤ 1 ∧ r = ⟪y, x⟫}
  · exact le_csSup hbdd ⟨0, S.zero_mem, by rw [hp.map_zero]; exact zero_le_one,
      (inner_zero_right y).symm⟩
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Evaluating `restrictedDualGauge p S` at `0` always yields `0`. -/
@[simp, grind =]
theorem restrictedDualGauge_zero (p : E → ℝ) (S : Submodule ℝ E) :
    restrictedDualGauge p S 0 = 0 := by
  rw [restrictedDualGauge_def]
  refine le_antisymm (Real.sSup_nonpos fun r ⟨_, _, _, hr⟩ ↦ by simp [hr])
    (Real.sSup_nonneg fun r ⟨_, _, _, hr⟩ ↦ by simp [hr])

/-- The restricted dual gauge `restrictedDualGauge p S` is invariant under orthogonal projection
`S.starProjection`. -/
theorem restrictedDualGauge_comp_starProjection (p : E → ℝ) (S : Submodule ℝ E)
    [S.HasOrthogonalProjection] (y : E) :
    restrictedDualGauge p S (S.starProjection y) = restrictedDualGauge p S y := by
  rw [restrictedDualGauge_def, restrictedDualGauge_def]
  congr 1; ext r
  refine exists_congr fun x ↦ and_congr_right fun hxS ↦ and_congr_right fun _ ↦ ?_
  rw [Submodule.inner_starProjection_left_eq_right, S.starProjection_eq_self_iff.mpr hxS]

end RestrictedDualGaugeBasic

section RestrictedDualGaugeFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma bddAbove_restrictedDualGaugeSet {p : E → ℝ} (hp : IsDefiniteGauge p)
    (S : Submodule ℝ E) (y : E) :
    BddAbove {r : ℝ | ∃ x ∈ S, p x ≤ 1 ∧ r = ⟪y, x⟫} := by
  refine (bddAbove_dualGaugeSet hp y).mono ?_
  rintro _ ⟨x, -, hx, hr⟩
  exact ⟨x, hx, hr⟩

/-- For any definite gauge `p` and subspace `S`, `restrictedDualGauge p S y ≤ dualGauge p y`. -/
theorem restrictedDualGauge_le_dualGauge {p : E → ℝ} (hp : IsDefiniteGauge p)
    (S : Submodule ℝ E) (y : E) : restrictedDualGauge p S y ≤ dualGauge p y := by
  refine csSup_le_csSup (bddAbove_dualGaugeSet hp y)
    (nonempty_restrictedDualGaugeSet hp.isGauge S y) ?_
  rintro _ ⟨x, -, hx, hr⟩
  exact ⟨x, hx, hr⟩

/-- If `x ∈ S` and `p x ≤ 1`, then `⟪y, x⟫ ≤ restrictedDualGauge p S y`. -/
theorem le_restrictedDualGauge_of_le_one {p : E → ℝ} (hp : IsDefiniteGauge p)
    {S : Submodule ℝ E} (y : E) {x : E} (hxS : x ∈ S) (hx : p x ≤ 1) :
    ⟪y, x⟫ ≤ restrictedDualGauge p S y :=
  le_csSup (bddAbove_restrictedDualGaugeSet hp S y) ⟨x, hxS, hx, rfl⟩

/-- Upper-bound characterization of `restrictedDualGauge`: for a definite gauge `p`,
`restrictedDualGauge p S y ≤ t` iff `⟪y, x⟫ ≤ t` for all `x ∈ S` with `p x ≤ 1`. -/
theorem restrictedDualGauge_le_iff {p : E → ℝ} (hp : IsDefiniteGauge p)
    {S : Submodule ℝ E} {y : E} {t : ℝ} :
    restrictedDualGauge p S y ≤ t ↔ ∀ x ∈ S, p x ≤ 1 → ⟪y, x⟫ ≤ t := by
  refine ⟨fun h x hxS hx ↦ (le_restrictedDualGauge_of_le_one hp y hxS hx).trans h, fun h ↦ ?_⟩
  rw [restrictedDualGauge_def]
  exact csSup_le (nonempty_restrictedDualGaugeSet hp.isGauge S y)
    fun _ ⟨x, hxS, hx, hr⟩ ↦ hr ▸ h x hxS hx

/-- Positive homogeneity of `restrictedDualGauge p S` for a definite gauge `p`. -/
theorem restrictedDualGauge_smul {p : E → ℝ} (hp : IsDefiniteGauge p) (S : Submodule ℝ E)
    {t : ℝ} (ht : 0 ≤ t) (y : E) :
    restrictedDualGauge p S (t • y) = t * restrictedDualGauge p S y := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [zero_smul, zero_mul, restrictedDualGauge_zero]
  · refine le_antisymm ?_ ?_
    · rw [restrictedDualGauge_le_iff hp]
      intro x hxS hx
      rw [real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left (le_restrictedDualGauge_of_le_one hp y hxS hx) ht_pos.le
    · rw [← le_inv_mul_iff₀ ht_pos, restrictedDualGauge_le_iff hp]
      intro x hxS hx
      rw [le_inv_mul_iff₀ ht_pos, ← real_inner_smul_left]
      exact le_restrictedDualGauge_of_le_one hp (t • y) hxS hx

/-- Subadditivity of `restrictedDualGauge p S` for a definite gauge `p`. -/
theorem restrictedDualGauge_add_le {p : E → ℝ} (hp : IsDefiniteGauge p) (S : Submodule ℝ E)
    (y₁ y₂ : E) :
    restrictedDualGauge p S (y₁ + y₂) ≤
      restrictedDualGauge p S y₁ + restrictedDualGauge p S y₂ := by
  rw [restrictedDualGauge_le_iff hp]
  intro x hxS hx
  rw [inner_add_left]
  exact add_le_add (le_restrictedDualGauge_of_le_one hp y₁ hxS hx)
    (le_restrictedDualGauge_of_le_one hp y₂ hxS hx)

/-- Restricted pairing inequality: for `x ∈ S`, `⟪y, x⟫ ≤ restrictedDualGauge p S y * p x`. -/
theorem inner_le_restrictedDualGauge_mul {p : E → ℝ} (hp : IsDefiniteGauge p)
    {S : Submodule ℝ E} (y : E) {x : E} (hxS : x ∈ S) :
    ⟪y, x⟫ ≤ restrictedDualGauge p S y * p x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hp.isGauge.map_zero]
  · have hpx : 0 < p x := hp.pos_of_ne_zero hx
    have hu : p ((p x)⁻¹ • x) ≤ 1 := by
      rw [hp.isGauge.posHom x (inv_nonneg.mpr hpx.le), inv_mul_cancel₀ hpx.ne']
    have hle := le_restrictedDualGauge_of_le_one hp y (S.smul_mem _ hxS) hu
    rw [real_inner_smul_right, inv_mul_le_iff₀ hpx, mul_comm] at hle
    exact hle

/-- On `S`, `restrictedDualGauge p S` is definite: for `y ∈ S`,
`restrictedDualGauge p S y = 0 ↔ y = 0`. -/
theorem restrictedDualGauge_eq_zero_iff_of_mem {p : E → ℝ} (hp : IsDefiniteGauge p)
    {S : Submodule ℝ E} {y : E} (hy : y ∈ S) :
    restrictedDualGauge p S y = 0 ↔ y = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ restrictedDualGauge_zero p S⟩
  have h := inner_le_restrictedDualGauge_mul hp y hy
  rw [h0, zero_mul, real_inner_self_eq_norm_sq] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg ‖y‖)))

/-- **Projection-image characterization of the restricted dual unit ball**:
`{y ∈ S | restrictedDualGauge p S y ≤ 1} = S.starProjection '' {w | dualGauge p w ≤ 1}`. -/
theorem unitBall_restrictedDualGauge_eq_image_starProjection {p : E → ℝ}
    (hp : IsDefiniteGauge p) (S : Submodule ℝ E) :
    {y : E | y ∈ S ∧ restrictedDualGauge p S y ≤ 1} =
      S.starProjection '' {w : E | dualGauge p w ≤ 1} := by
  have hdp : IsDefiniteGauge (dualGauge p) := isDefiniteGauge_dualGauge hp
  set K : Set E := S.starProjection '' {w : E | dualGauge p w ≤ 1}
  have hK_cl : IsClosed K :=
    ((hdp.isCompact_sublevel 1).image S.starProjection.continuous).isClosed
  have hK_conv : Convex ℝ K := (hdp.convex_sublevel 1).linear_image S.starProjection.toLinearMap
  have h0K : (0 : E) ∈ K := ⟨0, by simp [dualGauge_zero], map_zero _⟩
  ext y
  constructor
  · rintro ⟨hyS, hy_le⟩
    rw [← InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex hK_cl hK_conv h0K,
      InnerProductSpace.mem_oneSidedPolar]
    intro z hz
    have hPz : p (S.starProjection z) ≤ 1 := by
      rw [← dualGauge_dualGauge_eq hp (S.starProjection z), dualGauge_le_iff hdp]
      intro w hw
      have h1 : ⟪S.starProjection w, z⟫ ≤ 1 :=
        InnerProductSpace.mem_oneSidedPolar.mp hz (S.starProjection w) ⟨w, hw, rfl⟩
      rwa [S.inner_starProjection_left_eq_right w z, real_inner_comm] at h1
    have hinner : ⟪z, y⟫ = ⟪y, S.starProjection z⟫ := by
      calc ⟪z, y⟫ = ⟪z, S.starProjection y⟫ := by rw [S.starProjection_eq_self_iff.mpr hyS]
        _ = ⟪S.starProjection z, y⟫ := (S.inner_starProjection_left_eq_right z y).symm
        _ = ⟪y, S.starProjection z⟫ := real_inner_comm _ _
    rw [hinner]
    exact ((restrictedDualGauge_le_iff hp).mp hy_le) (S.starProjection z)
      (S.starProjection_apply_mem z) hPz
  · rintro ⟨w, hw, rfl⟩
    refine ⟨S.starProjection_apply_mem w, ?_⟩
    rw [restrictedDualGauge_comp_starProjection]
    exact (restrictedDualGauge_le_dualGauge hp S w).trans hw

/-- **Minimum extension theorem (attainment)**: for every definite gauge `p`, subspace `S`, and
vector `y : E`, there exists an orthogonal correction `ξ ∈ Sᗮ` attaining
`restrictedDualGauge p S y = dualGauge p (y + ξ)`. -/
theorem exists_mem_orthogonal_restrictedDualGauge_eq_dualGauge {p : E → ℝ}
    (hp : IsDefiniteGauge p) (S : Submodule ℝ E) (y : E) :
    ∃ ξ ∈ Sᗮ, restrictedDualGauge p S y = dualGauge p (y + ξ) := by
  set yS : E := S.starProjection y
  have hyS : yS ∈ S := S.starProjection_apply_mem y
  have hη : y - yS ∈ Sᗮ := S.sub_starProjection_mem_orthogonal y
  have hsame : restrictedDualGauge p S y = restrictedDualGauge p S yS :=
    (restrictedDualGauge_comp_starProjection p S y).symm
  rcases eq_or_ne yS 0 with hyS0 | hyS_ne
  · refine ⟨-y, ?_, ?_⟩
    · have : -y = -(y - yS) := by simp [hyS0]
      rw [this]; exact Sᗮ.neg_mem hη
    · rw [hsame, hyS0, restrictedDualGauge_zero, add_neg_cancel, dualGauge_zero]
  · set r : ℝ := restrictedDualGauge p S yS
    have hr_pos : 0 < r := lt_of_le_of_ne (restrictedDualGauge_nonneg hp.isGauge S yS)
      fun h ↦ hyS_ne ((restrictedDualGauge_eq_zero_iff_of_mem hp hyS).mp h.symm)
    have hmem : r⁻¹ • yS ∈ S.starProjection '' {w : E | dualGauge p w ≤ 1} := by
      rw [← unitBall_restrictedDualGauge_eq_image_starProjection hp S]
      refine ⟨S.smul_mem _ hyS, ?_⟩
      rw [restrictedDualGauge_smul hp S (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
    obtain ⟨w, hw_le, hw_proj⟩ := hmem
    set ξ₀ : E := r • (w - S.starProjection w)
    have hξ₀ : ξ₀ ∈ Sᗮ := Sᗮ.smul_mem r (S.sub_starProjection_mem_orthogonal w)
    refine ⟨ξ₀ - (y - yS), Sᗮ.sub_mem hξ₀ hη, ?_⟩
    have hadd : y + (ξ₀ - (y - yS)) = r • w := by
      have hrw : r • S.starProjection w = yS := by
        rw [hw_proj, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
      calc y + (ξ₀ - (y - yS)) = yS + ξ₀ := by abel
        _ = r • S.starProjection w + r • (w - S.starProjection w) := by rw [hrw]
        _ = r • w := by rw [← smul_add, add_sub_cancel]
    have hle : dualGauge p (y + (ξ₀ - (y - yS))) ≤ restrictedDualGauge p S y := by
      rw [hadd, dualGauge_smul hp hr_pos.le, hsame]
      exact (mul_le_mul_of_nonneg_left hw_le hr_pos.le).trans_eq (mul_one r)
    have hge : restrictedDualGauge p S y ≤ dualGauge p (y + (ξ₀ - (y - yS))) := by
      set z : E := y + (ξ₀ - (y - yS))
      have hproj : S.starProjection z = yS := by
        rw [map_add, S.starProjection_apply_eq_zero_iff.mpr (Sᗮ.sub_mem hξ₀ hη), add_zero]
      calc restrictedDualGauge p S y = restrictedDualGauge p S yS := hsame
        _ = restrictedDualGauge p S (S.starProjection z) := by rw [hproj]
        _ = restrictedDualGauge p S z := restrictedDualGauge_comp_starProjection p S z
        _ ≤ dualGauge p z := restrictedDualGauge_le_dualGauge hp S z
    exact le_antisymm hge hle

/-- **Minimum extension theorem (infimum formula)**: for every definite gauge `p`, subspace `S`,
and vector `y : E`, `restrictedDualGauge p S y = sInf {r | ∃ ξ ∈ Sᗮ, r = dualGauge p (y + ξ)}`. -/
theorem restrictedDualGauge_eq_sInf_dualGauge {p : E → ℝ} (hp : IsDefiniteGauge p)
    (S : Submodule ℝ E) (y : E) :
    restrictedDualGauge p S y = sInf {r : ℝ | ∃ ξ ∈ Sᗮ, r = dualGauge p (y + ξ)} := by
  obtain ⟨ξ₀, hξ₀, heq⟩ := exists_mem_orthogonal_restrictedDualGauge_eq_dualGauge hp S y
  have hlb : ∀ r ∈ {r : ℝ | ∃ ξ ∈ Sᗮ, r = dualGauge p (y + ξ)},
      restrictedDualGauge p S y ≤ r := by
    rintro _ ⟨ξ, hξ, rfl⟩
    have hproj : S.starProjection (y + ξ) = S.starProjection y := by
      rw [map_add, S.starProjection_apply_eq_zero_iff.mpr hξ, add_zero]
    calc restrictedDualGauge p S y
        = restrictedDualGauge p S (S.starProjection y) :=
          (restrictedDualGauge_comp_starProjection p S y).symm
      _ = restrictedDualGauge p S (S.starProjection (y + ξ)) := by rw [hproj]
      _ = restrictedDualGauge p S (y + ξ) := restrictedDualGauge_comp_starProjection p S (y + ξ)
      _ ≤ dualGauge p (y + ξ) := restrictedDualGauge_le_dualGauge hp S (y + ξ)
  refine le_antisymm (le_csInf ⟨_, ξ₀, hξ₀, rfl⟩ hlb) ?_
  rw [heq]
  exact csInf_le ⟨restrictedDualGauge p S y, hlb⟩ ⟨ξ₀, hξ₀, rfl⟩

end RestrictedDualGaugeFiniteDim

section OperatorGaugeBasic

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The operator gauge `‖T‖_p = sup {p (T x) | p x ≤ 1}` of a linear endomorphism `T : E →ₗ[ℝ] E`
relative to `p : E → ℝ`. -/
noncomputable def operatorGauge (p : E → ℝ) (T : E →ₗ[ℝ] E) : ℝ :=
  sSup {r : ℝ | ∃ x : E, p x ≤ 1 ∧ r = p (T x)}

/-- Definitional unfolding of `Convex.operatorGauge`. -/
theorem operatorGauge_def (p : E → ℝ) (T : E →ₗ[ℝ] E) :
    operatorGauge p T = sSup {r : ℝ | ∃ x : E, p x ≤ 1 ∧ r = p (T x)} := rfl

private lemma nonempty_operatorGaugeSet {p : E → ℝ} (hp : IsGauge p) (T : E →ₗ[ℝ] E) :
    {r : ℝ | ∃ x : E, p x ≤ 1 ∧ r = p (T x)}.Nonempty :=
  ⟨0, 0, by rw [hp.map_zero]; exact zero_le_one, by rw [map_zero, hp.map_zero]⟩

/-- For any gauge `p`, the operator gauge `operatorGauge p T` is nonnegative. -/
theorem operatorGauge_nonneg {p : E → ℝ} (hp : IsGauge p) (T : E →ₗ[ℝ] E) :
    0 ≤ operatorGauge p T :=
  Real.sSup_nonneg fun _ ⟨x, _, hr⟩ ↦ hr ▸ hp.nonneg (T x)

end OperatorGaugeBasic

section OperatorGaugeFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma bddAbove_operatorGaugeSet {p : E → ℝ} (hp : IsDefiniteGauge p) (T : E →ₗ[ℝ] E) :
    BddAbove {r : ℝ | ∃ x : E, p x ≤ 1 ∧ r = p (T x)} := by
  obtain ⟨c, hc, hlo⟩ := hp.exists_pos_mul_norm_le
  obtain ⟨C, hC, hhi⟩ := hp.exists_le_mul_norm
  let L : E →L[ℝ] E := T.toContinuousLinearMap
  refine ⟨C * ‖L‖ / c, fun r ⟨x, hx, hr⟩ ↦ ?_⟩
  rw [hr, le_div_iff₀ hc]
  have hnx : c * ‖x‖ ≤ 1 := (hlo x).trans hx
  calc p (T x) * c ≤ (C * ‖L x‖) * c := mul_le_mul_of_nonneg_right (hhi (T x)) hc.le
    _ ≤ (C * (‖L‖ * ‖x‖)) * c :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (L.le_opNorm x) hC.le) hc.le
    _ = (C * ‖L‖) * (c * ‖x‖) := by ring
    _ ≤ (C * ‖L‖) * 1 := mul_le_mul_of_nonneg_left hnx (mul_nonneg hC.le (norm_nonneg L))
    _ = C * ‖L‖ := mul_one _

/-- If `p x ≤ 1`, then `p (T x) ≤ operatorGauge p T` for any definite gauge `p`. -/
theorem le_operatorGauge_of_le_one {p : E → ℝ} (hp : IsDefiniteGauge p) (T : E →ₗ[ℝ] E) {x : E}
    (hx : p x ≤ 1) : p (T x) ≤ operatorGauge p T :=
  le_csSup (bddAbove_operatorGaugeSet hp T) ⟨x, hx, rfl⟩

/-- Upper-bound characterization of `operatorGauge`: `operatorGauge p T ≤ t` iff `p (T x) ≤ t`
whenever `p x ≤ 1`. -/
theorem operatorGauge_le_iff {p : E → ℝ} (hp : IsDefiniteGauge p) {T : E →ₗ[ℝ] E} {t : ℝ} :
    operatorGauge p T ≤ t ↔ ∀ x : E, p x ≤ 1 → p (T x) ≤ t := by
  refine ⟨fun h x hx ↦ (le_operatorGauge_of_le_one hp T hx).trans h, fun h ↦ ?_⟩
  rw [operatorGauge_def]
  exact csSup_le (nonempty_operatorGaugeSet hp.isGauge T) fun _ ⟨x, hx, hr⟩ ↦ hr ▸ h x hx

/-- Submultiplicative bound `p (T x) ≤ operatorGauge p T * p x` for any definite gauge `p`. -/
theorem apply_le_operatorGauge_mul {p : E → ℝ} (hp : IsDefiniteGauge p) (T : E →ₗ[ℝ] E) (x : E) :
    p (T x) ≤ operatorGauge p T * p x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hp.isGauge.map_zero]
  · have hpx : 0 < p x := hp.pos_of_ne_zero hx
    have hu : p ((p x)⁻¹ • x) ≤ 1 := by
      rw [hp.isGauge.posHom x (inv_nonneg.mpr hpx.le), inv_mul_cancel₀ hpx.ne']
    have hle := le_operatorGauge_of_le_one hp T hu
    rw [map_smul, hp.isGauge.posHom (T x) (inv_nonneg.mpr hpx.le), inv_mul_le_iff₀ hpx,
      mul_comm] at hle
    exact hle

/-- On a nontrivial finite-dimensional real normed space, the identity operator has operator gauge
equal to `1` for every definite gauge `p`. -/
theorem operatorGauge_id_eq_one [Nontrivial E] {p : E → ℝ} (hp : IsDefiniteGauge p) :
    operatorGauge p LinearMap.id = 1 := by
  refine le_antisymm ((operatorGauge_le_iff hp).mpr fun _ hx ↦ hx) ?_
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hpx : 0 < p x := hp.pos_of_ne_zero hx
  have hu : p ((p x)⁻¹ • x) = 1 := by
    rw [hp.isGauge.posHom x (inv_nonneg.mpr hpx.le), inv_mul_cancel₀ hpx.ne']
  simpa [hu] using le_operatorGauge_of_le_one hp LinearMap.id hu.le

/-- Any nonzero idempotent linear endomorphism (`T ∘ₗ T = T`, `T ≠ 0`) has operator gauge at
least `1` for every definite gauge `p`. -/
theorem one_le_operatorGauge_of_isIdem {p : E → ℝ} (hp : IsDefiniteGauge p) {T : E →ₗ[ℝ] E}
    (hidem : T ∘ₗ T = T) (hT : T ≠ 0) : 1 ≤ operatorGauge p T := by
  have hex : ∃ x : E, T x ≠ 0 := by
    by_contra h
    push Not at h
    exact hT (LinearMap.ext h)
  obtain ⟨x, hx⟩ := hex
  set z : E := T x
  have hTz : T z = z := DFunLike.congr_fun hidem x
  have hpz : 0 < p z := hp.pos_of_ne_zero hx
  have hu : p ((p z)⁻¹ • z) = 1 := by
    rw [hp.isGauge.posHom z (inv_nonneg.mpr hpz.le), inv_mul_cancel₀ hpz.ne']
  have hTu : T ((p z)⁻¹ • z) = (p z)⁻¹ • z := by rw [map_smul, hTz]
  have hle := le_operatorGauge_of_le_one hp T hu.le
  rwa [hTu, hu] at hle

end OperatorGaugeFiniteDim

section ProjectionCriterion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Unconditional projection-norm criterion**: for a definite gauge `p` and any subspace `S`,
`dualGauge p` agrees with `restrictedDualGauge p S` on `S` if and only if
`operatorGauge p S.starProjection ≤ 1`. -/
theorem forall_dualGauge_eq_restrictedDualGauge_iff_operatorGauge_le_one {p : E → ℝ}
    (hp : IsDefiniteGauge p) (S : Submodule ℝ E) :
    (∀ y ∈ S, dualGauge p y = restrictedDualGauge p S y) ↔
      operatorGauge p S.starProjection ≤ 1 := by
  constructor
  · intro heq
    rw [operatorGauge_le_iff hp]
    intro x hx
    change p (S.starProjection x) ≤ 1
    rw [← dualGauge_dualGauge_eq hp (S.starProjection x),
      dualGauge_le_iff (isDefiniteGauge_dualGauge hp)]
    intro w hw
    have hPwS : S.starProjection w ∈ S := S.starProjection_apply_mem w
    have hdual_le : dualGauge p (S.starProjection w) ≤ 1 := by
      rw [heq (S.starProjection w) hPwS, restrictedDualGauge_comp_starProjection]
      exact (restrictedDualGauge_le_dualGauge hp S w).trans hw
    calc ⟪S.starProjection x, w⟫ = ⟪x, S.starProjection w⟫ :=
          S.inner_starProjection_left_eq_right x w
      _ = ⟪S.starProjection w, x⟫ := real_inner_comm _ _
      _ ≤ dualGauge p (S.starProjection w) * p x := inner_le_dualGauge_mul hp _ x
      _ ≤ 1 * 1 := mul_le_mul hdual_le hx (hp.isGauge.nonneg x) zero_le_one
      _ = 1 := mul_one 1
  · intro hop y hyS
    refine le_antisymm ?_ (restrictedDualGauge_le_dualGauge hp S y)
    rw [dualGauge_le_iff hp]
    intro x hx
    have hPx : p (S.starProjection x) ≤ 1 := (operatorGauge_le_iff hp).mp hop x hx
    have hinner : ⟪y, x⟫ = ⟪y, S.starProjection x⟫ := by
      rw [← Submodule.inner_starProjection_left_eq_right, S.starProjection_eq_self_iff.mpr hyS]
    rw [hinner]
    exact le_restrictedDualGauge_of_le_one hp y (S.starProjection_apply_mem x) hPx

/-- **Projection-norm theorem**: for a definite gauge `p` and any nonzero subspace `S ≠ ⊥`,
`dualGauge p` agrees with `restrictedDualGauge p S` on `S` if and only if the orthogonal
projection `S.starProjection` has operator gauge equal to `1`. -/
theorem forall_dualGauge_eq_restrictedDualGauge_iff_operatorGauge_eq_one {p : E → ℝ}
    (hp : IsDefiniteGauge p) {S : Submodule ℝ E} (hS : S ≠ ⊥) :
    (∀ y ∈ S, dualGauge p y = restrictedDualGauge p S y) ↔
      operatorGauge p S.starProjection = 1 := by
  have hidem : (S.starProjection : E →ₗ[ℝ] E) ∘ₗ (S.starProjection : E →ₗ[ℝ] E) =
      (S.starProjection : E →ₗ[ℝ] E) :=
    LinearMap.ext fun x ↦ S.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem x)
  have hne : (S.starProjection : E →ₗ[ℝ] E) ≠ 0 := by
    obtain ⟨x, hxS, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
    intro h0
    have hx_eq : S.starProjection x = 0 := DFunLike.congr_fun h0 x
    rw [S.starProjection_eq_self_iff.mpr hxS] at hx_eq
    exact hx0 hx_eq
  have hge : 1 ≤ operatorGauge p S.starProjection := one_le_operatorGauge_of_isIdem hp hidem hne
  rw [forall_dualGauge_eq_restrictedDualGauge_iff_operatorGauge_le_one hp S]
  exact ⟨fun hle ↦ le_antisymm hle hge, fun h ↦ h.le⟩

end ProjectionCriterion

/-! ### 4. Polyhedral Max-Linear Gauges and Active-Atom Subdifferentials -/

section PolyhedralGaugeBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The polyhedral max-linear gauge `p_v(x) = max_{i : Fin K} ⟪v i, x⟫` determined by a nonempty
finite family of atoms `v : Fin K → E`. -/
def polyhedralGauge {K : ℕ} [NeZero K] (v : Fin K → E) (x : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪v i, x⟫

/-- Definitional unfolding of `Convex.polyhedralGauge`. -/
theorem polyhedralGauge_def {K : ℕ} [NeZero K] (v : Fin K → E) (x : E) :
    polyhedralGauge v x = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪v i, x⟫ := rfl

/-- Each atom pairing `⟪v i, x⟫` is bounded above by `polyhedralGauge v x`. -/
theorem le_polyhedralGauge {K : ℕ} [NeZero K] (v : Fin K → E) (i : Fin K) (x : E) :
    ⟪v i, x⟫ ≤ polyhedralGauge v x :=
  Finset.le_sup' (fun j ↦ ⟪v j, x⟫) (Finset.mem_univ i)

/-- Upper-bound characterization of `Convex.polyhedralGauge`. -/
@[simp, grind =]
theorem polyhedralGauge_le_iff {K : ℕ} [NeZero K] {v : Fin K → E} {x : E} {t : ℝ} :
    polyhedralGauge v x ≤ t ↔ ∀ i : Fin K, ⟪v i, x⟫ ≤ t := by
  rw [polyhedralGauge_def, Finset.sup'_le_iff]
  simp

/-- Evaluating `polyhedralGauge v` at `0` yields `0`. -/
@[simp, grind =]
theorem polyhedralGauge_zero {K : ℕ} [NeZero K] (v : Fin K → E) : polyhedralGauge v 0 = 0 := by
  refine le_antisymm (polyhedralGauge_le_iff.mpr fun i ↦ by simp) ?_
  simpa using le_polyhedralGauge v 0 0

/-- Positive homogeneity of `Convex.polyhedralGauge`. -/
theorem polyhedralGauge_smul {K : ℕ} [NeZero K] (v : Fin K → E) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    polyhedralGauge v (t • x) = t * polyhedralGauge v x := by
  refine le_antisymm ?_ ?_
  · rw [polyhedralGauge_le_iff]
    intro i
    rw [real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (le_polyhedralGauge v i x) ht
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun j : Fin K ↦ ⟪v j, x⟫
    rw [polyhedralGauge_def, hi, ← real_inner_smul_right]
    exact le_polyhedralGauge v i (t • x)

/-- Subadditivity of `Convex.polyhedralGauge`. -/
theorem polyhedralGauge_add_le {K : ℕ} [NeZero K] (v : Fin K → E) (x y : E) :
    polyhedralGauge v (x + y) ≤ polyhedralGauge v x + polyhedralGauge v y :=
  polyhedralGauge_le_iff.mpr fun i ↦ by
    rw [inner_add_right]
    exact add_le_add (le_polyhedralGauge v i x) (le_polyhedralGauge v i y)

/-- Global convexity of `Convex.polyhedralGauge`. -/
theorem convexOn_polyhedralGauge {K : ℕ} [NeZero K] (v : Fin K → E) :
    ConvexOn ℝ Set.univ (polyhedralGauge v) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  calc polyhedralGauge v (a • x + b • y)
      ≤ polyhedralGauge v (a • x) + polyhedralGauge v (b • y) := polyhedralGauge_add_le v _ _
    _ = a • polyhedralGauge v x + b • polyhedralGauge v y := by
      rw [polyhedralGauge_smul v ha, polyhedralGauge_smul v hb, smul_eq_mul, smul_eq_mul]

private lemma inner_le_polyhedralGauge_of_mem_convexHull {K : ℕ} [NeZero K] {v : Fin K → E}
    {w : E} (hw : w ∈ convexHull ℝ (Set.range v)) (x : E) : ⟪w, x⟫ ≤ polyhedralGauge v x := by
  have hconv : Convex ℝ {z : E | ⟪z, x⟫ ≤ polyhedralGauge v x} := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, inner_add_left, real_inner_smul_left] at hz₁ hz₂ ⊢
    calc a * ⟪z₁, x⟫ + b * ⟪z₂, x⟫
        ≤ a * polyhedralGauge v x + b * polyhedralGauge v x :=
          add_le_add (mul_le_mul_of_nonneg_left hz₁ ha) (mul_le_mul_of_nonneg_left hz₂ hb)
      _ = polyhedralGauge v x := by rw [← add_mul, hab, one_mul]
  have hsub : Set.range v ⊆ {z : E | ⟪z, x⟫ ≤ polyhedralGauge v x} := by
    rintro _ ⟨i, rfl⟩
    exact le_polyhedralGauge v i x
  exact convexHull_min hsub hconv hw

/-- If `0 ∈ convexHull ℝ (Set.range v)`, then `polyhedralGauge v` is a gauge (`Convex.IsGauge`). -/
theorem isGauge_polyhedralGauge {K : ℕ} [NeZero K] {v : Fin K → E}
    (h0 : (0 : E) ∈ convexHull ℝ (Set.range v)) : IsGauge (polyhedralGauge v) :=
  ⟨convexOn_polyhedralGauge v,
    fun x ↦ by simpa using inner_le_polyhedralGauge_of_mem_convexHull h0 x,
    fun x _ ht ↦ polyhedralGauge_smul v ht x⟩

/-- If `0 ∈ interior (convexHull ℝ (Set.range v))`, then `polyhedralGauge v` is a definite gauge
(`Convex.IsDefiniteGauge`). -/
theorem isDefiniteGauge_polyhedralGauge {K : ℕ} [NeZero K] {v : Fin K → E}
    (h0 : (0 : E) ∈ interior (convexHull ℝ (Set.range v))) :
    IsDefiniteGauge (polyhedralGauge v) := by
  refine ⟨isGauge_polyhedralGauge (interior_subset h0), fun x hx ↦ ?_⟩
  by_contra hx0
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  set z : E := (ε / (2 * ‖x‖)) • x
  have hz_mem : z ∈ convexHull ℝ (Set.range v) := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hcalc : ε / (2 * ‖x‖) * ‖x‖ = ε / 2 := by field_simp [hnx.ne']
    rw [hcalc]
    linarith
  have hle := inner_le_polyhedralGauge_of_mem_convexHull hz_mem x
  rw [hx, real_inner_smul_left, real_inner_self_eq_norm_sq] at hle
  have hpos : 0 < ε / (2 * ‖x‖) * ‖x‖ ^ 2 := by positivity
  linarith

/-- The active atom index set `{i : Fin K | ⟪v i, x⟫ = polyhedralGauge v x}` attaining the
maximum defining `polyhedralGauge v x`. -/
noncomputable def activeAtomSet {K : ℕ} [NeZero K] (v : Fin K → E) (x : E) : Finset (Fin K) :=
  @Finset.filter (Fin K) (fun i ↦ ⟪v i, x⟫ = polyhedralGauge v x) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Convex.activeAtomSet`. -/
theorem activeAtomSet_def {K : ℕ} [NeZero K] (v : Fin K → E) (x : E) :
    activeAtomSet v x =
      @Finset.filter (Fin K) (fun i ↦ ⟪v i, x⟫ = polyhedralGauge v x)
        (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `Convex.activeAtomSet`. -/
@[simp, grind =]
theorem mem_activeAtomSet_iff {K : ℕ} [NeZero K] {v : Fin K → E} {x : E} {i : Fin K} :
    i ∈ activeAtomSet v x ↔ ⟪v i, x⟫ = polyhedralGauge v x := by
  rw [activeAtomSet_def, Finset.mem_filter]
  simp

/-- The active atom set `activeAtomSet v x` is always nonempty. -/
theorem activeAtomSet_nonempty {K : ℕ} [NeZero K] (v : Fin K → E) (x : E) :
    (activeAtomSet v x).Nonempty := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun j : Fin K ↦ ⟪v j, x⟫
  exact ⟨i, mem_activeAtomSet_iff.mpr hi.symm⟩

end PolyhedralGaugeBasic

section PolyhedralGaugeFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Polar characterization of polyhedral dual gauges**: when
`0 ∈ interior (convexHull ℝ (Set.range v))`, the unit sublevel ball of
`dualGauge (polyhedralGauge v)` is precisely `convexHull ℝ (Set.range v)`. -/
theorem dualGauge_polyhedralGauge_le_one_iff {K : ℕ} [NeZero K] {v : Fin K → E}
    (h0 : (0 : E) ∈ interior (convexHull ℝ (Set.range v))) {y : E} :
    dualGauge (polyhedralGauge v) y ≤ 1 ↔ y ∈ convexHull ℝ (Set.range v) := by
  have hdef : IsDefiniteGauge (polyhedralGauge v) := isDefiniteGauge_polyhedralGauge h0
  have hunit :
      {x : E | polyhedralGauge v x ≤ 1} = InnerProductSpace.oneSidedPolar (Set.range v) := by
    ext x
    simp only [Set.mem_ofPred_eq, polyhedralGauge_le_iff, InnerProductSpace.mem_oneSidedPolar,
      Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  have hmem : y ∈ {z : E | dualGauge (polyhedralGauge v) z ≤ 1} ↔
      y ∈ convexHull ℝ (Set.range v) := by
    rw [unitBall_dualGauge_eq_oneSidedPolar hdef, hunit,
      InnerProductSpace.oneSidedPolar_oneSidedPolar]
    have hins : convexHull ℝ (insert (0 : E) (Set.range v)) = convexHull ℝ (Set.range v) :=
      Subset.antisymm
        (convexHull_min (Set.insert_subset (interior_subset h0) (subset_convexHull ℝ _))
          (convex_convexHull ℝ _))
        (convexHull_mono (Set.subset_insert 0 _))
    rw [hins, ((Set.finite_range v).isCompact_convexHull ℝ).isClosed.closure_eq]
  exact hmem

/-- **Subdifferential formula for polyhedral max-linear gauges**: when
`0 ∈ interior (convexHull ℝ (Set.range v))`, a vector `y` lies in
`TauCeti.subdifferential (innerₗ E) (fun z ↦ (polyhedralGauge v z : EReal)) x` if and only if
`y` belongs to the convex hull of the active atoms `v '' activeAtomSet v x`. -/
theorem mem_subdifferential_polyhedralGauge_iff {K : ℕ} [NeZero K] {v : Fin K → E}
    (h0 : (0 : E) ∈ interior (convexHull ℝ (Set.range v))) {x y : E} :
    y ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (polyhedralGauge v z : EReal)) x ↔
      y ∈ convexHull ℝ (v '' (activeAtomSet v x : Set (Fin K))) := by
  have hdef : IsDefiniteGauge (polyhedralGauge v) := isDefiniteGauge_polyhedralGauge h0
  rw [mem_subdifferential_iff_dualGauge_le_one hdef, dualGauge_polyhedralGauge_le_one_iff h0]
  constructor
  · rintro ⟨heq, hy_mem⟩
    obtain ⟨ι, _, w, z, hw_nonneg, hw_sum, hz_mem, rfl⟩ :=
      mem_convexHull_iff_exists_fintype.mp hy_mem
    have hpair : ∑ j : ι, w j * (polyhedralGauge v x - ⟪z j, x⟫) = 0 := by
      have h1 : ∑ j : ι, w j * polyhedralGauge v x = polyhedralGauge v x := by
        rw [← Finset.sum_mul, hw_sum, one_mul]
      have h2 : ∑ j : ι, w j * ⟪z j, x⟫ = ⟪∑ j : ι, w j • z j, x⟫ := by
        rw [sum_inner]
        exact Finset.sum_congr rfl fun j _ ↦ (real_inner_smul_left (z j) x (w j)).symm
      calc ∑ j : ι, w j * (polyhedralGauge v x - ⟪z j, x⟫)
          = ∑ j : ι, w j * polyhedralGauge v x - ∑ j : ι, w j * ⟪z j, x⟫ := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ mul_sub (w j) _ _
        _ = polyhedralGauge v x - ⟪∑ j : ι, w j • z j, x⟫ := by rw [h1, h2]
        _ = 0 := sub_eq_zero.mpr heq
    have hnonneg_term : ∀ j : ι, 0 ≤ w j * (polyhedralGauge v x - ⟪z j, x⟫) := fun j ↦ by
      obtain ⟨i, hzi⟩ := hz_mem j
      rw [← hzi]
      exact mul_nonneg (hw_nonneg j) (sub_nonneg.mpr (le_polyhedralGauge v i x))
    have hterm_zero : ∀ j : ι, w j * (polyhedralGauge v x - ⟪z j, x⟫) = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnonneg_term k).mp hpair j (Finset.mem_univ j)
    classical
    let J : Finset ι := Finset.univ.filter fun j ↦ w j ≠ 0
    have hsum_J : ∑ j ∈ J, w j = 1 := by
      rw [← hw_sum]
      exact Finset.sum_subset (Finset.subset_univ _) fun j _ hjJ ↦ by
        simpa [J] using hjJ
    have hy_J : ∑ j ∈ J, w j • z j = ∑ j : ι, w j • z j := by
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hjJ ↦ ?_
      have hw0 : w j = 0 := by simpa [J] using hjJ
      rw [hw0, zero_smul]
    rw [← hy_J]
    refine (convex_convexHull ℝ _).sum_mem (fun j _ ↦ hw_nonneg j) hsum_J fun j hjJ ↦ ?_
    have hw_ne : w j ≠ 0 := (Finset.mem_filter.mp hjJ).2
    obtain ⟨i, hzi⟩ := hz_mem j
    have hsub0 : polyhedralGauge v x - ⟪z j, x⟫ = 0 :=
      (mul_eq_zero.mp (hterm_zero j)).resolve_left hw_ne
    have hiA : i ∈ activeAtomSet v x :=
      mem_activeAtomSet_iff.mpr (by rw [hzi]; exact (sub_eq_zero.mp hsub0).symm)
    exact subset_convexHull ℝ _ ⟨i, hiA, hzi⟩
  · intro hy
    refine ⟨?_, convexHull_mono (by rintro _ ⟨i, _, rfl⟩; exact ⟨i, rfl⟩) hy⟩
    have hsub : y ∈ TauCeti.subdifferential (innerₗ E)
        (fun z ↦ (polyhedralGauge v z : EReal)) x := by
      refine convexHull_min ?_ (TauCeti.convex_subdifferential (innerₗ E) _ x) hy
      rintro _ ⟨i, hi, rfl⟩
      rw [TauCeti.mem_subdifferential_coe_iff]
      intro z
      rw [innerₗ_apply_apply, real_inner_comm, inner_sub_right, mem_activeAtomSet_iff.mp hi]
      linarith [le_polyhedralGauge v i z]
    exact ((mem_subdifferential_iff_dualGauge_le_one hdef).mp hsub).1

end PolyhedralGaugeFiniteDim

/-! ### 5. Nontrivial `EuclideanSpace ℝ (Fin 2)` Witnesses and Hypothesis Sharpness -/

section Witnesses

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def vec2 (a b : ℝ) : E2 := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

private lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a := rfl

private lemma vec2_one (a b : ℝ) : vec2 a b 1 = b := rfl

private lemma inner_e2 (x y : E2) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private noncomputable def l1Atoms2 : Fin 4 → E2
  | 0 => vec2 1 1
  | 1 => vec2 1 (-1)
  | 2 => vec2 (-1) 1
  | 3 => vec2 (-1) (-1)

private lemma polyhedralGauge_l1Atoms2 (x : E2) :
    polyhedralGauge l1Atoms2 x = |x 0| + |x 1| := by
  refine le_antisymm (polyhedralGauge_le_iff.mpr fun i ↦ ?_) ?_
  · fin_cases i <;>
      simp [l1Atoms2, inner_e2, vec2_zero, vec2_one] <;>
      linarith [le_abs_self (x 0), neg_le_abs (x 0), le_abs_self (x 1), neg_le_abs (x 1)]
  · rcases le_total 0 (x 0) with hx0 | hx0 <;> rcases le_total 0 (x 1) with hx1 | hx1
    · have h := le_polyhedralGauge l1Atoms2 0 x
      simp [l1Atoms2, inner_e2, vec2_zero, vec2_one, abs_of_nonneg hx0, abs_of_nonneg hx1] at h ⊢
      linarith
    · have h := le_polyhedralGauge l1Atoms2 1 x
      simp [l1Atoms2, inner_e2, vec2_zero, vec2_one, abs_of_nonneg hx0, abs_of_nonpos hx1] at h ⊢
      linarith
    · have h := le_polyhedralGauge l1Atoms2 2 x
      simp [l1Atoms2, inner_e2, vec2_zero, vec2_one, abs_of_nonpos hx0, abs_of_nonneg hx1] at h ⊢
      linarith
    · have h := le_polyhedralGauge l1Atoms2 3 x
      simp [l1Atoms2, inner_e2, vec2_zero, vec2_one, abs_of_nonpos hx0, abs_of_nonpos hx1] at h ⊢
      linarith

private lemma mem_convexHull_l1Atoms2_of_abs_le_one {x : E2} (hx0 : |x 0| ≤ 1) (hx1 : |x 1| ≤ 1) :
    x ∈ convexHull ℝ (Set.range l1Atoms2) := by
  have hx0_lo : -1 ≤ x 0 := (abs_le.mp hx0).1
  have hx0_hi : x 0 ≤ 1 := (abs_le.mp hx0).2
  have hx1_lo : -1 ≤ x 1 := (abs_le.mp hx1).1
  have hx1_hi : x 1 ≤ 1 := (abs_le.mp hx1).2
  let w : Fin 4 → ℝ :=
    ![((1 + x 0) * (1 + x 1)) / 4, ((1 + x 0) * (1 - x 1)) / 4,
      ((1 - x 0) * (1 + x 1)) / 4, ((1 - x 0) * (1 - x 1)) / 4]
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w i := fun i _ ↦ by
    fin_cases i <;> dsimp [w] <;> nlinarith
  have hw_sum : ∑ i : Fin 4, w i = 1 := by
    simp only [Fin.sum_univ_four, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hx_eq : ∑ i : Fin 4, w i • l1Atoms2 i = x := by
    ext j
    fin_cases j
    · change (∑ i : Fin 4, w i • l1Atoms2 i) 0 = x 0
      simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w, l1Atoms2,
        vec2_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · change (∑ i : Fin 4, w i • l1Atoms2 i) 1 = x 1
      simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w, l1Atoms2,
        vec2_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
  rw [← hx_eq]
  exact (convex_convexHull ℝ (Set.range l1Atoms2)).sum_mem hw_nonneg hw_sum
    fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩

private lemma zero_mem_interior_convexHull_l1Atoms2 :
    (0 : E2) ∈ interior (convexHull ℝ (Set.range l1Atoms2)) := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hcoord (i : Fin 2) : |x i| ≤ 1 :=
    ((Real.norm_eq_abs (x i)).symm.trans_le (PiLp.norm_apply_le x i)).trans hx.le
  exact mem_convexHull_l1Atoms2_of_abs_le_one (hcoord 0) (hcoord 1)

private lemma dualGauge_l1Atoms2 (y : E2) :
    dualGauge (polyhedralGauge l1Atoms2) y = max |y 0| |y 1| := by
  have hdef : IsDefiniteGauge (polyhedralGauge l1Atoms2) :=
    isDefiniteGauge_polyhedralGauge zero_mem_interior_convexHull_l1Atoms2
  refine le_antisymm ((dualGauge_le_iff hdef).mpr fun x hx ↦ ?_) ?_
  · rw [polyhedralGauge_l1Atoms2] at hx
    rw [inner_e2]
    set m : ℝ := max |y 0| |y 1|
    have hm : 0 ≤ m := le_max_of_le_left (abs_nonneg _)
    have h0 : y 0 * x 0 ≤ m * |x 0| :=
      ((le_abs_self (y 0 * x 0)).trans_eq (abs_mul _ _)).trans
        (mul_le_mul_of_nonneg_right (le_max_left |y 0| |y 1|) (abs_nonneg _))
    have h1 : y 1 * x 1 ≤ m * |x 1| :=
      ((le_abs_self (y 1 * x 1)).trans_eq (abs_mul _ _)).trans
        (mul_le_mul_of_nonneg_right (le_max_right |y 0| |y 1|) (abs_nonneg _))
    calc y 0 * x 0 + y 1 * x 1 ≤ m * |x 0| + m * |x 1| := add_le_add h0 h1
      _ = m * (|x 0| + |x 1|) := (mul_add m |x 0| |x 1|).symm
      _ ≤ m * 1 := mul_le_mul_of_nonneg_left hx hm
      _ = m := mul_one m
  · refine max_le ?_ ?_
    · let s0 : ℝ := if 0 ≤ y 0 then 1 else -1
      have hs0_abs : |s0| = 1 := by by_cases h : 0 ≤ y 0 <;> simp [s0, h]
      have hs0_mul : y 0 * s0 = |y 0| := by
        by_cases h : 0 ≤ y 0
        · simp [s0, h, abs_of_nonneg h]
        · push Not at h; simp [s0, h.not_ge, abs_of_neg h]
      have hx : polyhedralGauge l1Atoms2 (vec2 s0 0) ≤ 1 := by
        rw [polyhedralGauge_l1Atoms2, vec2_zero, vec2_one, hs0_abs, abs_zero, add_zero]
      have hle := le_dualGauge_of_le_one hdef y hx
      simpa [inner_e2, vec2_zero, vec2_one, hs0_mul] using hle
    · let s1 : ℝ := if 0 ≤ y 1 then 1 else -1
      have hs1_abs : |s1| = 1 := by by_cases h : 0 ≤ y 1 <;> simp [s1, h]
      have hs1_mul : y 1 * s1 = |y 1| := by
        by_cases h : 0 ≤ y 1
        · simp [s1, h, abs_of_nonneg h]
        · push Not at h; simp [s1, h.not_ge, abs_of_neg h]
      have hx : polyhedralGauge l1Atoms2 (vec2 0 s1) ≤ 1 := by
        rw [polyhedralGauge_l1Atoms2, vec2_zero, vec2_one, hs1_abs, abs_zero, zero_add]
      have hle := le_dualGauge_of_le_one hdef y hx
      simpa [inner_e2, vec2_zero, vec2_one, hs1_mul] using hle

private lemma starProjection_span_e₀ (x : E2) :
    (Submodule.span ℝ {vec2 1 0}).starProjection x = x 0 • vec2 1 0 := by
  set e₀ : E2 := vec2 1 0
  rw [Submodule.starProjection_singleton]
  have hnorm : ‖e₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_e2]; norm_num [e₀, vec2_zero, vec2_one]
  have hinner : ⟪e₀, x⟫ = x 0 := by simp [inner_e2, e₀, vec2_zero, vec2_one]
  have hdiv : ⟪e₀, x⟫ / (‖e₀‖ ^ 2 : ℝ) = x 0 := by rw [hinner, hnorm, div_one]
  exact congrArg (· • e₀) hdiv

private lemma starProjection_span_y₁ (x : E2) :
    (Submodule.span ℝ {vec2 2 1}).starProjection x = ((2 * x 0 + x 1) / 5) • vec2 2 1 := by
  set y₁ : E2 := vec2 2 1
  rw [Submodule.starProjection_singleton]
  have hnorm : ‖y₁‖ ^ 2 = 5 := by
    rw [← real_inner_self_eq_norm_sq, inner_e2]; norm_num [y₁, vec2_zero, vec2_one]
  have hinner : ⟪y₁, x⟫ = 2 * x 0 + x 1 := by
    simp only [inner_e2, y₁, vec2_zero, vec2_one]; ring
  have hdiv : ⟪y₁, x⟫ / (‖y₁‖ ^ 2 : ℝ) = (2 * x 0 + x 1) / 5 := by rw [hinner, hnorm]
  exact congrArg (· • y₁) hdiv

private lemma operatorGauge_starProjection_span_e₀ :
    operatorGauge (polyhedralGauge l1Atoms2) (Submodule.span ℝ {vec2 1 0}).starProjection = 1 := by
  let e₀ : E2 := vec2 1 0
  let S₀ : Submodule ℝ E2 := Submodule.span ℝ {e₀}
  have hdef : IsDefiniteGauge (polyhedralGauge l1Atoms2) :=
    isDefiniteGauge_polyhedralGauge zero_mem_interior_convexHull_l1Atoms2
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun z : E2 ↦ z 0) h; norm_num [e₀, vec2_zero] at this
  refine le_antisymm ((operatorGauge_le_iff hdef).mpr fun x hx ↦ ?_) ?_
  · rw [polyhedralGauge_l1Atoms2] at hx
    change polyhedralGauge l1Atoms2 (S₀.starProjection x) ≤ 1
    rw [starProjection_span_e₀, polyhedralGauge_l1Atoms2]
    simp only [PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one, mul_one, mul_zero,
      abs_zero, add_zero]
    linarith [abs_nonneg (x 1)]
  · have hidem : (S₀.starProjection : E2 →ₗ[ℝ] E2) ∘ₗ (S₀.starProjection : E2 →ₗ[ℝ] E2) =
        (S₀.starProjection : E2 →ₗ[ℝ] E2) :=
      LinearMap.ext fun x ↦ S₀.starProjection_eq_self_iff.mpr (S₀.starProjection_apply_mem x)
    have hne : (S₀.starProjection : E2 →ₗ[ℝ] E2) ≠ 0 := fun h ↦ by
      have hx_eq : S₀.starProjection e₀ = 0 := DFunLike.congr_fun h e₀
      rw [S₀.starProjection_eq_self_iff.mpr (Submodule.subset_span (Set.mem_singleton e₀))]
        at hx_eq
      exact he₀_ne hx_eq
    exact one_le_operatorGauge_of_isIdem hdef hidem hne

private lemma operatorGauge_starProjection_span_y₁ :
    operatorGauge (polyhedralGauge l1Atoms2) (Submodule.span ℝ {vec2 2 1}).starProjection =
      6 / 5 := by
  let e₀ : E2 := vec2 1 0
  let y₁ : E2 := vec2 2 1
  let S₁ : Submodule ℝ E2 := Submodule.span ℝ {y₁}
  have hdef : IsDefiniteGauge (polyhedralGauge l1Atoms2) :=
    isDefiniteGauge_polyhedralGauge zero_mem_interior_convexHull_l1Atoms2
  refine le_antisymm ((operatorGauge_le_iff hdef).mpr fun x hx ↦ ?_) ?_
  · rw [polyhedralGauge_l1Atoms2] at hx
    change polyhedralGauge l1Atoms2 (S₁.starProjection x) ≤ 6 / 5
    rw [starProjection_span_y₁, polyhedralGauge_l1Atoms2]
    simp only [PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_one, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    have htri : |2 * x 0 + x 1| ≤ 2 * |x 0| + |x 1| := by
      calc |2 * x 0 + x 1| ≤ |2 * x 0| + |x 1| := abs_add_le _ _
        _ = 2 * |x 0| + |x 1| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_nonneg (x 0), abs_nonneg (x 1)]
  · have he₀_le : polyhedralGauge l1Atoms2 e₀ ≤ 1 := by
      rw [polyhedralGauge_l1Atoms2]; norm_num [e₀, vec2_zero, vec2_one]
    have hle := le_operatorGauge_of_le_one hdef S₁.starProjection he₀_le
    change polyhedralGauge l1Atoms2 (S₁.starProjection e₀) ≤ _ at hle
    rw [starProjection_span_y₁, polyhedralGauge_l1Atoms2] at hle
    norm_num [e₀, vec2_zero, vec2_one] at hle
    exact hle

/-- **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**: for the 4-atom $\ell_1$ polyhedral gauge
`p(x) = |x 0| + |x 1|`:
1. `0 ∈ interior (convexHull ℝ (Set.range v))` and `IsDefiniteGauge (polyhedralGauge v)`;
2. `dualGauge (polyhedralGauge v) y = max |y 0| |y 1|`;
3. on the horizontal axis `S₀ = span {(1, 0)} ≠ ⊥`, `operatorGauge p S₀.starProjection = 1` and
   `dualGauge p = restrictedDualGauge p S₀` on `S₀`;
4. on the tilted line `S₁ = span {(2, 1)} ≠ ⊥`, `operatorGauge p S₁.starProjection = 6 / 5 > 1`,
   `dualGauge p (2, 1) = 2`, `restrictedDualGauge p S₁ (2, 1) = 5 / 3 < 2`, and the orthogonal
   correction `ξ = (-1/3, 2/3) ∈ S₁ᗮ` attains the minimum extension
   `restrictedDualGauge p S₁ (2, 1) = dualGauge p ((2, 1) + ξ)`;
5. at `(1, 0)`, `activeAtomSet v (1, 0) = {0, 1}`, `(1, 0)` lies in the subdifferential of
   `polyhedralGauge v` at `(1, 0)`, and `(0, 1)` does not. -/
theorem exists_dualGauge_polyhedral_witnesses_euclidean_fin_two :
    ∃ (v : Fin 4 → EuclideanSpace ℝ (Fin 2)) (S₀ S₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (y₁ ξ₁ x₀ g_in g_out : EuclideanSpace ℝ (Fin 2)),
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ (Set.range v)) ∧
      IsDefiniteGauge (polyhedralGauge v) ∧
      (∀ y, dualGauge (polyhedralGauge v) y = max |y 0| |y 1|) ∧
      S₀ ≠ ⊥ ∧
      operatorGauge (polyhedralGauge v) S₀.starProjection = 1 ∧
      (∀ y ∈ S₀, dualGauge (polyhedralGauge v) y = restrictedDualGauge (polyhedralGauge v) S₀ y) ∧
      S₁ ≠ ⊥ ∧
      y₁ ∈ S₁ ∧
      ξ₁ ∈ S₁ᗮ ∧
      operatorGauge (polyhedralGauge v) S₁.starProjection = 6 / 5 ∧
      restrictedDualGauge (polyhedralGauge v) S₁ y₁ = 5 / 3 ∧
      dualGauge (polyhedralGauge v) y₁ = 2 ∧
      restrictedDualGauge (polyhedralGauge v) S₁ y₁ = dualGauge (polyhedralGauge v) (y₁ + ξ₁) ∧
      activeAtomSet v x₀ = {0, 1} ∧
      g_in ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (polyhedralGauge v z : EReal)) x₀ ∧
      g_out ∉ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (polyhedralGauge v z : EReal)) x₀ := by
  let e₀ : E2 := vec2 1 0
  let e₁ : E2 := vec2 0 1
  let y₁ : E2 := vec2 2 1
  let ξ₁ : E2 := vec2 (-(1 / 3)) (2 / 3)
  let S₀ : Submodule ℝ E2 := Submodule.span ℝ {e₀}
  let S₁ : Submodule ℝ E2 := Submodule.span ℝ {y₁}
  have h0 : (0 : E2) ∈ interior (convexHull ℝ (Set.range l1Atoms2)) :=
    zero_mem_interior_convexHull_l1Atoms2
  have hdef : IsDefiniteGauge (polyhedralGauge l1Atoms2) := isDefiniteGauge_polyhedralGauge h0
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have := congrArg (fun z : E2 ↦ z 0) h; norm_num [e₀, vec2_zero] at this
  have hS₀_ne : S₀ ≠ ⊥ := fun h ↦ by
    have hmem : e₀ ∈ (⊥ : Submodule ℝ E2) := h ▸ Submodule.subset_span (Set.mem_singleton e₀)
    exact he₀_ne ((Submodule.mem_bot ℝ).mp hmem)
  have hy₁_ne : y₁ ≠ 0 := fun h ↦ by
    have := congrArg (fun z : E2 ↦ z 0) h; norm_num [y₁, vec2_zero] at this
  have hy₁_mem : y₁ ∈ S₁ := Submodule.subset_span (Set.mem_singleton y₁)
  have hS₁_ne : S₁ ≠ ⊥ := fun h ↦ by
    have hmem : y₁ ∈ (⊥ : Submodule ℝ E2) := h ▸ hy₁_mem
    exact hy₁_ne ((Submodule.mem_bot ℝ).mp hmem)
  have hξ₁_orth : ξ₁ ∈ S₁ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp only [inner_e2, y₁, ξ₁, vec2_zero, vec2_one]; ring
  have hop₀ : operatorGauge (polyhedralGauge l1Atoms2) S₀.starProjection = 1 :=
    operatorGauge_starProjection_span_e₀
  have heq₀ : ∀ y ∈ S₀, dualGauge (polyhedralGauge l1Atoms2) y =
      restrictedDualGauge (polyhedralGauge l1Atoms2) S₀ y :=
    (forall_dualGauge_eq_restrictedDualGauge_iff_operatorGauge_eq_one hdef hS₀_ne).mpr hop₀
  have hop₁ : operatorGauge (polyhedralGauge l1Atoms2) S₁.starProjection = 6 / 5 :=
    operatorGauge_starProjection_span_y₁
  have hdual_y₁ : dualGauge (polyhedralGauge l1Atoms2) y₁ = 2 := by
    rw [dualGauge_l1Atoms2]; norm_num [y₁, vec2_zero, vec2_one]
  have hdual_sum : dualGauge (polyhedralGauge l1Atoms2) (y₁ + ξ₁) = 5 / 3 := by
    rw [dualGauge_l1Atoms2]; simp only [PiLp.add_apply, y₁, ξ₁, vec2_zero, vec2_one]; norm_num
  have hrestr_y₁ : restrictedDualGauge (polyhedralGauge l1Atoms2) S₁ y₁ = 5 / 3 := by
    refine le_antisymm ?_ ?_
    · rw [restrictedDualGauge_eq_sInf_dualGauge hdef S₁ y₁, ← hdual_sum]
      exact csInf_le ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ dualGauge_nonneg hdef.isGauge _⟩
        ⟨ξ₁, hξ₁_orth, rfl⟩
    · have hu_mem : (1 / 3 : ℝ) • y₁ ∈ S₁ := S₁.smul_mem _ hy₁_mem
      have hu_le : polyhedralGauge l1Atoms2 ((1 / 3 : ℝ) • y₁) ≤ 1 := by
        rw [polyhedralGauge_l1Atoms2]; norm_num [y₁, vec2_zero, vec2_one]
      have hle := le_restrictedDualGauge_of_le_one hdef y₁ hu_mem hu_le
      norm_num [inner_e2, y₁, vec2_zero, vec2_one] at hle
      exact hle
  have hact : activeAtomSet l1Atoms2 e₀ = {0, 1} := by
    ext i
    rw [mem_activeAtomSet_iff, polyhedralGauge_l1Atoms2]
    fin_cases i <;> norm_num [l1Atoms2, e₀, inner_e2, vec2_zero, vec2_one]
  have hgin : e₀ ∈ TauCeti.subdifferential (innerₗ E2)
      (fun z ↦ (polyhedralGauge l1Atoms2 z : EReal)) e₀ := by
    rw [mem_subdifferential_polyhedralGauge_iff h0, hact]
    have hmid : (1 / 2 : ℝ) • l1Atoms2 0 + (1 / 2 : ℝ) • l1Atoms2 1 = e₀ := by
      ext j; fin_cases j <;> norm_num [l1Atoms2, e₀, vec2_zero, vec2_one]
    have h0_mem : l1Atoms2 0 ∈ l1Atoms2 '' (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) :=
      ⟨0, by simp, rfl⟩
    have h1_mem : l1Atoms2 1 ∈ l1Atoms2 '' (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) :=
      ⟨1, by simp, rfl⟩
    rw [← hmid]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ h0_mem) (subset_convexHull ℝ _ h1_mem)
      (by norm_num) (by norm_num) (by norm_num)
  have hgout : e₁ ∉ TauCeti.subdifferential (innerₗ E2)
      (fun z ↦ (polyhedralGauge l1Atoms2 z : EReal)) e₀ := by
    rw [mem_subdifferential_iff_dualGauge_le_one hdef]
    intro ⟨heq, _⟩
    rw [polyhedralGauge_l1Atoms2] at heq
    norm_num [e₀, e₁, inner_e2, vec2_zero, vec2_one] at heq
  exact ⟨l1Atoms2, S₀, S₁, y₁, ξ₁, e₀, e₀, e₁, h0, hdef, dualGauge_l1Atoms2, hS₀_ne, hop₀, heq₀,
    hS₁_ne, hy₁_mem, hξ₁_orth, hop₁, hrestr_y₁, hdual_y₁, hrestr_y₁.trans hdual_sum.symm, hact,
    hgin, hgout⟩

/-- **Hypothesis sharpness for `S ≠ ⊥` in the projection-norm theorem**: on
`EuclideanSpace ℝ (Fin 2)` with `p = norm` and `S = ⊥`, `dualGauge norm` agrees with
`restrictedDualGauge norm ⊥` on `⊥`, yet
`operatorGauge norm (⊥ : Submodule ℝ _).starProjection = 0 ≠ 1`. -/
theorem exists_bot_sharpness_forall_dualGauge_eq_restrictedDualGauge :
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ⊥
    IsDefiniteGauge (norm : EuclideanSpace ℝ (Fin 2) → ℝ) ∧
    (∀ y ∈ S, dualGauge (norm : EuclideanSpace ℝ (Fin 2) → ℝ) y =
      restrictedDualGauge (norm : EuclideanSpace ℝ (Fin 2) → ℝ) S y) ∧
    operatorGauge (norm : EuclideanSpace ℝ (Fin 2) → ℝ) S.starProjection = 0 ∧
    operatorGauge (norm : EuclideanSpace ℝ (Fin 2) → ℝ) S.starProjection ≠ 1 := by
  intro S
  have hproj0 : ∀ x : E2, S.starProjection x = 0 := fun x ↦
    (Submodule.mem_bot ℝ).mp (S.starProjection_apply_mem x)
  have hop0 : operatorGauge (norm : E2 → ℝ) S.starProjection = 0 := by
    refine le_antisymm ((operatorGauge_le_iff norm_isDefiniteGauge).mpr fun x _ ↦ ?_)
      (operatorGauge_nonneg norm_isDefiniteGauge.isGauge _)
    change ‖S.starProjection x‖ ≤ 0
    rw [hproj0 x, norm_zero]
  refine ⟨norm_isDefiniteGauge, fun y hy ↦ ?_, hop0, by rw [hop0]; exact zero_ne_one⟩
  rw [(Submodule.mem_bot ℝ).mp hy, dualGauge_zero, restrictedDualGauge_zero]

end Witnesses

end Convex
