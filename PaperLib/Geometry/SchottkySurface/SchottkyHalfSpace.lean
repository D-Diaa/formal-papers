/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Automorphism.RoseNorm
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import TauCeti.Analysis.Complex.Conformal.Poincare.Isometry.Equiv
public import TauCeti.Analysis.Complex.Conformal.Poincare.MetricSpace

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Complex.Conformal.Poincare.Topology
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Rigidity
import TauCeti.GroupTheory.FreeGroup.PingPong

/-!
# Rank-2 Schottky Half-Spaces, Ford Disks, and Fundamental Domains on the Poincaré Disc

Geometric foundation of rank-2 Schottky groups directly on `TauCeti.PoincareDisc` (no proxy
structures or oracle predicates): perpendicular bisector half-spaces $D(h), D^\circ(h)$, Euclidean
Ford disks orthogonal to the unit circle, holomorphic automorphisms (`IsHolomorphicAuto`),
continuous Möbius extensions (`moebiusExtend`) with exact reciprocity and contraction bounds,
`IsSchottkyPair` dynamics (freeness via ping-pong, nested Ford disk contraction, orbit discreteness,
tiling, open-tile disjointness, tile adjacency, purely hyperbolic action), and canonical torus,
pants, and negative witnesses.

## Main declarations

* `origin`, `bisectorHalfSpace`, `openBisectorHalfSpace`, `mapsTo_bisectorHalfSpace`,
  `mapsTo_openBisectorHalfSpace`, `mem_bisectorHalfSpace_iff_euclidean`,
  `mem_openBisectorHalfSpace_iff_euclidean`, `fordCenter`, `fordRadius`, `fordClosedDisk`,
  `fordBoundaryArc`, `fordCenter_sq_sub_fordRadius_sq`, `norm_one_sub_conj_eq_mul_dist_fordCenter`,
  `mem_bisectorHalfSpace_iff_mem_fordClosedDisk`, `mem_openBisectorHalfSpace_iff_mem_fordBall`,
  `exists_mem_fordClosedDisk_inter_sphere`.
* `IsHolomorphicAuto`, `moebiusFormula`, `moebiusExtend`, `moebiusExtend_mul`,
  `norm_one_sub_conj_moebiusExtend_mul`, `moebiusExtend_mem_fordClosedDisk`,
  `norm_moebiusExtend_sub_eq`, `moebiusExtend_contraction_of_dist_ge`.
* `genEquiv`, `schottkyHom`, `IsSchottkyPair`, `fundamentalDomain`,
  `openFundamentalDomain`, `IsSchottkyPair.exists_contraction_factor`,
  `IsSchottkyPair.schottkyHom_injective`, `IsSchottkyPair.mapsTo_nested_fordClosedDisk`,
  `IsSchottkyPair.contraction_nested_fordClosedDisk`, `IsSchottkyPair.orbit_dist_sphere_le`,
  `IsSchottkyPair.finite_orbit_ball`, `IsSchottkyPair.iUnion_fundamentalDomain`,
  `IsSchottkyPair.disjoint_openFundamentalDomain`, `IsSchottkyPair.adjacent_tiles_iff`,
  `IsSchottkyPair.purelyHyperbolic`, `canonicalTorusA`, `canonicalTorusB`,
  `isSchottkyPair_canonicalTorus`, `canonicalPantsA`, `canonicalPantsB`,
  `isSchottkyPair_canonicalPants`, `not_isSchottkyPair_refl`, `not_isSchottkyPair_self`.
-/

public section

namespace TauCeti.PoincareDisc

open _root_.Complex Metric Set
open FreeGroup.SignedGen (bar bar_bar bar_fst bar_snd bar_mk bar_ne_self)
open scoped ComplexConjugate Pointwise

/-! ### Section 1: Origin and perpendicular bisector half-spaces -/

/-- The origin `0` of the Poincaré disc `PoincareDisc`. -/
noncomputable def origin : PoincareDisc := Complex.UnitDisc.toPoincare 0

lemma origin_def : origin = Complex.UnitDisc.toPoincare 0 := by rfl

@[simp] lemma toUnitDisc_origin : origin.toUnitDisc = 0 := by rfl

lemma coe_toUnitDisc_origin : (origin.toUnitDisc : ℂ) = 0 := by rfl

lemma dist_origin_eq (z : PoincareDisc) :
    dist z origin = Real.artanh ‖(z.toUnitDisc : ℂ)‖ := dist_toPoincare_zero_right z

/-- Closed perpendicular bisector half-space `D(h) = {z | dist z (h origin) ≤ dist z origin}`. -/
def bisectorHalfSpace (h : PoincareDisc ≃ᵢ PoincareDisc) : Set PoincareDisc :=
  {z | dist z (h origin) ≤ dist z origin}

/-- Open perpendicular bisector half-space `D°(h) = {z | dist z (h origin) < dist z origin}`. -/
def openBisectorHalfSpace (h : PoincareDisc ≃ᵢ PoincareDisc) : Set PoincareDisc :=
  {z | dist z (h origin) < dist z origin}

section HalfSpace
variable (h : PoincareDisc ≃ᵢ PoincareDisc)
lemma bisectorHalfSpace_def :
    bisectorHalfSpace h = {z | dist z (h origin) ≤ dist z origin} := by rfl

lemma openBisectorHalfSpace_def :
    openBisectorHalfSpace h = {z | dist z (h origin) < dist z origin} := by rfl

@[simp] lemma mem_bisectorHalfSpace {h : PoincareDisc ≃ᵢ PoincareDisc} {z : PoincareDisc} :
    z ∈ bisectorHalfSpace h ↔ dist z (h origin) ≤ dist z origin := by rfl

@[simp] lemma mem_openBisectorHalfSpace {h : PoincareDisc ≃ᵢ PoincareDisc} {z : PoincareDisc} :
    z ∈ openBisectorHalfSpace h ↔ dist z (h origin) < dist z origin := by rfl

lemma openBisectorHalfSpace_subset_bisectorHalfSpace :
    openBisectorHalfSpace h ⊆ bisectorHalfSpace h :=
  fun _ hz ↦ le_of_lt (mem_openBisectorHalfSpace.mp hz)

lemma isClosed_bisectorHalfSpace : IsClosed (bisectorHalfSpace h) :=
  isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

lemma isOpen_openBisectorHalfSpace : IsOpen (openBisectorHalfSpace h) :=
  isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

lemma origin_not_mem_openBisectorHalfSpace : origin ∉ openBisectorHalfSpace h := by
  rw [mem_openBisectorHalfSpace, dist_self, not_lt]; exact dist_nonneg

lemma apply_origin_mem_bisectorHalfSpace : h origin ∈ bisectorHalfSpace h := by
  rw [mem_bisectorHalfSpace, dist_self]; exact dist_nonneg
variable {h}
lemma origin_not_mem_bisectorHalfSpace (hh : h origin ≠ origin) : origin ∉ bisectorHalfSpace h := by
  rw [mem_bisectorHalfSpace, dist_self, not_le]; exact dist_pos.mpr hh.symm

lemma apply_origin_mem_openBisectorHalfSpace (hh : h origin ≠ origin) :
    h origin ∈ openBisectorHalfSpace h := by
  rw [mem_openBisectorHalfSpace, dist_self]; exact dist_pos.mpr hh

private lemma dist_apply_origin (h : PoincareDisc ≃ᵢ PoincareDisc) (z : PoincareDisc) :
    dist (h z) origin = dist z (h.symm origin) := by
  simpa [IsometryEquiv.apply_symm_apply] using h.dist_eq z (h.symm origin)

/-- Fundamental isometry ping-pong lemma (closed): `h` maps `(D°(h⁻¹))ᶜ` into `D(h)`. -/
theorem mapsTo_bisectorHalfSpace {z : PoincareDisc} (hz : z ∉ openBisectorHalfSpace h.symm) :
    h z ∈ bisectorHalfSpace h := by
  rw [mem_openBisectorHalfSpace, not_lt] at hz
  rw [mem_bisectorHalfSpace, h.dist_eq, dist_apply_origin]; exact hz

/-- Fundamental isometry ping-pong lemma (open): `h` maps `(D(h⁻¹))ᶜ` into `D°(h)`. -/
theorem mapsTo_openBisectorHalfSpace {z : PoincareDisc} (hz : z ∉ bisectorHalfSpace h.symm) :
    h z ∈ openBisectorHalfSpace h := by
  rw [mem_bisectorHalfSpace, not_le] at hz
  rw [mem_openBisectorHalfSpace, h.dist_eq, dist_apply_origin]; exact hz
end HalfSpace

private lemma norm_sq_sub_factor (z c : ℂ) :
    ‖z - c‖ ^ 2 - ‖z‖ ^ 2 * ‖1 - starRingEnd ℂ c * z‖ ^ 2 =
      (1 - ‖z‖ ^ 2) * (‖z‖ ^ 2 * ‖c‖ ^ 2 + ‖c‖ ^ 2 - 2 * (starRingEnd ℂ c * z).re) := by
  simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, mul_re, mul_im,
    conj_re, conj_im, one_re, one_im]; ring

private lemma bisector_bounds (h : PoincareDisc ≃ᵢ PoincareDisc) (z : PoincareDisc) :
    pseudoHyperbolicExpr (z.toUnitDisc : ℂ) ((h origin).toUnitDisc : ℂ) ∈ Ioo (-1 : ℝ) 1 ∧
    ‖(z.toUnitDisc : ℂ)‖ ∈ Ioo (-1 : ℝ) 1 ∧
    0 < ‖(1 : ℂ) - starRingEnd ℂ ((h origin).toUnitDisc : ℂ) * (z.toUnitDisc : ℂ)‖ ∧
    0 < 1 - ‖(z.toUnitDisc : ℂ)‖ ^ 2 :=
  ⟨pseudoHyperbolicExpr_mem_Ioo_of_norm_lt_one z.toUnitDisc.norm_lt_one
    (h origin).toUnitDisc.norm_lt_one,
   ⟨by linarith [norm_nonneg (z.toUnitDisc : ℂ)], z.toUnitDisc.norm_lt_one⟩,
   norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one z.toUnitDisc.norm_lt_one.le
    (h origin).toUnitDisc.norm_lt_one, one_sub_sq_norm_pos_of_norm_lt_one z.toUnitDisc.norm_lt_one⟩

/-- Explicit Euclidean characterization of the closed perpendicular bisector half-space `D(h)`. -/
theorem mem_bisectorHalfSpace_iff_euclidean (h : PoincareDisc ≃ᵢ PoincareDisc) (z : PoincareDisc) :
    z ∈ bisectorHalfSpace h ↔ ‖(z.toUnitDisc : ℂ)‖ ^ 2 * ‖((h origin).toUnitDisc : ℂ)‖ ^ 2 +
      ‖((h origin).toUnitDisc : ℂ)‖ ^ 2 ≤
        2 * (starRingEnd ℂ ((h origin).toUnitDisc : ℂ) * (z.toUnitDisc : ℂ)).re := by
  obtain ⟨hp, hz, hd, hf⟩ := bisector_bounds h z
  rw [mem_bisectorHalfSpace, dist_origin_eq, dist_eq, hyperbolicDist_def,
    Real.artanh_le_artanh_iff hp hz, pseudoHyperbolicExpr_eq_norm_div_norm, div_le_iff₀ hd,
    ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) hd.le), mul_pow, ← sub_nonpos,
    norm_sq_sub_factor, mul_nonpos_iff]
  exact ⟨by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> linarith, fun hle ↦ Or.inl ⟨hf.le, by linarith⟩⟩

/-- Explicit Euclidean characterization of the open perpendicular bisector half-space `D°(h)`. -/
theorem mem_openBisectorHalfSpace_iff_euclidean (h : PoincareDisc ≃ᵢ PoincareDisc)
    (z : PoincareDisc) :
    z ∈ openBisectorHalfSpace h ↔ ‖(z.toUnitDisc : ℂ)‖ ^ 2 * ‖((h origin).toUnitDisc : ℂ)‖ ^ 2 +
      ‖((h origin).toUnitDisc : ℂ)‖ ^ 2 <
        2 * (starRingEnd ℂ ((h origin).toUnitDisc : ℂ) * (z.toUnitDisc : ℂ)).re := by
  obtain ⟨hp, hz, hd, hf⟩ := bisector_bounds h z
  rw [mem_openBisectorHalfSpace, dist_origin_eq, dist_eq, hyperbolicDist_def,
    Real.artanh_lt_artanh_iff hp hz, pseudoHyperbolicExpr_eq_norm_div_norm, div_lt_iff₀ hd,
    ← sq_lt_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) hd.le), mul_pow, ← sub_neg,
    norm_sq_sub_factor, mul_neg_iff]
  exact ⟨by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> linarith, fun hlt ↦ Or.inl ⟨hf, by linarith⟩⟩

/-! ### Section 2: Euclidean Ford disks and boundary arcs -/

/-- Euclidean center `c / ‖c‖²` of the Ford disk (`c = h origin`); totalized to `0` at `c = 0`. -/
noncomputable def fordCenter (h : PoincareDisc ≃ᵢ PoincareDisc) : ℂ :=
  ((h origin).toUnitDisc : ℂ) / ((‖((h origin).toUnitDisc : ℂ)‖ ^ 2 : ℝ) : ℂ)

/-- Euclidean radius `√(1 - ‖c‖²) / ‖c‖` of the Ford disk; totalized to `0` at `c = 0`. -/
noncomputable def fordRadius (h : PoincareDisc ≃ᵢ PoincareDisc) : ℝ :=
  Real.sqrt (1 - ‖((h origin).toUnitDisc : ℂ)‖ ^ 2) / ‖((h origin).toUnitDisc : ℂ)‖

/-- Closed Euclidean Ford disk `closedBall (fordCenter h) (fordRadius h)`. -/
noncomputable def fordClosedDisk (h : PoincareDisc ≃ᵢ PoincareDisc) : Set ℂ :=
  closedBall (fordCenter h) (fordRadius h)

/-- Boundary arc of `fordClosedDisk h` on the unit circle `Circle`. -/
noncomputable def fordBoundaryArc (h : PoincareDisc ≃ᵢ PoincareDisc) : Set Circle :=
  {u : Circle | (u : ℂ) ∈ fordClosedDisk h}

section FordDisk
variable {h : PoincareDisc ≃ᵢ PoincareDisc}
lemma fordCenter_def (h : PoincareDisc ≃ᵢ PoincareDisc) : fordCenter h =
    ((h origin).toUnitDisc : ℂ) / ((‖((h origin).toUnitDisc : ℂ)‖ ^ 2 : ℝ) : ℂ) := by rfl

lemma fordRadius_def (h : PoincareDisc ≃ᵢ PoincareDisc) : fordRadius h =
    Real.sqrt (1 - ‖((h origin).toUnitDisc : ℂ)‖ ^ 2) / ‖((h origin).toUnitDisc : ℂ)‖ := by rfl

lemma fordClosedDisk_def (h : PoincareDisc ≃ᵢ PoincareDisc) :
    fordClosedDisk h = closedBall (fordCenter h) (fordRadius h) := by rfl

lemma fordBoundaryArc_def (h : PoincareDisc ≃ᵢ PoincareDisc) :
    fordBoundaryArc h = {u : Circle | (u : ℂ) ∈ fordClosedDisk h} := by rfl

@[simp] lemma mem_fordClosedDisk {z : ℂ} :
    z ∈ fordClosedDisk h ↔ dist z (fordCenter h) ≤ fordRadius h := by
  rw [fordClosedDisk_def, mem_closedBall]

@[simp] lemma mem_fordBoundaryArc {u : Circle} :
    u ∈ fordBoundaryArc h ↔ (u : ℂ) ∈ fordClosedDisk h := by rfl

lemma origin_ne_iff_coe_ne_zero (h : PoincareDisc ≃ᵢ PoincareDisc) :
    h origin ≠ origin ↔ ((h origin).toUnitDisc : ℂ) ≠ 0 :=
  ⟨fun hh hc ↦ hh (toUnitDisc.injective (Complex.UnitDisc.coe_injective hc)),
   fun hc hh ↦ hc (by rw [hh, coe_toUnitDisc_origin])⟩

lemma symm_origin_ne_iff (h : PoincareDisc ≃ᵢ PoincareDisc) :
    h.symm origin ≠ origin ↔ h origin ≠ origin :=
  ⟨fun hh heq ↦ hh (by simpa using congrArg h.symm heq.symm),
   fun hh heq ↦ hh (by simpa using congrArg h heq.symm)⟩

lemma norm_fordCenter (hh : h origin ≠ origin) :
    ‖fordCenter h‖ = 1 / ‖((h origin).toUnitDisc : ℂ)‖ := by
  have hc := norm_ne_zero_iff.mpr ((origin_ne_iff_coe_ne_zero h).mp hh)
  rw [fordCenter_def, norm_div, norm_real, Real.norm_of_nonneg (sq_nonneg _)]; field_simp

lemma one_lt_norm_fordCenter (hh : h origin ≠ origin) : 1 < ‖fordCenter h‖ := by
  rw [norm_fordCenter hh, one_div]
  exact (one_lt_inv₀ (norm_pos_iff.mpr ((origin_ne_iff_coe_ne_zero h).mp hh))).mpr
    (h origin).toUnitDisc.norm_lt_one

lemma fordRadius_pos (hh : h origin ≠ origin) : 0 < fordRadius h :=
  div_pos (Real.sqrt_pos.mpr (one_sub_sq_norm_pos_of_norm_lt_one (h origin).toUnitDisc.norm_lt_one))
    (norm_pos_iff.mpr ((origin_ne_iff_coe_ne_zero h).mp hh))

/-- Orthogonality of the Ford circle to the unit circle: `‖fordCenter h‖² - (fordRadius h)² = 1`. -/
theorem fordCenter_sq_sub_fordRadius_sq (hh : h origin ≠ origin) :
    ‖fordCenter h‖ ^ 2 - fordRadius h ^ 2 = 1 := by
  have hc := norm_ne_zero_iff.mpr ((origin_ne_iff_coe_ne_zero h).mp hh)
  rw [norm_fordCenter hh, fordRadius_def, div_pow, div_pow,
    Real.sq_sqrt (one_sub_sq_norm_pos_of_norm_lt_one (h origin).toUnitDisc.norm_lt_one).le]
  field_simp; ring

/-- Algebraic relation `‖1 - conj c * z‖ = ‖c‖ * dist z (fordCenter h)` for `c = h(0) ≠ 0`. -/
theorem norm_one_sub_conj_eq_mul_dist_fordCenter (hh : h origin ≠ origin) (z : ℂ) :
    ‖(1 : ℂ) - starRingEnd ℂ ((h origin).toUnitDisc : ℂ) * z‖ =
      ‖((h origin).toUnitDisc : ℂ)‖ * dist z (fordCenter h) := by
  set c : ℂ := ((h origin).toUnitDisc : ℂ)
  have hm : starRingEnd ℂ c * (c / ((‖c‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    rw [mul_div_assoc', conj_mul', ofReal_pow, div_self (pow_ne_zero 2
      (by exact_mod_cast norm_ne_zero_iff.mpr ((origin_ne_iff_coe_ne_zero h).mp hh)))]
  rw [show (1 : ℂ) - starRingEnd ℂ c * z = -(starRingEnd ℂ c) * (z - fordCenter h) by
    rw [fordCenter_def]; linear_combination -hm, norm_mul, norm_neg, norm_conj, dist_eq_norm]

/-- Characterization of `fordClosedDisk h` via the Möbius denominator norm. -/
theorem mem_fordClosedDisk_iff_norm_one_sub (hh : h origin ≠ origin) (z : ℂ) :
    z ∈ fordClosedDisk h ↔ ‖(1 : ℂ) - starRingEnd ℂ ((h origin).toUnitDisc : ℂ) * z‖ ≤
      Real.sqrt (1 - ‖((h origin).toUnitDisc : ℂ)‖ ^ 2) := by
  rw [mem_fordClosedDisk, fordRadius_def, norm_one_sub_conj_eq_mul_dist_fordCenter hh,
    le_div_iff₀' (norm_pos_iff.mpr ((origin_ne_iff_coe_ne_zero h).mp hh))]

/-- Characterization of the open Ford ball via the Möbius denominator norm. -/
theorem mem_fordBall_iff_norm_one_sub (hh : h origin ≠ origin) (z : ℂ) :
    z ∈ ball (fordCenter h) (fordRadius h) ↔
      ‖(1 : ℂ) - starRingEnd ℂ ((h origin).toUnitDisc : ℂ) * z‖ <
        Real.sqrt (1 - ‖((h origin).toUnitDisc : ℂ)‖ ^ 2) := by
  rw [mem_ball, fordRadius_def, norm_one_sub_conj_eq_mul_dist_fordCenter hh,
    lt_div_iff₀' (norm_pos_iff.mpr ((origin_ne_iff_coe_ne_zero h).mp hh))]

private lemma norm_sq_one_sub_conj_sub (z c : ℂ) :
    ‖(1 : ℂ) - starRingEnd ℂ c * z‖ ^ 2 - (1 - ‖c‖ ^ 2) =
      ‖z‖ ^ 2 * ‖c‖ ^ 2 + ‖c‖ ^ 2 - 2 * (starRingEnd ℂ c * z).re := by
  simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, mul_re, mul_im,
    conj_re, conj_im, one_re, one_im]; ring

/-- Inside the Poincaré disc, `z ∈ D(h)` iff `(z.toUnitDisc : ℂ) ∈ fordClosedDisk h`. -/
theorem mem_bisectorHalfSpace_iff_mem_fordClosedDisk (hh : h origin ≠ origin) (z : PoincareDisc) :
    z ∈ bisectorHalfSpace h ↔ (z.toUnitDisc : ℂ) ∈ fordClosedDisk h := by
  rw [mem_bisectorHalfSpace_iff_euclidean, mem_fordClosedDisk_iff_norm_one_sub hh,
    ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
    Real.sq_sqrt (one_sub_sq_norm_pos_of_norm_lt_one (h origin).toUnitDisc.norm_lt_one).le,
    ← sub_nonpos (a := ‖(1 : ℂ) - _‖ ^ 2), norm_sq_one_sub_conj_sub, sub_nonpos]

/-- Inside the Poincaré disc, `z ∈ D°(h)` iff `(z.toUnitDisc : ℂ) ∈ ball (fordCenter h) R`. -/
theorem mem_openBisectorHalfSpace_iff_mem_fordBall (hh : h origin ≠ origin) (z : PoincareDisc) :
    z ∈ openBisectorHalfSpace h ↔ (z.toUnitDisc : ℂ) ∈ ball (fordCenter h) (fordRadius h) := by
  rw [mem_openBisectorHalfSpace_iff_euclidean, mem_fordBall_iff_norm_one_sub hh,
    ← sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
    Real.sq_sqrt (one_sub_sq_norm_pos_of_norm_lt_one (h origin).toUnitDisc.norm_lt_one).le,
    ← sub_neg (a := ‖(1 : ℂ) - _‖ ^ 2), norm_sq_one_sub_conj_sub, sub_neg]

/-- Radial projection `c / ‖c‖ ∈ fordClosedDisk h ∩ sphere 0 1` at distance `1 - ‖c‖` from `c`. -/
theorem exists_mem_fordClosedDisk_inter_sphere (hh : h origin ≠ origin) :
    ∃ ζ ∈ fordClosedDisk h ∩ sphere (0 : ℂ) 1,
      ‖((h origin).toUnitDisc : ℂ) - ζ‖ = 1 - ‖((h origin).toUnitDisc : ℂ)‖ := by
  set c : ℂ := ((h origin).toUnitDisc : ℂ); have hc1 := (h origin).toUnitDisc.norm_lt_one
  have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr ((origin_ne_iff_coe_ne_zero h).mp hh)
  have hne : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  refine ⟨c / (‖c‖ : ℂ), ⟨?_, by simp [hc0.ne']⟩, ?_⟩
  · rw [mem_fordClosedDisk_iff_norm_one_sub hh,
      show starRingEnd ℂ c * (c / (‖c‖ : ℂ)) = (‖c‖ : ℂ) by
        rw [mul_div_assoc', conj_mul', sq]; field_simp [hne],
      show (1 : ℂ) - (‖c‖ : ℂ) = ((1 - ‖c‖ : ℝ) : ℂ) by push_cast; ring,
      norm_real, Real.norm_of_nonneg (by linarith), Real.le_sqrt (by linarith) (by nlinarith)]
    nlinarith
  · rw [show c - c / (‖c‖ : ℂ) = c * (((‖c‖ - 1 : ℝ) : ℂ) / (‖c‖ : ℂ)) by
        field_simp [hne]; push_cast; ring,
      norm_mul, norm_div, norm_real, norm_real, Real.norm_of_nonneg hc0.le,
      Real.norm_of_nonpos (by linarith)]; field_simp [hc0.ne']; ring
end FordDisk

/-! ### Section 3: Holomorphic automorphisms, Möbius extension, and contraction -/

/-- Orientation-preserving Poincaré isometry (`unitDiscStandardAutomorphismIsometryEquiv u c`). -/
def IsHolomorphicAuto (h : PoincareDisc ≃ᵢ PoincareDisc) : Prop :=
  ∃ (u : Circle) (c : Complex.UnitDisc), h = unitDiscStandardAutomorphismIsometryEquiv u c

/-- Scalar Möbius formula `z ↦ u * (z - c) / (1 - conj c * z)` on `ℂ`. -/
noncomputable def moebiusFormula (u : Circle) (c : Complex.UnitDisc) (z : ℂ) : ℂ :=
  (u : ℂ) * ((z - (c : ℂ)) / (1 - starRingEnd ℂ (c : ℂ) * z))

lemma moebiusFormula_def (u : Circle) (c : Complex.UnitDisc) (z : ℂ) :
    moebiusFormula u c z = (u : ℂ) * ((z - (c : ℂ)) / (1 - starRingEnd ℂ (c : ℂ) * z)) := by rfl

lemma isHolomorphicAuto_def (h : PoincareDisc ≃ᵢ PoincareDisc) : IsHolomorphicAuto h ↔
    ∃ (u : Circle) (c : Complex.UnitDisc), h = unitDiscStandardAutomorphismIsometryEquiv u c :=
  by rfl

lemma unitDiscStandardAutomorphismIsometryEquiv_apply_origin
    (u : Circle) (c : Complex.UnitDisc) : unitDiscStandardAutomorphismIsometryEquiv u c origin =
      Complex.UnitDisc.toPoincare (u • (-c)) := by simp [origin]

lemma unitDiscStandardAutomorphismIsometryEquiv_symm_origin
    (u : Circle) (c : Complex.UnitDisc) :
    (unitDiscStandardAutomorphismIsometryEquiv u c).symm origin =
      Complex.UnitDisc.toPoincare c := by simp [origin]

/-- The parameters `(u, c)` of a standard disc automorphism are uniquely determined. -/
theorem unitDiscStandardAutomorphismIsometryEquiv_injective {u₁ u₂ : Circle}
    {c₁ c₂ : Complex.UnitDisc} (h : unitDiscStandardAutomorphismIsometryEquiv u₁ c₁ =
      unitDiscStandardAutomorphismIsometryEquiv u₂ c₂) : u₁ = u₂ ∧ c₁ = c₂ := by
  have hc : c₁ = c₂ := by
    simpa using congrArg (fun e : PoincareDisc ≃ᵢ PoincareDisc ↦ (e.symm origin).toUnitDisc) h
  subst hc; refine ⟨Subtype.ext ?_, rfl⟩
  by_cases hc0 : c₁ = 0
  · subst hc0; let w : Complex.UnitDisc := Complex.UnitDisc.mk (1 / 2 : ℂ) (by norm_num)
    exact mul_right_cancel₀ (show (w : ℂ) ≠ 0 by simp [w]) <| by
      simpa [unitDiscStandardAutomorphismEquiv_zero, MulAction.toPerm_apply,
        Complex.UnitDisc.coe_circle_smul] using congrArg (fun e : PoincareDisc ≃ᵢ PoincareDisc ↦
          ((e (Complex.UnitDisc.toPoincare w)).toUnitDisc : ℂ)) h
  · exact mul_right_cancel₀ (neg_ne_zero.mpr fun h0 ↦ hc0 (Complex.UnitDisc.coe_injective h0)) <| by
      simpa [Complex.UnitDisc.coe_circle_smul, Complex.UnitDisc.coe_neg] using
        congrArg (fun e : PoincareDisc ≃ᵢ PoincareDisc ↦ ((e origin).toUnitDisc : ℂ)) h

lemma IsHolomorphicAuto.one : IsHolomorphicAuto (1 : PoincareDisc ≃ᵢ PoincareDisc) :=
  ⟨1, 0, by ext z; simp⟩

private lemma mapsTo_ball_moebiusFormula (u : Circle) (c : Complex.UnitDisc) :
    MapsTo (moebiusFormula u c) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
  simpa [moebiusFormula_def, mem_ball_zero_iff, norm_mul, Circle.norm_coe] using
    mapsTo_ball_unitDiscMoebiusFormula c hz

private lemma isHolomorphicAuto_of_formula {h : PoincareDisc ≃ᵢ PoincareDisc} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hm : MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (ha : ∀ z : PoincareDisc, ((h z).toUnitDisc : ℂ) = f (z.toUnitDisc : ℂ)) :
    IsHolomorphicAuto h := by
  have hd : hyperbolicDist (f 0) (f (1 / 2 : ℂ)) = hyperbolicDist 0 (1 / 2 : ℂ) := by
    have h0 := h.dist_eq origin (Complex.UnitDisc.toPoincare (Complex.UnitDisc.mk (1 / 2)
      (by norm_num)))
    simp only [dist_eq, ha] at h0; simpa using h0
  obtain ⟨u, a, hfa⟩ :=
    exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv_of_hyperbolicDist_map_eq
      hf hm (mem_ball_self one_pos) (by simp; norm_num) (by norm_num) hd
  exact ⟨u, a, by ext z; exact toUnitDisc.injective (Complex.UnitDisc.coe_injective
    (by simpa [ha] using hfa z.toUnitDisc))⟩

lemma IsHolomorphicAuto.symm {h : PoincareDisc ≃ᵢ PoincareDisc} (hh : IsHolomorphicAuto h) :
    IsHolomorphicAuto h.symm := by
  obtain ⟨u, c, rfl⟩ := hh
  have hr : MapsTo (fun z : ℂ ↦ ((u⁻¹ : Circle) : ℂ) * z) (ball 0 1) (ball 0 1) :=
    fun z hz ↦ by simpa [mem_ball_zero_iff, norm_mul, Circle.norm_coe] using hz
  exact isHolomorphicAuto_of_formula ((differentiableOn_unitDiscMoebiusFormula (-c)).comp
    ((differentiableOn_const ((u⁻¹ : Circle) : ℂ)).mul differentiableOn_id) hr)
    ((mapsTo_ball_unitDiscMoebiusFormula (-c)).comp hr)
    fun z ↦ by simp [unitDiscMoebiusEquiv_apply, Complex.UnitDisc.coe_circle_smul]

lemma IsHolomorphicAuto.mul {h₁ h₂ : PoincareDisc ≃ᵢ PoincareDisc}
    (hh₁ : IsHolomorphicAuto h₁) (hh₂ : IsHolomorphicAuto h₂) : IsHolomorphicAuto (h₁ * h₂) := by
  obtain ⟨u₁, c₁, rfl⟩ := hh₁; obtain ⟨u₂, c₂, rfl⟩ := hh₂
  exact isHolomorphicAuto_of_formula
    ((differentiableOn_unitDiscStandardAutomorphismFormula u₁ c₁).comp
      (differentiableOn_unitDiscStandardAutomorphismFormula u₂ c₂)
      (mapsTo_ball_moebiusFormula u₂ c₂))
    ((mapsTo_ball_moebiusFormula u₁ c₁).comp (mapsTo_ball_moebiusFormula u₂ c₂))
    fun z ↦ by simp [IsometryEquiv.mul_apply]

/-- Continuous Möbius extension of an orientation-preserving Poincaré isometry `h` to `ℂ`;
totalized to `0` when `¬ IsHolomorphicAuto h`. -/
noncomputable def moebiusExtend (h : PoincareDisc ≃ᵢ PoincareDisc) (z : ℂ) : ℂ :=
  @dite _ (IsHolomorphicAuto h) (Classical.propDecidable _)
    (fun hh ↦ moebiusFormula hh.choose hh.choose_spec.choose z) (fun _ ↦ 0)

@[simp] lemma moebiusExtend_unitDiscStandardAutomorphismIsometryEquiv
    (u : Circle) (c : Complex.UnitDisc) (z : ℂ) :
    moebiusExtend (unitDiscStandardAutomorphismIsometryEquiv u c) z = moebiusFormula u c z := by
  have hh : IsHolomorphicAuto (unitDiscStandardAutomorphismIsometryEquiv u c) := ⟨u, c, rfl⟩
  rw [show moebiusExtend (unitDiscStandardAutomorphismIsometryEquiv u c) z =
    moebiusFormula hh.choose hh.choose_spec.choose z by simp [moebiusExtend, hh]]
  obtain ⟨hu, hc⟩ := unitDiscStandardAutomorphismIsometryEquiv_injective hh.choose_spec.choose_spec
  exact congrArg₂ (fun u' c' ↦ moebiusFormula u' c' z) hu.symm hc.symm

@[simp] lemma moebiusExtend_one (z : ℂ) :
    moebiusExtend (1 : PoincareDisc ≃ᵢ PoincareDisc) z = z := by
  rw [show (1 : PoincareDisc ≃ᵢ PoincareDisc) = unitDiscStandardAutomorphismIsometryEquiv 1 0 by
    ext w; simp, moebiusExtend_unitDiscStandardAutomorphismIsometryEquiv]; simp [moebiusFormula]

section MobiusExtend
variable {h h₁ h₂ : PoincareDisc ≃ᵢ PoincareDisc}
lemma moebiusExtend_apply_unitDisc (hh : IsHolomorphicAuto h) (z : PoincareDisc) :
    moebiusExtend h (z.toUnitDisc : ℂ) = ((h z).toUnitDisc : ℂ) := by
  obtain ⟨u, c, rfl⟩ := hh
  rw [moebiusExtend_unitDiscStandardAutomorphismIsometryEquiv, moebiusFormula_def]; simp

lemma continuousOn_moebiusExtend (hh : IsHolomorphicAuto h) :
    ContinuousOn (moebiusExtend h) (closedBall (0 : ℂ) 1) := by
  obtain ⟨u, c, rfl⟩ := hh
  rw [show moebiusExtend (unitDiscStandardAutomorphismIsometryEquiv u c) = moebiusFormula u c from
    funext (moebiusExtend_unitDiscStandardAutomorphismIsometryEquiv u c)]
  exact continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).div
    (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) fun z hz ↦
      one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_closedBall_zero_iff.mp hz) c.norm_lt_one)

lemma mapsTo_closedBall_moebiusExtend (hh : IsHolomorphicAuto h) :
    MapsTo (moebiusExtend h) (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
  obtain ⟨u, c, rfl⟩ := hh; intro z hz; rw [mem_closedBall_zero_iff] at hz ⊢
  have hd := norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz c.norm_lt_one
  have hf := norm_sq_one_sub_conj_mul_sub_norm_sq_sub z (c : ℂ)
  have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg z) hz)
  rw [moebiusExtend_unitDiscStandardAutomorphismIsometryEquiv, moebiusFormula_def, norm_mul,
    Circle.norm_coe, one_mul, norm_div, div_le_one hd]
  exact (sq_le_sq₀ (norm_nonneg _) hd.le).mp
    (by nlinarith [(one_sub_sq_norm_pos_of_norm_lt_one c.norm_lt_one).le])

lemma mapsTo_sphere_moebiusExtend (hh : IsHolomorphicAuto h) :
    MapsTo (moebiusExtend h) (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) := by
  obtain ⟨u, c, rfl⟩ := hh; intro z hz; rw [mem_sphere_zero_iff_norm] at hz ⊢
  have hd := norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz.le c.norm_lt_one
  have hf := norm_sq_one_sub_conj_mul_sub_norm_sq_sub z (c : ℂ); rw [hz] at hf
  rw [moebiusExtend_unitDiscStandardAutomorphismIsometryEquiv, moebiusFormula_def, norm_mul,
    Circle.norm_coe, one_mul, norm_div, div_eq_one_iff_eq hd.ne']
  exact (sq_eq_sq₀ (norm_nonneg _) hd.le).mp (by linarith)

/-- Multiplicativity of `moebiusExtend` on `closedBall (0 : ℂ) 1` by density of `ball 0 1`. -/
theorem moebiusExtend_mul (hh₁ : IsHolomorphicAuto h₁) (hh₂ : IsHolomorphicAuto h₂)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    moebiusExtend (h₁ * h₂) z = moebiusExtend h₁ (moebiusExtend h₂ z) := by
  have hcl := IsClosed.isClosed_eq isClosed_closedBall (continuousOn_moebiusExtend (hh₁.mul hh₂))
    ((continuousOn_moebiusExtend hh₁).comp (continuousOn_moebiusExtend hh₂)
      (mapsTo_closedBall_moebiusExtend hh₂))
  have hsub : ball (0 : ℂ) 1 ⊆ {w ∈ closedBall (0 : ℂ) 1 |
      moebiusExtend (h₁ * h₂) w = moebiusExtend h₁ (moebiusExtend h₂ w)} := fun w hw ↦
    ⟨ball_subset_closedBall hw, by
      let wp := Complex.UnitDisc.toPoincare (Complex.UnitDisc.mk w (mem_ball_zero_iff.mp hw))
      rw [show w = (wp.toUnitDisc : ℂ) from rfl, moebiusExtend_apply_unitDisc (hh₁.mul hh₂),
        moebiusExtend_apply_unitDisc hh₂, moebiusExtend_apply_unitDisc hh₁]; rfl⟩
  exact (closure_minimal hsub hcl ((closure_ball (0 : ℂ) one_ne_zero).symm ▸ hz)).2

/-- Isometric-circle reciprocity:
`‖1 - conj (h 0) * moebiusExtend h z‖ * ‖1 - conj (h⁻¹ 0) * z‖ = 1 - ‖h⁻¹ 0‖²`. -/
theorem norm_one_sub_conj_moebiusExtend_mul (hh : IsHolomorphicAuto h)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖(1 : ℂ) - starRingEnd ℂ ((h origin).toUnitDisc : ℂ) * moebiusExtend h z‖ *
      ‖(1 : ℂ) - starRingEnd ℂ ((h.symm origin).toUnitDisc : ℂ) * z‖ =
      1 - ‖((h.symm origin).toUnitDisc : ℂ)‖ ^ 2 := by
  obtain ⟨u, c, rfl⟩ := hh
  have hd := one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (mem_closedBall_zero_iff.mp hz) c.norm_lt_one
  have hu : starRingEnd ℂ (u : ℂ) * (u : ℂ) = 1 := by rw [conj_mul', Circle.norm_coe]; norm_num
  simp only [unitDiscStandardAutomorphismIsometryEquiv_apply_origin,
    unitDiscStandardAutomorphismIsometryEquiv_symm_origin, toUnitDisc_toPoincare,
    moebiusExtend_unitDiscStandardAutomorphismIsometryEquiv, moebiusFormula_def,
    Complex.UnitDisc.coe_circle_smul, Complex.UnitDisc.coe_neg]
  rw [show (1 : ℂ) - starRingEnd ℂ ((u : ℂ) * -(c : ℂ)) *
      ((u : ℂ) * ((z - (c : ℂ)) / (1 - starRingEnd ℂ (c : ℂ) * z))) =
      ((1 - ‖(c : ℂ)‖ ^ 2 : ℝ) : ℂ) / (1 - starRingEnd ℂ (c : ℂ) * z) by
        have hc : starRingEnd ℂ (c : ℂ) * (c : ℂ) = (‖(c : ℂ)‖ : ℂ) ^ 2 := conj_mul' _
        rw [map_mul, map_neg]; field_simp [hd]; push_cast
        linear_combination (starRingEnd ℂ (c : ℂ) * (z - (c : ℂ))) * hu - hc,
    norm_div, norm_real, Real.norm_of_nonneg (one_sub_sq_norm_pos_of_norm_lt_one c.norm_lt_one).le,
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd)]

/-- Closed-disc ping-pong: `moebiusExtend h` maps `closedBall 0 1 \ ball (fordCenter h⁻¹) R` into
`fordClosedDisk h ∩ closedBall 0 1`. -/
theorem moebiusExtend_mem_fordClosedDisk (hh : IsHolomorphicAuto h) (h0 : h origin ≠ origin)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hout : z ∉ ball (fordCenter h.symm) (fordRadius h.symm)) :
    moebiusExtend h z ∈ fordClosedDisk h ∩ closedBall (0 : ℂ) 1 := by
  refine ⟨?_, mapsTo_closedBall_moebiusExtend hh hz⟩
  rw [mem_fordBall_iff_norm_one_sub ((symm_origin_ne_iff h).mpr h0), not_lt] at hout
  have hne : ‖((h origin).toUnitDisc : ℂ)‖ = ‖((h.symm origin).toUnitDisc : ℂ)‖ := by
    obtain ⟨u, c, rfl⟩ := hh; simp [Complex.UnitDisc.coe_circle_smul, Circle.norm_coe]
  have hd := one_sub_sq_norm_pos_of_norm_lt_one (h.symm origin).toUnitDisc.norm_lt_one
  have hs := Real.sqrt_pos.mpr hd
  rw [mem_fordClosedDisk_iff_norm_one_sub h0, hne,
    eq_div_of_mul_eq (lt_of_lt_of_le hs hout).ne' (norm_one_sub_conj_moebiusExtend_mul hh hz)]
  exact (div_le_div_of_nonneg_left hd.le hs hout).trans_eq
    ((div_eq_iff hs.ne').mpr (Real.mul_self_sqrt hd.le).symm)

/-- Exact Euclidean difference formula for `moebiusExtend h` on `closedBall (0 : ℂ) 1`. -/
theorem norm_moebiusExtend_sub_eq (hh : IsHolomorphicAuto h) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ closedBall (0 : ℂ) 1) (hz₂ : z₂ ∈ closedBall (0 : ℂ) 1) :
    ‖moebiusExtend h z₁ - moebiusExtend h z₂‖ =
      (1 - ‖((h.symm origin).toUnitDisc : ℂ)‖ ^ 2) /
        (‖(1 : ℂ) - starRingEnd ℂ ((h.symm origin).toUnitDisc : ℂ) * z₁‖ *
          ‖(1 : ℂ) - starRingEnd ℂ ((h.symm origin).toUnitDisc : ℂ) * z₂‖) * ‖z₁ - z₂‖ := by
  obtain ⟨u, c, rfl⟩ := hh
  rw [unitDiscStandardAutomorphismIsometryEquiv_symm_origin, toUnitDisc_toPoincare,
    moebiusExtend_unitDiscStandardAutomorphismIsometryEquiv,
    moebiusExtend_unitDiscStandardAutomorphismIsometryEquiv, moebiusFormula_def, moebiusFormula_def,
    ← mul_sub, unitDiscMoebiusFormula_sub_unitDiscMoebiusFormula (c : ℂ)
      (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_closedBall_zero_iff.mp hz₁) c.norm_lt_one)
      (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_closedBall_zero_iff.mp hz₂) c.norm_lt_one),
    norm_mul, Circle.norm_coe, one_mul, norm_div, norm_mul, norm_mul,
    norm_one_sub_conj_mul_self_of_norm_le_one c.norm_lt_one.le]; ring

/-- Explicit strict Euclidean contraction away from the isometric circle of `h⁻¹`. -/
theorem moebiusExtend_contraction_of_dist_ge (hh : IsHolomorphicAuto h) (h0 : h origin ≠ origin)
    {δ : ℝ} (hδ : 0 < δ) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ closedBall (0 : ℂ) 1)
    (hz₂ : z₂ ∈ closedBall (0 : ℂ) 1) (hd₁ : fordRadius h.symm + δ ≤ dist z₁ (fordCenter h.symm))
    (hd₂ : fordRadius h.symm + δ ≤ dist z₂ (fordCenter h.symm)) :
    let c : ℂ := ((h.symm origin).toUnitDisc : ℂ)
    ‖moebiusExtend h z₁ - moebiusExtend h z₂‖ ≤
      ((1 - ‖c‖ ^ 2) / (Real.sqrt (1 - ‖c‖ ^ 2) + ‖c‖ * δ) ^ 2) * ‖z₁ - z₂‖ ∧
      (1 - ‖c‖ ^ 2) / (Real.sqrt (1 - ‖c‖ ^ 2) + ‖c‖ * δ) ^ 2 < 1 := by
  set c : ℂ := ((h.symm origin).toUnitDisc : ℂ); have hs0 := (symm_origin_ne_iff h).mpr h0
  have hc := norm_pos_iff.mpr ((origin_ne_iff_coe_ne_zero h.symm).mp hs0)
  have hd := one_sub_sq_norm_pos_of_norm_lt_one (h.symm origin).toUnitDisc.norm_lt_one
  have hm : 0 < Real.sqrt (1 - ‖c‖ ^ 2) + ‖c‖ * δ := by positivity
  have hb : ∀ z : ℂ, fordRadius h.symm + δ ≤ dist z (fordCenter h.symm) →
      Real.sqrt (1 - ‖c‖ ^ 2) + ‖c‖ * δ ≤ ‖(1 : ℂ) - starRingEnd ℂ c * z‖ := fun z hdz ↦ by
    rw [norm_one_sub_conj_eq_mul_dist_fordCenter hs0]
    nlinarith [mul_le_mul_of_nonneg_left hdz hc.le,
      show ‖c‖ * fordRadius h.symm = Real.sqrt (1 - ‖c‖ ^ 2) by
        rw [fordRadius_def, mul_div_cancel₀ _ hc.ne']]
  refine ⟨?_, (div_lt_one (sq_pos_of_pos hm)).mpr <| (Real.sq_sqrt hd.le).symm.trans_lt <|
      (sq_lt_sq₀ (Real.sqrt_nonneg _) hm.le).mpr (by linarith [mul_pos hc hδ])⟩
  rw [norm_moebiusExtend_sub_eq hh hz₁ hz₂]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hd.le (sq_pos_of_pos hm) ?_)
    (norm_nonneg _)
  rw [sq]; exact mul_le_mul (hb z₁ hd₁) (hb z₂ hd₂) hm.le (hm.le.trans (hb z₁ hd₁))
end MobiusExtend

/-! ### Section 4: Rank-2 Schottky pairs, fundamental domains, and dynamics -/

/-- Signed generators: `(0, true) ↦ a`, `(0, false) ↦ a⁻¹`, `(1, true) ↦ b`, `(1, false) ↦ b⁻¹`. -/
noncomputable def genEquiv (a b : PoincareDisc ≃ᵢ PoincareDisc) :
    Fin 2 × Bool → (PoincareDisc ≃ᵢ PoincareDisc)
  | (0, true) => a | (0, false) => a.symm | (1, true) => b | (1, false) => b.symm

/-- Free-group homomorphism `FreeGroup (Fin 2) →* (PoincareDisc ≃ᵢ PoincareDisc)` from `(a, b)`. -/
noncomputable def schottkyHom (a b : PoincareDisc ≃ᵢ PoincareDisc) :
    FreeGroup (Fin 2) →* (PoincareDisc ≃ᵢ PoincareDisc) := FreeGroup.lift ![a, b]

/-- A pair `(a, b)` of orientation-preserving Poincaré isometries is a **rank-2 Schottky pair**
when neither fixes `origin` and the four closed Ford disks inside `closedBall 0 1` are disjoint. -/
def IsSchottkyPair (a b : PoincareDisc ≃ᵢ PoincareDisc) : Prop :=
  IsHolomorphicAuto a ∧ IsHolomorphicAuto b ∧ a origin ≠ origin ∧ b origin ≠ origin ∧
    ∀ e₁ e₂ : Fin 2 × Bool, e₁ ≠ e₂ →
      Disjoint (fordClosedDisk (genEquiv a b e₁) ∩ closedBall (0 : ℂ) 1)
        (fordClosedDisk (genEquiv a b e₂) ∩ closedBall (0 : ℂ) 1)

/-- Closed fundamental domain `𝒫 = ⋂ e, (D°(e))ᶜ`. -/
noncomputable def fundamentalDomain (a b : PoincareDisc ≃ᵢ PoincareDisc) : Set PoincareDisc :=
  ⋂ e : Fin 2 × Bool, (openBisectorHalfSpace (genEquiv a b e))ᶜ

/-- Open fundamental domain `𝒫° = ⋂ e, (D(e))ᶜ`. -/
noncomputable def openFundamentalDomain (a b : PoincareDisc ≃ᵢ PoincareDisc) : Set PoincareDisc :=
  ⋂ e : Fin 2 × Bool, (bisectorHalfSpace (genEquiv a b e))ᶜ

section BasicPair
variable (a b : PoincareDisc ≃ᵢ PoincareDisc)
@[simp] lemma genEquiv_zero_true : genEquiv a b (0, true) = a := by rfl

@[simp] lemma genEquiv_zero_false : genEquiv a b (0, false) = a.symm := by rfl

@[simp] lemma genEquiv_one_true : genEquiv a b (1, true) = b := by rfl

@[simp] lemma genEquiv_one_false : genEquiv a b (1, false) = b.symm := by rfl

@[simp] lemma genEquiv_bar (e : Fin 2 × Bool) :
    genEquiv a b (bar e) = (genEquiv a b e).symm := by
  rcases e with ⟨i, s⟩; rw [bar_mk]; fin_cases i <;> cases s <;> rfl

lemma schottkyHom_def : schottkyHom a b = FreeGroup.lift ![a, b] := by rfl

@[simp] lemma schottkyHom_mk_singleton (e : Fin 2 × Bool) :
    schottkyHom a b (FreeGroup.mk [e]) = genEquiv a b e := by
  rcases e with ⟨i, s⟩; fin_cases i <;> cases s <;> rfl

lemma schottkyHom_mk_cons (e : Fin 2 × Bool) (w : List (Fin 2 × Bool)) :
    schottkyHom a b (FreeGroup.mk (e :: w)) =
      genEquiv a b e * schottkyHom a b (FreeGroup.mk w) := by
  rw [show FreeGroup.mk (e :: w) = FreeGroup.mk [e] * FreeGroup.mk w by
    rw [FreeGroup.mul_mk]; rfl, map_mul, schottkyHom_mk_singleton]

lemma isSchottkyPair_def : IsSchottkyPair a b ↔ IsHolomorphicAuto a ∧ IsHolomorphicAuto b ∧
    a origin ≠ origin ∧ b origin ≠ origin ∧ ∀ e₁ e₂ : Fin 2 × Bool, e₁ ≠ e₂ →
      Disjoint (fordClosedDisk (genEquiv a b e₁) ∩ closedBall (0 : ℂ) 1)
        (fordClosedDisk (genEquiv a b e₂) ∩ closedBall (0 : ℂ) 1) := by rfl

lemma fundamentalDomain_def :
    fundamentalDomain a b = ⋂ e : Fin 2 × Bool, (openBisectorHalfSpace (genEquiv a b e))ᶜ := by rfl

lemma openFundamentalDomain_def :
    openFundamentalDomain a b = ⋂ e : Fin 2 × Bool, (bisectorHalfSpace (genEquiv a b e))ᶜ := by rfl

@[simp] lemma mem_fundamentalDomain_iff {a b : PoincareDisc ≃ᵢ PoincareDisc} {z : PoincareDisc} :
    z ∈ fundamentalDomain a b ↔ ∀ e : Fin 2 × Bool, z ∉ openBisectorHalfSpace (genEquiv a b e) := by
  simp [fundamentalDomain]

@[simp] lemma mem_openFundamentalDomain_iff {a b : PoincareDisc ≃ᵢ PoincareDisc}
    {z : PoincareDisc} : z ∈ openFundamentalDomain a b ↔
      ∀ e : Fin 2 × Bool, z ∉ bisectorHalfSpace (genEquiv a b e) := by simp [openFundamentalDomain]

lemma openFundamentalDomain_subset_fundamentalDomain :
    openFundamentalDomain a b ⊆ fundamentalDomain a b := fun _ hz ↦
  mem_fundamentalDomain_iff.mpr fun e he ↦
    mem_openFundamentalDomain_iff.mp hz e (openBisectorHalfSpace_subset_bisectorHalfSpace _ he)

lemma origin_mem_fundamentalDomain : origin ∈ fundamentalDomain a b :=
  mem_fundamentalDomain_iff.mpr fun e ↦ origin_not_mem_openBisectorHalfSpace (genEquiv a b e)
end BasicPair

section SchottkyPair
variable {a b : PoincareDisc ≃ᵢ PoincareDisc}
lemma IsSchottkyPair.isHolomorphicAuto_genEquiv (h : IsSchottkyPair a b) (e : Fin 2 × Bool) :
    IsHolomorphicAuto (genEquiv a b e) := by
  rcases e with ⟨i, s⟩; fin_cases i <;> cases s; exacts [h.1.symm, h.1, h.2.1.symm, h.2.1]

lemma IsSchottkyPair.isHolomorphicAuto_schottkyHom (h : IsSchottkyPair a b)
    (g : FreeGroup (Fin 2)) : IsHolomorphicAuto (schottkyHom a b g) := by
  induction g using FreeGroup.induction_on with
  | one => simpa using IsHolomorphicAuto.one
  | of i => fin_cases i; exacts [h.1, h.2.1]
  | inv_of i => fin_cases i; exacts [h.1.symm, h.2.1.symm]
  | mul _ _ hx hy => rw [map_mul]; exact hx.mul hy

lemma IsSchottkyPair.genEquiv_origin_ne (h : IsSchottkyPair a b) (e : Fin 2 × Bool) :
    genEquiv a b e origin ≠ origin := by
  rcases e with ⟨i, s⟩; fin_cases i <;> cases s
  exacts [(symm_origin_ne_iff a).mpr h.2.2.1, h.2.2.1,
    (symm_origin_ne_iff b).mpr h.2.2.2.1, h.2.2.2.1]

lemma IsSchottkyPair.disjoint_fordClosedDisk (h : IsSchottkyPair a b)
    {e₁ e₂ : Fin 2 × Bool} (hne : e₁ ≠ e₂) :
    Disjoint (fordClosedDisk (genEquiv a b e₁) ∩ closedBall (0 : ℂ) 1)
      (fordClosedDisk (genEquiv a b e₂) ∩ closedBall (0 : ℂ) 1) := h.2.2.2.2 e₁ e₂ hne

lemma IsSchottkyPair.disjoint_bisectorHalfSpace (h : IsSchottkyPair a b)
    {e₁ e₂ : Fin 2 × Bool} (hne : e₁ ≠ e₂) :
    Disjoint (bisectorHalfSpace (genEquiv a b e₁)) (bisectorHalfSpace (genEquiv a b e₂)) :=
  disjoint_left.mpr fun z hz₁ hz₂ ↦ disjoint_left.mp (h.disjoint_fordClosedDisk hne)
    ⟨(mem_bisectorHalfSpace_iff_mem_fordClosedDisk (h.genEquiv_origin_ne e₁) z).mp hz₁,
      mem_closedBall_zero_iff.mpr z.toUnitDisc.norm_lt_one.le⟩
    ⟨(mem_bisectorHalfSpace_iff_mem_fordClosedDisk (h.genEquiv_origin_ne e₂) z).mp hz₂,
      mem_closedBall_zero_iff.mpr z.toUnitDisc.norm_lt_one.le⟩

lemma IsSchottkyPair.disjoint_openBisectorHalfSpace (h : IsSchottkyPair a b)
    {e₁ e₂ : Fin 2 × Bool} (hne : e₁ ≠ e₂) :
    Disjoint (openBisectorHalfSpace (genEquiv a b e₁))
      (openBisectorHalfSpace (genEquiv a b e₂)) :=
  (h.disjoint_bisectorHalfSpace hne).mono (openBisectorHalfSpace_subset_bisectorHalfSpace _)
    (openBisectorHalfSpace_subset_bisectorHalfSpace _)

lemma IsSchottkyPair.origin_mem_openFundamentalDomain (h : IsSchottkyPair a b) :
    origin ∈ openFundamentalDomain a b :=
  mem_openFundamentalDomain_iff.mpr fun e ↦
    origin_not_mem_bisectorHalfSpace (h.genEquiv_origin_ne e)

private lemma not_mem_bar_ball (h : IsSchottkyPair a b) {e e' : Fin 2 × Bool}
    (hne : e' ≠ bar e) {z : ℂ}
    (hz : z ∈ fordClosedDisk (genEquiv a b e') ∩ closedBall (0 : ℂ) 1) :
    z ∉ ball (fordCenter (genEquiv a b e).symm) (fordRadius (genEquiv a b e).symm) :=
  fun hb ↦ disjoint_left.mp (h.disjoint_fordClosedDisk hne) hz
    ⟨by rw [genEquiv_bar]; exact ball_subset_closedBall hb, hz.2⟩

/-- Uniform strict Euclidean contraction factor `q ∈ [0, 1)` on complementary closed Ford disks. -/
theorem IsSchottkyPair.exists_contraction_factor (h : IsSchottkyPair a b) :
    ∃ q ∈ Ico (0 : ℝ) 1, ∀ (e e' : Fin 2 × Bool), e' ≠ bar e →
      ∀ z₁ ∈ fordClosedDisk (genEquiv a b e') ∩ closedBall (0 : ℂ) 1,
      ∀ z₂ ∈ fordClosedDisk (genEquiv a b e') ∩ closedBall (0 : ℂ) 1,
        ‖moebiusExtend (genEquiv a b e) z₁ - moebiusExtend (genEquiv a b e) z₂‖ ≤
          q * ‖z₁ - z₂‖ := by
  classical
  have hpair : ∀ (e e' : Fin 2 × Bool), e' ≠ bar e → ∃ q ∈ Ico (0 : ℝ) 1,
      ∀ z₁ ∈ fordClosedDisk (genEquiv a b e') ∩ closedBall (0 : ℂ) 1,
      ∀ z₂ ∈ fordClosedDisk (genEquiv a b e') ∩ closedBall (0 : ℂ) 1,
        ‖moebiusExtend (genEquiv a b e) z₁ - moebiusExtend (genEquiv a b e) z₂‖ ≤
          q * ‖z₁ - z₂‖ := fun e e' hne ↦ by
    obtain ⟨ζ, ⟨hζd, hζs⟩, _⟩ := exists_mem_fordClosedDisk_inter_sphere (h.genEquiv_origin_ne e')
    obtain ⟨z₀, hz₀, hmin⟩ := ((isCompact_closedBall _ _).inter_right isClosed_closedBall)
      |>.exists_isMinOn ⟨ζ, hζd, sphere_subset_closedBall hζs⟩
        (continuous_id.dist continuous_const).continuousOn
    set δ := dist z₀ (fordCenter (genEquiv a b e).symm) - fordRadius (genEquiv a b e).symm
    have hδ : 0 < δ := sub_pos.mpr <| not_le.mp fun hle ↦ disjoint_left.mp
      (h.disjoint_fordClosedDisk hne) hz₀ ⟨by rw [genEquiv_bar, mem_fordClosedDisk]; exact hle,
        hz₀.2⟩
    refine ⟨_, ⟨div_nonneg (one_sub_sq_norm_pos_of_norm_lt_one
        ((genEquiv a b e).symm origin).toUnitDisc.norm_lt_one).le (sq_nonneg _),
      (moebiusExtend_contraction_of_dist_ge (h.isHolomorphicAuto_genEquiv e)
        (h.genEquiv_origin_ne e) hδ hz₀.2 hz₀.2 (by dsimp [δ]; linarith)
        (by dsimp [δ]; linarith)).2⟩,
      fun z₁ hz₁ z₂ hz₂ ↦ (moebiusExtend_contraction_of_dist_ge (h.isHolomorphicAuto_genEquiv e)
        (h.genEquiv_origin_ne e) hδ hz₁.2 hz₂.2 (by have := hmin hz₁; dsimp [δ] at *; linarith)
        (by have := hmin hz₂; dsimp [δ] at *; linarith)).1⟩
  let qP : (Fin 2 × Bool) × (Fin 2 × Bool) → ℝ := fun p ↦
    if hp : p.2 ≠ bar p.1 then (hpair p.1 p.2 hp).choose else 0
  refine ⟨Finset.univ.sup' Finset.univ_nonempty qP, ⟨?_, ?_⟩, fun e e' hne z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  · have hn : ((0 : Fin 2), true) ≠ bar ((0 : Fin 2), true) := by decide
    exact (hpair _ _ hn).choose_spec.1.1.trans <|
      (show qP ((0, true), (0, true)) = (hpair _ _ hn).choose by simp [qP]) ▸
        Finset.le_sup' qP (Finset.mem_univ _)
  · rw [Finset.sup'_lt_iff]; intro p _
    by_cases hp : p.2 ≠ bar p.1
    · rw [show qP p = (hpair p.1 p.2 hp).choose by simp [qP, hp]]
      exact (hpair p.1 p.2 hp).choose_spec.1.2
    · rw [show qP p = 0 by simp [qP, hp]]; exact zero_lt_one
  · have hle := Finset.le_sup' qP (Finset.mem_univ (e, e'))
    rw [show qP (e, e') = (hpair e e' hne).choose by simp [qP, hne]] at hle
    exact ((hpair e e' hne).choose_spec.2 z₁ hz₁ z₂ hz₂).trans
      (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

private lemma pow_maps_openBisectorHalfSpace (h : IsSchottkyPair a b) (e : Fin 2 × Bool)
    {z : PoincareDisc} (hz : z ∉ bisectorHalfSpace (genEquiv a b (bar e))) :
    ∀ k : ℕ, ((genEquiv a b e) ^ (k + 1)) z ∈ openBisectorHalfSpace (genEquiv a b e)
  | 0 => by
      rw [Nat.zero_add, pow_one]; exact mapsTo_openBisectorHalfSpace (genEquiv_bar a b e ▸ hz)
  | k + 1 => by
      rw [pow_succ']; change (genEquiv a b e) (((genEquiv a b e) ^ (k + 1)) z) ∈ _
      exact mapsTo_openBisectorHalfSpace (genEquiv_bar a b e ▸
        disjoint_left.mp (h.disjoint_bisectorHalfSpace (bar_ne_self e).symm)
          (openBisectorHalfSpace_subset_bisectorHalfSpace _
            (pow_maps_openBisectorHalfSpace h e hz k)))

/-- The Schottky homomorphism `schottkyHom a b` is injective via TauCeti's ping-pong lemma
`FreeGroup.injective_lift_of_ping_pong_pair`. -/
theorem IsSchottkyPair.schottkyHom_injective (h : IsSchottkyPair a b) :
    Function.Injective (schottkyHom a b) := by
  let φ : (PoincareDisc ≃ᵢ PoincareDisc) →* Equiv.Perm PoincareDisc :=
    ⟨⟨fun e ↦ e.toEquiv, rfl⟩, fun _ _ ↦ rfl⟩
  suffices hcomp : Function.Injective (FreeGroup.lift ![φ a, φ b]) by
    have heq : FreeGroup.lift ![φ a, φ b] = φ.comp (schottkyHom a b) := by
      ext i; fin_cases i <;> simp [schottkyHom]
    rw [heq, MonoidHom.coe_comp] at hcomp; exact Function.Injective.of_comp hcomp
  let U : Fin 2 → Set PoincareDisc := fun i ↦
    openBisectorHalfSpace (genEquiv a b (i, true)) ∪ openBisectorHalfSpace (genEquiv a b (i, false))
  have hXY : Disjoint (U 0) (U 1) := by
    simp only [U, disjoint_union_left, disjoint_union_right]
    exact ⟨⟨h.disjoint_openBisectorHalfSpace (by decide),
            h.disjoint_openBisectorHalfSpace (by decide)⟩,
           ⟨h.disjoint_openBisectorHalfSpace (by decide),
            h.disjoint_openBisectorHalfSpace (by decide)⟩⟩
  have hbranch : ∀ (i j : Fin 2), i ≠ j → ∀ (n : ℤ), n ≠ 0 →
      (φ (genEquiv a b (i, true))) ^ n • U j ⊆ U i := by
    intro i j hij n hn; rintro _ ⟨z, hz, rfl⟩
    have hnot : ∀ s : Bool, z ∉ bisectorHalfSpace (genEquiv a b (i, s)) := fun s ↦
      hz.elim (fun h1 ↦ disjoint_right.mp (h.disjoint_bisectorHalfSpace (hij ∘ congrArg Prod.fst))
          (openBisectorHalfSpace_subset_bisectorHalfSpace _ h1))
        (fun h2 ↦ disjoint_right.mp (h.disjoint_bisectorHalfSpace (hij ∘ congrArg Prod.fst))
          (openBisectorHalfSpace_subset_bisectorHalfSpace _ h2))
    rcases Int.lt_or_gt_of_ne hn with hlt | hgt
    · rw [show (φ (genEquiv a b (i, true))) ^ n =
          (φ (genEquiv a b (i, false))) ^ ((-n).toNat - 1 + 1) by
            rw [show φ (genEquiv a b (i, false)) = (φ (genEquiv a b (i, true)))⁻¹ by
              fin_cases i <;> rfl, inv_pow, ← zpow_natCast, ← zpow_neg]; congr 1; omega, ← map_pow]
      exact Or.inr (pow_maps_openBisectorHalfSpace h (i, false) (hnot true) ((-n).toNat - 1))
    · rw [show (φ (genEquiv a b (i, true))) ^ n =
          (φ (genEquiv a b (i, true))) ^ (n.toNat - 1 + 1) by
            rw [← zpow_natCast]; congr 1; omega, ← map_pow]
      exact Or.inl (pow_maps_openBisectorHalfSpace h (i, true) (hnot false) (n.toNat - 1))
  exact FreeGroup.injective_lift_of_ping_pong_pair
    ⟨a origin, Or.inl (apply_origin_mem_openBisectorHalfSpace h.2.2.1)⟩ hXY
    (hbranch 0 1 (by decide)) (hbranch 1 0 (by decide))

private lemma isReduced_cons_ne_bar {e₁ e₂ : Fin 2 × Bool} {w : List (Fin 2 × Bool)}
    (hr : FreeGroup.IsReduced (e₁ :: e₂ :: w)) : e₂ ≠ bar e₁ := fun heq ↦ by
  have h2 := (FreeGroup.isReduced_cons_cons.mp hr).1 (show e₁.1 = e₂.1 by rw [heq, bar_fst])
  rw [heq] at h2; cases hs : e₁.2 <;> simp [bar_snd, hs] at h2

/-- Nested Ford disk mapping property: any nonempty reduced word `w` maps complementary Ford disks
into the Ford disk of `w.head`. -/
theorem IsSchottkyPair.mapsTo_nested_fordClosedDisk (h : IsSchottkyPair a b) :
    ∀ (w : List (Fin 2 × Bool)) (hw : w ≠ []), FreeGroup.IsReduced w →
      ∀ {e' : Fin 2 × Bool}, e' ≠ bar (w.getLast hw) →
      MapsTo (moebiusExtend (schottkyHom a b (FreeGroup.mk w)))
        (fordClosedDisk (genEquiv a b e') ∩ closedBall (0 : ℂ) 1)
        (fordClosedDisk (genEquiv a b (w.head hw)) ∩ closedBall (0 : ℂ) 1)
  | [], hw, _, _, _ => absurd rfl hw
  | [e], _, _, e', he' => fun z hz ↦ by
      simp only [List.head_cons, List.getLast_singleton, schottkyHom_mk_singleton] at he' ⊢
      exact moebiusExtend_mem_fordClosedDisk (h.isHolomorphicAuto_genEquiv e)
        (h.genEquiv_origin_ne e) hz.2 (not_mem_bar_ball h he' hz)
  | e :: e₂ :: rest, _, hr, e', he' => fun z hz ↦ by
      have hmid := h.mapsTo_nested_fordClosedDisk (e₂ :: rest) (List.cons_ne_nil _ _)
        (FreeGroup.isReduced_cons_cons.mp hr).2
        (by simpa [List.getLast_cons (List.cons_ne_nil _ _)] using he') hz
      simp only [List.head_cons] at hmid ⊢
      rw [schottkyHom_mk_cons, moebiusExtend_mul (h.isHolomorphicAuto_genEquiv e)
        (h.isHolomorphicAuto_schottkyHom _) hz.2]
      exact moebiusExtend_mem_fordClosedDisk (h.isHolomorphicAuto_genEquiv e)
        (h.genEquiv_origin_ne e) hmid.2 (not_mem_bar_ball h (isReduced_cons_ne_bar hr) hmid)

section Contraction
variable (h : IsSchottkyPair a b) {q : ℝ} (hq0 : 0 ≤ q)
  (hq : ∀ (e e' : Fin 2 × Bool), e' ≠ bar e →
    ∀ z₁ ∈ fordClosedDisk (genEquiv a b e') ∩ closedBall (0 : ℂ) 1,
    ∀ z₂ ∈ fordClosedDisk (genEquiv a b e') ∩ closedBall (0 : ℂ) 1,
      ‖moebiusExtend (genEquiv a b e) z₁ - moebiusExtend (genEquiv a b e) z₂‖ ≤ q * ‖z₁ - z₂‖)
include h hq0 hq
/-- Nested Ford disk contraction: a nonempty reduced word `w` contracts distances on complementary
Ford disks by `q ^ w.length` (Euclidean diameter at most `2 * q ^ w.length`). -/
theorem IsSchottkyPair.contraction_nested_fordClosedDisk :
    ∀ (w : List (Fin 2 × Bool)) (hw : w ≠ []), FreeGroup.IsReduced w →
      ∀ {e' : Fin 2 × Bool}, e' ≠ bar (w.getLast hw) → ∀ {z₁ z₂ : ℂ},
      z₁ ∈ fordClosedDisk (genEquiv a b e') ∩ closedBall (0 : ℂ) 1 →
      z₂ ∈ fordClosedDisk (genEquiv a b e') ∩ closedBall (0 : ℂ) 1 →
      ‖moebiusExtend (schottkyHom a b (FreeGroup.mk w)) z₁ -
        moebiusExtend (schottkyHom a b (FreeGroup.mk w)) z₂‖ ≤ q ^ w.length * ‖z₁ - z₂‖
  | [], hw, _, _, _, _, _, _, _ => absurd rfl hw
  | [e], _, _, e', he', z₁, z₂, hz₁, hz₂ => by
      simpa [schottkyHom_mk_singleton] using hq e e' (by simpa using he') z₁ hz₁ z₂ hz₂
  | e :: e₂ :: rest, _, hr, e', he', z₁, z₂, hz₁, hz₂ => by
      have hne' : e₂ :: rest ≠ [] := List.cons_ne_nil _ _
      have hr' := (FreeGroup.isReduced_cons_cons.mp hr).2
      have he'_r : e' ≠ bar ((e₂ :: rest).getLast hne') := by
        simpa [List.getLast_cons hne'] using he'
      have hm₁ := h.mapsTo_nested_fordClosedDisk (e₂ :: rest) hne' hr' he'_r hz₁
      have hm₂ := h.mapsTo_nested_fordClosedDisk (e₂ :: rest) hne' hr' he'_r hz₂
      simp only [List.head_cons] at hm₁ hm₂
      rw [schottkyHom_mk_cons, moebiusExtend_mul (h.isHolomorphicAuto_genEquiv e)
        (h.isHolomorphicAuto_schottkyHom _) hz₁.2, moebiusExtend_mul
        (h.isHolomorphicAuto_genEquiv e) (h.isHolomorphicAuto_schottkyHom _) hz₂.2]
      refine (hq e e₂ (isReduced_cons_ne_bar hr) _ hm₁ _ hm₂).trans <|
        (mul_le_mul_of_nonneg_left (IsSchottkyPair.contraction_nested_fordClosedDisk
          (e₂ :: rest) hne' hr' he'_r hz₁ hz₂) hq0).trans_eq
          (by simp only [List.length_cons, pow_succ']; ring)

/-- Exponential approach of orbit points to the unit circle: for `g ≠ 1`,
`1 - ‖(schottkyHom a b g origin).toUnitDisc‖ ≤ q ^ (g.toWord.length - 1)`. -/
theorem IsSchottkyPair.orbit_dist_sphere_le {g : FreeGroup (Fin 2)} (hg : g ≠ 1) :
    1 - ‖((schottkyHom a b g origin).toUnitDisc : ℂ)‖ ≤ q ^ (g.toWord.length - 1) := by
  have hw : g.toWord ≠ [] := fun hnil ↦ hg (FreeGroup.toWord_eq_nil_iff.mp hnil)
  set init := g.toWord.dropLast; set e_last := g.toWord.getLast hw
  have hsplit : init ++ [e_last] = g.toWord := List.dropLast_append_getLast hw
  cases hinit : init with
  | nil =>
      rw [hinit, List.nil_append] at hsplit; rw [← hsplit, List.length_singleton, Nat.sub_self]
      simpa only [pow_zero] using show 1 - ‖((schottkyHom a b g origin).toUnitDisc : ℂ)‖ ≤ 1 by
        linarith [norm_nonneg ((schottkyHom a b g origin).toUnitDisc : ℂ)]
  | cons e₀ rest =>
      set w' := e₀ :: rest; have hw' : w' ≠ [] := List.cons_ne_nil _ _; rw [hinit] at hsplit
      have hr : FreeGroup.IsReduced (w' ++ [e_last]) := hsplit.symm ▸ FreeGroup.isReduced_toWord
      have hlast : w'.dropLast ++ [w'.getLast hw', e_last] = w' ++ [e_last] := by
        simpa [List.append_assoc] using
          congrArg (· ++ [e_last]) (List.dropLast_append_getLast hw')
      have hne_last : e_last ≠ bar (w'.getLast hw') :=
        isReduced_cons_ne_bar (hr.infix ⟨w'.dropLast, [], by simpa using hlast⟩)
      set p : ℂ := ((genEquiv a b e_last origin).toUnitDisc : ℂ)
      obtain ⟨ζ₀, ⟨hζd, hζs⟩, hdist⟩ :=
        exists_mem_fordClosedDisk_inter_sphere (h.genEquiv_origin_ne e_last)
      have hact : ((schottkyHom a b g origin).toUnitDisc : ℂ) =
          moebiusExtend (schottkyHom a b (FreeGroup.mk w')) p := by
        rw [show g = FreeGroup.mk w' * FreeGroup.mk [e_last] by
            rw [FreeGroup.mul_mk, hsplit, FreeGroup.mk_toWord],
          map_mul, schottkyHom_mk_singleton, IsometryEquiv.mul_apply,
          moebiusExtend_apply_unitDisc (h.isHolomorphicAuto_schottkyHom _)]
      have hsph := mapsTo_sphere_moebiusExtend
        (h.isHolomorphicAuto_schottkyHom (FreeGroup.mk w')) hζs
      have hcon := h.contraction_nested_fordClosedDisk hq0 hq w' hw'
        (hr.infix ⟨[], [e_last], by simp⟩) hne_last
        ⟨(mem_bisectorHalfSpace_iff_mem_fordClosedDisk (h.genEquiv_origin_ne e_last) _).mp
          (apply_origin_mem_bisectorHalfSpace _),
          mem_closedBall_zero_iff.mpr (genEquiv a b e_last origin).toUnitDisc.norm_lt_one.le⟩
        ⟨hζd, sphere_subset_closedBall hζs⟩
      rw [show g.toWord.length - 1 = w'.length by rw [← hsplit]; simp, hact,
        ← mem_sphere_zero_iff_norm.mp hsph]
      exact ((norm_sub_norm_le _ _).trans_eq (norm_sub_rev _ _)).trans <| hcon.trans <| by
        rw [hdist]; nlinarith [pow_nonneg hq0 w'.length, norm_nonneg p]
end Contraction

/-- Discreteness of the Schottky orbit: only finitely many group elements map `origin` into any
closed hyperbolic ball of radius `R` around `origin`. -/
theorem IsSchottkyPair.finite_orbit_ball (h : IsSchottkyPair a b) (R : ℝ) :
    {g : FreeGroup (Fin 2) | dist (schottkyHom a b g origin) origin ≤ R}.Finite := by
  obtain ⟨q, ⟨hq0, hq1⟩, hq⟩ := h.exists_contraction_factor
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr (Real.tanh_lt_one R)) hq1
  have hfin : {w : List (Fin 2 × Bool) | w.length ≤ N}.Finite :=
    (Finite.biUnion (Finset.finite_toSet (Finset.range (N + 1))) fun k _ ↦
      (finite_univ.image (fun f : Fin k → Fin 2 × Bool ↦ List.ofFn f))).subset fun w hw ↦ by
        simp only [mem_iUnion, Finset.mem_coe, Finset.mem_range, mem_image, mem_univ, true_and]
        exact ⟨w.length, Nat.lt_succ_of_le hw, fun i ↦ w.get i, by simp⟩
  refine (hfin.preimage FreeGroup.toWord_injective.injOn).subset fun g hg ↦ ?_
  by_cases hg1 : g = 1
  · subst hg1; simp [FreeGroup.toWord_one]
  · have hdg : dist (schottkyHom a b g origin) origin ≤ R := hg
    have hnorm := (hyperbolicDist_zero_le_iff_norm_le_tanh
      (schottkyHom a b g origin).toUnitDisc.norm_lt_one R).mp (by
        simpa only [dist_eq, toUnitDisc_origin, Complex.UnitDisc.coe_zero] using hdg)
    have hgap := h.orbit_dist_sphere_le hq0 hq hg1
    exact Nat.le_of_pred_lt (show g.toWord.length - 1 < N by
      by_contra hge; push Not at hge; linarith [pow_le_pow_of_le_one hq0 hq1.le hge])

/-- Exact tiling of `PoincareDisc` by `Γ`-translates of `fundamentalDomain a b`. -/
theorem IsSchottkyPair.iUnion_fundamentalDomain (h : IsSchottkyPair a b) :
    (⋃ g : FreeGroup (Fin 2), (schottkyHom a b g) '' fundamentalDomain a b) = univ := by
  ext z; simp only [mem_iUnion, mem_image, mem_univ, iff_true]
  let S : Set (FreeGroup (Fin 2)) := {g | dist z (schottkyHom a b g origin) ≤ dist z origin}
  have hS_fin : S.Finite := (h.finite_orbit_ball (2 * dist z origin)).subset fun g hg ↦ by
    have := dist_triangle (schottkyHom a b g origin) z origin
    rw [dist_comm (schottkyHom a b g origin) z] at this
    exact this.trans (by linarith [mem_ofPred.mp hg])
  obtain ⟨g, hgS, hgmin⟩ := exists_min_image S (fun k ↦ dist z (schottkyHom a b k origin))
    hS_fin ⟨1, by simp [S]⟩
  refine ⟨g, (schottkyHom a b g).symm z, ?_, IsometryEquiv.apply_symm_apply _ z⟩
  rw [mem_fundamentalDomain_iff]; intro e he; rw [mem_openBisectorHalfSpace] at he
  have h1 : dist ((schottkyHom a b g).symm z) origin = dist z (schottkyHom a b g origin) := by
    simpa [IsometryEquiv.apply_symm_apply] using
      ((schottkyHom a b g).dist_eq ((schottkyHom a b g).symm z) origin).symm
  have h2 : dist ((schottkyHom a b g).symm z) (genEquiv a b e origin) =
      dist z (schottkyHom a b (g * FreeGroup.mk [e]) origin) := by
    have hde := (schottkyHom a b g).dist_eq ((schottkyHom a b g).symm z) (genEquiv a b e origin)
    rw [IsometryEquiv.apply_symm_apply] at hde
    rw [← hde, map_mul, schottkyHom_mk_singleton, IsometryEquiv.mul_apply]
  rw [h1, h2] at he; exact not_le_of_gt he (hgmin _ (le_trans he.le hgS))

private lemma apply_mem_bisectorHalfSpace_of_isReduced (h : IsSchottkyPair a b) :
    ∀ (w : List (Fin 2 × Bool)) (hw : w ≠ []), FreeGroup.IsReduced w →
      ∀ z ∈ fundamentalDomain a b,
        schottkyHom a b (FreeGroup.mk w) z ∈ bisectorHalfSpace (genEquiv a b (w.head hw))
  | [], hw, _, _, _ => absurd rfl hw
  | [e], _, _, z, hz => by
      simp only [List.head_cons, schottkyHom_mk_singleton]
      exact mapsTo_bisectorHalfSpace (genEquiv_bar a b e ▸ mem_fundamentalDomain_iff.mp hz _)
  | e :: e₂ :: rest, _, hr, z, hz => by
      have hmid := apply_mem_bisectorHalfSpace_of_isReduced h (e₂ :: rest) (List.cons_ne_nil _ _)
        (FreeGroup.isReduced_cons_cons.mp hr).2 z hz
      simp only [List.head_cons] at hmid ⊢; rw [schottkyHom_mk_cons, IsometryEquiv.mul_apply]
      exact openBisectorHalfSpace_subset_bisectorHalfSpace _ <| mapsTo_openBisectorHalfSpace <|
        genEquiv_bar a b e ▸ disjoint_left.mp
          (h.disjoint_bisectorHalfSpace (isReduced_cons_ne_bar hr)) hmid

private lemma word_mem_openBisector (h : IsSchottkyPair a b) :
    ∀ {w : List (Fin 2 × Bool)} (hw : w ≠ []), FreeGroup.IsReduced w →
      ∀ {z : PoincareDisc}, z ∈ openFundamentalDomain a b ∨
        (2 ≤ w.length ∧ z ∈ fundamentalDomain a b) →
      schottkyHom a b (FreeGroup.mk w) z ∈ openBisectorHalfSpace (genEquiv a b (w.head hw))
  | [], hw, _, _, _ => absurd rfl hw
  | [e], _, _, z, hz => hz.elim (fun hzo ↦ by
      simp only [List.head_cons, schottkyHom_mk_singleton]
      exact mapsTo_openBisectorHalfSpace (genEquiv_bar a b e ▸
        mem_openFundamentalDomain_iff.mp hzo _)) (fun ⟨hlen, _⟩ ↦ by simp at hlen)
  | e :: e₂ :: rest, _, hr, z, hz => by
      have hmid := apply_mem_bisectorHalfSpace_of_isReduced h (e₂ :: rest) (List.cons_ne_nil _ _)
        (FreeGroup.isReduced_cons_cons.mp hr).2 z
        (hz.elim (openFundamentalDomain_subset_fundamentalDomain a b ·) And.right)
      simp only [List.head_cons] at hmid ⊢; rw [schottkyHom_mk_cons, IsometryEquiv.mul_apply]
      exact mapsTo_openBisectorHalfSpace <| genEquiv_bar a b e ▸ disjoint_left.mp
        (h.disjoint_bisectorHalfSpace (isReduced_cons_ne_bar hr)) hmid

/-- Distinct translates of the open fundamental domain are pairwise disjoint. -/
theorem IsSchottkyPair.disjoint_openFundamentalDomain (h : IsSchottkyPair a b)
    {g k : FreeGroup (Fin 2)} (hgk : g ≠ k) :
    Disjoint ((schottkyHom a b g) '' openFundamentalDomain a b)
      ((schottkyHom a b k) '' openFundamentalDomain a b) := by
  rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  have hu : g⁻¹ * k ≠ 1 := fun heq ↦ hgk (by simpa [mul_assoc] using (congrArg (g * ·) heq).symm)
  have hxy' : schottkyHom a b (g⁻¹ * k) y = x := by
    rw [map_mul, map_inv, IsometryEquiv.mul_apply]
    change (schottkyHom a b g).symm (schottkyHom a b k y) = x
    rw [hxy, IsometryEquiv.symm_apply_apply]
  have hw := word_mem_openBisector h (w := (g⁻¹ * k).toWord)
    (fun hnil ↦ hu (FreeGroup.toWord_eq_nil_iff.mp hnil)) FreeGroup.isReduced_toWord (Or.inl hy)
  rw [FreeGroup.mk_toWord, hxy'] at hw
  exact mem_openFundamentalDomain_iff.mp hx _
    (openBisectorHalfSpace_subset_bisectorHalfSpace _ hw)

private lemma exists_midpoint_mem_inter (h : IsSchottkyPair a b) (e : Fin 2 × Bool) :
    ∃ m ∈ fundamentalDomain a b, (genEquiv a b e).symm m ∈ fundamentalDomain a b := by
  set g := genEquiv a b e; set c : ℂ := ((g origin).toUnitDisc : ℂ)
  have hc1 := (g origin).toUnitDisc.norm_lt_one; have hg0 := h.genEquiv_origin_ne e
  set s := Real.sqrt (1 - ‖c‖ ^ 2); set t := 1 / (1 + s)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (one_sub_sq_norm_pos_of_norm_lt_one hc1)
  have hs_sq : s ^ 2 = 1 - ‖c‖ ^ 2 := Real.sq_sqrt (one_sub_sq_norm_pos_of_norm_lt_one hc1).le
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by rw [div_lt_one (by linarith)]; linarith
  let m : PoincareDisc := Complex.UnitDisc.toPoincare (Complex.UnitDisc.mk ((t : ℂ) * c) (by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht0.le]; nlinarith [norm_nonneg c]))
  have hden : ‖(1 : ℂ) - starRingEnd ℂ c * (m.toUnitDisc : ℂ)‖ = s := by
    have hval : (1 : ℂ) - starRingEnd ℂ c * ((t : ℂ) * c) = (s : ℂ) := by
      have hcc : starRingEnd ℂ c * c = ((1 - s ^ 2 : ℝ) : ℂ) := by
        rw [conj_mul']; exact_mod_cast (show ‖c‖ ^ 2 = 1 - s ^ 2 by linarith)
      have h1s : (1 + (s : ℂ)) ≠ 0 := by exact_mod_cast (show (1 : ℝ) + s ≠ 0 by linarith)
      rw [mul_left_comm, hcc]; dsimp [t]; push_cast; field_simp [h1s]; ring
    change ‖(1 : ℂ) - starRingEnd ℂ c * ((t : ℂ) * c)‖ = s
    rw [hval, norm_real, Real.norm_of_nonneg hs0.le]
  have hm_eq : dist m (g origin) = dist m origin := le_antisymm
    (mem_bisectorHalfSpace.mp ((mem_bisectorHalfSpace_iff_mem_fordClosedDisk hg0 m).mpr
      ((mem_fordClosedDisk_iff_norm_one_sub hg0 _).mpr hden.le)))
    (not_lt.mp fun hlt ↦ lt_irrefl s (by
      have := (mem_fordBall_iff_norm_one_sub hg0 _).mp
        ((mem_openBisectorHalfSpace_iff_mem_fordBall hg0 m).mp hlt)
      rwa [hden] at this))
  have hfund : ∀ (e₀ : Fin 2 × Bool) (p : PoincareDisc),
      dist p (genEquiv a b e₀ origin) = dist p origin → p ∈ fundamentalDomain a b :=
    fun e₀ p hp ↦ mem_fundamentalDomain_iff.mpr fun e' he' ↦ by
      by_cases hee : e' = e₀
      · subst hee; rw [mem_openBisectorHalfSpace, hp] at he'; exact lt_irrefl _ he'
      · exact disjoint_left.mp (h.disjoint_bisectorHalfSpace hee)
          (openBisectorHalfSpace_subset_bisectorHalfSpace _ he') (by rw [mem_bisectorHalfSpace, hp])
  refine ⟨m, hfund e m hm_eq, hfund (bar e) (g.symm m) ?_⟩
  rw [genEquiv_bar, g.symm.dist_eq m origin, ← hm_eq, ← g.symm.dist_eq m (g origin),
    IsometryEquiv.symm_apply_apply]

/-- Adjacent tile theorem: for `g ≠ k`, the closed tiles `g '' 𝒫` and `k '' 𝒫` meet iff
`k = g * mk [e]` for a single signed generator `e ∈ Fin 2 × Bool`. -/
theorem IsSchottkyPair.adjacent_tiles_iff (h : IsSchottkyPair a b)
    {g k : FreeGroup (Fin 2)} (hgk : g ≠ k) :
    ((schottkyHom a b g) '' fundamentalDomain a b ∩
        (schottkyHom a b k) '' fundamentalDomain a b).Nonempty ↔
      ∃ e : Fin 2 × Bool, k = g * FreeGroup.mk [e] := by
  constructor
  · rintro ⟨_, ⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, hzx⟩⟩; set u : FreeGroup (Fin 2) := g⁻¹ * k
    have hne : u ≠ 1 := fun heq ↦ hgk (by simpa [u, mul_assoc] using (congrArg (g * ·) heq).symm)
    have hact : schottkyHom a b u z₂ = z₁ := by
      rw [map_mul, map_inv, IsometryEquiv.mul_apply]
      change (schottkyHom a b g).symm (schottkyHom a b k z₂) = z₁
      rw [hzx, IsometryEquiv.symm_apply_apply]
    have hlt : u.toWord.length < 2 := by
      by_contra hge; push Not at hge
      have hw := word_mem_openBisector h (w := u.toWord) (fun hnil ↦ by simp [hnil] at hge)
        FreeGroup.isReduced_toWord (Or.inr ⟨hge, hz₂⟩)
      rw [FreeGroup.mk_toWord, hact] at hw; exact mem_fundamentalDomain_iff.mp hz₁ _ hw
    have hpos : 0 < u.toWord.length :=
      List.length_pos_iff.mpr fun hnil ↦ hne (FreeGroup.toWord_eq_nil_iff.mp hnil)
    obtain ⟨e, he⟩ := List.length_eq_one_iff.mp (by omega : u.toWord.length = 1)
    exact ⟨e, by rw [← (show u = FreeGroup.mk [e] by rw [← he, FreeGroup.mk_toWord])]; simp [u]⟩
  · rintro ⟨e, rfl⟩; obtain ⟨m, hm, hsymm⟩ := exists_midpoint_mem_inter h e
    exact ⟨schottkyHom a b g m, ⟨m, hm, rfl⟩, (genEquiv a b e).symm m, hsymm, by
      rw [map_mul, schottkyHom_mk_singleton, IsometryEquiv.mul_apply,
        IsometryEquiv.apply_symm_apply]⟩

/-- Purely hyperbolic action: no nontrivial element fixes any point of `PoincareDisc`. -/
theorem IsSchottkyPair.purelyHyperbolic (h : IsSchottkyPair a b)
    {g : FreeGroup (Fin 2)} (hg : g ≠ 1) (z : PoincareDisc) :
    schottkyHom a b g z ≠ z := fun hfix ↦ by
  have hpow : ∀ n : ℕ, schottkyHom a b (g ^ n) z = z := fun n ↦
    Nat.rec (by simp) (fun _ ih ↦ by rw [pow_succ', map_mul, IsometryEquiv.mul_apply, ih, hfix]) n
  let S : Set (FreeGroup (Fin 2)) :=
    {k | dist (schottkyHom a b k origin) origin ≤ 2 * dist z origin}
  have hrange : ∀ n : ℕ, g ^ n ∈ S := fun n ↦ by
    have h1 := dist_triangle (schottkyHom a b (g ^ n) origin) z origin
    have h2 : dist (schottkyHom a b (g ^ n) origin) z = dist origin z := by
      conv_lhs => rw [← hpow n]
      exact (schottkyHom a b (g ^ n)).dist_eq origin z
    change dist (schottkyHom a b (g ^ n) origin) origin ≤ 2 * dist z origin
    rw [h2, dist_comm origin z] at h1; linarith
  have hfin : Finite S := (h.finite_orbit_ball (2 * dist z origin)).to_subtype
  obtain ⟨m, n, hmn, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (⟨g ^ k, hrange k⟩ : S))
  have hstep : ∀ {p q : ℕ}, p < q → g ^ p = g ^ q → False := fun {p q} hpq he ↦
    hg (pow_left_injective (Nat.sub_ne_zero_of_lt hpq) (by simpa [one_pow] using
      (mul_left_cancel (by rw [← pow_add, Nat.add_sub_cancel' hpq.le, mul_one, he]) :
        g ^ (q - p) = 1)))
  exact (lt_or_gt_of_ne hmn).elim (fun hlt ↦ hstep hlt (congrArg Subtype.val heq))
    (fun hgt ↦ hstep hgt (congrArg Subtype.val heq).symm)
end SchottkyPair

/-! ### Section 5: Canonical concrete Schottky witnesses -/

private noncomputable def circleI : Circle := ⟨I, by simp [Submonoid.unitSphere]⟩

private def cardinalUnit : Fin 4 → ℂ | 0 => 1 | 1 => -1 | 2 => I | 3 => -I

private lemma norm_cardinalUnit (i : Fin 4) : ‖cardinalUnit i‖ = 1 := by
  fin_cases i <;> simp [cardinalUnit]

private lemma norm_four_fifths_cardinalUnit (i : Fin 4) : ‖(4 / 5 : ℂ) * cardinalUnit i‖ < 1 := by
  rw [norm_mul, norm_cardinalUnit, mul_one]; norm_num

private lemma cardinalUnit_disks_disjoint {i j : Fin 4} (hij : i ≠ j) :
    Disjoint (closedBall ((5 / 4 : ℂ) * cardinalUnit i) (3 / 4))
      (closedBall ((5 / 4 : ℂ) * cardinalUnit j) (3 / 4)) := by
  rw [disjoint_left]; intro z hz₁ hz₂
  have hle : dist ((5 / 4 : ℂ) * cardinalUnit i) ((5 / 4 : ℂ) * cardinalUnit j) ≤ 3 / 2 := by
    have := dist_triangle ((5 / 4 : ℂ) * cardinalUnit i) z ((5 / 4 : ℂ) * cardinalUnit j)
    rw [dist_comm _ z] at this; linarith [mem_closedBall.mp hz₁, mem_closedBall.mp hz₂]
  have hnsq : normSq ((5 / 4 : ℂ) * cardinalUnit i - (5 / 4 : ℂ) * cardinalUnit j) ≤ 9 / 4 := by
    rw [normSq_eq_norm_sq, ← dist_eq_norm]
    linarith [(sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)).mpr hle]
  fin_cases i <;> fin_cases j <;>
    first
    | exact hij rfl
    | (simp [cardinalUnit, normSq_apply] at hnsq; norm_num at hnsq)

private lemma isSchottkyPair_of_cardinalUnits {a b : PoincareDisc ≃ᵢ PoincareDisc}
    (ha : IsHolomorphicAuto a) (hb : IsHolomorphicAuto b) (p : Fin 2 × Bool → Fin 4)
    (hp_inj : Function.Injective p)
    (hcoe : ∀ e, ((genEquiv a b e origin).toUnitDisc : ℂ) = (4 / 5 : ℂ) * cardinalUnit (p e)) :
    IsSchottkyPair a b := by
  have hne0 : ∀ e, genEquiv a b e origin ≠ origin := fun e ↦ by
    rw [origin_ne_iff_coe_ne_zero, hcoe e]
    exact mul_ne_zero (by norm_num) (norm_ne_zero_iff.mp (by rw [norm_cardinalUnit]; norm_num))
  have hfd : ∀ e, fordClosedDisk (genEquiv a b e) =
      closedBall ((5 / 4 : ℂ) * cardinalUnit (p e)) (3 / 4) := fun e ↦ by
    have hn : ‖(4 / 5 : ℂ) * cardinalUnit (p e)‖ = 4 / 5 := by
      rw [norm_mul, norm_cardinalUnit, mul_one]; norm_num
    rw [fordClosedDisk_def, fordCenter_def, fordRadius_def, hcoe e, hn]; congr 1
    · rw [show (((4 / 5 : ℝ) ^ 2 : ℝ) : ℂ) = (16 / 25 : ℂ) by push_cast; norm_num]; ring
    · rw [show 1 - (4 / 5 : ℝ) ^ 2 = (3 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
  refine ⟨ha, hb, hne0 (0, true), hne0 (1, true), fun e₁ e₂ hne ↦
    Disjoint.mono inter_subset_left inter_subset_left ?_⟩
  rw [hfd e₁, hfd e₂]; exact cardinalUnit_disks_disjoint (hp_inj.ne hne)

private lemma coe_circleI_apply (v : ℂ) (hv : ‖v‖ < 1) :
    ((unitDiscStandardAutomorphismIsometryEquiv circleI (Complex.UnitDisc.mk v hv) origin
      ).toUnitDisc : ℂ) = I * -v := by
  rw [unitDiscStandardAutomorphismIsometryEquiv_apply_origin, toUnitDisc_toPoincare,
    Complex.UnitDisc.coe_circle_smul, Complex.UnitDisc.coe_neg]; rfl

/-- First canonical generator for the punctured-torus Schottky pair (`a(0) = 4/5`). -/
noncomputable def canonicalTorusA : PoincareDisc ≃ᵢ PoincareDisc :=
  unitDiscStandardAutomorphismIsometryEquiv 1
    (Complex.UnitDisc.mk ((4 / 5 : ℂ) * cardinalUnit 1) (norm_four_fifths_cardinalUnit 1))

/-- Second canonical generator for the punctured-torus Schottky pair (`b(0) = 4/5 * I`). -/
noncomputable def canonicalTorusB : PoincareDisc ≃ᵢ PoincareDisc :=
  unitDiscStandardAutomorphismIsometryEquiv 1
    (Complex.UnitDisc.mk ((4 / 5 : ℂ) * cardinalUnit 3) (norm_four_fifths_cardinalUnit 3))

/-- The canonical punctured-torus pair `(canonicalTorusA, canonicalTorusB)` is a rank-2 Schottky
pair (alternating cyclic order `a, b, ā, b̄` on the unit circle). -/
theorem isSchottkyPair_canonicalTorus : IsSchottkyPair canonicalTorusA canonicalTorusB :=
  isSchottkyPair_of_cardinalUnits ⟨1, _, rfl⟩ ⟨1, _, rfl⟩
    (fun | (0, true) => 0 | (0, false) => 1 | (1, true) => 2 | (1, false) => 3) (by decide)
    fun ⟨i, s⟩ ↦ by
      fin_cases i <;> cases s <;> simp [canonicalTorusA, canonicalTorusB, cardinalUnit]

/-- First canonical generator for the pair-of-pants Schottky pair (`a(0) = 4/5`,
`a⁻¹(0) = 4/5 * I`). -/
noncomputable def canonicalPantsA : PoincareDisc ≃ᵢ PoincareDisc :=
  unitDiscStandardAutomorphismIsometryEquiv circleI
    (Complex.UnitDisc.mk ((4 / 5 : ℂ) * cardinalUnit 2) (norm_four_fifths_cardinalUnit 2))

/-- Second canonical generator for the pair-of-pants Schottky pair (`b(0) = -4/5`,
`b⁻¹(0) = -4/5 * I`). -/
noncomputable def canonicalPantsB : PoincareDisc ≃ᵢ PoincareDisc :=
  unitDiscStandardAutomorphismIsometryEquiv circleI
    (Complex.UnitDisc.mk ((4 / 5 : ℂ) * cardinalUnit 3) (norm_four_fifths_cardinalUnit 3))

/-- The canonical pair-of-pants pair `(canonicalPantsA, canonicalPantsB)` is a rank-2 Schottky
pair (paired cyclic order `a, ā, b, b̄` on the unit circle). -/
theorem isSchottkyPair_canonicalPants : IsSchottkyPair canonicalPantsA canonicalPantsB :=
  isSchottkyPair_of_cardinalUnits ⟨circleI, _, rfl⟩ ⟨circleI, _, rfl⟩
    (fun | (0, true) => 0 | (0, false) => 2 | (1, true) => 1 | (1, false) => 3) (by decide)
    fun ⟨i, s⟩ ↦ by
      fin_cases i <;> cases s
      · simp [canonicalPantsA, cardinalUnit]
      · dsimp [genEquiv]; rw [canonicalPantsA, coe_circleI_apply]; simp only [cardinalUnit]
        linear_combination -(4 / 5 : ℂ) * I_sq
      · simp [canonicalPantsB, cardinalUnit]
      · dsimp [genEquiv]; rw [canonicalPantsB, coe_circleI_apply]; simp only [cardinalUnit]
        linear_combination (4 / 5 : ℂ) * I_sq

/-- Negative witness: the pair of identity isometries is not a Schottky pair. -/
theorem not_isSchottkyPair_refl :
    ¬ IsSchottkyPair (IsometryEquiv.refl PoincareDisc) (IsometryEquiv.refl PoincareDisc) :=
  fun h ↦ h.2.2.1 rfl

/-- Negative witness: a duplicated pair `(a, a)` is never a Schottky pair. -/
theorem not_isSchottkyPair_self (a : PoincareDisc ≃ᵢ PoincareDisc) : ¬ IsSchottkyPair a a := by
  intro h; obtain ⟨ζ, ⟨hζd, hζs⟩, _⟩ := exists_mem_fordClosedDisk_inter_sphere h.2.2.1
  exact disjoint_left.mp
    (h.disjoint_fordClosedDisk (e₁ := (0, true)) (e₂ := (1, true)) (by decide))
    ⟨hζd, sphere_subset_closedBall hζs⟩ ⟨hζd, sphere_subset_closedBall hζs⟩

end TauCeti.PoincareDisc
