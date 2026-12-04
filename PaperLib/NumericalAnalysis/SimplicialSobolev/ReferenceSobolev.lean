module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetTrace
public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Approximation
public import PaperLib.NumericalAnalysis.FiniteElement.TaylorHood

import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse
import Mathlib.Analysis.LocallyConvex.HahnBanach
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Sobolev.Wkp.Compactness
import TauCeti.Analysis.Sobolev.Wkp.Embedding
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Reference Triangle Polyhedron, Deny–Lions Approximation, and Sobolev–Morrey Embedding

This module develops the reference-triangle Sobolev and polynomial approximation theory underlying
conforming planar finite element analysis on `EuclideanSpace ℝ (Fin 2)`:

1. **Reference triangle polyhedral presentation**: outward unit normals `refNormal` and offsets
   `refOffset` cutting out the open unit right triangle
   `refOpenPolyhedron = {x ∈ ℝ² | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1}` and closed reference triangle
   `TauCeti.closedPolyhedron refNormal refOffset = {x ∈ ℝ² | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}`,
   together with compactness, convexity, preconnectedness, and closure/interior identifications.
2. **Canonical polynomial-to-Sobolev embedding**: smooth regularity, vanishing higher Fréchet
   derivatives, and the linear map `polyFunToWkpLM` embedding `Module.polyFunSubmodule Vec2 k` into
   `TauCeti.Wkp volume U 2 m` on bounded open planar domains `U`, with injectivity on nonempty `U`
   and vanishing `sobolevSeminorm` above degree `k`.
3. **Vanishing `m`-th weak derivative and reference Deny–Lions approximation**: characterization of
   functions in `W^{m, 2}(U)` (`m ≥ 1`) with zero `m`-th Sobolev seminorm on preconnected open
   planar sets as polynomials of total degree `≤ m - 1`, and the reference Deny–Lions / Poincaré
   quotient estimate on `refOpenPolyhedron` via Rellich–Kondrachov compactness and Peetre's
   compact-error estimate.
4. **Reference two-dimensional Sobolev–Morrey continuous representative**: bounded linear operators
   `refMorreyHolderL` into `C^{0, 1/2}(T̂)` and `refMorreyContinuousL` into `C(T̂, ℝ)` obtained by
   composing `W^{2, 2}(T̂) ↪ W^{1, 4}(T̂)` with Morrey's supercritical embedding, together with
   uniqueness, exact polynomial reproduction, and `H^1` frontier-trace consistency.
5. **Reference Bramble–Hilbert operator estimates and witnesses**: quantitative operator bounds for
   linear maps annihilating `P_{m-1}` and polynomial-reproducing operators on `W^{m, 2}(T̂)`,
   paired with quadratic non-vacuity and disconnected-domain counterexample witnesses.

## Main declarations

* `FiniteElement.SimplicialSobolev.refNormal`, `FiniteElement.SimplicialSobolev.refOffset`,
  `FiniteElement.SimplicialSobolev.refOpenPolyhedron`,
  `FiniteElement.SimplicialSobolev.mem_openPolyhedron_refNormal_iff`,
  `FiniteElement.SimplicialSobolev.mem_closedPolyhedron_refNormal_iff`,
  `FiniteElement.SimplicialSobolev.isBounded_refOpenPolyhedron`,
  `FiniteElement.SimplicialSobolev.instCompactSpaceClosedPolyhedronRefNormal`.
* `FiniteElement.SimplicialSobolev.contDiff_of_mem_polyFunSubmodule`,
  `FiniteElement.SimplicialSobolev.iteratedFDeriv_eq_zero_of_mem_polyFunSubmodule`,
  `FiniteElement.SimplicialSobolev.polyFunToWkpLM`,
  `FiniteElement.SimplicialSobolev.value_polyFunToWkpLM_ae`,
  `FiniteElement.SimplicialSobolev.polyFunToWkpLM_injective`,
  `FiniteElement.SimplicialSobolev.sobolevSeminorm_polyFunToWkpLM_eq_zero`.
* `FiniteElement.SimplicialSobolev.exists_mem_polyFunSubmodule_of_sobolevSeminorm_eq_zero`,
  `FiniteElement.SimplicialSobolev.exists_eq_polyFunToWkpLM_of_sobolevSeminorm_eq_zero`,
  `FiniteElement.SimplicialSobolev.exists_ref_denyLions_const`.
* `FiniteElement.SimplicialSobolev.refMorreyHolderL`,
  `FiniteElement.SimplicialSobolev.refMorreyContinuousL`,
  `FiniteElement.SimplicialSobolev.refMorreyContinuousL_ae`,
  `FiniteElement.SimplicialSobolev.eq_refMorreyContinuousL`,
  `FiniteElement.SimplicialSobolev.refMorreyContinuousL_polyFunToWkpLM`,
  `FiniteElement.SimplicialSobolev.polyhedronFrontierTrace_firstOrder_ae_eq_refMorreyContinuousL`.
* `FiniteElement.SimplicialSobolev.norm_apply_le_of_eq_zero_on_polyFunToWkpLM`,
  `FiniteElement.SimplicialSobolev.exists_norm_apply_le_sobolevSeminorm_of_eq_zero`,
  `FiniteElement.SimplicialSobolev.sobolevSeminorm_sub_le_of_fixes_polyFunToWkpLM`,
  `FiniteElement.SimplicialSobolev.exists_ref_denyLions_quadratic_witness`,
  `FiniteElement.SimplicialSobolev.exists_not_isPreconnected_seminorm_zero_not_poly`.
-/

public section

noncomputable section

namespace FiniteElement.SimplicialSobolev

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open PaperLib.FiniteElement.TaylorHood
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Reference Open and Closed Triangle Polyhedron -/

section ReferencePolyhedron

/-- Outward unit normals `ν_0 = (1/√2, 1/√2)`, `ν_1 = (-1, 0)`, `ν_2 = (0, -1)` of the reference
triangle `T̂ = {(x₁, x₂) ∈ ℝ² | x₁ ≥ 0, x₂ ≥ 0, x₁ + x₂ ≤ 1}`. -/
def refNormal : Fin 3 → Vec2 :=
  ![vec2 (1 / Real.sqrt 2) (1 / Real.sqrt 2), vec2 (-1) 0, vec2 0 (-1)]

theorem refNormal_def :
    refNormal = ![vec2 (1 / Real.sqrt 2) (1 / Real.sqrt 2), vec2 (-1) 0, vec2 0 (-1)] := by rfl

@[simp, grind =]
theorem refNormal_zero : refNormal 0 = vec2 (1 / Real.sqrt 2) (1 / Real.sqrt 2) := by rfl

@[simp, grind =]
theorem refNormal_one : refNormal 1 = vec2 (-1) 0 := by rfl

@[simp, grind =]
theorem refNormal_two : refNormal 2 = vec2 0 (-1) := by rfl

/-- Half-space offsets `c_0 = 1/√2`, `c_1 = 0`, `c_2 = 0` of the reference triangle `T̂`. -/
def refOffset : Fin 3 → ℝ :=
  ![1 / Real.sqrt 2, 0, 0]

theorem refOffset_def : refOffset = ![1 / Real.sqrt 2, 0, 0] := by rfl

@[simp, grind =]
theorem refOffset_zero : refOffset 0 = 1 / Real.sqrt 2 := by rfl

@[simp, grind =]
theorem refOffset_one : refOffset 1 = 0 := by rfl

@[simp, grind =]
theorem refOffset_two : refOffset 2 = 0 := by rfl

/-- Each outward normal `refNormal i` of the reference triangle has unit Euclidean norm. -/
@[simp, grind =]
theorem norm_refNormal (i : Fin 3) : ‖refNormal i‖ = 1 := by
  have hsq : ‖refNormal i‖ ^ 2 = 1 ^ 2 := by
    fin_cases i
    · change ‖refNormal 0‖ ^ 2 = 1 ^ 2
      rw [refNormal_zero, norm_vec2_sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    · change ‖refNormal 1‖ ^ 2 = 1 ^ 2
      rw [refNormal_one, norm_vec2_sq]; norm_num
    · change ‖refNormal 2‖ ^ 2 = 1 ^ 2
      rw [refNormal_two, norm_vec2_sq]; norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Every outward normal `refNormal i` is nonzero. -/
theorem refNormal_ne_zero (i : Fin 3) : refNormal i ≠ 0 := by
  intro h
  have hn := norm_refNormal i
  rw [h, norm_zero] at hn
  norm_num at hn

/-- The three outward unit normals `refNormal i` of the reference triangle are pairwise distinct. -/
theorem pairwise_ne_refNormal : Pairwise fun i j ↦ refNormal i ≠ refNormal j := by
  intro i j hij hEq
  have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · have h0 := congrArg (fun v : Vec2 ↦ v 0) hEq
    simp only [Fin.zero_eta, Fin.mk_one, refNormal_zero, refNormal_one, vec2_zero] at h0
    linarith
  · have h0 := congrArg (fun v : Vec2 ↦ v 0) hEq
    simp only [Fin.zero_eta, Fin.reduceFinMk, refNormal_zero, refNormal_two, vec2_zero] at h0
    linarith
  · have h0 := congrArg (fun v : Vec2 ↦ v 0) hEq
    simp only [Fin.mk_one, Fin.zero_eta, refNormal_one, refNormal_zero, vec2_zero] at h0
    linarith
  · exact hij rfl
  · have h0 := congrArg (fun v : Vec2 ↦ v 0) hEq
    simp only [Fin.mk_one, Fin.reduceFinMk, refNormal_one, refNormal_two, vec2_zero] at h0
    norm_num at h0
  · have h0 := congrArg (fun v : Vec2 ↦ v 0) hEq
    simp only [Fin.reduceFinMk, Fin.zero_eta, refNormal_two, refNormal_zero, vec2_zero] at h0
    linarith
  · have h0 := congrArg (fun v : Vec2 ↦ v 0) hEq
    simp only [Fin.reduceFinMk, Fin.mk_one, refNormal_two, refNormal_one, vec2_zero] at h0
    norm_num at h0
  · exact hij rfl

/-- No two distinct reference normals are negatives of one another. -/
theorem pairwise_ne_neg_refNormal : Pairwise fun i j ↦ refNormal i ≠ -refNormal j := by
  intro i j hij hEq
  have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · have h1 := congrArg (fun v : Vec2 ↦ v 1) hEq
    simp only [Fin.zero_eta, Fin.mk_one, refNormal_zero, refNormal_one, vec2_neg, vec2_one,
      neg_zero] at h1
    linarith
  · have h0 := congrArg (fun v : Vec2 ↦ v 0) hEq
    simp only [Fin.zero_eta, Fin.reduceFinMk, refNormal_zero, refNormal_two, vec2_neg, vec2_zero,
      neg_zero] at h0
    linarith
  · have h1 := congrArg (fun v : Vec2 ↦ v 1) hEq
    simp only [Fin.mk_one, Fin.zero_eta, refNormal_one, refNormal_zero, vec2_neg, vec2_one] at h1
    linarith
  · exact hij rfl
  · have h0 := congrArg (fun v : Vec2 ↦ v 0) hEq
    simp only [Fin.mk_one, Fin.reduceFinMk, refNormal_one, refNormal_two, vec2_neg, vec2_zero,
      neg_zero] at h0
    norm_num at h0
  · have h0 := congrArg (fun v : Vec2 ↦ v 0) hEq
    simp only [Fin.reduceFinMk, Fin.zero_eta, refNormal_two, refNormal_zero, vec2_neg,
      vec2_zero] at h0
    linarith
  · have h0 := congrArg (fun v : Vec2 ↦ v 0) hEq
    simp only [Fin.reduceFinMk, Fin.mk_one, refNormal_two, refNormal_one, vec2_neg,
      vec2_zero] at h0
    norm_num at h0
  · exact hij rfl

/-- Coordinate characterization of the open reference triangle
`TauCeti.openPolyhedron refNormal refOffset = {x ∈ ℝ² | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1}`. -/
theorem mem_openPolyhedron_refNormal_iff (x : Vec2) :
    x ∈ TauCeti.openPolyhedron refNormal refOffset ↔ 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1 := by
  rw [TauCeti.mem_openPolyhedron_iff]
  have hfin : (∀ i : Fin 3, ⟪x, refNormal i⟫_ℝ < refOffset i) ↔
      ⟪x, refNormal 0⟫_ℝ < refOffset 0 ∧
      ⟪x, refNormal 1⟫_ℝ < refOffset 1 ∧
      ⟪x, refNormal 2⟫_ℝ < refOffset 2 :=
    ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
  rw [hfin]
  have hx : x = vec2 (x 0) (x 1) := (vec2_eta x).symm
  have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  conv_lhs => rw [hx]
  simp only [refNormal_zero, refNormal_one, refNormal_two, refOffset_zero, refOffset_one,
    refOffset_two, inner_vec2]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨by linarith, by linarith, ?_⟩
    have hmul : (x 0 + x 1) * (1 / Real.sqrt 2) < 1 * (1 / Real.sqrt 2) := by linarith
    exact lt_of_mul_lt_mul_right hmul hpos.le
  · rintro ⟨h1, h2, h0⟩
    refine ⟨?_, by linarith, by linarith⟩
    have hmul := mul_lt_mul_of_pos_right h0 hpos
    linarith

/-- Coordinate characterization of the closed reference triangle
`TauCeti.closedPolyhedron refNormal refOffset = {x ∈ ℝ² | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}`. -/
theorem mem_closedPolyhedron_refNormal_iff (x : Vec2) :
    x ∈ TauCeti.closedPolyhedron refNormal refOffset ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by
  rw [TauCeti.mem_closedPolyhedron_iff]
  have hfin : (∀ i : Fin 3, ⟪x, refNormal i⟫_ℝ ≤ refOffset i) ↔
      ⟪x, refNormal 0⟫_ℝ ≤ refOffset 0 ∧
      ⟪x, refNormal 1⟫_ℝ ≤ refOffset 1 ∧
      ⟪x, refNormal 2⟫_ℝ ≤ refOffset 2 :=
    ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
  rw [hfin]
  have hx : x = vec2 (x 0) (x 1) := (vec2_eta x).symm
  have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  conv_lhs => rw [hx]
  simp only [refNormal_zero, refNormal_one, refNormal_two, refOffset_zero, refOffset_one,
    refOffset_two, inner_vec2]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨by linarith, by linarith, ?_⟩
    have hmul : (x 0 + x 1) * (1 / Real.sqrt 2) ≤ 1 * (1 / Real.sqrt 2) := by linarith
    exact le_of_mul_le_mul_right hmul hpos
  · rintro ⟨h1, h2, h0⟩
    refine ⟨?_, by linarith, by linarith⟩
    have hmul := mul_le_mul_of_nonneg_right h0 hpos.le
    linarith

/-- Open reference triangle `{x ∈ ℝ² | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1}` bundled as an element of
`TopologicalSpace.Opens Vec2`. -/
abbrev refOpenPolyhedron : Opens Vec2 :=
  TauCeti.openPolyhedronOpens refNormal refOffset

theorem refOpenPolyhedron_def :
    refOpenPolyhedron = TauCeti.openPolyhedronOpens refNormal refOffset := by rfl

@[grind =]
theorem coe_refOpenPolyhedron :
    (refOpenPolyhedron : Set Vec2) = TauCeti.openPolyhedron refNormal refOffset := by rfl

theorem mem_refOpenPolyhedron_iff (x : Vec2) :
    x ∈ refOpenPolyhedron ↔ 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1 :=
  mem_openPolyhedron_refNormal_iff x

/-- The open reference triangle `refOpenPolyhedron` is nonempty (witnessed by `(1/4, 1/4)`). -/
theorem nonempty_refOpenPolyhedron : (refOpenPolyhedron : Set Vec2).Nonempty :=
  ⟨vec2 (1 / 4) (1 / 4), by rw [coe_refOpenPolyhedron, mem_openPolyhedron_refNormal_iff]; norm_num⟩

/-- Inclusion of the open reference triangle in the closed reference triangle. -/
theorem refOpenPolyhedron_subset_closedPolyhedron :
    (refOpenPolyhedron : Set Vec2) ⊆ TauCeti.closedPolyhedron refNormal refOffset :=
  fun _ hx i ↦ (hx i).le

/-- The closed reference triangle is nonempty. -/
theorem nonempty_closedPolyhedron_refNormal :
    (TauCeti.closedPolyhedron refNormal refOffset).Nonempty :=
  nonempty_refOpenPolyhedron.mono refOpenPolyhedron_subset_closedPolyhedron

instance instNonemptyClosedPolyhedronRefNormal :
    Nonempty (TauCeti.closedPolyhedron refNormal refOffset) :=
  nonempty_closedPolyhedron_refNormal.to_subtype

/-- Topological closure identification `closure T̂° = T̂` for the reference triangle. -/
theorem closure_refOpenPolyhedron :
    closure (refOpenPolyhedron : Set Vec2) = TauCeti.closedPolyhedron refNormal refOffset :=
  TauCeti.closure_openPolyhedron_eq_closedPolyhedron nonempty_refOpenPolyhedron

/-- Topological interior identification `interior T̂ = T̂°` for the reference triangle. -/
theorem interior_closedPolyhedron_refNormal :
    interior (TauCeti.closedPolyhedron refNormal refOffset) = (refOpenPolyhedron : Set Vec2) :=
  TauCeti.interior_closedPolyhedron refNormal_ne_zero refOffset

/-- The closed reference triangle `TauCeti.closedPolyhedron refNormal refOffset` is bounded. -/
theorem isBounded_closedPolyhedron_refNormal :
    IsBounded (TauCeti.closedPolyhedron refNormal refOffset) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Real.sqrt 2, fun x hx ↦ ?_⟩
  obtain ⟨hx0, hx1, hsum⟩ := (mem_closedPolyhedron_refNormal_iff x).mp hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ Real.sqrt 2 ^ 2 := by
    rw [norm_sq_eq_coord_sum, Real.sq_sqrt (by norm_num)]
    nlinarith
  exact le_of_sq_le_sq hsq (by positivity)

/-- The open reference triangle `refOpenPolyhedron` is bounded. -/
theorem isBounded_refOpenPolyhedron : IsBounded (refOpenPolyhedron : Set Vec2) :=
  isBounded_closedPolyhedron_refNormal.subset refOpenPolyhedron_subset_closedPolyhedron

/-- The closed reference triangle `TauCeti.closedPolyhedron refNormal refOffset` is compact. -/
theorem isCompact_closedPolyhedron_refNormal :
    IsCompact (TauCeti.closedPolyhedron refNormal refOffset) :=
  Metric.isCompact_of_isClosed_isBounded
    (TauCeti.isClosed_closedPolyhedron refNormal refOffset)
    isBounded_closedPolyhedron_refNormal

/-- Compact-space instance on `TauCeti.closedPolyhedron refNormal refOffset`, equipping
`C(TauCeti.closedPolyhedron refNormal refOffset, ℝ)` with its supremum Banach-space norm. -/
instance instCompactSpaceClosedPolyhedronRefNormal :
    CompactSpace (TauCeti.closedPolyhedron refNormal refOffset) :=
  isCompact_iff_compactSpace.mp isCompact_closedPolyhedron_refNormal

/-- The open reference triangle `refOpenPolyhedron` is convex. -/
theorem convex_refOpenPolyhedron : Convex ℝ (refOpenPolyhedron : Set Vec2) :=
  TauCeti.convex_openPolyhedron refNormal refOffset

/-- The closed reference triangle is convex. -/
theorem convex_closedPolyhedron_refNormal :
    Convex ℝ (TauCeti.closedPolyhedron refNormal refOffset) :=
  TauCeti.convex_closedPolyhedron refNormal refOffset

/-- The open reference triangle `refOpenPolyhedron` is preconnected. -/
theorem isPreconnected_refOpenPolyhedron : IsPreconnected (refOpenPolyhedron : Set Vec2) :=
  convex_refOpenPolyhedron.isPreconnected

end ReferencePolyhedron

/-! ### 2. Canonical Polynomial-to-Sobolev Embedding `polyFunToWkpLM` -/

section PolyFunToWkp

/-- Identification of `Module.polyFunSubmodule Vec2 k` with `FiniteElement.totalDegreePolySubmodule
2 k` on `Vec2`. -/
theorem polyFunSubmodule_vec2_eq_totalDegreePolySubmodule (k : ℕ) :
    Module.polyFunSubmodule Vec2 k = totalDegreePolySubmodule 2 k := by
  apply le_antisymm
  · intro f hf
    obtain ⟨p, hp, hfp⟩ := Module.mem_polyFunSubmodule_euclidean_iff.mp hf
    have heq : f = fun x : Vec2 ↦ MvPolynomial.eval x.ofLp p := funext hfp
    rw [heq]
    rw [MvPolynomial.restrictTotalDegree_eq_span] at hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨s, hs, rfl⟩
      have hmon : (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp (MvPolynomial.monomial s (1 : ℝ))) =
          monomialFun (fun i : Fin 2 ↦ s i) := by
        ext x
        rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
          monomialFun_def]
      rw [hmon]
      refine monomialFun_mem_totalDegreePolySubmodule ?_
      change s.support.sum s ≤ k at hs
      rwa [Finset.sum_subset (Finset.subset_univ s.support)
        fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi] at hs
    · have h0 : (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp (0 : MvPolynomial (Fin 2) ℝ)) = 0 := by
        ext x; simp
      rw [h0]; exact Submodule.zero_mem _
    · intro p₁ p₂ _ _ hp₁ hp₂
      have hadd : (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp (p₁ + p₂)) =
          (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp p₁) +
            (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp p₂) := by ext x; simp
      rw [hadd]; exact Submodule.add_mem _ hp₁ hp₂
    · intro c p₁ _ hp₁
      have hsmul : (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp (c • p₁)) =
          c • (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp p₁) := by
        ext x; simp [MvPolynomial.smul_eq_C_mul]
      rw [hsmul]; exact Submodule.smul_mem _ c hp₁
  · rw [totalDegreePolySubmodule_def]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, hα, rfl⟩
    let s : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm α
    have hs : s.degree ≤ k := by
      change s.support.sum s ≤ k
      rw [Finset.sum_subset (Finset.subset_univ s.support)
        fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi]
      simpa [s] using hα
    refine Module.mem_polyFunSubmodule_euclidean_iff.mpr
      ⟨MvPolynomial.monomial s 1, MvPolynomial.monomial_mem_restrictTotalDegree hs 1, fun x ↦ ?_⟩
    rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
      monomialFun_def]
    simp [s]

/-- Every polynomial function `q ∈ Module.polyFunSubmodule Vec2 k` is smooth (`C^∞`) on `Vec2`. -/
theorem contDiff_of_mem_polyFunSubmodule {k : ℕ} {q : Vec2 → ℝ}
    (hq : q ∈ Module.polyFunSubmodule Vec2 k) : ContDiff ℝ (⊤ : ℕ∞) q :=
  (FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule hq).contDiff

private lemma fderiv_monomialFun (α : Fin 2 → ℕ) :
    fderiv ℝ (monomialFun α) =
      fun y : Vec2 ↦ ∑ j : Fin 2,
        ((α j : ℝ) * monomialFun (Function.update α j (α j - 1)) y) •
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j) := by
  ext y v
  have hhas : HasFDerivAt (monomialFun α)
      (∑ j : Fin 2,
        ((α j : ℝ) * monomialFun (Function.update α j (α j - 1)) y) •
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j)) y := by
    have hprod := HasFDerivAt.finsetProd (u := (Finset.univ : Finset (Fin 2)))
      (g := fun j (z : Vec2) ↦ (z j) ^ (α j))
      (g' := fun j ↦ ((α j : ℝ) * (y j) ^ (α j - 1)) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j))
      fun j _ ↦ (hasDerivAt_pow (α j) (y j)).comp_hasFDerivAt y
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j).hasFDerivAt
    have hfn : (fun z : Vec2 ↦ ∏ j : Fin 2, (z j) ^ (α j)) = monomialFun α :=
      funext fun z ↦ (monomialFun_def α z).symm
    have hderiv :
        (∑ j : Fin 2, (∏ k ∈ Finset.univ.erase j, (y k) ^ (α k)) •
          (((α j : ℝ) * (y j) ^ (α j - 1)) •
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j))) =
        ∑ j : Fin 2, ((α j : ℝ) * monomialFun (Function.update α j (α j - 1)) y) •
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ext w
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [monomialFun_def,
        ← Finset.mul_prod_erase Finset.univ
          (fun k ↦ (y k) ^ (Function.update α j (α j - 1) k)) (Finset.mem_univ j),
        Function.update_self]
      have herase : ∏ k ∈ Finset.univ.erase j, (y k) ^ (Function.update α j (α j - 1) k) =
          ∏ k ∈ Finset.univ.erase j, (y k) ^ (α k) :=
        Finset.prod_congr rfl fun k hk ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [herase]; ring
    rw [← hfn, ← hderiv]
    exact hprod
  rw [hhas.fderiv]

private lemma iteratedFDeriv_monomialFun_eq_zero :
    ∀ {d : ℕ} {α : Fin 2 → ℕ}, (∑ i : Fin 2, α i) ≤ d →
      ∀ x : Vec2, iteratedFDeriv ℝ (d + 1) (monomialFun α) x = 0
  | 0, α, hα, x => by
    have hα0 : ∀ i : Fin 2, α i = 0 := fun i ↦
      Nat.le_zero.mp ((Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α j))
        (Finset.mem_univ i)).trans hα)
    have hconst : monomialFun α = fun _ : Vec2 ↦ (1 : ℝ) := by
      ext y; simp [monomialFun_def, hα0]
    rw [hconst, iteratedFDeriv_succ_const]; rfl
  | d + 1, α, hα, x => by
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, fderiv_monomialFun]
    let term : Fin 2 → Vec2 → (Vec2 →L[ℝ] ℝ) :=
      fun j y ↦ ((α j : ℝ) * monomialFun (Function.update α j (α j - 1)) y) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j)
    have hfun_sum : (fun y ↦ ∑ j : Fin 2, term j y) = ∑ j : Fin 2, term j := by ext y v; simp
    have hterm_cd : ∀ j ∈ (Finset.univ : Finset (Fin 2)), ContDiffAt ℝ (d + 1) (term j) x :=
      fun j _ ↦ (((contDiff_const.mul (contDiff_monomialFun _)).smul
        contDiff_const).of_le (by simp)).contDiffAt
    have hsum_zero : iteratedFDeriv ℝ (d + 1) (fun y ↦ ∑ j : Fin 2, term j y) x = 0 := by
      rw [hfun_sum, iteratedFDeriv_sum_apply hterm_cd]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : α j = 0
      · have h0 : term j = fun _ ↦ (0 : Vec2 →L[ℝ] ℝ) := by ext y v; simp [term, hj]
        rw [h0, iteratedFDeriv_succ_const]; rfl
      · have hdeg : (∑ i : Fin 2, Function.update α j (α j - 1) i) ≤ d := by
          have hsum_eq : ∑ i : Fin 2, Function.update α j (α j - 1) i + 1 = ∑ i : Fin 2, α i := by
            rw [← Finset.add_sum_erase Finset.univ (Function.update α j (α j - 1))
                (Finset.mem_univ j),
              ← Finset.add_sum_erase Finset.univ α (Finset.mem_univ j)]
            have herase : ∑ i ∈ Finset.univ.erase j, Function.update α j (α j - 1) i =
                ∑ i ∈ Finset.univ.erase j, α i :=
              Finset.sum_congr rfl fun i hi ↦
                Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
            rw [Function.update_self, herase]; omega
          omega
        have hL : term j =
            (((ContinuousLinearMap.id ℝ ℝ).smulRight
              ((α j : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) j)) ∘
              monomialFun (Function.update α j (α j - 1))) := by
          ext y v
          simp only [term, Function.comp_apply, ContinuousLinearMap.smulRight_apply,
            ContinuousLinearMap.id_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hL, ContinuousLinearMap.iteratedFDeriv_comp_left _
          ((contDiff_monomialFun _).of_le (by simp)).contDiffAt le_rfl,
          iteratedFDeriv_monomialFun_eq_zero hdeg x]
        ext v; simp
    rw [hsum_zero, map_zero]

/-- Every polynomial `q ∈ Module.polyFunSubmodule Vec2 k` has vanishing `r`-th Fréchet derivative
for all `r > k`. -/
theorem iteratedFDeriv_eq_zero_of_mem_polyFunSubmodule {k r : ℕ} (hkr : k < r) {q : Vec2 → ℝ}
    (hq : q ∈ Module.polyFunSubmodule Vec2 k) (x : Vec2) :
    iteratedFDeriv ℝ r q x = 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, r = d + 1 := ⟨r - 1, by omega⟩
  have hqd : q ∈ totalDegreePolySubmodule 2 d := by
    rw [← polyFunSubmodule_vec2_eq_totalDegreePolySubmodule]
    exact Module.polyFunSubmodule_mono (by omega : k ≤ d) hq
  rw [totalDegreePolySubmodule_def] at hqd
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hqd
  · rintro _ ⟨α, hα, rfl⟩; exact iteratedFDeriv_monomialFun_eq_zero hα x
  · change iteratedFDeriv ℝ (d + 1) (fun _ : Vec2 ↦ (0 : ℝ)) x = 0
    rw [iteratedFDeriv_succ_const]; rfl
  · intro p₁ p₂ hp₁ hp₂ ih₁ ih₂
    have hp₁' : p₁ ∈ totalDegreePolySubmodule 2 d := by rwa [totalDegreePolySubmodule_def]
    have hp₂' : p₂ ∈ totalDegreePolySubmodule 2 d := by rwa [totalDegreePolySubmodule_def]
    rw [iteratedFDeriv_add_apply
      ((contDiff_of_mem_totalDegreePolySubmodule hp₁').of_le (by simp)).contDiffAt
      ((contDiff_of_mem_totalDegreePolySubmodule hp₂').of_le (by simp)).contDiffAt,
      ih₁, ih₂, add_zero]
  · intro c p₁ hp₁ ih₁
    have hp₁' : p₁ ∈ totalDegreePolySubmodule 2 d := by rwa [totalDegreePolySubmodule_def]
    rw [iteratedFDeriv_const_smul_apply
      ((contDiff_of_mem_totalDegreePolySubmodule hp₁').of_le (by simp)).contDiffAt,
      ih₁, smul_zero]

/-- Canonical linear embedding of `Module.polyFunSubmodule Vec2 k` into `TauCeti.Wkp volume U 2 m`
on any bounded open planar set `U`. -/
def polyFunToWkpLM (U : Opens Vec2) (hUb : IsBounded (U : Set Vec2)) (m k : ℕ) :
    Module.polyFunSubmodule Vec2 k →ₗ[ℝ] TauCeti.Wkp volume U 2 m where
  toFun q := smoothToWkp U hUb m q.1 (contDiff_of_mem_polyFunSubmodule q.2)
  map_add' q₁ q₂ := by
    apply TauCeti.Wkp.ext m; apply Lp.ext; rw [TauCeti.Wkp.value_add]
    filter_upwards [
      value_smoothToWkp_ae U hUb m (q₁ + q₂).1 (contDiff_of_mem_polyFunSubmodule (q₁ + q₂).2),
      value_smoothToWkp_ae U hUb m q₁.1 (contDiff_of_mem_polyFunSubmodule q₁.2),
      value_smoothToWkp_ae U hUb m q₂.1 (contDiff_of_mem_polyFunSubmodule q₂.2),
      Lp.coeFn_add (TauCeti.Wkp.value m (smoothToWkp U hUb m q₁.1
          (contDiff_of_mem_polyFunSubmodule q₁.2)))
        (TauCeti.Wkp.value m (smoothToWkp U hUb m q₂.1
          (contDiff_of_mem_polyFunSubmodule q₂.2)))] with x h12 h1 h2 hadd
    rw [h12, hadd, Pi.add_apply, h1, h2]; rfl
  map_smul' c q := by
    simp only [RingHom.id_apply]
    apply TauCeti.Wkp.ext m; apply Lp.ext; rw [TauCeti.Wkp.value_smul]
    filter_upwards [
      value_smoothToWkp_ae U hUb m (c • q).1 (contDiff_of_mem_polyFunSubmodule (c • q).2),
      value_smoothToWkp_ae U hUb m q.1 (contDiff_of_mem_polyFunSubmodule q.2),
      Lp.coeFn_smul c (TauCeti.Wkp.value m (smoothToWkp U hUb m q.1
        (contDiff_of_mem_polyFunSubmodule q.2)))] with x hcq hq hsmul
    rw [hcq, hsmul, Pi.smul_apply, hq]; rfl

theorem polyFunToWkpLM_def (U : Opens Vec2) (hUb : IsBounded (U : Set Vec2)) (m k : ℕ)
    (q : Module.polyFunSubmodule Vec2 k) :
    polyFunToWkpLM U hUb m k q =
      smoothToWkp U hUb m q.1 (contDiff_of_mem_polyFunSubmodule q.2) := by rfl

/-- Almost-everywhere agreement of `TauCeti.Wkp.value m (polyFunToWkpLM U hUb m k q)` with `q.1` on
`U`. -/
theorem value_polyFunToWkpLM_ae (U : Opens Vec2) (hUb : IsBounded (U : Set Vec2)) (m k : ℕ)
    (q : Module.polyFunSubmodule Vec2 k) :
    (TauCeti.Wkp.value m (polyFunToWkpLM U hUb m k q) : Vec2 → ℝ) =ᵐ[volume.restrict U] q.1 :=
  value_smoothToWkp_ae U hUb m q.1 (contDiff_of_mem_polyFunSubmodule q.2)

/-- Compatibility of `polyFunToWkpLM` with order-lowering `lowerOrderN`. -/
@[simp, grind =]
theorem lowerOrderN_polyFunToWkpLM (U : Opens Vec2) (hUb : IsBounded (U : Set Vec2))
    {r m : ℕ} (hrm : r ≤ m) (k : ℕ) (q : Module.polyFunSubmodule Vec2 k) :
    lowerOrderN U hrm (polyFunToWkpLM U hUb m k q) = polyFunToWkpLM U hUb r k q := by
  apply TauCeti.Wkp.ext r; apply Lp.ext
  rw [value_lowerOrderN]
  exact (value_polyFunToWkpLM_ae U hUb m k q).trans (value_polyFunToWkpLM_ae U hUb r k q).symm

/-- Compatibility of `polyFunToWkpLM` with polynomial degree inclusion `k₁ ≤ k₂`. -/
@[simp, grind =]
theorem polyFunToWkpLM_inclusion (U : Opens Vec2) (hUb : IsBounded (U : Set Vec2)) (m : ℕ)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (q : Module.polyFunSubmodule Vec2 k₁) :
    polyFunToWkpLM U hUb m k₂ (Submodule.inclusion (Module.polyFunSubmodule_mono hk) q) =
      polyFunToWkpLM U hUb m k₁ q := by
  apply TauCeti.Wkp.ext m; apply Lp.ext
  exact (value_polyFunToWkpLM_ae U hUb m k₂ _).trans (value_polyFunToWkpLM_ae U hUb m k₁ q).symm

/-- Compatibility of `polyFunToWkpLM` with open-subdomain Sobolev restriction `Wkp.restrictL`. -/
@[simp, grind =]
theorem restrictL_polyFunToWkpLM {U V : Opens Vec2} (hUV : U ≤ V)
    (hVb : IsBounded (V : Set Vec2)) (m k : ℕ) (q : Module.polyFunSubmodule Vec2 k) :
    TauCeti.Wkp.restrictL hUV m (polyFunToWkpLM V hVb m k q) =
      polyFunToWkpLM U (hVb.subset (SetLike.coe_subset_coe.mpr hUV)) m k q := by
  apply TauCeti.Wkp.ext m; apply Lp.ext
  have h1 := TauCeti.Wkp.value_restrictL_ae hUV m (polyFunToWkpLM V hVb m k q)
  have h2 := ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hUV)
    (value_polyFunToWkpLM_ae V hVb m k q)
  have h3 := (value_polyFunToWkpLM_ae U (hVb.subset (SetLike.coe_subset_coe.mpr hUV)) m k q).symm
  exact Filter.EventuallyEq.trans h1 (Filter.EventuallyEq.trans h2 h3)

/-- On any nonempty bounded open planar set `U`, the `L^2(U)` value of `polyFunToWkpLM` is
injective on `Module.polyFunSubmodule Vec2 k`. -/
theorem value_polyFunToWkpLM_injective {U : Opens Vec2} (hUb : IsBounded (U : Set Vec2))
    (hUne : (U : Set Vec2).Nonempty) (m k : ℕ) :
    Function.Injective (fun q : Module.polyFunSubmodule Vec2 k ↦
      TauCeti.Wkp.value m (polyFunToWkpLM U hUb m k q)) := by
  intro q₁ q₂ hEq
  have hae : (q₁.1 : Vec2 → ℝ) =ᵐ[volume.restrict (U : Set Vec2)] q₂.1 := by
    have h1 := value_polyFunToWkpLM_ae U hUb m k q₁
    have h2 := value_polyFunToWkpLM_ae U hUb m k q₂
    exact h1.symm.trans (by simpa only [hEq] using h2)
  have heqOn : EqOn q₁.1 q₂.1 (U : Set Vec2) :=
    Measure.eqOn_open_of_ae_eq hae U.isOpen
      (contDiff_of_mem_polyFunSubmodule q₁.2).continuous.continuousOn
      (contDiff_of_mem_polyFunSubmodule q₂.2).continuous.continuousOn
  have hsub0 : q₁.1 - q₂.1 = 0 :=
    FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero
      (by rwa [U.isOpen.interior_eq]) (Submodule.sub_mem _ q₁.2 q₂.2)
      fun x hx ↦ sub_eq_zero.mpr (heqOn hx)
  exact Subtype.ext (sub_eq_zero.mp hsub0)

/-- On any nonempty bounded open planar set `U`, `polyFunToWkpLM U hUb m k` is injective. -/
theorem polyFunToWkpLM_injective {U : Opens Vec2} (hUb : IsBounded (U : Set Vec2))
    (hUne : (U : Set Vec2).Nonempty) (m k : ℕ) :
    Function.Injective (polyFunToWkpLM U hUb m k) :=
  fun _ _ h ↦ value_polyFunToWkpLM_injective hUb hUne m k (congrArg (TauCeti.Wkp.value m) h)

/-- Vanishing of `sobolevSeminorm U r m hrm (polyFunToWkpLM U hUb m k q)` whenever `k < r ≤ m`. -/
@[simp, grind =]
theorem sobolevSeminorm_polyFunToWkpLM_eq_zero (U : Opens Vec2) (hUb : IsBounded (U : Set Vec2))
    {m k r : ℕ} (hrm : r ≤ m) (hkr : k < r) (q : Module.polyFunSubmodule Vec2 k) :
    sobolevSeminorm U r m hrm (polyFunToWkpLM U hUb m k q) = 0 := by
  have hcd : ContDiffOn ℝ m q.1 U :=
    ((contDiff_of_mem_polyFunSubmodule q.2).of_le (by simp)).contDiffOn
  rw [sobolevSeminorm_of_contDiffOn U r m hrm _ hcd (value_polyFunToWkpLM_ae U hUb m k q)]
  have hzero : iteratedFDeriv ℝ r q.1 = 0 :=
    funext (iteratedFDeriv_eq_zero_of_mem_polyFunSubmodule hkr q.2)
  simp [hzero, lpNorm]

end PolyFunToWkp

/-! ### 3. Vanishing `m`-th Weak Derivative and Reference Deny–Lions Approximation -/

section DenyLions

/-- **Polynomial characterization of vanishing `m`-th Sobolev seminorm**: on any preconnected open
subset `U` of `Vec2` and any `m ≥ 1`, if `w ∈ W^{m, 2}(U)` satisfies `|w|_{W^{m, 2}(U)} = 0`, then
`w` agrees `volume`-almost everywhere on `U` with a polynomial in `Module.polyFunSubmodule Vec2
(m - 1)`. -/
theorem exists_mem_polyFunSubmodule_of_sobolevSeminorm_eq_zero {U : Opens Vec2}
    (hconn : IsPreconnected (U : Set Vec2)) {m : ℕ} (hm : 1 ≤ m)
    {w : TauCeti.Wkp volume U 2 m} (hw : sobolevSeminorm U m m le_rfl w = 0) :
    ∃ q : Module.polyFunSubmodule Vec2 (m - 1),
      (TauCeti.Wkp.value m w : Vec2 → ℝ) =ᵐ[volume.restrict U] q.1 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  obtain ⟨C_box, _, hbox⟩ := exists_box_poly_approx_const (n := 2) (by decide) (j + 1)
    (le_refl (1 : ℝ))
  have hlocal : ∀ x ∈ (U : Set Vec2), ∃ q : Module.polyFunSubmodule Vec2 j,
      ∃ V ∈ 𝓝 x, (TauCeti.Wkp.value (j + 1) w : Vec2 → ℝ) =ᵐ[volume.restrict V] q.1 := by
    intro x hx
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp U.isOpen x hx
    set r : ℝ := R / 4
    have hr : 0 < r := by positivity
    let a : Fin 2 → ℝ := fun i ↦ x i - r
    let b : Fin 2 → ℝ := fun i ↦ x i + r
    let Q := openBox a b
    have hsub_ball : (Q : Set Vec2) ⊆ Metric.ball x R := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm]
      have hy0 := (mem_openBox_iff.mp hy) 0
      have hy1 := (mem_openBox_iff.mp hy) 1
      have hsq : ‖y - x‖ ^ 2 < R ^ 2 := by
        rw [norm_sq_eq_coord_sum]
        simp only [PiLp.sub_apply, a, b, r] at hy0 hy1 ⊢
        nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 hR.le hsq
    have hQU : Q ≤ U := SetLike.coe_subset_coe.mp (hsub_ball.trans hball)
    have hbar : HasBoundedAspectRatio a b 1 := by
      rw [hasBoundedAspectRatio_iff]
      have hlen : ∀ k : Fin 2, b k - a k = 2 * r := fun k ↦ by simp [a, b]; ring
      refine ⟨zero_lt_one, fun i ↦ by linarith [hlen i], fun i ↦ ?_⟩
      rw [one_mul, hlen i, boxMeshSize_def]
      split_ifs with hne
      · exact Finset.sup'_le _ _ fun k _ ↦ le_of_eq (hlen k)
      · linarith
    let wQ := TauCeti.Wkp.restrictL hQU (j + 1) w
    have hwQ0 : sobolevSeminorm Q (j + 1) (j + 1) le_rfl wQ = 0 :=
      le_antisymm ((sobolevSeminorm_restrictL_le hQU (j + 1) (j + 1) le_rfl w).trans_eq hw)
        (sobolevSeminorm_nonneg Q (j + 1) (j + 1) le_rfl wQ)
    obtain ⟨qt, hqt⟩ := hbox a b hbar wQ
    let qc : coordPolySubmodule (fun _ : Fin 2 ↦ j) :=
      ⟨qt.1, totalDegreePolySubmodule_le_coordPolySubmodule
        (p := fun _ ↦ j) (fun _ ↦ le_rfl) qt.2⟩
    have h0 := hqt 0 (Nat.zero_le (j + 1))
    rw [hwQ0, mul_zero, sobolevSeminorm_zero_order, ← TauCeti.Wkp.valueL_apply, map_sub,
      TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply] at h0
    have hval_eq : TauCeti.Wkp.value (j + 1) wQ =
        TauCeti.Wkp.value (j + 1) (polyToWkp Q (isBounded_openBox a b) (j + 1) qc) :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))
    let q : Module.polyFunSubmodule Vec2 j :=
      ⟨qt.1, (polyFunSubmodule_vec2_eq_totalDegreePolySubmodule j).symm ▸ qt.2⟩
    have hxQ : x ∈ (Q : Set Vec2) := mem_openBox_iff.mpr fun i ↦ by simp [a, b, hr]
    have haeQ : (TauCeti.Wkp.value (j + 1) wQ : Vec2 → ℝ) =ᵐ[volume.restrict Q] q.1 := by
      rw [hval_eq]
      exact value_polyToWkp_ae Q (isBounded_openBox a b) (j + 1) qc
    exact ⟨q, (Q : Set Vec2), Q.isOpen.mem_nhds hxQ,
      (TauCeti.Wkp.value_restrictL_ae hQU (j + 1) w).symm.trans haeQ⟩
  let P (q : Module.polyFunSubmodule Vec2 j) (x : Vec2) : Prop :=
    ∃ V ∈ 𝓝 x, (TauCeti.Wkp.value (j + 1) w : Vec2 → ℝ) =ᵐ[volume.restrict V] q.1
  have hunique {q₁ q₂ : Module.polyFunSubmodule Vec2 j} {x : Vec2}
      (hq₁ : P q₁ x) (hq₂ : P q₂ x) : q₁ = q₂ := by
    obtain ⟨V₁, hV₁, hae₁⟩ := hq₁
    obtain ⟨V₂, hV₂, hae₂⟩ := hq₂
    let W : Set Vec2 := interior (V₁ ∩ V₂)
    have hxW : x ∈ W := mem_interior_iff_mem_nhds.mpr (Filter.inter_mem hV₁ hV₂)
    have haeW : (q₁.1 : Vec2 → ℝ) =ᵐ[volume.restrict W] q₂.1 := by
      have hw₁ := ae_restrict_of_ae_restrict_of_subset
        (s := W) (t := V₁) (interior_subset.trans inter_subset_left) hae₁
      have hw₂ := ae_restrict_of_ae_restrict_of_subset
        (s := W) (t := V₂) (interior_subset.trans inter_subset_right) hae₂
      exact Filter.EventuallyEq.trans (Filter.EventuallyEq.symm hw₁) hw₂
    have heqOn : EqOn q₁.1 q₂.1 W :=
      Measure.eqOn_open_of_ae_eq haeW isOpen_interior
        (contDiff_of_mem_polyFunSubmodule q₁.2).continuous.continuousOn
        (contDiff_of_mem_polyFunSubmodule q₂.2).continuous.continuousOn
    have hsub0 : q₁.1 - q₂.1 = 0 :=
      FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero
        (by rw [interior_interior]; exact ⟨x, hxW⟩) (Submodule.sub_mem _ q₁.2 q₂.2)
        fun y hy ↦ sub_eq_zero.mpr (heqOn hy)
    exact Subtype.ext (sub_eq_zero.mp hsub0)
  rcases (U : Set Vec2).eq_empty_or_nonempty with hU0 | ⟨x₀, hx₀⟩
  · refine ⟨0, ?_⟩
    have hμ0 : volume.restrict (U : Set Vec2) = 0 := by
      rw [hU0, Measure.restrict_empty]
    exact Filter.eventually_iff_exists_mem.mpr
      ⟨∅, by simp [hμ0], fun x hx ↦ False.elim hx⟩
  obtain ⟨q₀, hq₀⟩ := hlocal x₀ hx₀
  have hall (x : Vec2) (hx : x ∈ (U : Set Vec2)) : P q₀ x := by
    obtain ⟨q, hq₀', hqx⟩ := hconn.induction₂ (fun x y ↦ ∃ q, P q x ∧ P q y)
      (fun y hy ↦ by
        obtain ⟨q, V, hV, hqV⟩ := hlocal y hy
        filter_upwards [nhdsWithin_le_nhds (eventually_mem_nhds_iff.mpr hV)] with z hz
        exact ⟨q, ⟨V, hV, hqV⟩, V, hz, hqV⟩)
      (fun _ _ _ _ _ _ ⟨q₁, h₁x, h₁y⟩ ⟨q₂, h₂y, h₂z⟩ ↦ ⟨q₁, h₁x, hunique h₁y h₂y ▸ h₂z⟩)
      (fun _ _ _ _ ⟨q, hqx, hqy⟩ ↦ ⟨q, hqy, hqx⟩) hx₀ hx
    exact hunique hq₀' hq₀ ▸ hqx
  choose! V hV hVq using hall
  obtain ⟨S, hSc, hSU, hcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof (U : Set Vec2)).elim_nhds_subcover V hV
  exact ⟨q₀, ae_restrict_of_ae_restrict_of_subset hcover <|
    (ae_restrict_biUnion_iff _ hSc _).mpr fun x hx ↦ hVq x (hSU x hx)⟩

/-- On any bounded preconnected open planar set `U` and `m ≥ 1`, if `sobolevSeminorm U m m le_rfl w
= 0`, then `w` lies in the range of `polyFunToWkpLM U hUb m (m - 1)`. -/
theorem exists_eq_polyFunToWkpLM_of_sobolevSeminorm_eq_zero {U : Opens Vec2}
    (hconn : IsPreconnected (U : Set Vec2)) (hUb : IsBounded (U : Set Vec2))
    {m : ℕ} (hm : 1 ≤ m) {w : TauCeti.Wkp volume U 2 m}
    (hw : sobolevSeminorm U m m le_rfl w = 0) :
    ∃ q : Module.polyFunSubmodule Vec2 (m - 1), w = polyFunToWkpLM U hUb m (m - 1) q := by
  obtain ⟨q, hq⟩ := exists_mem_polyFunSubmodule_of_sobolevSeminorm_eq_zero hconn hm hw
  exact ⟨q, TauCeti.Wkp.ext m (Lp.ext (hq.trans (value_polyFunToWkpLM_ae U hUb m (m - 1) q).symm))⟩

/-- **Reference Deny–Lions polynomial approximation theorem** (`\label{thm:ss-deny-lions}` (i)):
for every `m ≥ 1`, there exists `C > 0` such that every `u ∈ W^{m, 2}(refOpenPolyhedron)` admits a
polynomial `q ∈ Module.polyFunSubmodule Vec2 (m - 1)` satisfying
`‖u - polyFunToWkpLM refOpenPolyhedron _ m (m - 1) q‖ ≤ C * |u|_{W^{m, 2}}`. -/
theorem exists_ref_denyLions_const (m : ℕ) (hm : 1 ≤ m) :
    ∃ C > 0, ∀ u : TauCeti.Wkp volume refOpenPolyhedron 2 m,
      ∃ q : Module.polyFunSubmodule Vec2 (m - 1),
        ‖u - polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron m (m - 1) q‖ ≤
          C * sobolevSeminorm refOpenPolyhedron m m le_rfl u := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  let T := TauCeti.Wkp.iteratedGradientL (mu := volume) (Omega := refOpenPolyhedron) (p := 2) j
  let K := TauCeti.Wkp.lowerOrderL (mu := volume) (Omega := refOpenPolyhedron) (p := 2) j
  have hK : IsCompactOperator K :=
    TauCeti.Wkp.isCompactOperator_lowerOrderL_of_isCompactOperator_valueL
      (TauCeti.W1p.isCompactOperator_valueL_openPolyhedron isBounded_refOpenPolyhedron) j
  have hbound : ∀ u : TauCeti.Wkp volume refOpenPolyhedron 2 (j + 1),
      ‖u‖ ≤ 1 * ‖T u‖ + ‖K u‖ := fun u ↦ by
    have h1 := TauCeti.Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient j u
    have h2 : ‖K u‖ = ‖TauCeti.Wkp.lowerOrder j u‖ :=
      congrArg norm (TauCeti.Wkp.lowerOrderL_apply j u)
    have h3 : ‖T u‖ = ‖TauCeti.Wkp.iteratedGradient j u‖ :=
      congrArg norm (TauCeti.Wkp.iteratedGradientL_apply j u)
    linarith
  have : FiniteDimensional ℝ T.ker := T.finiteDimensional_ker_of_compact_estimate hK hbound
  obtain ⟨M, hMclosed, hMcompl⟩ :=
    (Submodule.ClosedComplemented.of_finiteDimensional T.ker).exists_isClosed_isCompl
  obtain ⟨c, hc, hcM⟩ :=
    T.exists_pos_mul_norm_le_of_compact_estimate hK hbound hMclosed hMcompl.disjoint
  refine ⟨c⁻¹, inv_pos.mpr hc, fun u ↦ ?_⟩
  have hu_mem : u ∈ T.ker ⊔ M := by rw [hMcompl.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨k, hk_ker, x, hxM, hkx⟩ := Submodule.mem_sup.mp hu_mem
  have hTk : T k = 0 := LinearMap.mem_ker.mp hk_ker
  have hk_semi : sobolevSeminorm refOpenPolyhedron (j + 1) (j + 1) le_rfl k = 0 := by
    rw [sobolevSeminorm_succ_order, lowerOrderN_self, ← TauCeti.Wkp.iteratedGradientL_apply]
    simpa only [T, hTk] using norm_zero
  obtain ⟨q, hkq⟩ := exists_eq_polyFunToWkpLM_of_sobolevSeminorm_eq_zero
    isPreconnected_refOpenPolyhedron isBounded_refOpenPolyhedron (m := j + 1) (by omega) hk_semi
  refine ⟨q, ?_⟩
  have hsub : u - polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron (j + 1)
      ((j + 1) - 1) q = x := by
    rw [← hkq, ← hkx, add_sub_cancel_left]
  have hTx : T x = T u := by
    rw [← hkx, map_add, hTk, zero_add]
  have hTnorm : ‖T u‖ = sobolevSeminorm refOpenPolyhedron (j + 1) (j + 1) le_rfl u := by
    rw [sobolevSeminorm_succ_order, lowerOrderN_self, ← TauCeti.Wkp.iteratedGradientL_apply]
  rw [hsub, le_inv_mul_iff₀ hc, ← hTnorm, ← hTx]
  exact hcM x hxM

/-- Seminorm corollary of `exists_ref_denyLions_const`: for every `m ≥ 1`, a single polynomial
`q ∈ Module.polyFunSubmodule Vec2 (m - 1)` simultaneously bounds all `W^{r, 2}` seminorms
(`0 ≤ r ≤ m`) of `u - q` by `C * |u|_{W^{m, 2}}`. -/
theorem exists_ref_denyLions_seminorm_const (m : ℕ) (hm : 1 ≤ m) :
    ∃ C > 0, ∀ u : TauCeti.Wkp volume refOpenPolyhedron 2 m,
      ∃ q : Module.polyFunSubmodule Vec2 (m - 1),
        ∀ r (hrm : r ≤ m),
          sobolevSeminorm refOpenPolyhedron r m hrm
            (u - polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron m (m - 1) q) ≤
          C * sobolevSeminorm refOpenPolyhedron m m le_rfl u := by
  obtain ⟨C, hC, hDL⟩ := exists_ref_denyLions_const m hm
  refine ⟨C, hC, fun u ↦ ?_⟩
  obtain ⟨q, hq⟩ := hDL u
  exact ⟨q, fun r hrm ↦ (sobolevSeminorm_le_norm refOpenPolyhedron r m hrm _).trans hq⟩

end DenyLions

/-! ### 4. Reference Two-Dimensional Sobolev–Morrey Continuous Representative -/

section SobolevMorrey

private def holderToContinuousMapL (α : ℝ≥0) (X : Type*) [MetricSpace X] [CompactSpace X] :
    TauCeti.HolderSpace α X ℝ →L[ℝ] C(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨f, f.continuous⟩
      map_add' := fun _ _ ↦ ContinuousMap.ext fun _ ↦ TauCeti.HolderSpace.add_apply _ _ _
      map_smul' := fun _ _ ↦ ContinuousMap.ext fun _ ↦ TauCeti.HolderSpace.smul_apply _ _ _ }
    1 fun f ↦ by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ ?_
      change ‖f x‖ ≤ ‖f‖
      rw [← TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
      exact (f.toBoundedContinuousFunction.norm_coe_le_norm x).trans
        (TauCeti.HolderSpace.norm_toBoundedContinuousFunction_le f)

private noncomputable def refMorreyHolderPackage :
    { H : TauCeti.Wkp volume refOpenPolyhedron 2 2 →L[ℝ]
        TauCeti.HolderSpace (1 / 2) (TauCeti.closedPolyhedron refNormal refOffset) ℝ //
      ∀ u, ∀ᵐ x ∂volume.restrict (refOpenPolyhedron : Set Vec2),
        ∀ hx : x ∈ TauCeti.closedPolyhedron refNormal refOffset,
          H u ⟨x, hx⟩ = TauCeti.Wkp.value 2 u x } := by
  have : Fact (1 ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  have hpq : (2 : ℝ≥0∞)⁻¹ < ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + (finrank ℝ Vec2 : ℝ≥0∞)⁻¹ := by
    rw [finrank_euclideanSpace_fin, add_comm]
    exact ENNReal.lt_add_right (by simp) (by simp)
  have hS_ex := TauCeti.W1p.exists_isCompactOperator_openPolyhedron
    (F := Vec2) (p := 2) (q := ((4 : ℝ≥0) : ℝ≥0∞)) (by simp) hpq isBounded_refOpenPolyhedron
  let S := hS_ex.choose
  have hS : ∀ v, S v =ᵐ[volume.restrict (refOpenPolyhedron : Set Vec2)] TauCeti.W1p.value v :=
    hS_ex.choose_spec.2
  have hT₁_ex := TauCeti.Wkp.exists_sobolevEmbeddingL_of_ae_eq le_rfl S hS 1
  let T₁ : TauCeti.Wkp volume refOpenPolyhedron 2 2 →L[ℝ]
      TauCeti.W1p volume refOpenPolyhedron ((4 : ℝ≥0) : ℝ≥0∞) := hT₁_ex.choose
  have hT₁ : ∀ u, TauCeti.W1p.value (T₁ u) =ᵐ[volume.restrict (refOpenPolyhedron : Set Vec2)]
      TauCeti.Wkp.value 2 u := fun u ↦ by
    have hu : TauCeti.Wkp.value 1 (T₁ u) =ᵐ[volume.restrict (refOpenPolyhedron : Set Vec2)]
        TauCeti.Wkp.value 2 u := hT₁_ex.choose_spec u
    rwa [TauCeti.Wkp.value_one (T₁ u)] at hu
  have hq4 : (finrank ℝ Vec2 : ℝ≥0) < (4 : ℝ≥0) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  have hM_ex := TauCeti.W1p.exists_morreyEmbeddingL_openPolyhedron
    (F := Vec2) (q := 4) hq4 isBounded_refOpenPolyhedron
  let M := hM_ex.choose
  have hM := hM_ex.choose_spec
  let incl : TauCeti.closedPolyhedron refNormal refOffset →
      closure (TauCeti.openPolyhedron refNormal refOffset) :=
    fun x ↦ ⟨x.1, closure_refOpenPolyhedron.symm ▸ x.2⟩
  have hincl_lip : LipschitzWith 1 incl := fun x y ↦ by
    rw [ENNReal.coe_one, one_mul]
    exact le_rfl
  have hexp : (1 / 2 : ℝ≥0) ≤ 1 - (finrank ℝ Vec2 : ℝ≥0) / 4 := by
    rw [finrank_euclideanSpace_fin, ← NNReal.coe_le_coe, NNReal.coe_sub (by norm_num)]
    push_cast
    norm_num
  let pullH : TauCeti.HolderSpace (1 - (finrank ℝ Vec2 : ℝ≥0) / 4)
        (closure (TauCeti.openPolyhedron refNormal refOffset)) ℝ →L[ℝ]
      TauCeti.HolderSpace (1 / 2) (TauCeti.closedPolyhedron refNormal refOffset) ℝ :=
    (TauCeti.HolderSpace.inclusionL hexp).comp (TauCeti.HolderSpace.compLipschitzL incl hincl_lip)
  refine ⟨pullH.comp (M.comp T₁), fun u ↦ ?_⟩
  have hMu := ae_restrict_of_ae (s := (refOpenPolyhedron : Set Vec2)) (hM (T₁ u))
  filter_upwards [ae_restrict_mem refOpenPolyhedron.isOpen.measurableSet, hMu, hT₁ u]
    with x hxΩ hMx hTx hxcl
  have hpt : incl ⟨x, hxcl⟩ = ⟨x, subset_closure hxΩ⟩ := rfl
  calc (pullH.comp (M.comp T₁)) u ⟨x, hxcl⟩
      = M (T₁ u) (incl ⟨x, hxcl⟩) := by
          simp only [pullH, ContinuousLinearMap.comp_apply, TauCeti.HolderSpace.inclusionL_apply,
            TauCeti.HolderSpace.compLipschitzL_apply]
    _ = M (T₁ u) ⟨x, subset_closure hxΩ⟩ := by rw [hpt]
    _ = TauCeti.W1p.value (T₁ u) x := hMx hxΩ
    _ = TauCeti.Wkp.value 2 u x := hTx

/-- Bounded linear Sobolev–Morrey operator `W^{2, 2}(refOpenPolyhedron) →L[ℝ] C^{0, 1/2}(T̂)` into
the `1/2`-Hölder space on the closed reference triangle. -/
def refMorreyHolderL :
    TauCeti.Wkp volume refOpenPolyhedron 2 2 →L[ℝ]
      TauCeti.HolderSpace (1 / 2) (TauCeti.closedPolyhedron refNormal refOffset) ℝ :=
  refMorreyHolderPackage.1

/-- Bounded linear Sobolev–Morrey continuous-representative operator
`W^{2, 2}(refOpenPolyhedron) →L[ℝ] C(TauCeti.closedPolyhedron refNormal refOffset, ℝ)`. -/
def refMorreyContinuousL :
    TauCeti.Wkp volume refOpenPolyhedron 2 2 →L[ℝ]
      C(TauCeti.closedPolyhedron refNormal refOffset, ℝ) :=
  (holderToContinuousMapL (1 / 2) (TauCeti.closedPolyhedron refNormal refOffset)).comp
    refMorreyHolderL

/-- Pointwise agreement of `refMorreyContinuousL u` and `refMorreyHolderL u` on the closed reference
triangle. -/
@[grind =]
theorem refMorreyContinuousL_apply_eq_refMorreyHolderL
    (u : TauCeti.Wkp volume refOpenPolyhedron 2 2)
    (x : TauCeti.closedPolyhedron refNormal refOffset) :
    refMorreyContinuousL u x = refMorreyHolderL u x := by
  rfl

/-- Almost-everywhere agreement of `refMorreyContinuousL u` with `TauCeti.Wkp.value 2 u` on
`refOpenPolyhedron` for any closed-triangle membership proof `hx`. -/
theorem refMorreyContinuousL_ae_closedPolyhedron
    (u : TauCeti.Wkp volume refOpenPolyhedron 2 2) :
    ∀ᵐ x ∂volume.restrict (refOpenPolyhedron : Set Vec2),
      ∀ hx : x ∈ TauCeti.closedPolyhedron refNormal refOffset,
        refMorreyContinuousL u ⟨x, hx⟩ = TauCeti.Wkp.value 2 u x := by
  filter_upwards [refMorreyHolderPackage.2 u] with x hx hxcl
  rw [refMorreyContinuousL_apply_eq_refMorreyHolderL]
  exact hx hxcl

/-- Almost-everywhere agreement of `refMorreyContinuousL u` with `TauCeti.Wkp.value 2 u` on
`refOpenPolyhedron`. -/
theorem refMorreyContinuousL_ae (u : TauCeti.Wkp volume refOpenPolyhedron 2 2) :
    ∀ᵐ x ∂volume.restrict (refOpenPolyhedron : Set Vec2),
      ∀ hx : x ∈ (refOpenPolyhedron : Set Vec2),
        refMorreyContinuousL u
          ⟨x, TauCeti.closure_openPolyhedron_eq_closedPolyhedron nonempty_refOpenPolyhedron ▸
            subset_closure hx⟩ =
          TauCeti.Wkp.value 2 u x := by
  filter_upwards [refMorreyContinuousL_ae_closedPolyhedron u] with x hx hxΩ
  exact hx _

/-- **Uniqueness of the Sobolev–Morrey continuous representative**: any continuous function
`g : C(TauCeti.closedPolyhedron refNormal refOffset, ℝ)` agreeing `volume`-almost everywhere on
`refOpenPolyhedron` with `TauCeti.Wkp.value 2 u` equals `refMorreyContinuousL u`. -/
theorem eq_refMorreyContinuousL {u : TauCeti.Wkp volume refOpenPolyhedron 2 2}
    {g : C(TauCeti.closedPolyhedron refNormal refOffset, ℝ)}
    (hg : ∀ᵐ x ∂volume.restrict (refOpenPolyhedron : Set Vec2),
      ∀ hx : x ∈ (refOpenPolyhedron : Set Vec2),
        g ⟨x, TauCeti.closure_openPolyhedron_eq_closedPolyhedron nonempty_refOpenPolyhedron ▸
          subset_closure hx⟩ = TauCeti.Wkp.value 2 u x) :
    g = refMorreyContinuousL u := by
  let incl : closure (TauCeti.openPolyhedron refNormal refOffset) →
      TauCeti.closedPolyhedron refNormal refOffset :=
    fun y ↦ ⟨y.1, (TauCeti.closure_openPolyhedron_eq_closedPolyhedron
      nonempty_refOpenPolyhedron) ▸ y.2⟩
  have hincl_cont : Continuous incl := Continuous.subtype_mk continuous_subtype_val _
  have hae_res : ∀ᵐ x ∂volume.restrict (TauCeti.openPolyhedron refNormal refOffset),
      ∀ hx : x ∈ TauCeti.openPolyhedron refNormal refOffset,
        (g ∘ incl) ⟨x, subset_closure hx⟩ =
          (refMorreyContinuousL u ∘ incl) ⟨x, subset_closure hx⟩ := by
    filter_upwards [hg, refMorreyContinuousL_ae u] with x hgx hux hxΩ
    exact (hgx hxΩ).trans (hux hxΩ).symm
  have hae_vol : ∀ᵐ x ∂volume, ∀ hx : x ∈ TauCeti.openPolyhedron refNormal refOffset,
      (g ∘ incl) ⟨x, subset_closure hx⟩ =
        (refMorreyContinuousL u ∘ incl) ⟨x, subset_closure hx⟩ := by
    filter_upwards [(ae_restrict_iff' (TauCeti.isOpen_openPolyhedron refNormal refOffset
      |>.measurableSet)).mp hae_res] with x hx hxΩ
    exact hx hxΩ hxΩ
  have hcomp_eq := (TauCeti.isOpen_openPolyhedron refNormal refOffset).ext_closure_of_ae_eq
    (g.continuous.comp hincl_cont) ((refMorreyContinuousL u).continuous.comp hincl_cont) hae_vol
  ext z
  exact congrFun hcomp_eq ⟨z.1, closure_refOpenPolyhedron.symm ▸ z.2⟩

/-- Pointwise evaluation of `refMorreyContinuousL u` whenever `u` agrees almost everywhere on
`refOpenPolyhedron` with a function `f` continuous on `TauCeti.closedPolyhedron refNormal
refOffset`. -/
theorem refMorreyContinuousL_apply_of_continuousOn
    {u : TauCeti.Wkp volume refOpenPolyhedron 2 2} {f : Vec2 → ℝ}
    (hf : ContinuousOn f (TauCeti.closedPolyhedron refNormal refOffset))
    (hu : (TauCeti.Wkp.value 2 u : Vec2 → ℝ) =ᵐ[volume.restrict refOpenPolyhedron] f)
    (x : TauCeti.closedPolyhedron refNormal refOffset) :
    refMorreyContinuousL u x = f x.1 := by
  let g : C(TauCeti.closedPolyhedron refNormal refOffset, ℝ) :=
    ⟨fun z ↦ f z.1, continuousOn_iff_continuous_domRestrict.mp hf⟩
  have hg : g = refMorreyContinuousL u := eq_refMorreyContinuousL <| by
    filter_upwards [hu] with y hy _
    exact hy.symm
  exact (congrArg (fun h : C(TauCeti.closedPolyhedron refNormal refOffset, ℝ) ↦ h x) hg).symm

/-- Exact agreement of `refMorreyContinuousL` with `f` on `smoothToWkp`. -/
@[grind =]
theorem refMorreyContinuousL_smoothToWkp (f : Vec2 → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (x : TauCeti.closedPolyhedron refNormal refOffset) :
    refMorreyContinuousL (smoothToWkp refOpenPolyhedron isBounded_refOpenPolyhedron 2 f hf) x =
      f x.1 :=
  refMorreyContinuousL_apply_of_continuousOn hf.continuous.continuousOn
    (value_smoothToWkp_ae refOpenPolyhedron isBounded_refOpenPolyhedron 2 f hf) x

/-- Exact polynomial reproduction of `refMorreyContinuousL` on `polyFunToWkpLM`. -/
@[grind =]
theorem refMorreyContinuousL_polyFunToWkpLM (k : ℕ) (q : Module.polyFunSubmodule Vec2 k)
    (x : TauCeti.closedPolyhedron refNormal refOffset) :
    refMorreyContinuousL (polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron 2 k q) x =
      q.1 x.1 :=
  refMorreyContinuousL_smoothToWkp q.1 (contDiff_of_mem_polyFunSubmodule q.2) x

/-- **Boundary-trace consistency** (`\label{thm:ss-w22-continuous}` (ii) on `refOpenPolyhedron`):
for every `u ∈ W^{2, 2}(refOpenPolyhedron)`, the `H^1` polyhedral frontier trace of `Wkp.firstOrder
1 u` agrees `μHE[1]`-almost everywhere on `frontier refOpenPolyhedron` with `refMorreyContinuousL
u`. -/
theorem polyhedronFrontierTrace_firstOrder_ae_eq_refMorreyContinuousL
    (u : TauCeti.Wkp volume refOpenPolyhedron 2 2) :
    ∀ᵐ x ∂(μHE[finrank ℝ Vec2 - 1] : Measure Vec2).restrict
        (frontier (TauCeti.openPolyhedron refNormal refOffset)),
      ∀ hx : x ∈ TauCeti.closedPolyhedron refNormal refOffset,
        TauCeti.W1p.polyhedronFrontierTrace (p := 2) (by simp) isBounded_refOpenPolyhedron
          (TauCeti.Wkp.firstOrder 1 u) x = refMorreyContinuousL u ⟨x, hx⟩ := by
  classical
  let f : Vec2 → ℝ := fun x ↦
    if hx : x ∈ TauCeti.closedPolyhedron refNormal refOffset then
      refMorreyContinuousL u ⟨x, hx⟩
    else 0
  have hf_cont : ContinuousOn f (closure (TauCeti.openPolyhedron refNormal refOffset)) := by
    rw [TauCeti.closure_openPolyhedron_eq_closedPolyhedron nonempty_refOpenPolyhedron,
      continuousOn_iff_continuous_domRestrict]
    convert (refMorreyContinuousL u).continuous using 1
    ext z; exact dite_eq_left z.2
  have hu_ae : TauCeti.W1p.value (TauCeti.Wkp.firstOrder 1 u) =ᵐ[
      volume.restrict (TauCeti.openPolyhedron refNormal refOffset)] f := by
    rw [TauCeti.Wkp.value_firstOrder]
    filter_upwards [ae_restrict_mem refOpenPolyhedron.isOpen.measurableSet,
      refMorreyContinuousL_ae_closedPolyhedron u] with x hxΩ hx
    have hxcl : x ∈ TauCeti.closedPolyhedron refNormal refOffset :=
      refOpenPolyhedron_subset_closedPolyhedron hxΩ
    simpa only [f, dite_eq_left hxcl] using (hx hxcl).symm
  filter_upwards [TauCeti.W1p.polyhedronFrontierTrace_ae_eq_of_continuousOn
    (p := 2) (by simp) isBounded_refOpenPolyhedron hf_cont hu_ae] with x hx hxcl
  rw [hx]
  exact dite_eq_left hxcl

end SobolevMorrey

/-! ### 5. Reference Bramble–Hilbert Operator Estimates -/

section BrambleHilbert

variable {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Reference Bramble–Hilbert operator estimate** (explicit-constant form): if a continuous linear
map `L : W^{m, 2}(refOpenPolyhedron) →L[ℝ] Y` vanishes on `P_{m-1}` and `C_DL` is any Deny–Lions
constant on `refOpenPolyhedron`, then `‖L u‖ ≤ (‖L‖ * C_DL) * |u|_{W^{m, 2}}`. -/
theorem norm_apply_le_of_eq_zero_on_polyFunToWkpLM {m : ℕ} {C_DL : ℝ}
    (hDL : ∀ u : TauCeti.Wkp volume refOpenPolyhedron 2 m,
      ∃ q : Module.polyFunSubmodule Vec2 (m - 1),
        ‖u - polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron m (m - 1) q‖ ≤
          C_DL * sobolevSeminorm refOpenPolyhedron m m le_rfl u)
    (L : TauCeti.Wkp volume refOpenPolyhedron 2 m →L[ℝ] Y)
    (hL : ∀ q : Module.polyFunSubmodule Vec2 (m - 1),
      L (polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron m (m - 1) q) = 0)
    (u : TauCeti.Wkp volume refOpenPolyhedron 2 m) :
    ‖L u‖ ≤ (‖L‖ * C_DL) * sobolevSeminorm refOpenPolyhedron m m le_rfl u := by
  obtain ⟨q, hq⟩ := hDL u
  set p := polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron m (m - 1) q
  have hLu : L u = L (u - p) := by rw [map_sub, hL q, sub_zero]
  calc ‖L u‖
      = ‖L (u - p)‖ := congrArg norm hLu
    _ ≤ ‖L‖ * ‖u - p‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (C_DL * sobolevSeminorm refOpenPolyhedron m m le_rfl u) :=
        mul_le_mul_of_nonneg_left hq (norm_nonneg L)
    _ = (‖L‖ * C_DL) * sobolevSeminorm refOpenPolyhedron m m le_rfl u := (mul_assoc _ _ _).symm

/-- **Reference Bramble–Hilbert operator estimate** (`\label{thm:ss-deny-lions}` (iii)): for every
`m ≥ 1` and every continuous linear map `L : W^{m, 2}(refOpenPolyhedron) →L[ℝ] Y` vanishing on
`polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron m (m - 1)`, there exists `C ≥ 0` such
that `‖L u‖ ≤ C * |u|_{W^{m, 2}}` for all `u`. -/
theorem exists_norm_apply_le_sobolevSeminorm_of_eq_zero {m : ℕ} (hm : 1 ≤ m)
    (L : TauCeti.Wkp volume refOpenPolyhedron 2 m →L[ℝ] Y)
    (hL : ∀ q : Module.polyFunSubmodule Vec2 (m - 1),
      L (polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron m (m - 1) q) = 0) :
    ∃ C ≥ 0, ∀ u : TauCeti.Wkp volume refOpenPolyhedron 2 m,
      ‖L u‖ ≤ C * sobolevSeminorm refOpenPolyhedron m m le_rfl u := by
  obtain ⟨C_DL, hC_DL, hDL⟩ := exists_ref_denyLions_const m hm
  exact ⟨‖L‖ * C_DL, mul_nonneg (norm_nonneg L) hC_DL.le,
    norm_apply_le_of_eq_zero_on_polyFunToWkpLM hDL L hL⟩

/-- Full-norm Bramble–Hilbert bound for any continuous linear operator `P` on
`W^{m, 2}(refOpenPolyhedron)` fixing `P_{m-1}`:
`‖u - P u‖ ≤ (1 + ‖P‖) * C_DL * |u|_{W^{m, 2}}`. -/
theorem norm_sub_le_of_fixes_polyFunToWkpLM {m : ℕ} {C_DL : ℝ}
    (hDL : ∀ u : TauCeti.Wkp volume refOpenPolyhedron 2 m,
      ∃ q : Module.polyFunSubmodule Vec2 (m - 1),
        ‖u - polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron m (m - 1) q‖ ≤
          C_DL * sobolevSeminorm refOpenPolyhedron m m le_rfl u)
    (P : TauCeti.Wkp volume refOpenPolyhedron 2 m →L[ℝ]
      TauCeti.Wkp volume refOpenPolyhedron 2 m)
    (hP : ∀ q : Module.polyFunSubmodule Vec2 (m - 1),
      P (polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron m (m - 1) q) =
        polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron m (m - 1) q)
    (u : TauCeti.Wkp volume refOpenPolyhedron 2 m) :
    ‖u - P u‖ ≤ (1 + ‖P‖) * C_DL * sobolevSeminorm refOpenPolyhedron m m le_rfl u := by
  obtain ⟨q, hq⟩ := hDL u
  set p := polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron m (m - 1) q
  have hsub : u - P u = (u - p) - P (u - p) := by
    rw [map_sub, hP q, sub_sub_sub_cancel_right]
  calc ‖u - P u‖
      = ‖(u - p) - P (u - p)‖ := congrArg norm hsub
    _ ≤ ‖u - p‖ + ‖P (u - p)‖ := norm_sub_le _ _
    _ ≤ 1 * ‖u - p‖ + ‖P‖ * ‖u - p‖ := by
        rw [one_mul]; exact add_le_add_right (P.le_opNorm _) _
    _ = (1 + ‖P‖) * ‖u - p‖ := (add_mul 1 ‖P‖ ‖u - p‖).symm
    _ ≤ (1 + ‖P‖) * (C_DL * sobolevSeminorm refOpenPolyhedron m m le_rfl u) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
    _ = (1 + ‖P‖) * C_DL * sobolevSeminorm refOpenPolyhedron m m le_rfl u :=
        (mul_assoc _ _ _).symm

/-- Order-`r` seminorm Bramble–Hilbert bound for any continuous linear operator `P` on
`W^{m, 2}(refOpenPolyhedron)` fixing `P_{m-1}`:
`|u - P u|_{W^{r, 2}} ≤ (1 + ‖P‖) * C_DL * |u|_{W^{m, 2}}`. -/
theorem sobolevSeminorm_sub_le_of_fixes_polyFunToWkpLM {m r : ℕ} (hrm : r ≤ m) {C_DL : ℝ}
    (hDL : ∀ u : TauCeti.Wkp volume refOpenPolyhedron 2 m,
      ∃ q : Module.polyFunSubmodule Vec2 (m - 1),
        ‖u - polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron m (m - 1) q‖ ≤
          C_DL * sobolevSeminorm refOpenPolyhedron m m le_rfl u)
    (P : TauCeti.Wkp volume refOpenPolyhedron 2 m →L[ℝ]
      TauCeti.Wkp volume refOpenPolyhedron 2 m)
    (hP : ∀ q : Module.polyFunSubmodule Vec2 (m - 1),
      P (polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron m (m - 1) q) =
        polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron m (m - 1) q)
    (u : TauCeti.Wkp volume refOpenPolyhedron 2 m) :
    sobolevSeminorm refOpenPolyhedron r m hrm (u - P u) ≤
      (1 + ‖P‖) * C_DL * sobolevSeminorm refOpenPolyhedron m m le_rfl u :=
  (sobolevSeminorm_le_norm refOpenPolyhedron r m hrm (u - P u)).trans
    (norm_sub_le_of_fixes_polyFunToWkpLM hDL P hP u)

/-- Existential Bramble–Hilbert seminorm bound for any continuous linear operator `P` on
`W^{m, 2}(refOpenPolyhedron)` (`m ≥ 1`) fixing `P_{m-1}`. -/
theorem exists_sobolevSeminorm_sub_le_of_fixes_polyFunToWkpLM {m : ℕ} (hm : 1 ≤ m)
    (P : TauCeti.Wkp volume refOpenPolyhedron 2 m →L[ℝ]
      TauCeti.Wkp volume refOpenPolyhedron 2 m)
    (hP : ∀ q : Module.polyFunSubmodule Vec2 (m - 1),
      P (polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron m (m - 1) q) =
        polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron m (m - 1) q) :
    ∃ C > 0, ∀ (u : TauCeti.Wkp volume refOpenPolyhedron 2 m) (r : ℕ) (hrm : r ≤ m),
      sobolevSeminorm refOpenPolyhedron r m hrm (u - P u) ≤
        C * sobolevSeminorm refOpenPolyhedron m m le_rfl u := by
  obtain ⟨C_DL, hC_DL, hDL⟩ := exists_ref_denyLions_const m hm
  exact ⟨(1 + ‖P‖) * C_DL, by positivity, fun u r hrm ↦
    sobolevSeminorm_sub_le_of_fixes_polyFunToWkpLM hrm hDL P hP u⟩

end BrambleHilbert

/-! ### 6. Non-Vacuity and Hypothesis-Necessity Witnesses -/

section Witnesses

private lemma sq_coord_zero_notMem_polyFunSubmodule_one :
    (fun x : Vec2 ↦ (x 0) ^ 2) ∉ Module.polyFunSubmodule Vec2 1 := by
  intro hmem
  rw [polyFunSubmodule_vec2_eq_totalDegreePolySubmodule] at hmem
  have haff : ∀ g ∈ totalDegreePolySubmodule 2 1,
      g (vec2 (-1) 0) + g (vec2 1 0) = 2 * g (vec2 0 0) := by
    intro g hg
    rw [totalDegreePolySubmodule_def] at hg
    refine Submodule.span_induction ?_ (by simp)
      (fun f₁ f₂ _ _ h₁ h₂ ↦ by simp only [Pi.add_apply]; linarith)
      (fun c f₁ _ h₁ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * h₁) hg
    rintro _ ⟨α, hα, rfl⟩
    have hsum : α 0 + α 1 ≤ 1 := by simpa [Fin.sum_univ_two] using hα
    have h01 : (α 0 = 0 ∧ α 1 = 0) ∨ (α 0 = 1 ∧ α 1 = 0) ∨ (α 0 = 0 ∧ α 1 = 1) := by omega
    rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · simp [monomialFun_def, Fin.prod_univ_two, h0, h1]; norm_num
    · simp [monomialFun_def, Fin.prod_univ_two, h0, h1]
    · simp [monomialFun_def, Fin.prod_univ_two, h0, h1]
  have hbad := haff _ hmem
  norm_num at hbad

private lemma sobolevSeminorm_quadratic_witness_pos {f : Vec2 → ℝ}
    (hf_mem : f ∈ Module.polyFunSubmodule Vec2 2)
    (hnot : f ∉ Module.polyFunSubmodule Vec2 1) :
    0 < sobolevSeminorm refOpenPolyhedron 2 2 le_rfl
      (polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron 2 2 ⟨f, hf_mem⟩) := by
  refine lt_of_le_of_ne (sobolevSeminorm_nonneg _ _ _ _ _) (Ne.symm fun h0 ↦ ?_)
  obtain ⟨q, hq⟩ := exists_eq_polyFunToWkpLM_of_sobolevSeminorm_eq_zero
    isPreconnected_refOpenPolyhedron isBounded_refOpenPolyhedron (by omega) h0
  have hq2 := polyFunToWkpLM_inclusion refOpenPolyhedron isBounded_refOpenPolyhedron 2
    (by omega : 1 ≤ 2) q
  rw [← hq2] at hq
  have hinj := polyFunToWkpLM_injective isBounded_refOpenPolyhedron nonempty_refOpenPolyhedron 2 2
    hq
  have hf_eq : f = q.1 := congrArg Subtype.val hinj
  exact hnot (hf_eq ▸ q.2)

private lemma exists_pos_le_norm_sub_of_notMem_range {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →ₗ[ℝ] W) {w₀ : W} (hw₀ : ∀ v : V, L v ≠ w₀) :
    ∃ δ > 0, ∀ v : V, δ ≤ ‖w₀ - L v‖ := by
  let S := LinearMap.range L
  have : FiniteDimensional ℝ S := LinearMap.finiteDimensional_range L
  have hS_closed : IsClosed (S : Set W) := S.isClosed_of_finiteDimensional
  have hnotMem : w₀ ∉ (S : Set W) := by rintro ⟨v, hv⟩; exact hw₀ v hv
  have hδ : 0 < Metric.infDist w₀ (S : Set W) := by
    rw [← hS_closed.closure_eq] at hnotMem
    exact (Metric.infDist_pos_iff_notMem_closure ⟨0, S.zero_mem⟩).mp hnotMem
  refine ⟨Metric.infDist w₀ (S : Set W), hδ, fun v ↦ ?_⟩
  simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (LinearMap.mem_range_self L v)

/-- **Positive quadratic non-vacuity witness**: the quadratic polynomial `x ↦ (x 0) ^ 2` in
`W^{2, 2}(refOpenPolyhedron)` has strictly positive `W^{2, 2}` seminorm and strictly positive
uniform `L^2(refOpenPolyhedron)` distance `δ > 0` from all affine polynomials in
`Module.polyFunSubmodule Vec2 1`. -/
theorem exists_ref_denyLions_quadratic_witness :
    ∃ (u : TauCeti.Wkp volume refOpenPolyhedron 2 2) (δ : ℝ),
      0 < δ ∧
      0 < sobolevSeminorm refOpenPolyhedron 2 2 le_rfl u ∧
      ∀ q : Module.polyFunSubmodule Vec2 1,
        δ ≤ sobolevSeminorm refOpenPolyhedron 0 2 (Nat.zero_le 2)
          (u - polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron 2 1 q) := by
  have hf_mem : (fun x : Vec2 ↦ (x 0) ^ 2) ∈ Module.polyFunSubmodule Vec2 2 := by
    rw [polyFunSubmodule_vec2_eq_totalDegreePolySubmodule]
    have hmon : (fun x : Vec2 ↦ (x 0) ^ 2) = monomialFun ![2, 0] := by
      ext x; simp [monomialFun_def, Fin.prod_univ_two]
    rw [hmon]
    exact monomialFun_mem_totalDegreePolySubmodule (by simp [Fin.sum_univ_two])
  have : FiniteDimensional ℝ (Module.polyFunSubmodule Vec2 1) := by
    rw [polyFunSubmodule_vec2_eq_totalDegreePolySubmodule]
    infer_instance
  let u := polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron 2 2 ⟨_, hf_mem⟩
  let valMap : Module.polyFunSubmodule Vec2 1 →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (refOpenPolyhedron : Set Vec2)) :=
    (TauCeti.Wkp.valueL (mu := volume) (Omega := refOpenPolyhedron) (p := 2) 2).toLinearMap.comp
      (polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron 2 1)
  obtain ⟨δ, hδ, hdist⟩ := exists_pos_le_norm_sub_of_notMem_range valMap
    (w₀ := TauCeti.Wkp.value 2 u) fun q hq ↦ by
      have hq2 := polyFunToWkpLM_inclusion refOpenPolyhedron isBounded_refOpenPolyhedron 2
        (by omega : 1 ≤ 2) q
      have hval_eq : TauCeti.Wkp.value 2
          (polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron 2 2
            (Submodule.inclusion (Module.polyFunSubmodule_mono (by omega : 1 ≤ 2)) q)) =
          TauCeti.Wkp.value 2 u := by
        rw [hq2]
        exact (TauCeti.Wkp.valueL_apply 2 _).symm.trans hq
      have hinj := value_polyFunToWkpLM_injective isBounded_refOpenPolyhedron
        nonempty_refOpenPolyhedron 2 2 hval_eq
      have hf_eq : q.1 = (fun x : Vec2 ↦ (x 0) ^ 2) := congrArg Subtype.val hinj
      exact sq_coord_zero_notMem_polyFunSubmodule_one (hf_eq ▸ q.2)
  refine ⟨u, δ, hδ,
    sobolevSeminorm_quadratic_witness_pos hf_mem sq_coord_zero_notMem_polyFunSubmodule_one,
    fun q ↦ (hdist q).trans_eq ?_⟩
  rw [sobolevSeminorm_zero_order]
  congr 1
  change TauCeti.Wkp.value 2 u -
      TauCeti.Wkp.valueL 2 (polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron 2 1 q) = _
  rw [← TauCeti.Wkp.valueL_apply 2 u, ← map_sub, TauCeti.Wkp.valueL_apply]

/-- **Disconnected-domain counterexample witness**: on the disconnected bounded open set
`U = ball (0, 0) (1/2) ∪ ball (2, 0) (1/2)`, there exists `w ∈ W^{1, 2}(U)` with vanishing `H^1`
seminorm `sobolevSeminorm U 1 1 le_rfl w = 0` that does not agree almost everywhere on `U` with any
polynomial in `Module.polyFunSubmodule Vec2 k` of any degree `k`, showing `IsPreconnected` in
`exists_mem_polyFunSubmodule_of_sobolevSeminorm_eq_zero` is indispensable. -/
theorem exists_not_isPreconnected_seminorm_zero_not_poly :
    ∃ (U : Opens Vec2) (w : TauCeti.Wkp volume U 2 1),
      IsBounded (U : Set Vec2) ∧
      (U : Set Vec2).Nonempty ∧
      ¬ IsPreconnected (U : Set Vec2) ∧
      sobolevSeminorm U 1 1 le_rfl w = 0 ∧
      ∀ (k : ℕ) (q : Module.polyFunSubmodule Vec2 k),
        ¬ ((TauCeti.Wkp.value 1 w : Vec2 → ℝ) =ᵐ[volume.restrict U] q.1) := by
  let B₁ : Set Vec2 := Metric.ball (vec2 0 0) (1 / 2)
  let B₂ : Set Vec2 := Metric.ball (vec2 2 0) (1 / 2)
  have h20 : ‖vec2 2 0 - vec2 0 0‖ = 2 := by
    have hsq : ‖vec2 2 0 - vec2 0 0‖ ^ 2 = 2 ^ 2 := by simp
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hdisj : Disjoint B₁ B₂ := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [Metric.mem_ball, dist_eq_norm] at hx₁ hx₂
    have htri : ‖vec2 2 0 - vec2 0 0‖ ≤ ‖x - vec2 0 0‖ + ‖vec2 2 0 - x‖ := by
      simpa using norm_add_le (x - vec2 0 0) (vec2 2 0 - x)
    rw [norm_sub_rev (vec2 2 0) x] at htri
    linarith
  let U : Opens Vec2 := ⟨B₁ ∪ B₂, isOpen_ball.union isOpen_ball⟩
  have hUb : IsBounded (U : Set Vec2) :=
    (Metric.isBounded_ball (x := vec2 0 0) (r := 1 / 2)).union
      (Metric.isBounded_ball (x := vec2 2 0) (r := 1 / 2))
  have hx₁ : vec2 0 0 ∈ B₁ := Metric.mem_ball_self (by norm_num)
  have hx₂ : vec2 2 0 ∈ B₂ := Metric.mem_ball_self (by norm_num)
  have hnot_conn : ¬ IsPreconnected (U : Set Vec2) := by
    intro hconn
    obtain ⟨z, _, hz₁, hz₂⟩ := hconn B₁ B₂ isOpen_ball isOpen_ball subset_rfl
      ⟨vec2 0 0, Or.inl hx₁, hx₁⟩ ⟨vec2 2 0, Or.inr hx₂, hx₂⟩
    exact Set.disjoint_left.mp hdisj hz₁ hz₂
  let ζ : ContDiffBump (vec2 0 0) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hζ_one : ∀ y ∈ B₁, ζ y = 1 := fun y hy ↦
    ζ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  have hζ_zero : ∀ y ∈ B₂, ζ y = 0 := by
    intro y hy
    apply ζ.zero_of_le_dist
    rw [dist_eq_norm]
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have htri : ‖vec2 2 0 - vec2 0 0‖ ≤ ‖y - vec2 0 0‖ + ‖vec2 2 0 - y‖ := by
      simpa using norm_add_le (y - vec2 0 0) (vec2 2 0 - y)
    rw [norm_sub_rev (vec2 2 0) y] at htri
    change (1 : ℝ) ≤ ‖y - vec2 0 0‖
    linarith
  let w : TauCeti.Wkp volume U 2 1 := smoothToWkp U hUb 1 ζ ζ.contDiff
  have hw_ae : (TauCeti.Wkp.value 1 w : Vec2 → ℝ) =ᵐ[volume.restrict (U : Set Vec2)] ζ :=
    value_smoothToWkp_ae U hUb 1 ζ ζ.contDiff
  have hw_semi : sobolevSeminorm U 1 1 le_rfl w = 0 := by
    have hcd1 : ContDiffOn ℝ 1 (ζ : Vec2 → ℝ) U :=
      ((ζ.contDiff : ContDiff ℝ (⊤ : ℕ∞) (ζ : Vec2 → ℝ)).of_le (by simp)).contDiffOn
    rw [sobolevSeminorm_of_contDiffOn U 1 1 le_rfl w hcd1 hw_ae]
    have hfd0 : EqOn (iteratedFDeriv ℝ 1 (ζ : Vec2 → ℝ)) 0 (U : Set Vec2) := by
      intro x hx
      rcases hx with hxB₁ | hxB₂
      · have hev : (ζ : Vec2 → ℝ) =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hxB₁) hζ_one
        rw [(hev.iteratedFDeriv ℝ 1).eq_of_nhds, iteratedFDeriv_succ_const]
      · have hev : (ζ : Vec2 → ℝ) =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hxB₂) hζ_zero
        rw [(hev.iteratedFDeriv ℝ 1).eq_of_nhds, iteratedFDeriv_succ_const]
    have hae0 : iteratedFDeriv ℝ 1 (ζ : Vec2 → ℝ) =ᵐ[volume.restrict (U : Set Vec2)] 0 := by
      filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx using hfd0 hx
    simp only [lpNorm, eLpNorm_congr_ae hae0, eLpNorm_zero, ENNReal.toReal_zero]
  refine ⟨U, w, hUb, ⟨vec2 0 0, Or.inl hx₁⟩, hnot_conn, hw_semi, fun k q hq_ae ↦ ?_⟩
  have hζq_ae : (ζ : Vec2 → ℝ) =ᵐ[volume.restrict (U : Set Vec2)] q.1 := hw_ae.symm.trans hq_ae
  have hqB₂ : EqOn q.1 0 B₂ := by
    have hae₂ : (q.1 : Vec2 → ℝ) =ᵐ[volume.restrict B₂] (0 : Vec2 → ℝ) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.subset_union_right hζq_ae.symm,
        ae_restrict_mem isOpen_ball.measurableSet] with x hx hxB₂
      exact hx.trans (hζ_zero x hxB₂)
    exact Measure.eqOn_open_of_ae_eq hae₂ isOpen_ball
      (contDiff_of_mem_polyFunSubmodule q.2).continuous.continuousOn continuousOn_const
  have hq0 : q.1 = 0 :=
    FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero
      (by rw [isOpen_ball.interior_eq]; exact ⟨vec2 2 0, hx₂⟩) q.2 hqB₂
  have hqB₁ : EqOn (ζ : Vec2 → ℝ) q.1 B₁ :=
    Measure.eqOn_open_of_ae_eq
      (ae_restrict_of_ae_restrict_of_subset Set.subset_union_left hζq_ae) isOpen_ball
      (ζ.contDiff (n := (⊤ : ℕ∞))).continuous.continuousOn
      (contDiff_of_mem_polyFunSubmodule q.2).continuous.continuousOn
  have h10 := hqB₁ hx₁
  rw [hζ_one _ hx₁, hq0, Pi.zero_apply] at h10
  norm_num at h10

end Witnesses

end FiniteElement.SimplicialSobolev

end
