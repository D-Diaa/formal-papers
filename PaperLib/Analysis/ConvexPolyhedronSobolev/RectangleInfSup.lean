/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetTrace
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Basic

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Continuous Mixed-Boundary Velocity--Pressure LBB Inf--Sup Condition on 2D Rectangles

This module proves the exact continuous velocity--pressure Ladyzhenskaya--Babuška--Brezzi (LBB)
inf--sup condition on any open planar rectangle $\Omega = (0, L) \times (0, d) \subset \mathbb{R}^2$
($L > 0$, $d > 0$) for any componentwise mixed-boundary velocity test space
$Y_S = \{v \in H^1(\Omega)^2 : \forall c \in \{0, 1\},\, \forall i \in S(c),\, T_i(v_c) = 0\}$
whose Dirichlet boundary mask $S : \mathrm{Fin}\,2 \to \mathrm{Set}\,(\mathrm{Fin}\,4)$ satisfies
$S(0) \subseteq \{0, 2, 3\}$ and $S(1) \subseteq \{0\}$ (in particular, the partial-Dirichlet space
with $v = 0$ on the left side $\Gamma_0 = \{0\} \times [0, d]$ and the mixed tangential-Dirichlet
space with $v = 0$ on $\Gamma_0$ and zero tangential velocity $v_0 = 0$ on the horizontal walls
$\Gamma_2 \cup \Gamma_3$, leaving the right side $\Gamma_1 = \{L\} \times [0, d]$ unconstrained),
paired with the full pressure space $Q = L^2(\Omega)$ without any zero-mean restriction. It also
identifies the full-Dirichlet mask $S(c) = \mathrm{univ}$ with $H^1_0(\Omega)^2$.

## Mathematical construction

On finite linear combinations $q_S(x, y) = \sum_{(m, k) \in S} c_{m, k} \sin(m\pi x / L)
\sin(k\pi y / d) = \sum_k q_k(x) \sin(k\pi y / d)$ ($m, k \ge 1$), we solve the exact
one-dimensional ODE $a_k'(x) + \lambda_k a_k(x) = -q_k(x)$ with $a_k(0) = 0$ and
$\lambda_k = k\pi / d$ in closed elementary form, and set
$v_0(x, y) = \sum_k a_k(x) \sin(k\pi y / d)$ and
$v_1(x, y) = -\sum_k a_k(x) \cos(k\pi y / d)$.
This smooth velocity field satisfies $v(0, y) = 0$, $v_0(x, 0) = v_0(x, d) = 0$, and
$\mathrm{div}\,v = -q_S$ pointwise everywhere. Fubini's theorem, $L^2(0, d)$ orthogonality
of $\{\sin(k\pi y / d)\}_{k \ge 1}$ and $\{\cos(k\pi y / d)\}_{k \ge 1}$, and the 1D energy
identity $\int_0^L (a_k'(x)^2 + \lambda_k^2 a_k(x)^2)\,dx = \int_0^L q_k(x)^2\,dx -
\lambda_k a_k(L)^2 \le \int_0^L q_k(x)^2\,dx$ yield the sharp norm bound
$\|v\|_{H^1(\Omega)^2} \le \sqrt{2 + 2 d^2 / \pi^2}\, \|q_S\|_{L^2(\Omega)}$.
Extending this bounded linear operator from the dense sine-mode subspace to all of $L^2(\Omega)$
produces a bounded right inverse $R : L^2(\Omega) \toL[\mathbb{R}] Y_S$ with
$\mathrm{sobolevDivL}(R q) = -q$, from which both the operator-theoretic inf--sup condition
`(rectDivBilin L d S).flip.SatisfiesInfSupWith (rectInfSupConst d)` and its explicit `sSup`
formulation follow immediately.

## Main declarations

* Rectangle half-space presentation and facet geometry: `rectNormal`, `rectThreshold`, `rectOpens`,
  `norm_rectNormal`, `pairwise_ne_rectNormal`, `openPolyhedron_rect_eq`,
  `isBounded_openPolyhedron_rect`, `polyhedronFacet_rect_zero`, `polyhedronFacet_rect_one`,
  `polyhedronFacet_rect_two`, `polyhedronFacet_rect_three`.
* Parameterized facet-trace Dirichlet velocity subspaces: `rectFacetZeroVelSubmodule`,
  `mem_rectFacetZeroVelSubmodule_iff`, `rectFacetZeroVelSubmodule_anti`,
  `isClosed_rectFacetZeroVelSubmodule`, `completeSpace_rectFacetZeroVelSubmodule`,
  `rectTangentialSlipMask`, `rectMixedVelSubmodule`, `mem_rectMixedVelSubmodule_iff`,
  `rectPartialDirichletSubmodule`, `mem_rectPartialDirichletSubmodule_iff`,
  `rectFullDirichletSubmodule`, `mem_rectFullDirichletSubmodule_iff_mem_w1p0`.
* Divergence bilinear form and right inverse: `rectDivBilin`, `rectDivBilin_apply`,
  `rectInfSupConst`, `rectInfSupConst_pos`, `rectDivRightInverse`,
  `sobolevDivL_rectDivRightInverse`, `norm_rectDivRightInverse_le`.
* Continuous LBB inf--sup theorems and non-vacuity witness:
  `rectDivBilin_flip_satisfiesInfSupWith`, `rectDivBilin_infSup_sSup`,
  `rectDivRightInverse_const_one_ne_zero`,
  `rectPartialDirichlet_divBilin_flip_satisfiesInfSupWith`,
  `rectMixedVel_divBilin_flip_satisfiesInfSupWith`.
-/

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Module Set TauCeti TauCeti.PDE
  TopologicalSpace
open scoped ContDiff ENNReal Gradient NNReal Real RealInnerProductSpace Topology

namespace PaperLib.Analysis.ConvexPolyhedronSobolev

/-! ### 1. Rectangle Half-Space Presentation and Facet Geometry -/

section RectangleGeometry

/-- Outward unit normals for the four sides of the planar rectangle `(0, L) × (0, d)`:
`0 ↦ -e₀` (left side `x = 0`), `1 ↦ e₀` (right side `x = L`), `2 ↦ -e₁` (bottom side `y = 0`),
`3 ↦ e₁` (top side `y = d`). -/
@[expose] public def rectNormal : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![-EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ),
    -EuclideanSpace.single 1 (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ)]

@[simp, grind =] public theorem rectNormal_zero :
    rectNormal 0 = -EuclideanSpace.single 0 (1 : ℝ) := by rfl
@[simp, grind =] public theorem rectNormal_one :
    rectNormal 1 = EuclideanSpace.single 0 (1 : ℝ) := by rfl
@[simp, grind =] public theorem rectNormal_two :
    rectNormal 2 = -EuclideanSpace.single 1 (1 : ℝ) := by rfl
@[simp, grind =] public theorem rectNormal_three :
    rectNormal 3 = EuclideanSpace.single 1 (1 : ℝ) := by rfl

/-- Half-space thresholds `![0, L, 0, d]` cutting out the open rectangle `(0, L) × (0, d)` together
with `rectNormal`. -/
@[expose] public def rectThreshold (L d : ℝ) : Fin 4 → ℝ := ![0, L, 0, d]

@[simp, grind =] public theorem rectThreshold_zero (L d : ℝ) : rectThreshold L d 0 = 0 := by rfl
@[simp, grind =] public theorem rectThreshold_one (L d : ℝ) : rectThreshold L d 1 = L := by rfl
@[simp, grind =] public theorem rectThreshold_two (L d : ℝ) : rectThreshold L d 2 = 0 := by rfl
@[simp, grind =] public theorem rectThreshold_three (L d : ℝ) : rectThreshold L d 3 = d := by rfl

/-- The open planar rectangle `(0, L) × (0, d)` bundled as `TopologicalSpace.Opens`. -/
@[expose] public def rectOpens (L d : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  openPolyhedronOpens rectNormal (rectThreshold L d)

/-- Coercion of `rectOpens` to `Set (EuclideanSpace ℝ (Fin 2))`. -/
@[grind =] public theorem coe_rectOpens (L d : ℝ) :
    (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2))) =
      openPolyhedron rectNormal (rectThreshold L d) := by rfl

/-- Every outward normal `rectNormal i` has Euclidean norm `1`. -/
@[simp] public theorem norm_rectNormal (i : Fin 4) : ‖rectNormal i‖ = 1 := by
  fin_cases i <;> simp

/-- The four outward unit normals `rectNormal` are pairwise distinct. -/
public theorem pairwise_ne_rectNormal : Pairwise fun i j : Fin 4 ↦ rectNormal i ≠ rectNormal j := by
  intro i j hij h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  fin_cases i <;> fin_cases j <;> simp at hij h0 h1 <;> linarith

/-- Explicit coordinate characterization of `openPolyhedron rectNormal (rectThreshold L d)` as
`{x ∈ ℝ² | 0 < x 0 ∧ x 0 < L ∧ 0 < x 1 ∧ x 1 < d}`. -/
public theorem openPolyhedron_rect_eq (L d : ℝ) :
    openPolyhedron rectNormal (rectThreshold L d) =
      {x : EuclideanSpace ℝ (Fin 2) | 0 < x 0 ∧ x 0 < L ∧ 0 < x 1 ∧ x 1 < d} := by
  ext x; rw [mem_openPolyhedron_iff, mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨by simpa [EuclideanSpace.inner_single_right] using h 0,
      by simpa [EuclideanSpace.inner_single_right] using h 1,
      by simpa [EuclideanSpace.inner_single_right] using h 2,
      by simpa [EuclideanSpace.inner_single_right] using h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by
    fin_cases i <;> simp [EuclideanSpace.inner_single_right, h0, h1, h2, h3]⟩

private theorem closedPolyhedron_rect_eq (L d : ℝ) :
    closedPolyhedron rectNormal (rectThreshold L d) =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 0 ≤ L ∧ 0 ≤ x 1 ∧ x 1 ≤ d} := by
  ext x; rw [mem_closedPolyhedron_iff, mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨by simpa [EuclideanSpace.inner_single_right] using h 0,
      by simpa [EuclideanSpace.inner_single_right] using h 1,
      by simpa [EuclideanSpace.inner_single_right] using h 2,
      by simpa [EuclideanSpace.inner_single_right] using h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ by
    fin_cases i <;> simp [EuclideanSpace.inner_single_right, h0, h1, h2, h3]⟩

private theorem nonempty_openPolyhedron_rect {L d : ℝ} (hL : 0 < L) (hd : 0 < d) :
    (openPolyhedron rectNormal (rectThreshold L d)).Nonempty := by
  rw [openPolyhedron_rect_eq]
  exact ⟨WithLp.toLp 2 ![L / 2, d / 2],
    show 0 < L / 2 ∧ L / 2 < L ∧ 0 < d / 2 ∧ d / 2 < d from
      ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-- Every open rectangle `openPolyhedron rectNormal (rectThreshold L d)` is bounded in `ℝ²`. -/
public theorem isBounded_openPolyhedron_rect (L d : ℝ) :
    IsBounded (openPolyhedron rectNormal (rectThreshold L d)) := by
  rw [openPolyhedron_rect_eq]
  refine isBounded_iff_forall_norm_le.2 ⟨Real.sqrt (L ^ 2 + d ^ 2), fun x hx ↦ ?_⟩
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_sqrt ?_
  rw [Real.norm_of_nonneg hx.1.le, Real.norm_of_nonneg hx.2.2.1.le]
  nlinarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]

/-- Facet `0` (left vertical side) of `(0, L) × (0, d)` is
`{x ∈ ℝ² | x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ d}`. -/
public theorem polyhedronFacet_rect_zero {L d : ℝ} (hL : 0 < L) (hd : 0 < d) :
    polyhedronFacet rectNormal (rectThreshold L d) 0 =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ d} := by
  rw [polyhedronFacet_eq_closedPolyhedron_inter (nonempty_openPolyhedron_rect hL hd),
    closedPolyhedron_rect_eq]; ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_polyhedronHyperplane_iff, rectNormal_zero,
    rectThreshold_zero, inner_neg_right, EuclideanSpace.inner_single_right, one_mul, neg_eq_zero]
  exact ⟨fun ⟨h, h0⟩ ↦ ⟨h0, h.2.2⟩, fun ⟨h0, h1, h2⟩ ↦ ⟨⟨h0.ge, h0 ▸ hL.le, h1, h2⟩, h0⟩⟩

/-- Facet `1` (right vertical side) of `(0, L) × (0, d)` is
`{x ∈ ℝ² | x 0 = L ∧ 0 ≤ x 1 ∧ x 1 ≤ d}`. -/
public theorem polyhedronFacet_rect_one {L d : ℝ} (hL : 0 < L) (hd : 0 < d) :
    polyhedronFacet rectNormal (rectThreshold L d) 1 =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = L ∧ 0 ≤ x 1 ∧ x 1 ≤ d} := by
  rw [polyhedronFacet_eq_closedPolyhedron_inter (nonempty_openPolyhedron_rect hL hd),
    closedPolyhedron_rect_eq]; ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_polyhedronHyperplane_iff, rectNormal_one,
    rectThreshold_one, EuclideanSpace.inner_single_right, one_mul]
  exact ⟨fun ⟨h, h0⟩ ↦ ⟨h0, h.2.2⟩, fun ⟨h0, h1, h2⟩ ↦ ⟨⟨h0 ▸ hL.le, h0.le, h1, h2⟩, h0⟩⟩

/-- Facet `2` (bottom horizontal side) of `(0, L) × (0, d)` is
`{x ∈ ℝ² | 0 ≤ x 0 ∧ x 0 ≤ L ∧ x 1 = 0}`. -/
public theorem polyhedronFacet_rect_two {L d : ℝ} (hL : 0 < L) (hd : 0 < d) :
    polyhedronFacet rectNormal (rectThreshold L d) 2 =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 0 ≤ L ∧ x 1 = 0} := by
  rw [polyhedronFacet_eq_closedPolyhedron_inter (nonempty_openPolyhedron_rect hL hd),
    closedPolyhedron_rect_eq]; ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_polyhedronHyperplane_iff, rectNormal_two,
    rectThreshold_two, inner_neg_right, EuclideanSpace.inner_single_right, one_mul, neg_eq_zero]
  exact ⟨fun ⟨h, h2⟩ ↦ ⟨h.1, h.2.1, h2⟩, fun ⟨h0, h1, h2⟩ ↦ ⟨⟨h0, h1, h2.ge, h2 ▸ hd.le⟩, h2⟩⟩

/-- Facet `3` (top horizontal side) of `(0, L) × (0, d)` is
`{x ∈ ℝ² | 0 ≤ x 0 ∧ x 0 ≤ L ∧ x 1 = d}`. -/
public theorem polyhedronFacet_rect_three {L d : ℝ} (hL : 0 < L) (hd : 0 < d) :
    polyhedronFacet rectNormal (rectThreshold L d) 3 =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 0 ≤ L ∧ x 1 = d} := by
  rw [polyhedronFacet_eq_closedPolyhedron_inter (nonempty_openPolyhedron_rect hL hd),
    closedPolyhedron_rect_eq]; ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_polyhedronHyperplane_iff, rectNormal_three,
    rectThreshold_three, EuclideanSpace.inner_single_right, one_mul]
  exact ⟨fun ⟨h, h2⟩ ↦ ⟨h.1, h.2.1, h2⟩, fun ⟨h0, h1, h2⟩ ↦ ⟨⟨h0, h1, h2 ▸ hd.le, h2.le⟩, h2⟩⟩

end RectangleGeometry

/-! ### 2. Parameterized Facet-Trace Dirichlet Velocity Subspaces and Divergence Form -/

section MixedSubspaces

/-- Componentwise mixed Dirichlet facet-trace subspace of `H¹((0, L) × (0, d))²` determined by a
family `S : Fin 2 → Set (Fin 4)` prescribing, for each velocity component `c : Fin 2`, the facets
`i ∈ S c` on which the facet trace `T_i(u_c)` vanishes:
`{u ∈ H¹(Ω)² | ∀ c : Fin 2, ∀ i ∈ S c, T_i(u c) = 0}`. -/
@[expose] public def rectFacetZeroVelSubmodule (L d : ℝ) (S : Fin 2 → Set (Fin 4)) :
    Submodule ℝ (SobolevH1Vec (rectOpens L d)) :=
  ⨅ (c : Fin 2) (i : Fin 4) (_ : i ∈ S c),
    ((W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_openPolyhedron_rect L d) i).comp
      (PiLp.proj 2 (fun _ : Fin 2 ↦ W1p volume (rectOpens L d) 2) c)).ker

/-- Membership characterization for `rectFacetZeroVelSubmodule`. -/
public theorem mem_rectFacetZeroVelSubmodule_iff (L d : ℝ) (S : Fin 2 → Set (Fin 4))
    (u : SobolevH1Vec (rectOpens L d)) :
    u ∈ rectFacetZeroVelSubmodule L d S ↔
      ∀ c : Fin 2, ∀ i ∈ S c,
        W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_openPolyhedron_rect L d) i (u c) = 0 := by
  simp only [rectFacetZeroVelSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]; rfl

/-- Antitonicity of `rectFacetZeroVelSubmodule` with respect to the facet mask `S`: imposing fewer
vanishing trace conditions yields a larger velocity subspace. -/
public theorem rectFacetZeroVelSubmodule_anti (L d : ℝ) {S₁ S₂ : Fin 2 → Set (Fin 4)}
    (hS : ∀ c, S₁ c ⊆ S₂ c) :
    rectFacetZeroVelSubmodule L d S₂ ≤ rectFacetZeroVelSubmodule L d S₁ := fun u hu ↦
  (mem_rectFacetZeroVelSubmodule_iff L d S₁ u).2 fun c i hi ↦
    (mem_rectFacetZeroVelSubmodule_iff L d S₂ u).1 hu c i (hS c hi)

/-- `rectFacetZeroVelSubmodule L d S` is a closed subspace of `SobolevH1Vec (rectOpens L d)`. -/
public theorem isClosed_rectFacetZeroVelSubmodule (L d : ℝ) (S : Fin 2 → Set (Fin 4)) :
    IsClosed (rectFacetZeroVelSubmodule L d S : Set (SobolevH1Vec (rectOpens L d))) := by
  have hset : (rectFacetZeroVelSubmodule L d S : Set (SobolevH1Vec (rectOpens L d))) =
      ⋂ c : Fin 2, ⋂ i : Fin 4, ⋂ (_ : i ∈ S c),
        (((W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
              (isBounded_openPolyhedron_rect L d) i).comp
          (PiLp.proj 2 (fun _ : Fin 2 ↦ W1p volume (rectOpens L d) 2) c)).ker :
            Set (SobolevH1Vec (rectOpens L d))) := by
    ext u; simp only [SetLike.mem_coe, mem_rectFacetZeroVelSubmodule_iff, mem_iInter,
      LinearMap.mem_ker]; rfl
  rw [hset]
  exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    ContinuousLinearMap.isClosed_ker _

/-- `rectFacetZeroVelSubmodule L d S` is a complete Hilbert subspace of
`SobolevH1Vec (rectOpens L d)`. -/
public instance completeSpace_rectFacetZeroVelSubmodule (L d : ℝ) (S : Fin 2 → Set (Fin 4)) :
    CompleteSpace (rectFacetZeroVelSubmodule L d S) :=
  (isClosed_rectFacetZeroVelSubmodule L d S).completeSpace_coe

/-- Boundary mask enforcing full Dirichlet vanishing on the left vertical side `Γ₀` (`x = 0`) and
zero tangential velocity (`u₀ = 0`) on the bottom and top horizontal sides `Γ₂ ∪ Γ₃` (`y ∈ {0, d}`),
leaving the right vertical side `Γ₁` (`x = L`) unconstrained. -/
@[expose] public def rectTangentialSlipMask : Fin 2 → Set (Fin 4) :=
  fun c ↦ if c = 0 then ({0, 2, 3} : Set (Fin 4)) else ({0} : Set (Fin 4))

/-- The mixed tangential-Dirichlet velocity space on `(0, L) × (0, d)`:
`{u ∈ H¹(Ω)² | T₀(u₀) = 0, T₀(u₁) = 0, T₂(u₀) = 0, T₃(u₀) = 0}`. -/
public abbrev rectMixedVelSubmodule (L d : ℝ) : Submodule ℝ (SobolevH1Vec (rectOpens L d)) :=
  rectFacetZeroVelSubmodule L d rectTangentialSlipMask

private lemma forall_rectTangentialSlipMask_iff (P : Fin 2 → Fin 4 → Prop) :
    (∀ c, ∀ i ∈ rectTangentialSlipMask c, P c i) ↔ P 0 0 ∧ P 1 0 ∧ P 0 2 ∧ P 0 3 := by
  refine ⟨fun h ↦ ⟨h 0 0 (by simp [rectTangentialSlipMask]),
      h 1 0 (by simp [rectTangentialSlipMask]), h 0 2 (by simp [rectTangentialSlipMask]),
      h 0 3 (by simp [rectTangentialSlipMask])⟩, fun ⟨h00, h01, h20, h30⟩ c i hi ↦ ?_⟩
  by_cases hc : c = 0
  · subst hc; simp only [rectTangentialSlipMask, ↓reduceIte, mem_insert_iff,
      mem_singleton_iff] at hi
    rcases hi with rfl | rfl | rfl <;> assumption
  · have hc1 : c = 1 := by omega
    subst hc1; simp only [rectTangentialSlipMask, hc, ↓reduceIte, mem_singleton_iff] at hi
    subst hi; exact h01

/-- Membership characterization for `rectMixedVelSubmodule`. -/
public theorem mem_rectMixedVelSubmodule_iff (L d : ℝ) (u : SobolevH1Vec (rectOpens L d)) :
    u ∈ rectMixedVelSubmodule L d ↔
      W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_openPolyhedron_rect L d) 0 (u 0) = 0 ∧
        W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_openPolyhedron_rect L d) 0 (u 1) = 0 ∧
        W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_openPolyhedron_rect L d) 2 (u 0) = 0 ∧
        W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_openPolyhedron_rect L d) 3 (u 0) = 0 :=
  (mem_rectFacetZeroVelSubmodule_iff L d rectTangentialSlipMask u).trans
    (forall_rectTangentialSlipMask_iff fun c i ↦
      W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
        (isBounded_openPolyhedron_rect L d) i (u c) = 0)

/-- Canonical partial-Dirichlet Stokes velocity space `{u ∈ H¹(Ω)² | T₀(u₀) = 0, T₀(u₁) = 0}`
vanishing on the left vertical side `Γ₀` (`x = 0`) and unconstrained on the remaining sides. -/
public abbrev rectPartialDirichletSubmodule (L d : ℝ) :
    Submodule ℝ (SobolevH1Vec (rectOpens L d)) :=
  rectFacetZeroVelSubmodule L d (fun _ ↦ {0})

/-- Membership characterization for `rectPartialDirichletSubmodule`. -/
public theorem mem_rectPartialDirichletSubmodule_iff (L d : ℝ)
    (u : SobolevH1Vec (rectOpens L d)) :
    u ∈ rectPartialDirichletSubmodule L d ↔
      W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
          (isBounded_openPolyhedron_rect L d) 0 (u 0) = 0 ∧
        W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
            (isBounded_openPolyhedron_rect L d) 0 (u 1) = 0 := by
  rw [mem_rectFacetZeroVelSubmodule_iff]
  refine ⟨fun h ↦ ⟨h 0 0 rfl, h 1 0 rfl⟩, fun ⟨h0, h1⟩ c i hi ↦ ?_⟩
  simp only [mem_singleton_iff] at hi; subst hi
  by_cases hc : c = 0
  · subst hc; exact h0
  · have hc1 : c = 1 := by omega
    subst hc1; exact h1

/-- Canonical full-Dirichlet Stokes velocity space `{u ∈ H¹(Ω)² | ∀ c i, T_i(u c) = 0}` on
`(0, L) × (0, d)`. -/
public abbrev rectFullDirichletSubmodule (L d : ℝ) :
    Submodule ℝ (SobolevH1Vec (rectOpens L d)) :=
  rectFacetZeroVelSubmodule L d (fun _ ↦ Set.univ)

/-- The full-Dirichlet facet-trace subspace `rectFullDirichletSubmodule L d` coincides with
componentwise `H¹₀(Ω)²` (`w1p0Submodule`). -/
public theorem mem_rectFullDirichletSubmodule_iff_mem_w1p0 (L d : ℝ)
    (u : SobolevH1Vec (rectOpens L d)) :
    u ∈ rectFullDirichletSubmodule L d ↔
      ∀ c : Fin 2, u c ∈ w1p0Submodule volume (rectOpens L d) 2 := by
  rw [mem_rectFacetZeroVelSubmodule_iff]
  refine forall_congr' fun c ↦ ?_
  simp only [mem_univ, true_implies]
  exact (W1p.mem_w1p0Submodule_openPolyhedron_iff_forall_polyhedronFacetTrace_eq_zero
    (p := 2) ENNReal.ofNat_ne_top (isBounded_openPolyhedron_rect L d) (u c)).symm

/-- The continuous divergence bilinear form `b(v, q) = -⟪sobolevDivL v, q⟫_ℝ` pairing
`rectFacetZeroVelSubmodule L d S` with `L²(rectOpens L d)`. -/
@[expose] public def rectDivBilin (L d : ℝ) (S : Fin 2 → Set (Fin 4)) :
    rectFacetZeroVelSubmodule L d S →L[ℝ]
      Lp ℝ 2 (volume.restrict (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))) →L[ℝ] ℝ :=
  -(innerSL ℝ).comp (sobolevDivL.comp (rectFacetZeroVelSubmodule L d S).subtypeL)

@[simp, grind =] public theorem rectDivBilin_apply (L d : ℝ) (S : Fin 2 → Set (Fin 4))
    (v : rectFacetZeroVelSubmodule L d S)
    (q : Lp ℝ 2 (volume.restrict (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2))))) :
    rectDivBilin L d S v q = -⟪sobolevDivL (v : SobolevH1Vec (rectOpens L d)), q⟫_ℝ := by rfl

/-- The explicit continuous velocity--pressure inf--sup constant
`β(d) = (√(2 + 2 d² / π²))⁻¹` on `(0, L) × (0, d)`. -/
@[expose] public def rectInfSupConst (d : ℝ) : ℝ :=
  (Real.sqrt (2 + 2 * d ^ 2 / Real.pi ^ 2))⁻¹

/-- Positivity of the rectangle inf--sup constant `rectInfSupConst d` for every `d : ℝ`. -/
public theorem rectInfSupConst_pos (d : ℝ) : 0 < rectInfSupConst d := by
  unfold rectInfSupConst; positivity

end MixedSubspaces

/-! ### 3. Elementary 1D Trigonometric Orthogonality and ODE Right-Inverse Modes -/

section ModeConstruction

private lemma intervalIntegral_cos_int_mul_pi_div_eq_zero {d : ℝ} (hd : 0 < d) {n : ℤ}
    (hn : n ≠ 0) :
    ∫ y in (0 : ℝ)..d, Real.cos ((n : ℝ) * π * y / d) = 0 := by
  have hc : (n : ℝ) * π / d ≠ 0 :=
    div_ne_zero (mul_ne_zero (Int.cast_ne_zero.2 hn) Real.pi_ne_zero) hd.ne'
  have hfun : (fun y : ℝ ↦ Real.cos ((n : ℝ) * π * y / d)) =
      fun y ↦ Real.cos (((n : ℝ) * π / d) * y) := by ext y; ring_nf
  rw [hfun, intervalIntegral.integral_comp_mul_left (fun t ↦ Real.cos t) hc,
    integral_cos, mul_zero, Real.sin_zero, sub_zero]
  have hmul : (n : ℝ) * π / d * d = (n : ℝ) * π := by field_simp [hd.ne']
  rw [hmul, Real.sin_int_mul_pi, smul_zero]

private lemma integral_trig_mul_trig_Ioo {d : ℝ} (hd : 0 < d) {k j : ℕ} (hk : 0 < k) (hj : 0 < j)
    (s : ℝ) (f : ℝ → ℝ)
    (hf : ∀ y, f y = (1 / 2 : ℝ) * Real.cos (((k : ℝ) - j) * π * y / d) +
      s * ((1 / 2 : ℝ) * Real.cos (((k : ℝ) + j) * π * y / d))) :
    ∫ y in Ioo (0 : ℝ) d, f y = if k = j then d / 2 else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hd.le]
  simp_rw [hf]
  have hint (c : ℝ) : IntervalIntegrable (fun y ↦ (1 / 2 : ℝ) * Real.cos (c * π * y / d))
      volume 0 d := (by fun_prop : Continuous _).intervalIntegrable 0 d
  have hplus : ∫ y in (0 : ℝ)..d, s * ((1 / 2 : ℝ) * Real.cos (((k : ℝ) + j) * π * y / d)) = 0 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      show ((k : ℝ) + j) = (((k : ℤ) + j : ℤ) : ℝ) by push_cast; rfl,
      intervalIntegral_cos_int_mul_pi_div_eq_zero hd (by omega), mul_zero, mul_zero]
  rw [intervalIntegral.integral_add (hint _) ((hint _).const_mul s), hplus, add_zero]
  split_ifs with hkj
  · subst hkj
    simp only [sub_self, zero_mul, zero_div, Real.cos_zero, mul_one,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  · rw [intervalIntegral.integral_const_mul,
      show ((k : ℝ) - j) = (((k : ℤ) - j : ℤ) : ℝ) by push_cast; rfl,
      intervalIntegral_cos_int_mul_pi_div_eq_zero hd (by omega), mul_zero]

private lemma integral_sin_mul_sin_Ioo {d : ℝ} (hd : 0 < d) {k j : ℕ} (hk : 0 < k) (hj : 0 < j) :
    ∫ y in Ioo (0 : ℝ) d, Real.sin (k * π * y / d) * Real.sin (j * π * y / d) =
      if k = j then d / 2 else 0 :=
  integral_trig_mul_trig_Ioo hd hk hj (-1) _ fun y ↦ by
    have h1 : ((k : ℝ) - j) * π * y / d = k * π * y / d - j * π * y / d := by ring
    have h2 : ((k : ℝ) + j) * π * y / d = k * π * y / d + j * π * y / d := by ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]; ring

private lemma integral_cos_mul_cos_Ioo {d : ℝ} (hd : 0 < d) {k j : ℕ} (hk : 0 < k) (hj : 0 < j) :
    ∫ y in Ioo (0 : ℝ) d, Real.cos (k * π * y / d) * Real.cos (j * π * y / d) =
      if k = j then d / 2 else 0 :=
  integral_trig_mul_trig_Ioo hd hk hj 1 _ fun y ↦ by
    have h1 : ((k : ℝ) - j) * π * y / d = k * π * y / d - j * π * y / d := by ring
    have h2 : ((k : ℝ) + j) * π * y / d = k * π * y / d + j * π * y / d := by ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]; ring

private abbrev PosNat := {n : ℕ // 0 < n}

private def rectOmega (L : ℝ) (m : PosNat) : ℝ := (m : ℕ) * π / L
private def rectLambda (d : ℝ) (k : PosNat) : ℝ := (k : ℕ) * π / d

private lemma rectLambda_pos {d : ℝ} (hd : 0 < d) (k : PosNat) : 0 < rectLambda d k :=
  div_pos (mul_pos (Nat.cast_pos.2 k.2) Real.pi_pos) hd

private lemma pi_div_le_rectLambda {d : ℝ} (hd : 0 < d) (k : PosNat) : π / d ≤ rectLambda d k := by
  have hk1 : (1 : ℝ) ≤ (k : ℕ) := by exact_mod_cast k.2
  exact div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_right hk1 Real.pi_pos.le)
    hd.le

private def modeAmp (L d : ℝ) (m k : PosNat) (x : ℝ) : ℝ :=
  -(rectLambda d k * Real.sin (rectOmega L m * x) - rectOmega L m * Real.cos (rectOmega L m * x) +
      rectOmega L m * Real.exp (-rectLambda d k * x)) /
    (rectLambda d k ^ 2 + rectOmega L m ^ 2)

private def modeAmpDeriv (L d : ℝ) (m k : PosNat) (x : ℝ) : ℝ :=
  -(rectLambda d k * rectOmega L m * Real.cos (rectOmega L m * x) +
      rectOmega L m ^ 2 * Real.sin (rectOmega L m * x) -
      rectLambda d k * rectOmega L m * Real.exp (-rectLambda d k * x)) /
    (rectLambda d k ^ 2 + rectOmega L m ^ 2)

private lemma modeAmp_zero (L d : ℝ) (m k : PosNat) : modeAmp L d m k 0 = 0 := by simp [modeAmp]
private lemma contDiff_modeAmp (L d : ℝ) (m k : PosNat) :
    ContDiff ℝ (⊤ : ℕ∞) (modeAmp L d m k) := by unfold modeAmp; fun_prop

private lemma hasDerivAt_modeAmp (L d : ℝ) (m k : PosNat) (x : ℝ) :
    HasDerivAt (modeAmp L d m k) (modeAmpDeriv L d m k x) x := by
  unfold modeAmp modeAmpDeriv; set w := rectOmega L m; set lam := rectLambda d k
  have hsin : HasDerivAt (fun t ↦ lam * Real.sin (w * t)) (lam * (Real.cos (w * x) * w)) x := by
    simpa [mul_one] using (((hasDerivAt_id x).const_mul w).sin).const_mul lam
  have hcos : HasDerivAt (fun t ↦ w * Real.cos (w * t)) (w * (-Real.sin (w * x) * w)) x := by
    simpa [mul_one] using (((hasDerivAt_id x).const_mul w).cos).const_mul w
  have hexp :
      HasDerivAt (fun t ↦ w * Real.exp (-lam * t)) (w * (Real.exp (-lam * x) * (-lam))) x := by
    simpa [mul_one] using (((hasDerivAt_id x).const_mul (-lam)).exp).const_mul w
  convert (((hsin.sub hcos).add hexp).neg.div_const (lam ^ 2 + w ^ 2)) using 1; ring

private lemma modeAmp_ode (L : ℝ) {d : ℝ} (hd : 0 < d) (m k : PosNat) (x : ℝ) :
    modeAmpDeriv L d m k x + rectLambda d k * modeAmp L d m k x =
      -Real.sin (rectOmega L m * x) := by
  unfold modeAmp modeAmpDeriv; set w := rectOmega L m; set lam := rectLambda d k
  have hden : lam ^ 2 + w ^ 2 ≠ 0 := by have hlam : 0 < lam := rectLambda_pos hd k; positivity
  field_simp [hden]; ring

private def rectPressureMode (L d : ℝ) (mk : PosNat × PosNat) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (rectOmega L mk.1 * p 0) * Real.sin (rectLambda d mk.2 * p 1)

private def rectVelMode1 (L d : ℝ) (mk : PosNat × PosNat) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  modeAmp L d mk.1 mk.2 (p 0) * Real.sin (rectLambda d mk.2 * p 1)

private def rectVelMode2 (L d : ℝ) (mk : PosNat × PosNat) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -modeAmp L d mk.1 mk.2 (p 0) * Real.cos (rectLambda d mk.2 * p 1)

private lemma contDiff_coord (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma contDiff_rectPressureMode (L d : ℝ) (mk : PosNat × PosNat) :
    ContDiff ℝ (⊤ : ℕ∞) (rectPressureMode L d mk) :=
  (((contDiff_const.mul (contDiff_coord 0)).sin)).mul ((contDiff_const.mul (contDiff_coord 1)).sin)

private lemma contDiff_rectVelMode1 (L d : ℝ) (mk : PosNat × PosNat) :
    ContDiff ℝ (⊤ : ℕ∞) (rectVelMode1 L d mk) :=
  ((contDiff_modeAmp L d mk.1 mk.2).comp (contDiff_coord 0)).mul
    ((contDiff_const.mul (contDiff_coord 1)).sin)

private lemma contDiff_rectVelMode2 (L d : ℝ) (mk : PosNat × PosNat) :
    ContDiff ℝ (⊤ : ℕ∞) (rectVelMode2 L d mk) :=
  ((contDiff_modeAmp L d mk.1 mk.2).comp (contDiff_coord 0)).neg.mul
    ((contDiff_const.mul (contDiff_coord 1)).cos)

private lemma hasGradientAt_sep {g h : ℝ → ℝ} {g' h' : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hg : HasDerivAt g g' (p 0)) (hh : HasDerivAt h h' (p 1)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ g (z 0) * h (z 1))
      (WithLp.toLp 2 ![g' * h (p 1), g (p 0) * h']) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ g (z 0))
      (g' • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p :=
    hg.comp_hasFDerivAt p (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ h (z 1))
      (h' • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p :=
    hh.comp_hasFDerivAt p (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  convert h0.mul h1 using 1; ext v
  simp only [toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_two]
  change v 0 * (g' * h (p 1)) + v 1 * (g (p 0) * h') =
    g (p 0) * (h' * v 1) + h (p 1) * (g' * v 0)
  ring

private lemma gradient_rectVelMode1 (L d : ℝ) (mk : PosNat × PosNat)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ∇ (rectVelMode1 L d mk) p =
      WithLp.toLp 2
        ![modeAmpDeriv L d mk.1 mk.2 (p 0) * Real.sin (rectLambda d mk.2 * p 1),
          modeAmp L d mk.1 mk.2 (p 0) *
            (Real.cos (rectLambda d mk.2 * p 1) * rectLambda d mk.2)] :=
  (hasGradientAt_sep (hasDerivAt_modeAmp L d mk.1 mk.2 (p 0))
    (by simpa [mul_one] using ((hasDerivAt_id (p 1)).const_mul (rectLambda d mk.2)).sin)).gradient

private lemma gradient_rectVelMode2 (L d : ℝ) (mk : PosNat × PosNat)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ∇ (rectVelMode2 L d mk) p =
      WithLp.toLp 2
        ![-modeAmpDeriv L d mk.1 mk.2 (p 0) * Real.cos (rectLambda d mk.2 * p 1),
          -modeAmp L d mk.1 mk.2 (p 0) *
            (-Real.sin (rectLambda d mk.2 * p 1) * rectLambda d mk.2)] := by
  have hg : HasDerivAt (fun x ↦ -modeAmp L d mk.1 mk.2 x)
      (-modeAmpDeriv L d mk.1 mk.2 (p 0)) (p 0) :=
    (hasDerivAt_modeAmp L d mk.1 mk.2 (p 0)).neg
  have hh : HasDerivAt (fun y ↦ Real.cos (rectLambda d mk.2 * y))
      (-Real.sin (rectLambda d mk.2 * p 1) * rectLambda d mk.2) (p 1) := by
    simpa [mul_one] using ((hasDerivAt_id (p 1)).const_mul (rectLambda d mk.2)).cos
  exact (hasGradientAt_sep hg hh).gradient

private def rectProdEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)

private lemma rectProdEquiv_apply (p : EuclideanSpace ℝ (Fin 2)) :
    rectProdEquiv p = (p 0, p 1) := rfl

private lemma rectProdEquiv_symm_apply (z : ℝ × ℝ) :
    rectProdEquiv.symm z = WithLp.toLp 2 ![z.1, z.2] := by ext i; fin_cases i <;> rfl

private lemma measurePreserving_rectProdEquiv (L d : ℝ) :
    MeasurePreserving rectProdEquiv
      (volume.restrict (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2))))
      ((volume.restrict (Ioo (0 : ℝ) L)).prod (volume.restrict (Ioo (0 : ℝ) d))) := by
  have hmp_global : MeasurePreserving rectProdEquiv (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hpre : rectProdEquiv ⁻¹' (Ioo (0 : ℝ) L ×ˢ Ioo (0 : ℝ) d) =
      (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext p; rw [coe_rectOpens, openPolyhedron_rect_eq]
    simp only [mem_preimage, mem_prod, mem_Ioo, rectProdEquiv_apply, mem_ofPred_eq]; tauto
  rw [Measure.prod_restrict, ← hpre]
  exact hmp_global.restrict_preimage (measurableSet_Ioo.prod measurableSet_Ioo)

private lemma integral_rectOpens_eq_iterated {L d : ℝ} (f : ℝ → ℝ → ℝ)
    (hf : Integrable (fun z : ℝ × ℝ ↦ f z.1 z.2)
      ((volume.restrict (Ioo (0 : ℝ) L)).prod (volume.restrict (Ioo (0 : ℝ) d)))) :
    ∫ p in (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2))), f (p 0) (p 1) =
      ∫ x in Ioo (0 : ℝ) L, ∫ y in Ioo (0 : ℝ) d, f x y := by
  have h1 : ∫ p in (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2))), f (p 0) (p 1) =
      ∫ z, f z.1 z.2 ∂((volume.restrict (Ioo (0 : ℝ) L)).prod
        (volume.restrict (Ioo (0 : ℝ) d))) := by
    simpa [rectProdEquiv_apply] using
      (measurePreserving_rectProdEquiv L d).integral_comp rectProdEquiv.measurableEmbedding
        (fun z : ℝ × ℝ ↦ f z.1 z.2)
  rw [h1, integral_prod _ hf]

private lemma integrable_Ioo_of_continuous {a : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable g (volume.restrict (Ioo (0 : ℝ) a)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) a)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable M ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun x hx ↦ hM x (Ioo_subset_Icc_self hx)

private lemma integrable_prod_Ioo_of_continuous {L d : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : Continuous fun z : ℝ × ℝ ↦ g z.1 z.2) :
    Integrable (fun z : ℝ × ℝ ↦ g z.1 z.2)
      ((volume.restrict (Ioo (0 : ℝ) L)).prod (volume.restrict (Ioo (0 : ℝ) d))) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) L)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) d)) :=
    isFiniteMeasure_restrict.2 (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable M ?_
  rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)]
  exact Eventually.of_forall fun z hz ↦ hM z ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩

private lemma integrable_rectOpens_of_continuous {L d : ℝ} {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : Continuous g) :
    Integrable g (volume.restrict (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have : IsFiniteMeasure (volume.restrict (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.2 (isBounded_openPolyhedron_rect L d).measure_lt_top.ne
  obtain ⟨M, hM⟩ :=
    (isBounded_openPolyhedron_rect L d).isCompact_closure.exists_bound_of_continuousOn
      hg.continuousOn
  refine Integrable.of_bound hg.aestronglyMeasurable M ?_
  rw [ae_restrict_iff' (rectOpens L d).isOpen.measurableSet]
  exact Eventually.of_forall fun p hp ↦ hM p (subset_closure hp)

private lemma integral_sq_sum_trig_rectOpens {L d : ℝ} (trig : ℝ → ℝ)
    (htrig_cont : Continuous trig)
    (horth : ∀ k j : PosNat, ∫ y in Ioo (0 : ℝ) d,
      trig (rectLambda d k * y) * trig (rectLambda d j * y) = if k = j then d / 2 else 0)
    (K : Finset PosNat) (c : PosNat → ℝ → ℝ) (hc : ∀ k, Continuous (c k)) :
    ∫ p in (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2))),
        (∑ k ∈ K, c k (p 0) * trig (rectLambda d k * p 1)) ^ 2 =
      (d / 2) * ∑ k ∈ K, ∫ x in Ioo (0 : ℝ) L, (c k x) ^ 2 := by
  classical
  let f : ℝ → ℝ → ℝ := fun x y ↦ (∑ k ∈ K, c k x * trig (rectLambda d k * y)) ^ 2
  have hcont : Continuous fun z : ℝ × ℝ ↦ f z.1 z.2 :=
    (continuous_finsetSum K fun k _ ↦
      ((hc k).comp continuous_fst).mul
        (htrig_cont.comp (continuous_const.mul continuous_snd))).pow 2
  rw [show (∫ p in (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2))),
      (∑ k ∈ K, c k (p 0) * trig (rectLambda d k * p 1)) ^ 2) =
      ∫ x in Ioo (0 : ℝ) L, ∫ y in Ioo (0 : ℝ) d, f x y from
    integral_rectOpens_eq_iterated f (integrable_prod_Ioo_of_continuous hcont)]
  have hinner : ∀ x : ℝ, ∫ y in Ioo (0 : ℝ) d, f x y = (d / 2) * ∑ k ∈ K, (c k x) ^ 2 := fun x ↦ by
    have hexp : ∀ y : ℝ, f x y = ∑ k ∈ K, ∑ j ∈ K, (c k x * c j x) *
        (trig (rectLambda d k * y) * trig (rectLambda d j * y)) := fun y ↦ by
      dsimp only [f]; rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexp]
    have hint (k j : PosNat) : Integrable (fun y : ℝ ↦ (c k x * c j x) *
        (trig (rectLambda d k * y) * trig (rectLambda d j * y)))
        (volume.restrict (Ioo (0 : ℝ) d)) :=
      integrable_Ioo_of_continuous <| continuous_const.mul
        ((htrig_cont.comp (continuous_const.mul continuous_id)).mul
          (htrig_cont.comp (continuous_const.mul continuous_id)))
    rw [integral_finsetSum K fun k _ ↦ integrable_finsetSum K fun j _ ↦ hint k j]
    have hterm : ∀ k ∈ K,
        ∫ y in Ioo (0 : ℝ) d, ∑ j ∈ K, (c k x * c j x) *
            (trig (rectLambda d k * y) * trig (rectLambda d j * y)) =
          (d / 2) * (c k x) ^ 2 := fun k hk ↦ by
      rw [integral_finsetSum K fun j _ ↦ hint k j]
      have heach : ∀ j ∈ K,
          ∫ y in Ioo (0 : ℝ) d, (c k x * c j x) *
              (trig (rectLambda d k * y) * trig (rectLambda d j * y)) =
            if k = j then (d / 2) * (c k x) ^ 2 else 0 := fun j _ ↦ by
        rw [integral_const_mul, horth k j]
        split_ifs with hkj
        · subst hkj; rw [sq]; ring
        · rw [mul_zero]
      rw [Finset.sum_congr rfl heach, Finset.sum_ite_eq K k, ite_eq_left hk]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  simp_rw [hinner]
  rw [integral_const_mul]
  congr 1
  exact integral_finsetSum K fun k _ ↦ integrable_Ioo_of_continuous ((hc k).pow 2)

private lemma horth_sin_posNat {d : ℝ} (hd : 0 < d) (k j : PosNat) :
    ∫ y in Ioo (0 : ℝ) d, Real.sin (rectLambda d k * y) * Real.sin (rectLambda d j * y) =
      if k = j then d / 2 else 0 := by
  have harg (n : PosNat) (y : ℝ) : rectLambda d n * y = (n : ℕ) * π * y / d := by
    rw [rectLambda]; ring
  simp_rw [harg]; rw [integral_sin_mul_sin_Ioo hd k.2 j.2]
  simp [Subtype.ext_iff]

private lemma horth_cos_posNat {d : ℝ} (hd : 0 < d) (k j : PosNat) :
    ∫ y in Ioo (0 : ℝ) d, Real.cos (rectLambda d k * y) * Real.cos (rectLambda d j * y) =
      if k = j then d / 2 else 0 := by
  have harg (n : PosNat) (y : ℝ) : rectLambda d n * y = (n : ℕ) * π * y / d := by
    rw [rectLambda]; ring
  simp_rw [harg]; rw [integral_cos_mul_cos_Ioo hd k.2 j.2]
  simp [Subtype.ext_iff]

private lemma integral_deriv_sq_add_lam_sq_le {L lam : ℝ} (hL : 0 < L) (hlam : 0 < lam)
    {a a' : ℝ → ℝ} (ha : ∀ x, HasDerivAt a (a' x) x) (ha' : Continuous a') (ha0 : a 0 = 0) :
    ∫ x in Ioo (0 : ℝ) L, (a' x ^ 2 + lam ^ 2 * a x ^ 2) ≤
      ∫ x in Ioo (0 : ℝ) L, (a' x + lam * a x) ^ 2 := by
  have hac : Continuous a := continuous_iff_continuousAt.2 fun x ↦ (ha x).continuousAt
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le]
  have hint2 : IntervalIntegrable (fun x ↦ 2 * lam * (a x * a' x)) volume 0 L :=
    ((hac.mul ha').const_mul _).intervalIntegrable 0 L
  have hcross : ∫ x in (0 : ℝ)..L, (2 * lam * (a x * a' x)) = lam * a L ^ 2 := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt (fun t ↦ lam * a t ^ 2) (2 * lam * (a x * a' x)) x := fun x _ ↦ by
      convert ((ha x).pow 2).const_mul lam using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2, ha0]; ring
  have hsplit : ∀ x : ℝ, (a' x + lam * a x) ^ 2 =
      (a' x ^ 2 + lam ^ 2 * a x ^ 2) + 2 * lam * (a x * a' x) := fun x ↦ by ring
  simp_rw [hsplit]
  have hint1 : IntervalIntegrable (fun x ↦ a' x ^ 2 + lam ^ 2 * a x ^ 2) volume 0 L :=
    ((ha'.pow 2).add ((hac.pow 2).const_mul _)).intervalIntegrable 0 L
  rw [intervalIntegral.integral_add hint1 hint2, hcross]
  linarith [mul_nonneg hlam.le (sq_nonneg (a L))]

private lemma mode_energy_bound_1d {L d : ℝ} (hL : 0 < L) (hd : 0 < d) (k : PosNat)
    {a a' qk : ℝ → ℝ} (ha : ∀ x, HasDerivAt a (a' x) x) (ha' : Continuous a') (ha0 : a 0 = 0)
    (hode : ∀ x, a' x + rectLambda d k * a x = -qk x) :
    2 * (∫ x in Ioo (0 : ℝ) L, (a x) ^ 2) + 2 * (∫ x in Ioo (0 : ℝ) L, (a' x) ^ 2) +
      2 * (∫ x in Ioo (0 : ℝ) L, (rectLambda d k * a x) ^ 2) ≤
    (2 + 2 * d ^ 2 / Real.pi ^ 2) * (∫ x in Ioo (0 : ℝ) L, (qk x) ^ 2) := by
  have hac : Continuous a := continuous_iff_continuousAt.2 fun x ↦ (ha x).continuousAt
  have h1d := integral_deriv_sq_add_lam_sq_le hL (rectLambda_pos hd k) ha ha' ha0
  simp_rw [hode, neg_sq] at h1d
  have hlhs : ∫ x in Ioo (0 : ℝ) L, (a' x ^ 2 + rectLambda d k ^ 2 * a x ^ 2) =
      (∫ x in Ioo (0 : ℝ) L, (a' x) ^ 2) + ∫ x in Ioo (0 : ℝ) L, (rectLambda d k * a x) ^ 2 := by
    simp_rw [← mul_pow]
    exact integral_add (integrable_Ioo_of_continuous (ha'.pow 2))
      (integrable_Ioo_of_continuous ((continuous_const.mul hac).pow 2))
  rw [hlhs] at h1d
  have h_a'_nn : 0 ≤ ∫ x in Ioo (0 : ℝ) L, (a' x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have h_lam_a : (π / d) ^ 2 * (∫ x in Ioo (0 : ℝ) L, (a x) ^ 2) ≤
      ∫ x in Ioo (0 : ℝ) L, (rectLambda d k * a x) ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_Ioo_of_continuous (continuous_const.mul (hac.pow 2)))
      (integrable_Ioo_of_continuous ((continuous_const.mul hac).pow 2)) fun x ↦ by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (pi_div_le_rectLambda hd k) 2) (sq_nonneg _)
  have h_a_le : ∫ x in Ioo (0 : ℝ) L, (a x) ^ 2 ≤
      (d ^ 2 / Real.pi ^ 2) * (∫ x in Ioo (0 : ℝ) L, (qk x) ^ 2) := by
    have h2 := mul_le_mul_of_nonneg_left (show (π / d) ^ 2 * (∫ x in Ioo (0 : ℝ) L, (a x) ^ 2) ≤
        ∫ x in Ioo (0 : ℝ) L, (qk x) ^ 2 by linarith) (show 0 ≤ d ^ 2 / Real.pi ^ 2 by positivity)
    have hinv : d ^ 2 / Real.pi ^ 2 * (π / d) ^ 2 = 1 := by field_simp [hd.ne', Real.pi_ne_zero]
    linarith [show d ^ 2 / Real.pi ^ 2 * ((π / d) ^ 2 * ∫ x in Ioo (0 : ℝ) L, (a x) ^ 2) =
        ∫ x in Ioo (0 : ℝ) L, (a x) ^ 2 by rw [← mul_assoc, hinv, one_mul]]
  linarith [mul_le_mul_of_nonneg_left h_a_le zero_le_two,
    show 2 * (d ^ 2 / Real.pi ^ 2 * ∫ x in Ioo (0 : ℝ) L, qk x ^ 2) =
      2 * d ^ 2 / Real.pi ^ 2 * ∫ x in Ioo (0 : ℝ) L, qk x ^ 2 by ring,
    show (2 + 2 * d ^ 2 / Real.pi ^ 2) * (∫ x in Ioo (0 : ℝ) L, (qk x) ^ 2) =
      2 * (∫ x in Ioo (0 : ℝ) L, (qk x) ^ 2) +
        (2 * d ^ 2 / Real.pi ^ 2) * (∫ x in Ioo (0 : ℝ) L, (qk x) ^ 2) by ring]

private lemma memLp_rectPressureMode (L d : ℝ) (mk : PosNat × PosNat) :
    MemLp (rectPressureMode L d mk) 2
      (volume.restrict (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have : IsFiniteMeasure (volume.restrict (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.2 (isBounded_openPolyhedron_rect L d).measure_lt_top.ne
  refine MemLp.of_bound (contDiff_rectPressureMode L d mk).continuous.aestronglyMeasurable 1
    (Eventually.of_forall fun p ↦ ?_)
  rw [rectPressureMode, Real.norm_eq_abs, abs_mul]
  nlinarith [Real.abs_sin_le_one (rectOmega L mk.1 * p 0),
    Real.abs_sin_le_one (rectLambda d mk.2 * p 1),
    abs_nonneg (Real.sin (rectOmega L mk.1 * p 0)),
    abs_nonneg (Real.sin (rectLambda d mk.2 * p 1))]

private def rectPressureModeLp (L d : ℝ) (mk : PosNat × PosNat) :
    Lp ℝ 2 (volume.restrict (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))) :=
  (memLp_rectPressureMode L d mk).toLp (rectPressureMode L d mk)

private lemma coeFn_rectPressureModeLp (L d : ℝ) (mk : PosNat × PosNat) :
    (rectPressureModeLp L d mk : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict
      (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))] rectPressureMode L d mk :=
  (memLp_rectPressureMode L d mk).coeFn_toLp

private lemma eq_zero_of_forall_inner_sin_Ioo {a : ℝ} (ha : 0 < a)
    {b : PosNat → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) a))}
    (hb : ∀ m : PosNat, (b m : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) a)]
      fun t ↦ Real.sin ((m : ℕ) * π / a * t))
    (f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) a))) (hf : ∀ m, ⟪b m, f⟫_ℝ = 0) : f = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) a)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hf_oc : IntegrableOn f (Ioc (0 : ℝ) a) volume :=
    (show MemLp f 2 (volume.restrict (Ioc (0 : ℝ) a)) by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact Lp.memLp f).integrable one_le_two
  have h0 := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero hf_oc fun m hm ↦ by
    rw [intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo]
    have hin := hf ⟨m, hm⟩; rw [L2.inner_def] at hin
    refine (integral_congr_ae ((hb ⟨m, hm⟩).mono fun t ht ↦ ?_)).trans hin
    change f t * Real.sin (m * π * (t - 0) / (a - 0)) = inner ℝ (b ⟨m, hm⟩ t) (f t)
    rw [RCLike.inner_apply, conj_trivial, ht, sub_zero, sub_zero,
      show (m : ℝ) * π * t / a = (m : ℝ) * π / a * t by ring]
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h0
  exact Lp.ext (h0.trans (Lp.coeFn_zero ℝ 2 _).symm)

private lemma memLp_sin_Ioo {a c : ℝ} :
    MemLp (fun t : ℝ ↦ Real.sin (c * t)) 2 (volume.restrict (Ioo (0 : ℝ) a)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) a)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  exact MemLp.of_bound (by fun_prop) 1 (Eventually.of_forall fun _ ↦ by
    rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)

private lemma denseRange_finsupp_rectPressureModeLp {L d : ℝ} (hL : 0 < L) (hd : 0 < d) :
    DenseRange (Finsupp.linearCombination ℝ (rectPressureModeLp L d)) := by
  let L_q := Finsupp.linearCombination ℝ (rectPressureModeLp L d)
  rw [DenseRange, (LinearMap.coe_range L_q).symm, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]; intro g hg
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) L)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) d)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  let b₁ : PosNat → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L)) := fun m ↦
    (memLp_sin_Ioo (a := L) (c := rectOmega L m)).toLp _
  let b₂ : PosNat → Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) d)) := fun k ↦
    (memLp_sin_Ioo (a := d) (c := rectLambda d k)).toLp _
  have hb₁ : ∀ f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L)), (∀ m, ⟪b₁ m, f⟫_ℝ = 0) → f = 0 :=
    eq_zero_of_forall_inner_sin_Ioo hL fun m ↦
      (memLp_sin_Ioo (a := L) (c := rectOmega L m)).coeFn_toLp
  have hb₂ : ∀ f : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) d)), (∀ k, ⟪b₂ k, f⟫_ℝ = 0) → f = 0 :=
    eq_zero_of_forall_inner_sin_Ioo hd fun k ↦
      (memLp_sin_Ioo (a := d) (c := rectLambda d k)).coeFn_toLp
  have hmp_res := measurePreserving_rectProdEquiv L d
  have hmp_symm : MeasurePreserving rectProdEquiv.symm
      ((volume.restrict (Ioo (0 : ℝ) L)).prod (volume.restrict (Ioo (0 : ℝ) d)))
      (volume.restrict (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have hmp_global : MeasurePreserving rectProdEquiv.symm
        ((volume : Measure ℝ).prod (volume : Measure ℝ))
        (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
      rw [← Measure.volume_eq_prod]
      exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
        (volume_preserving_finTwoArrow ℝ).symm
    have hpre : rectProdEquiv.symm ⁻¹' (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2))) =
        Ioo (0 : ℝ) L ×ˢ Ioo (0 : ℝ) d := by
      ext z; rw [coe_rectOpens, openPolyhedron_rect_eq]
      simp only [mem_preimage, mem_ofPred_eq, rectProdEquiv_symm_apply, mem_prod, mem_Ioo]
      change 0 < z.1 ∧ z.1 < L ∧ 0 < z.2 ∧ z.2 < d ↔ (0 < z.1 ∧ z.1 < L) ∧ 0 < z.2 ∧ z.2 < d
      tauto
    rw [Measure.prod_restrict, ← hpre]
    exact hmp_global.restrict_preimage (rectOpens L d).isOpen.measurableSet
  let G := Lp.compMeasurePreserving rectProdEquiv.symm hmp_symm g
  have hG0 : G = 0 := by
    have hz_prod : ∀ m k, ⟪Lp.prodMul (b₁ m) (b₂ k), G⟫_ℝ = 0 := fun m k ↦ by
      have hinner0 : ⟪rectPressureModeLp L d (m, k), g⟫_ℝ = 0 :=
        hg _ ⟨Finsupp.single (m, k) 1, by rw [Finsupp.linearCombination_single, one_smul]⟩
      rw [L2.inner_def] at hinner0 ⊢
      have hae_b1 := (Measure.quasiMeasurePreserving_fst
        (μ := volume.restrict (Ioo (0 : ℝ) L))
        (ν := volume.restrict (Ioo (0 : ℝ) d))).tendsto_ae.eventually
          (memLp_sin_Ioo (a := L) (c := rectOmega L m)).coeFn_toLp
      have hae_b2 := (Measure.quasiMeasurePreserving_snd
        (μ := volume.restrict (Ioo (0 : ℝ) L))
        (ν := volume.restrict (Ioo (0 : ℝ) d))).tendsto_ae.eventually
          (memLp_sin_Ioo (a := d) (c := rectLambda d k)).coeFn_toLp
      have h1 : ∫ z, inner ℝ (Lp.prodMul (b₁ m) (b₂ k) z) (G z)
            ∂((volume.restrict (Ioo (0 : ℝ) L)).prod (volume.restrict (Ioo (0 : ℝ) d))) =
          ∫ z, g (rectProdEquiv.symm z) *
            (Real.sin (rectOmega L m * z.1) * Real.sin (rectLambda d k * z.2))
            ∂((volume.restrict (Ioo (0 : ℝ) L)).prod (volume.restrict (Ioo (0 : ℝ) d))) := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_prodMul (b₁ m) (b₂ k), hae_b1, hae_b2,
          Lp.coeFn_compMeasurePreserving g hmp_symm] with z hp h1 h2 hgz
        rw [RCLike.inner_apply, conj_trivial, hp, h1, h2, hgz, Function.comp_apply, mul_comm]
      rw [h1, ← hmp_res.integral_comp rectProdEquiv.measurableEmbedding _]
      refine (integral_congr_ae ((coeFn_rectPressureModeLp L d (m, k)).mono fun p hp ↦ ?_)).trans
        hinner0
      have hsymm : rectProdEquiv.symm (rectProdEquiv p) = p := rectProdEquiv.symm_apply_apply p
      rw [hsymm, rectProdEquiv_apply, RCLike.inner_apply, conj_trivial, hp, rectPressureMode,
        mul_comm]
    have hz_all : ∀ (F : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L)))
        (H : Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) d))), ⟪Lp.prodMul F H, G⟫_ℝ = 0 := fun F H ↦ by
      have step : ∀ m, (innerSL ℝ G).comp (Lp.prodMulL (b₁ m)) = 0 := fun m ↦ by
        have hd₂ : Dense (Submodule.span ℝ (Set.range b₂) :
            Set (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) d)))) := by
          rw [Submodule.dense_iff_topologicalClosure_eq_top,
            Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
          exact fun f hf ↦ hb₂ f fun k ↦ hf _ (Submodule.subset_span ⟨k, rfl⟩)
        apply ContinuousLinearMap.ext_on hd₂; rintro _ ⟨k, rfl⟩
        simpa [real_inner_comm] using hz_prod m k
      have hd₁ : Dense (Submodule.span ℝ (Set.range b₁) :
          Set (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) L)))) := by
        rw [Submodule.dense_iff_topologicalClosure_eq_top,
          Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
        exact fun f hf ↦ hb₁ f fun m ↦ hf _ (Submodule.subset_span ⟨m, rfl⟩)
      have hzero : (innerSL ℝ G).comp (Lp.prodMulL.flip H) = 0 := by
        apply ContinuousLinearMap.ext_on hd₁; rintro _ ⟨m, rfl⟩
        simpa using DFunLike.congr_fun (step m) H
      simpa [real_inner_comm] using DFunLike.congr_fun hzero F
    exact Lp.ext ((Lp.ae_eq_zero_of_forall_setIntegral_eq_zero G (by norm_num) (by norm_num)
      (fun s _ hs' ↦ integrableOn_Lp_of_measure_ne_top G one_le_two hs'.ne)
      (fun s hs hs' ↦ TauCeti.setIntegral_eq_zero_of_forall_inner hz_all s hs hs')).trans
      (Lp.coeFn_zero ℝ 2 _).symm)
  have hg_back : Lp.compMeasurePreserving rectProdEquiv hmp_res G = g := by
    dsimp only [G]
    rw [← Lp.compMeasurePreserving_comp_apply g hmp_symm hmp_res]
    have hid : rectProdEquiv.symm ∘ rectProdEquiv = id := funext rectProdEquiv.symm_apply_apply
    simp only [hid, Lp.compMeasurePreserving_id_apply]
  exact hg_back ▸ by rw [hG0, map_zero]

private lemma exists_rectVelMode {L d : ℝ} (hL : 0 < L) (hd : 0 < d) (mk : PosNat × PosNat) :
    ∃ v : rectMixedVelSubmodule L d,
      (W1p.value (v.1 0) : EuclideanSpace ℝ (Fin 2) → ℝ)
          =ᵐ[volume.restrict (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))]
        rectVelMode1 L d mk ∧
      (W1p.gradient (v.1 0) : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          =ᵐ[volume.restrict (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))]
        ∇ (rectVelMode1 L d mk) ∧
      (W1p.value (v.1 1) : EuclideanSpace ℝ (Fin 2) → ℝ)
          =ᵐ[volume.restrict (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))]
        rectVelMode2 L d mk ∧
      (W1p.gradient (v.1 1) : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          =ᵐ[volume.restrict (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))]
        ∇ (rectVelMode2 L d mk) ∧
      sobolevDivL v.1 = -rectPressureModeLp L d mk := by
  have hbdd := isBounded_openPolyhedron_rect L d
  obtain ⟨u0, hu0_val, hu0_grad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := rectOpens L d) (p := 2) isOpen_univ
    ((contDiff_rectVelMode1 L d mk).of_le (by simp)).contDiffOn
    hbdd.isCompact_closure subset_closure (subset_univ _)
  obtain ⟨u1, hu1_val, hu1_grad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := rectOpens L d) (p := 2) isOpen_univ
    ((contDiff_rectVelMode2 L d mk).of_le (by simp)).contDiffOn
    hbdd.isCompact_closure subset_closure (subset_univ _)
  let u : SobolevH1Vec (rectOpens L d) := WithLp.toLp 2 ![u0, u1]
  have htr_zero : ∀ (i : Fin 4) (w : W1p volume (rectOpens L d) 2)
      (f : EuclideanSpace ℝ (Fin 2) → ℝ), Continuous f →
      (W1p.value w : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict
          (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))] f →
      (∀ p ∈ polyhedronFacet rectNormal (rectThreshold L d) i, f p = 0) →
      W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top hbdd i w = 0 := by
    intro i w f hf hval hzero
    rw [Lp.eq_zero_iff_ae_eq_zero]
    have htr := W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top hbdd i
      hf.continuousOn hval
    filter_upwards [htr, ae_restrict_mem (measurableSet_polyhedronFacet rectNormal
      (rectThreshold L d) i)] with p hp hmem
    exact hp.trans (hzero p hmem)
  have htr0_u0 := htr_zero 0 u0 _ (contDiff_rectVelMode1 L d mk).continuous hu0_val fun p hp ↦ by
    rw [polyhedronFacet_rect_zero hL hd] at hp
    rw [rectVelMode1, hp.1, modeAmp_zero, zero_mul]
  have htr0_u1 := htr_zero 0 u1 _ (contDiff_rectVelMode2 L d mk).continuous hu1_val fun p hp ↦ by
    rw [polyhedronFacet_rect_zero hL hd] at hp
    rw [rectVelMode2, hp.1, modeAmp_zero, neg_zero, zero_mul]
  have htr2_u0 := htr_zero 2 u0 _ (contDiff_rectVelMode1 L d mk).continuous hu0_val fun p hp ↦ by
    rw [polyhedronFacet_rect_two hL hd] at hp
    rw [rectVelMode1, hp.2.2, mul_zero, Real.sin_zero, mul_zero]
  have htr3_u0 := htr_zero 3 u0 _ (contDiff_rectVelMode1 L d mk).continuous hu0_val fun p hp ↦ by
    rw [polyhedronFacet_rect_three hL hd] at hp
    have harg : rectLambda d mk.2 * d = (mk.2 : ℕ) * π := by rw [rectLambda]; field_simp [hd.ne']
    rw [rectVelMode1, hp.2.2, harg, Real.sin_nat_mul_pi, mul_zero]
  have hmem : u ∈ rectMixedVelSubmodule L d :=
    (mem_rectMixedVelSubmodule_iff L d u).2 ⟨htr0_u0, htr0_u1, htr2_u0, htr3_u0⟩
  have hdiv : sobolevDivL u = -rectPressureModeLp L d mk := by
    apply Lp.ext
    rw [sobolevDivL_apply, Fin.sum_univ_two]
    filter_upwards [Lp.coeFn_add (w1pPartialDerivL 0 (u 0)) (w1pPartialDerivL 1 (u 1)),
      w1pPartialDerivL_apply_ae 0 (u 0), w1pPartialDerivL_apply_ae 1 (u 1),
      hu0_grad, hu1_grad, Lp.coeFn_neg (rectPressureModeLp L d mk),
      coeFn_rectPressureModeLp L d mk] with p hadd hd0 hd1 hg0 hg1 hneg hq
    rw [hadd, Pi.add_apply, hd0, hd1, hneg, Pi.neg_apply, hq]
    have hu0' : u 0 = u0 := rfl
    have hu1' : u 1 = u1 := rfl
    rw [hu0', hu1', hg0, hg1, gradient_rectVelMode1, gradient_rectVelMode2,
      EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right, one_mul, one_mul]
    change modeAmpDeriv L d mk.1 mk.2 (p 0) * Real.sin (rectLambda d mk.2 * p 1) +
        -modeAmp L d mk.1 mk.2 (p 0) * (-Real.sin (rectLambda d mk.2 * p 1) * rectLambda d mk.2) =
      -(Real.sin (rectOmega L mk.1 * p 0) * Real.sin (rectLambda d mk.2 * p 1))
    have hode := modeAmp_ode L hd mk.1 mk.2 (p 0)
    calc modeAmpDeriv L d mk.1 mk.2 (p 0) * Real.sin (rectLambda d mk.2 * p 1) +
          -modeAmp L d mk.1 mk.2 (p 0) * (-Real.sin (rectLambda d mk.2 * p 1) * rectLambda d mk.2)
        = (modeAmpDeriv L d mk.1 mk.2 (p 0) + rectLambda d mk.2 * modeAmp L d mk.1 mk.2 (p 0)) *
            Real.sin (rectLambda d mk.2 * p 1) := by ring
      _ = -(Real.sin (rectOmega L mk.1 * p 0) * Real.sin (rectLambda d mk.2 * p 1)) := by
          rw [hode]; ring
  exact ⟨⟨u, hmem⟩, hu0_val, hu0_grad, hu1_val, hu1_grad, hdiv⟩

private lemma coeFn_finsetSum_smul_lp {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (f : ι → Lp E 2 μ) (g : ι → α → E) (hfg : ∀ i, (f i : α → E) =ᵐ[μ] g i) :
    ((∑ i ∈ s, c i • f i : Lp E 2 μ) : α → E) =ᵐ[μ] fun x ↦ ∑ i ∈ s, c i • g i x := by
  have hterm : ∀ i ∈ s, ((c i • f i : Lp E 2 μ) : α → E) =ᵐ[μ] fun x ↦ c i • g i x := fun i _ ↦ by
    filter_upwards [Lp.coeFn_smul (c i) (f i), hfg i] with x h1 h2
    rw [h1, Pi.smul_apply, h2]
  filter_upwards [Lp.coeFn_fun_finsetSum s (fun i ↦ c i • f i),
    (Filter.eventually_all_finset s).2 hterm] with x hx1 hx2
  rw [hx1]
  exact Finset.sum_congr rfl fun i hi ↦ hx2 i hi

private lemma velMode_comp_finsupp_eq {L d : ℝ}
    (vMode : PosNat × PosNat → rectMixedVelSubmodule L d) (α : (PosNat × PosNat) →₀ ℝ)
    (i : Fin 2) :
    (Finsupp.linearCombination ℝ vMode α).1 i = ∑ mk ∈ α.support, α mk • (vMode mk).1 i := by
  let projL : rectMixedVelSubmodule L d →ₗ[ℝ] W1p volume (rectOpens L d) 2 :=
    ((PiLp.proj 2 (fun _ : Fin 2 ↦ W1p volume (rectOpens L d) 2) i).toLinearMap).comp
      (rectMixedVelSubmodule L d).subtype
  change projL (Finsupp.linearCombination ℝ vMode α) = _
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun mk _ ↦ by rw [map_smul]; rfl

private lemma w1p_value_finsupp_velMode_eq {L d : ℝ}
    (vMode : PosNat × PosNat → rectMixedVelSubmodule L d) (α : (PosNat × PosNat) →₀ ℝ)
    (i : Fin 2) :
    W1p.value ((Finsupp.linearCombination ℝ vMode α).1 i) =
      ∑ mk ∈ α.support, α mk • W1p.value ((vMode mk).1 i) := by
  rw [velMode_comp_finsupp_eq vMode α i, ← W1p.valueL_apply, map_sum]
  exact Finset.sum_congr rfl fun mk _ ↦ by rw [map_smul, W1p.valueL_apply]

private lemma w1p_gradient_finsupp_velMode_eq {L d : ℝ}
    (vMode : PosNat × PosNat → rectMixedVelSubmodule L d) (α : (PosNat × PosNat) →₀ ℝ)
    (i : Fin 2) :
    W1p.gradient ((Finsupp.linearCombination ℝ vMode α).1 i) =
      ∑ mk ∈ α.support, α mk • W1p.gradient ((vMode mk).1 i) := by
  rw [velMode_comp_finsupp_eq vMode α i, ← W1p.gradientL_apply, map_sum]
  exact Finset.sum_congr rfl fun mk _ ↦ by rw [map_smul, W1p.gradientL_apply]

private lemma norm_sq_w1p_of_ae_trig {L d : ℝ} (w : W1p volume (rectOpens L d) 2)
    (K : Finset PosNat) (t0 t1 : ℝ → ℝ) (ht0 : Continuous t0) (ht1 : Continuous t1)
    (horth0 : ∀ k j : PosNat, ∫ y in Ioo (0 : ℝ) d,
      t0 (rectLambda d k * y) * t0 (rectLambda d j * y) = if k = j then d / 2 else 0)
    (horth1 : ∀ k j : PosNat, ∫ y in Ioo (0 : ℝ) d,
      t1 (rectLambda d k * y) * t1 (rectLambda d j * y) = if k = j then d / 2 else 0)
    (cv c0 c1 : PosNat → ℝ → ℝ) (hcv : ∀ k, Continuous (cv k)) (hc0 : ∀ k, Continuous (c0 k))
    (hc1 : ∀ k, Continuous (c1 k))
    (hval : (W1p.value w : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict
        (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))]
      fun p ↦ ∑ k ∈ K, cv k (p 0) * t0 (rectLambda d k * p 1))
    (hgrad : (W1p.gradient w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        =ᵐ[volume.restrict (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))]
      fun p ↦ WithLp.toLp 2
        ![∑ k ∈ K, c0 k (p 0) * t0 (rectLambda d k * p 1),
          ∑ k ∈ K, c1 k (p 0) * t1 (rectLambda d k * p 1)]) :
    ‖w‖ ^ 2 = ((d / 2) * ∑ k ∈ K, ∫ x in Ioo (0 : ℝ) L, (cv k x) ^ 2) +
      (((d / 2) * ∑ k ∈ K, ∫ x in Ioo (0 : ℝ) L, (c0 k x) ^ 2) +
       ((d / 2) * ∑ k ∈ K, ∫ x in Ioo (0 : ℝ) L, (c1 k x) ^ 2)) := by
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]; congr 1
  · rw [← Lp.integral_norm_sq_eq_norm_sq,
      integral_congr_ae (hval.mono fun p hp ↦ by rw [hp, Real.norm_eq_abs, sq_abs])]
    exact integral_sq_sum_trig_rectOpens t0 ht0 horth0 K cv hcv
  · rw [← Lp.integral_norm_sq_eq_norm_sq]
    have heq : ∫ p in (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2))), ‖W1p.gradient w p‖ ^ 2 =
        ∫ p in (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2))),
          ((∑ k ∈ K, c0 k (p 0) * t0 (rectLambda d k * p 1)) ^ 2 +
           (∑ k ∈ K, c1 k (p 0) * t1 (rectLambda d k * p 1)) ^ 2) := by
      refine integral_congr_ae (hgrad.mono fun p hp ↦ ?_)
      dsimp only; rw [hp, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖∑ k ∈ K, c0 k (p 0) * t0 (rectLambda d k * p 1)‖ ^ 2 +
          ‖∑ k ∈ K, c1 k (p 0) * t1 (rectLambda d k * p 1)‖ ^ 2 = _
      rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
    have hcont (c : PosNat → ℝ → ℝ) (hc : ∀ k, Continuous (c k)) (t : ℝ → ℝ) (ht : Continuous t) :
        Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦
          (∑ k ∈ K, c k (p 0) * t (rectLambda d k * p 1)) ^ 2) :=
      (continuous_finsetSum K fun k _ ↦ ((hc k).comp (PiLp.continuous_apply 2 _ 0)).mul
        (ht.comp (continuous_const.mul (PiLp.continuous_apply 2 _ 1)))).pow 2
    rw [heq, integral_add (integrable_rectOpens_of_continuous (hcont c0 hc0 t0 ht0))
        (integrable_rectOpens_of_continuous (hcont c1 hc1 t1 ht1)),
      integral_sq_sum_trig_rectOpens t0 ht0 horth0 K c0 hc0,
      integral_sq_sum_trig_rectOpens t1 ht1 horth1 K c1 hc1]

private def modeSumAmp (L d : ℝ) (α : (PosNat × PosNat) →₀ ℝ) (k : PosNat) (x : ℝ) : ℝ :=
  ∑ mk ∈ α.support with mk.2 = k, α mk * modeAmp L d mk.1 k x
private def modeSumAmpDeriv (L d : ℝ) (α : (PosNat × PosNat) →₀ ℝ) (k : PosNat) (x : ℝ) : ℝ :=
  ∑ mk ∈ α.support with mk.2 = k, α mk * modeAmpDeriv L d mk.1 k x
private def modeSumPressure (L : ℝ) (α : (PosNat × PosNat) →₀ ℝ) (k : PosNat) (x : ℝ) : ℝ :=
  ∑ mk ∈ α.support with mk.2 = k, α mk * Real.sin (rectOmega L mk.1 * x)

private lemma hasDerivAt_modeSumAmp (L d : ℝ) (α : (PosNat × PosNat) →₀ ℝ) (k : PosNat) (x : ℝ) :
    HasDerivAt (modeSumAmp L d α k) (modeSumAmpDeriv L d α k x) x :=
  HasDerivAt.fun_sum fun mk _ ↦ (hasDerivAt_modeAmp L d mk.1 k x).const_mul (α mk)
private lemma continuous_modeSumAmpDeriv (L d : ℝ) (α : (PosNat × PosNat) →₀ ℝ) (k : PosNat) :
    Continuous (modeSumAmpDeriv L d α k) := by
  unfold modeSumAmpDeriv modeAmpDeriv; exact continuous_finsetSum _ fun mk _ ↦ by fun_prop
private lemma continuous_modeSumPressure (L : ℝ) (α : (PosNat × PosNat) →₀ ℝ) (k : PosNat) :
    Continuous (modeSumPressure L α k) := continuous_finsetSum _ fun mk _ ↦ by fun_prop
private lemma continuous_modeSumAmp (L d : ℝ) (α : (PosNat × PosNat) →₀ ℝ) (k : PosNat) :
    Continuous (modeSumAmp L d α k) :=
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_modeSumAmp L d α k x).continuousAt
private lemma modeSumAmp_zero (L d : ℝ) (α : (PosNat × PosNat) →₀ ℝ) (k : PosNat) :
    modeSumAmp L d α k 0 = 0 := Finset.sum_eq_zero fun _ _ ↦ by simp [modeAmp_zero]

private lemma modeSumAmp_ode (L : ℝ) {d : ℝ} (hd : 0 < d) (α : (PosNat × PosNat) →₀ ℝ)
    (k : PosNat) (x : ℝ) :
    modeSumAmpDeriv L d α k x + rectLambda d k * modeSumAmp L d α k x =
      -modeSumPressure L α k x := by
  unfold modeSumAmp modeSumAmpDeriv modeSumPressure
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun mk _ ↦ ?_
  calc α mk * modeAmpDeriv L d mk.1 k x + rectLambda d k * (α mk * modeAmp L d mk.1 k x)
      = α mk * (modeAmpDeriv L d mk.1 k x + rectLambda d k * modeAmp L d mk.1 k x) := by ring
    _ = -(α mk * Real.sin (rectOmega L mk.1 * x)) := by rw [modeAmp_ode L hd mk.1 k x]; ring

private lemma sum_finsupp_fiberwise (α : (PosNat × PosNat) →₀ ℝ) (f : PosNat × PosNat → ℝ) :
    ∑ mk ∈ α.support, f mk =
      ∑ k ∈ α.support.image Prod.snd, ∑ mk ∈ α.support with mk.2 = k, f mk :=
  (Finset.sum_fiberwise_of_maps_to
    (fun _ hmk ↦ Finset.mem_image_of_mem Prod.snd hmk) f).symm

private lemma norm_sq_finsupp_pressure (L : ℝ) {d : ℝ} (hd : 0 < d)
    (α : (PosNat × PosNat) →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ (rectPressureModeLp L d) α‖ ^ 2 =
      (d / 2) * ∑ k ∈ α.support.image Prod.snd,
        ∫ x in Ioo (0 : ℝ) L, (modeSumPressure L α k x) ^ 2 := by
  classical
  have hae : (Finsupp.linearCombination ℝ (rectPressureModeLp L d) α :
      EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict
        (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))]
      fun p ↦ ∑ k ∈ α.support.image Prod.snd,
        modeSumPressure L α k (p 0) * Real.sin (rectLambda d k * p 1) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    filter_upwards [coeFn_finsetSum_smul_lp α.support α (rectPressureModeLp L d)
      (rectPressureMode L d) (coeFn_rectPressureModeLp L d)] with p hp
    rw [hp, sum_finsupp_fiberwise]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    unfold modeSumPressure; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun mk hmk ↦ ?_
    obtain ⟨_, rfl⟩ := Finset.mem_filter.1 hmk
    rw [smul_eq_mul, rectPressureMode, mul_assoc]
  rw [← Lp.integral_norm_sq_eq_norm_sq,
    integral_congr_ae (hae.mono fun p hp ↦ by rw [hp, Real.norm_eq_abs, sq_abs])]
  exact integral_sq_sum_trig_rectOpens Real.sin Real.continuous_sin (horth_sin_posNat hd)
    (α.support.image Prod.snd) (modeSumPressure L α) (continuous_modeSumPressure L α)

private lemma norm_sq_finsupp_velMode_comp0 {L d : ℝ} (hd : 0 < d)
    {vMode : PosNat × PosNat → rectMixedVelSubmodule L d}
    (hv0 : ∀ mk, (W1p.value ((vMode mk).1 0) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict
        (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))] rectVelMode1 L d mk)
    (hg0 : ∀ mk, (W1p.gradient ((vMode mk).1 0) : EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2)) =ᵐ[volume.restrict
        (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))] ∇ (rectVelMode1 L d mk))
    (α : (PosNat × PosNat) →₀ ℝ) :
    ‖(Finsupp.linearCombination ℝ vMode α).1 0‖ ^ 2 =
      ((d / 2) * ∑ k ∈ α.support.image Prod.snd,
          ∫ x in Ioo (0 : ℝ) L, (modeSumAmp L d α k x) ^ 2) +
      (((d / 2) * ∑ k ∈ α.support.image Prod.snd,
          ∫ x in Ioo (0 : ℝ) L, (modeSumAmpDeriv L d α k x) ^ 2) +
       ((d / 2) * ∑ k ∈ α.support.image Prod.snd,
          ∫ x in Ioo (0 : ℝ) L, (rectLambda d k * modeSumAmp L d α k x) ^ 2)) := by
  classical
  let K := α.support.image Prod.snd
  refine norm_sq_w1p_of_ae_trig _ K Real.sin Real.cos Real.continuous_sin Real.continuous_cos
    (horth_sin_posNat hd) (horth_cos_posNat hd) (modeSumAmp L d α) (modeSumAmpDeriv L d α)
    (fun k x ↦ rectLambda d k * modeSumAmp L d α k x) (continuous_modeSumAmp L d α)
    (continuous_modeSumAmpDeriv L d α)
    (fun k ↦ continuous_const.mul (continuous_modeSumAmp L d α k)) ?_ ?_
  · rw [w1p_value_finsupp_velMode_eq vMode α 0]
    filter_upwards [coeFn_finsetSum_smul_lp α.support α (fun mk ↦ W1p.value ((vMode mk).1 0))
      (rectVelMode1 L d) hv0] with p hp
    rw [hp, sum_finsupp_fiberwise]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    unfold modeSumAmp; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun mk hmk ↦ ?_
    obtain ⟨_, rfl⟩ := Finset.mem_filter.1 hmk
    rw [smul_eq_mul, rectVelMode1, mul_assoc]
  · rw [w1p_gradient_finsupp_velMode_eq vMode α 0]
    filter_upwards [coeFn_finsetSum_smul_lp α.support α (fun mk ↦ W1p.gradient ((vMode mk).1 0))
      (fun mk ↦ ∇ (rectVelMode1 L d mk)) hg0] with p hp
    rw [hp]; ext i
    rw [show (∑ mk ∈ α.support, α mk • ∇ (rectVelMode1 L d mk) p) i =
        ∑ mk ∈ α.support, (α mk • ∇ (rectVelMode1 L d mk) p) i by simp]
    fin_cases i
    · change ∑ mk ∈ α.support, α mk * (∇ (rectVelMode1 L d mk) p) 0 =
        ∑ k ∈ K, modeSumAmpDeriv L d α k (p 0) * Real.sin (rectLambda d k * p 1)
      rw [sum_finsupp_fiberwise]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      unfold modeSumAmpDeriv; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun mk hmk ↦ ?_
      obtain ⟨_, rfl⟩ := Finset.mem_filter.1 hmk; rw [gradient_rectVelMode1]
      change α mk * (modeAmpDeriv L d mk.1 mk.2 (p 0) * Real.sin (rectLambda d mk.2 * p 1)) = _
      ring
    · change ∑ mk ∈ α.support, α mk * (∇ (rectVelMode1 L d mk) p) 1 =
        ∑ k ∈ K, (rectLambda d k * modeSumAmp L d α k (p 0)) * Real.cos (rectLambda d k * p 1)
      rw [sum_finsupp_fiberwise]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      unfold modeSumAmp; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun mk hmk ↦ ?_
      obtain ⟨_, rfl⟩ := Finset.mem_filter.1 hmk; rw [gradient_rectVelMode1]
      change α mk * (modeAmp L d mk.1 mk.2 (p 0) *
        (Real.cos (rectLambda d mk.2 * p 1) * rectLambda d mk.2)) = _; ring

private lemma norm_sq_finsupp_velMode_comp1 {L d : ℝ} (hd : 0 < d)
    {vMode : PosNat × PosNat → rectMixedVelSubmodule L d}
    (hv1 : ∀ mk, (W1p.value ((vMode mk).1 1) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict
        (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))] rectVelMode2 L d mk)
    (hg1 : ∀ mk, (W1p.gradient ((vMode mk).1 1) : EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2)) =ᵐ[volume.restrict
        (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))] ∇ (rectVelMode2 L d mk))
    (α : (PosNat × PosNat) →₀ ℝ) :
    ‖(Finsupp.linearCombination ℝ vMode α).1 1‖ ^ 2 =
      ((d / 2) * ∑ k ∈ α.support.image Prod.snd,
          ∫ x in Ioo (0 : ℝ) L, (modeSumAmp L d α k x) ^ 2) +
      (((d / 2) * ∑ k ∈ α.support.image Prod.snd,
          ∫ x in Ioo (0 : ℝ) L, (modeSumAmpDeriv L d α k x) ^ 2) +
       ((d / 2) * ∑ k ∈ α.support.image Prod.snd,
          ∫ x in Ioo (0 : ℝ) L, (rectLambda d k * modeSumAmp L d α k x) ^ 2)) := by
  classical
  let K := α.support.image Prod.snd
  have h := norm_sq_w1p_of_ae_trig ((Finsupp.linearCombination ℝ vMode α).1 1) K
    Real.cos Real.sin Real.continuous_cos Real.continuous_sin (horth_cos_posNat hd)
    (horth_sin_posNat hd) (fun k x ↦ -modeSumAmp L d α k x) (fun k x ↦ -modeSumAmpDeriv L d α k x)
    (fun k x ↦ rectLambda d k * modeSumAmp L d α k x) (fun k ↦ (continuous_modeSumAmp L d α k).neg)
    (fun k ↦ (continuous_modeSumAmpDeriv L d α k).neg)
    (fun k ↦ continuous_const.mul (continuous_modeSumAmp L d α k)) ?_ ?_
  · simpa only [neg_sq] using h
  · rw [w1p_value_finsupp_velMode_eq vMode α 1]
    filter_upwards [coeFn_finsetSum_smul_lp α.support α (fun mk ↦ W1p.value ((vMode mk).1 1))
      (rectVelMode2 L d) hv1] with p hp
    rw [hp, sum_finsupp_fiberwise]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    unfold modeSumAmp; rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun mk hmk ↦ ?_
    obtain ⟨_, rfl⟩ := Finset.mem_filter.1 hmk
    rw [smul_eq_mul, rectVelMode2]; ring
  · rw [w1p_gradient_finsupp_velMode_eq vMode α 1]
    filter_upwards [coeFn_finsetSum_smul_lp α.support α (fun mk ↦ W1p.gradient ((vMode mk).1 1))
      (fun mk ↦ ∇ (rectVelMode2 L d mk)) hg1] with p hp
    rw [hp]; ext i
    rw [show (∑ mk ∈ α.support, α mk • ∇ (rectVelMode2 L d mk) p) i =
        ∑ mk ∈ α.support, (α mk • ∇ (rectVelMode2 L d mk) p) i by simp]
    fin_cases i
    · change ∑ mk ∈ α.support, α mk * (∇ (rectVelMode2 L d mk) p) 0 =
        ∑ k ∈ K, (-modeSumAmpDeriv L d α k (p 0)) * Real.cos (rectLambda d k * p 1)
      rw [sum_finsupp_fiberwise]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      unfold modeSumAmpDeriv; rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun mk hmk ↦ ?_
      obtain ⟨_, rfl⟩ := Finset.mem_filter.1 hmk; rw [gradient_rectVelMode2]
      change α mk * (-modeAmpDeriv L d mk.1 mk.2 (p 0) * Real.cos (rectLambda d mk.2 * p 1)) = _
      ring
    · change ∑ mk ∈ α.support, α mk * (∇ (rectVelMode2 L d mk) p) 1 =
        ∑ k ∈ K, (rectLambda d k * modeSumAmp L d α k (p 0)) * Real.sin (rectLambda d k * p 1)
      rw [sum_finsupp_fiberwise]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      unfold modeSumAmp; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun mk hmk ↦ ?_
      obtain ⟨_, rfl⟩ := Finset.mem_filter.1 hmk; rw [gradient_rectVelMode2]
      change α mk * (-modeAmp L d mk.1 mk.2 (p 0) *
        (-Real.sin (rectLambda d mk.2 * p 1) * rectLambda d mk.2)) = _; ring

private lemma norm_sq_rectMixedVel_eq {L d : ℝ} (v : rectMixedVelSubmodule L d) :
    ‖v‖ ^ 2 = ‖v.1 0‖ ^ 2 + ‖v.1 1‖ ^ 2 := by
  have h1 : ‖v‖ = ‖v.1‖ := rfl
  rw [h1, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

private lemma norm_finsupp_velMode_le {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
    {vMode : PosNat × PosNat → rectMixedVelSubmodule L d}
    (hv0 : ∀ mk, (W1p.value ((vMode mk).1 0) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict
        (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))] rectVelMode1 L d mk)
    (hg0 : ∀ mk, (W1p.gradient ((vMode mk).1 0) : EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2)) =ᵐ[volume.restrict
        (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))] ∇ (rectVelMode1 L d mk))
    (hv1 : ∀ mk, (W1p.value ((vMode mk).1 1) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict
        (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))] rectVelMode2 L d mk)
    (hg1 : ∀ mk, (W1p.gradient ((vMode mk).1 1) : EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2)) =ᵐ[volume.restrict
        (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))] ∇ (rectVelMode2 L d mk))
    (α : (PosNat × PosNat) →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ vMode α‖ ≤
      Real.sqrt (2 + 2 * d ^ 2 / Real.pi ^ 2) *
        ‖Finsupp.linearCombination ℝ (rectPressureModeLp L d) α‖ := by
  classical
  have hsq : ‖Finsupp.linearCombination ℝ vMode α‖ ^ 2 ≤
      (2 + 2 * d ^ 2 / Real.pi ^ 2) *
        ‖Finsupp.linearCombination ℝ (rectPressureModeLp L d) α‖ ^ 2 := by
    rw [norm_sq_rectMixedVel_eq _, norm_sq_finsupp_velMode_comp0 hd hv0 hg0 α,
      norm_sq_finsupp_velMode_comp1 hd hv1 hg1 α, norm_sq_finsupp_pressure L hd α]
    let K := α.support.image Prod.snd
    let S_a := ∑ k ∈ K, ∫ x in Ioo (0 : ℝ) L, (modeSumAmp L d α k x) ^ 2
    let S_a' := ∑ k ∈ K, ∫ x in Ioo (0 : ℝ) L, (modeSumAmpDeriv L d α k x) ^ 2
    let S_la := ∑ k ∈ K, ∫ x in Ioo (0 : ℝ) L, (rectLambda d k * modeSumAmp L d α k x) ^ 2
    let S_q := ∑ k ∈ K, ∫ x in Ioo (0 : ℝ) L, (modeSumPressure L α k x) ^ 2
    have hsum_le : 2 * S_a + 2 * S_a' + 2 * S_la ≤ (2 + 2 * d ^ 2 / Real.pi ^ 2) * S_q := by
      dsimp only [S_a, S_a', S_la, S_q]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦
        mode_energy_bound_1d hL hd k (hasDerivAt_modeSumAmp L d α k)
          (continuous_modeSumAmpDeriv L d α k) (modeSumAmp_zero L d α k)
          (modeSumAmp_ode L hd α k)
    change (d / 2 * S_a + (d / 2 * S_a' + d / 2 * S_la)) +
        (d / 2 * S_a + (d / 2 * S_a' + d / 2 * S_la)) ≤
      (2 + 2 * d ^ 2 / Real.pi ^ 2) * (d / 2 * S_q)
    calc (d / 2 * S_a + (d / 2 * S_a' + d / 2 * S_la)) +
          (d / 2 * S_a + (d / 2 * S_a' + d / 2 * S_la))
        = (d / 2) * (2 * S_a + 2 * S_a' + 2 * S_la) := by ring
      _ ≤ (d / 2) * ((2 + 2 * d ^ 2 / Real.pi ^ 2) * S_q) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (2 + 2 * d ^ 2 / Real.pi ^ 2) * (d / 2 * S_q) := by ring
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact hsq

end ModeConstruction

/-! ### 4. Bounded Divergence Right Inverse and Continuous Inf--Sup Condition -/

section InfSupMain

variable {L d : ℝ}

private def chosenRectVelMode (hL : 0 < L) (hd : 0 < d) (mk : PosNat × PosNat) :
    rectMixedVelSubmodule L d :=
  (exists_rectVelMode hL hd mk).choose

private lemma chosenRectVelMode_spec (hL : 0 < L) (hd : 0 < d) (mk : PosNat × PosNat) :
    (W1p.value ((chosenRectVelMode hL hd mk).1 0) : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (rectOpens L d : Set _)] rectVelMode1 L d mk ∧
    (W1p.gradient ((chosenRectVelMode hL hd mk).1 0) : EuclideanSpace ℝ (Fin 2) → _)
        =ᵐ[volume.restrict (rectOpens L d : Set _)] ∇ (rectVelMode1 L d mk) ∧
    (W1p.value ((chosenRectVelMode hL hd mk).1 1) : EuclideanSpace ℝ (Fin 2) → ℝ)
        =ᵐ[volume.restrict (rectOpens L d : Set _)] rectVelMode2 L d mk ∧
    (W1p.gradient ((chosenRectVelMode hL hd mk).1 1) : EuclideanSpace ℝ (Fin 2) → _)
        =ᵐ[volume.restrict (rectOpens L d : Set _)] ∇ (rectVelMode2 L d mk) ∧
    sobolevDivL (chosenRectVelMode hL hd mk).1 = -rectPressureModeLp L d mk :=
  (exists_rectVelMode hL hd mk).choose_spec

private def rectMixedDivRightInverse (hL : 0 < L) (hd : 0 < d) :
    Lp ℝ 2 (volume.restrict (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))) →L[ℝ]
      rectMixedVelSubmodule L d :=
  (Finsupp.linearCombination ℝ (chosenRectVelMode hL hd)).extendOfNorm
    (Finsupp.linearCombination ℝ (rectPressureModeLp L d))

private def rectVelInclusionL (L d : ℝ) {S₁ S₂ : Fin 2 → Set (Fin 4)} (hS : ∀ c, S₁ c ⊆ S₂ c) :
    rectFacetZeroVelSubmodule L d S₂ →L[ℝ] rectFacetZeroVelSubmodule L d S₁ :=
  (Submodule.inclusion (rectFacetZeroVelSubmodule_anti L d hS)).mkContinuous 1 fun v ↦ by
    rw [one_mul]; rfl

private lemma norm_finsupp_chosenRectVelMode_le (hL : 0 < L) (hd : 0 < d)
    (α : (PosNat × PosNat) →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ (chosenRectVelMode hL hd) α‖ ≤
      Real.sqrt (2 + 2 * d ^ 2 / Real.pi ^ 2) *
        ‖Finsupp.linearCombination ℝ (rectPressureModeLp L d) α‖ :=
  norm_finsupp_velMode_le hL hd (fun mk ↦ (chosenRectVelMode_spec hL hd mk).1)
    (fun mk ↦ (chosenRectVelMode_spec hL hd mk).2.1)
    (fun mk ↦ (chosenRectVelMode_spec hL hd mk).2.2.1)
    (fun mk ↦ (chosenRectVelMode_spec hL hd mk).2.2.2.1) α

private lemma rectMixedDivRightInverse_apply_finsupp (hL : 0 < L) (hd : 0 < d)
    (α : (PosNat × PosNat) →₀ ℝ) :
    rectMixedDivRightInverse hL hd (Finsupp.linearCombination ℝ (rectPressureModeLp L d) α) =
      Finsupp.linearCombination ℝ (chosenRectVelMode hL hd) α :=
  (Finsupp.linearCombination ℝ (chosenRectVelMode hL hd)).extendOfNorm_eq
    (denseRange_finsupp_rectPressureModeLp hL hd)
    ⟨Real.sqrt (2 + 2 * d ^ 2 / Real.pi ^ 2), norm_finsupp_chosenRectVelMode_le hL hd⟩ α

private lemma sobolevDivL_finsupp_chosenRectVelMode (hL : 0 < L) (hd : 0 < d)
    (α : (PosNat × PosNat) →₀ ℝ) :
    sobolevDivL (Finsupp.linearCombination ℝ (chosenRectVelMode hL hd) α).1 =
      -Finsupp.linearCombination ℝ (rectPressureModeLp L d) α := by
  let divSub : rectMixedVelSubmodule L d →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))) :=
    sobolevDivL.toLinearMap.comp (rectMixedVelSubmodule L d).subtype
  change divSub (Finsupp.linearCombination ℝ (chosenRectVelMode hL hd) α) =
    -Finsupp.linearCombination ℝ (rectPressureModeLp L d) α
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, neg_add, hf, hg]
  | single mk r =>
    simp only [Finsupp.linearCombination_single, map_smul]
    change r • sobolevDivL (chosenRectVelMode hL hd mk).1 = -(r • rectPressureModeLp L d mk)
    rw [(chosenRectVelMode_spec hL hd mk).2.2.2.2, smul_neg]

/-- Bounded linear right inverse `R : L²(rectOpens L d) →L[ℝ] rectFacetZeroVelSubmodule L d S` to
the negative divergence operator for any facet mask `S` with `∀ c, S c ⊆ rectTangentialSlipMask c`,
satisfying `sobolevDivL (R q).1 = -q` and `‖R q‖ ≤ √(2 + 2 d² / π²) ‖q‖`. -/
public def rectDivRightInverse (hL : 0 < L) (hd : 0 < d) {S : Fin 2 → Set (Fin 4)}
    (hS : ∀ c, S c ⊆ rectTangentialSlipMask c) :
    Lp ℝ 2 (volume.restrict (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))) →L[ℝ]
      rectFacetZeroVelSubmodule L d S :=
  (rectVelInclusionL L d hS).comp (rectMixedDivRightInverse hL hd)

/-- The right inverse `rectDivRightInverse hL hd hS` satisfies `sobolevDivL (R q).1 = -q` for every
`q ∈ L²(rectOpens L d)`. -/
public theorem sobolevDivL_rectDivRightInverse (hL : 0 < L) (hd : 0 < d)
    {S : Fin 2 → Set (Fin 4)} (hS : ∀ c, S c ⊆ rectTangentialSlipMask c)
    (q : Lp ℝ 2 (volume.restrict (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2))))) :
    sobolevDivL (rectDivRightInverse hL hd hS q).1 = -q := by
  change sobolevDivL (rectMixedDivRightInverse hL hd q).1 = -q
  let L_q := Finsupp.linearCombination ℝ (rectPressureModeLp L d)
  let divR : Lp ℝ 2 (volume.restrict (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))) →L[ℝ]
      Lp ℝ 2 (volume.restrict (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))) :=
    sobolevDivL.comp ((rectMixedVelSubmodule L d).subtypeL.comp (rectMixedDivRightInverse hL hd))
  refine (denseRange_finsupp_rectPressureModeLp hL hd).induction_on q
    (isClosed_eq divR.continuous continuous_neg) fun α ↦ ?_
  change sobolevDivL (rectMixedDivRightInverse hL hd (L_q α)).1 = -(L_q α)
  rw [rectMixedDivRightInverse_apply_finsupp hL hd α]
  exact sobolevDivL_finsupp_chosenRectVelMode hL hd α

/-- Sharp `H¹(Ω)²` norm bound for the divergence right inverse:
`‖rectDivRightInverse hL hd hS q‖ ≤ √(2 + 2 d² / π²) ‖q‖`. -/
public theorem norm_rectDivRightInverse_le (hL : 0 < L) (hd : 0 < d)
    {S : Fin 2 → Set (Fin 4)} (hS : ∀ c, S c ⊆ rectTangentialSlipMask c)
    (q : Lp ℝ 2 (volume.restrict (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2))))) :
    ‖rectDivRightInverse hL hd hS q‖ ≤ Real.sqrt (2 + 2 * d ^ 2 / Real.pi ^ 2) * ‖q‖ :=
  (Finsupp.linearCombination ℝ (chosenRectVelMode hL hd)).norm_extendOfNorm_apply_le
    (denseRange_finsupp_rectPressureModeLp hL hd) (Real.sqrt (2 + 2 * d ^ 2 / Real.pi ^ 2))
    (norm_finsupp_chosenRectVelMode_le hL hd) q

/-- **Continuous mixed-boundary velocity--pressure LBB inf--sup condition on `(0, L) × (0, d)`.**
For any componentwise Dirichlet facet mask `S` with `∀ c, S c ⊆ rectTangentialSlipMask c`, the
flipped divergence bilinear form `(rectDivBilin L d S).flip : L²(Ω) →L[ℝ] Y_S →L[ℝ] ℝ` satisfies
`ContinuousLinearMap.SatisfiesInfSupWith (rectInfSupConst d)`. -/
public theorem rectDivBilin_flip_satisfiesInfSupWith (hL : 0 < L) (hd : 0 < d)
    {S : Fin 2 → Set (Fin 4)} (hS : ∀ c, S c ⊆ rectTangentialSlipMask c) :
    (rectDivBilin L d S).flip.SatisfiesInfSupWith (rectInfSupConst d) := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]; refine ⟨rectInfSupConst_pos d, fun q ↦ ?_⟩
  let C : ℝ := Real.sqrt (2 + 2 * d ^ 2 / Real.pi ^ 2)
  have hC_pos : 0 < C := Real.sqrt_pos.2 (by positivity)
  by_cases hq : q = 0
  · simp [hq]
  · let v := rectDivRightInverse hL hd hS q
    have hbv : rectDivBilin L d S v q = ‖q‖ ^ 2 := by
      rw [rectDivBilin_apply, sobolevDivL_rectDivRightInverse hL hd hS q, inner_neg_left, neg_neg,
        real_inner_self_eq_norm_sq]
    have hv_le : ‖v‖ ≤ C * ‖q‖ := norm_rectDivRightInverse_le hL hd hS q
    have hq_pos : 0 < ‖q‖ := norm_pos_iff.2 hq
    let Nq : ℝ := ‖(rectDivBilin L d S).flip q‖
    have hle_op : ‖q‖ ^ 2 ≤ Nq * (C * ‖q‖) := by
      calc ‖q‖ ^ 2 = |(rectDivBilin L d S).flip q v| := by
            rw [ContinuousLinearMap.flip_apply, hbv, abs_of_nonneg (sq_nonneg _)]
        _ ≤ Nq * ‖v‖ := ((rectDivBilin L d S).flip q).le_opNorm v
        _ ≤ Nq * (C * ‖q‖) := mul_le_mul_of_nonneg_left hv_le (norm_nonneg _)
    have h1 : ‖q‖ ≤ Nq * C := by nlinarith
    have h2 : C⁻¹ * ‖q‖ ≤ C⁻¹ * (Nq * C) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hC_pos.le)
    have h3 : C⁻¹ * (Nq * C) = Nq := by field_simp [hC_pos.ne']
    exact (show rectInfSupConst d * ‖q‖ = C⁻¹ * ‖q‖ from rfl).le.trans (h2.trans_eq h3)

/-- Non-vacuity witness: on every rectangle `(0, L) × (0, d)` (`L > 0`, `d > 0`), applying
`rectDivRightInverse hL hd hS` to the constant pressure `1 ∈ L²(rectOpens L d)` yields a nonzero
element of `rectFacetZeroVelSubmodule L d S`. -/
public theorem rectDivRightInverse_const_one_ne_zero (hL : 0 < L) (hd : 0 < d)
    {S : Fin 2 → Set (Fin 4)} (hS : ∀ c, S c ⊆ rectTangentialSlipMask c) :
    let _ : IsFiniteMeasure
        (volume.restrict (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))) :=
      isFiniteMeasure_restrict.2 (isBounded_openPolyhedron_rect L d).measure_lt_top.ne
    rectDivRightInverse hL hd hS
      (Lp.const 2 (volume.restrict (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ)) ≠
        0 := by
  intro inst h0
  let μΩ := volume.restrict (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))
  let oneLp : Lp ℝ 2 μΩ := Lp.const 2 μΩ (1 : ℝ)
  have hdiv := sobolevDivL_rectDivRightInverse hL hd hS oneLp
  rw [h0, ZeroMemClass.coe_zero, map_zero] at hdiv
  have h10 : oneLp = 0 := neg_eq_zero.1 hdiv.symm
  have hvol_pos : 0 < volume (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2))) :=
    (rectOpens L d).isOpen.measure_pos volume (nonempty_openPolyhedron_rect hL hd)
  have hae : ∀ᵐ x ∂μΩ, (1 : ℝ) = 0 := by
    filter_upwards [Lp.coeFn_const 2 μΩ (1 : ℝ), Lp.eq_zero_iff_ae_eq_zero.1 h10] with x hx1 hx0
    exact hx1.symm.trans hx0
  have hzero : μΩ Set.univ = 0 := by simpa [ae_iff, one_ne_zero] using hae
  rw [Measure.restrict_apply_univ] at hzero; exact hvol_pos.ne' hzero

/-- Explicit `sSup` formulation of the continuous LBB inf--sup condition on `(0, L) × (0, d)`:
for every `q ∈ L²(rectOpens L d)` and admissible mask `S`, the Rayleigh-quotient set
`{r : ℝ | ∃ v : rectFacetZeroVelSubmodule L d S, v ≠ 0 ∧ r = rectDivBilin L d S v q / ‖v‖}`
is nonempty and bounded above, and its supremum is at least `rectInfSupConst d * ‖q‖`. -/
public theorem rectDivBilin_infSup_sSup (hL : 0 < L) (hd : 0 < d)
    {S : Fin 2 → Set (Fin 4)} (hS : ∀ c, S c ⊆ rectTangentialSlipMask c)
    (q : Lp ℝ 2 (volume.restrict (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2))))) :
    let R := {r : ℝ | ∃ v : rectFacetZeroVelSubmodule L d S, v ≠ 0 ∧
      r = rectDivBilin L d S v q / ‖v‖}
    R.Nonempty ∧ BddAbove R ∧ rectInfSupConst d * ‖q‖ ≤ sSup R := by
  intro R
  have hR_bdd : BddAbove R := by
    refine ⟨‖(rectDivBilin L d S).flip q‖, ?_⟩; rintro r ⟨v, hv, rfl⟩
    rw [div_le_iff₀ (norm_pos_iff.2 hv)]
    calc rectDivBilin L d S v q ≤ |rectDivBilin L d S v q| := le_abs_self _
      _ = ‖(rectDivBilin L d S).flip q v‖ := by
          rw [ContinuousLinearMap.flip_apply, Real.norm_eq_abs]
      _ ≤ ‖(rectDivBilin L d S).flip q‖ * ‖v‖ := ((rectDivBilin L d S).flip q).le_opNorm v
  have : IsFiniteMeasure (volume.restrict (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.2 (isBounded_openPolyhedron_rect L d).measure_lt_top.ne
  let v₀ : rectFacetZeroVelSubmodule L d S := rectDivRightInverse hL hd hS
    (Lp.const 2 (volume.restrict (rectOpens L d : Set (EuclideanSpace ℝ (Fin 2)))) (1 : ℝ))
  have hv₀ : v₀ ≠ 0 := rectDivRightInverse_const_one_ne_zero hL hd hS
  refine ⟨⟨rectDivBilin L d S v₀ q / ‖v₀‖, v₀, hv₀, rfl⟩, hR_bdd, ?_⟩
  by_cases hq : q = 0
  · subst hq; rw [norm_zero, mul_zero]; exact le_csSup hR_bdd ⟨v₀, hv₀, by simp⟩
  · let v := rectDivRightInverse hL hd hS q
    have hv_ne : v ≠ 0 := fun hv0 ↦ by
      have hdiv := sobolevDivL_rectDivRightInverse hL hd hS q
      rw [show (v : SobolevH1Vec (rectOpens L d)) = 0 from congrArg Subtype.val hv0,
        map_zero] at hdiv
      exact hq (neg_eq_zero.1 hdiv.symm)
    have hbv : rectDivBilin L d S v q = ‖q‖ ^ 2 := by
      rw [rectDivBilin_apply, sobolevDivL_rectDivRightInverse hL hd hS q, inner_neg_left, neg_neg,
        real_inner_self_eq_norm_sq]
    let C : ℝ := Real.sqrt (2 + 2 * d ^ 2 / Real.pi ^ 2)
    have hC_pos : 0 < C := Real.sqrt_pos.2 (by positivity)
    have hbound : C⁻¹ * ‖q‖ ≤ ‖q‖ ^ 2 / ‖v‖ := by
      rw [le_div_iff₀ (norm_pos_iff.2 hv_ne)]
      calc C⁻¹ * ‖q‖ * ‖v‖ ≤ C⁻¹ * ‖q‖ * (C * ‖q‖) :=
            mul_le_mul_of_nonneg_left (norm_rectDivRightInverse_le hL hd hS q)
              (mul_nonneg (inv_nonneg.2 hC_pos.le) (norm_nonneg q))
        _ = ‖q‖ ^ 2 := by field_simp [hC_pos.ne']
    exact hbound.trans (by rw [← hbv]; exact le_csSup hR_bdd ⟨v, hv_ne, rfl⟩)

/-- Continuous LBB inf--sup condition on the canonical partial-Dirichlet Stokes velocity space
`rectPartialDirichletSubmodule L d` (`u = 0` on `Γ₀`, unconstrained on `Γ₁ ∪ Γ₂ ∪ Γ₃`). -/
public theorem rectPartialDirichlet_divBilin_flip_satisfiesInfSupWith (hL : 0 < L) (hd : 0 < d) :
    (rectDivBilin L d (fun _ ↦ {0})).flip.SatisfiesInfSupWith (rectInfSupConst d) :=
  rectDivBilin_flip_satisfiesInfSupWith hL hd fun c ↦ by
    fin_cases c <;> simp [rectTangentialSlipMask]

/-- Continuous LBB inf--sup condition on the mixed tangential-Dirichlet velocity space
`rectMixedVelSubmodule L d` (`u = 0` on `Γ₀` and `u₀ = 0` on `Γ₂ ∪ Γ₃`). -/
public theorem rectMixedVel_divBilin_flip_satisfiesInfSupWith (hL : 0 < L) (hd : 0 < d) :
    (rectDivBilin L d rectTangentialSlipMask).flip.SatisfiesInfSupWith (rectInfSupConst d) :=
  rectDivBilin_flip_satisfiesInfSupWith hL hd fun _ ↦ Subset.rfl

end InfSupMain

end PaperLib.Analysis.ConvexPolyhedronSobolev
