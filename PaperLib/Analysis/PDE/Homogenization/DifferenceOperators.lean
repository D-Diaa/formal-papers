/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Elliptic Lattice Difference Operators and Piecewise-Constant Mesh Extensions

Discrete calculus, discrete Sobolev norms, scale-uniform elliptic Dirichlet solvability, and
continuum piecewise-constant mesh extension theory on $\varepsilon \mathbb{Z}^d \subseteq
\mathbb{R}^d$.

## Main declarations

* `gridPoint`, `discreteGrid`, `finite_discreteGrid`, `discreteGridFinset`, `IsSymmetricStencil`,
  `ContainsCoordBasis`, `nearestNeighborStencil`, `discreteBoundary`, `discreteClosure`,
  `finite_discreteClosure`, `discreteClosureFinset`.
* `latticeDiffOp`, `sum_latticeDiffOp_neg_mul_eq`, `discreteDivOp`, `discreteFluxVec`,
  `discreteDivOp_eq_randomWalk`.
* `IsSupportedOnGrid`, `discreteL2NormSq`, `discreteH10NormSq`, `discreteH10NormSq_eq_sum_superset`,
  `sum_discreteDivOp_mul_eq`, `discreteL2NormSq_le_mul_discreteH10NormSq`,
  `discreteEnergy_coercive_of_nearestNeighbor`, `existsUnique_discreteDirichlet`.
* `gridCell`, `meshIndex`, `volume_gridCell`, `meshExtend`, `measurable_meshExtend`,
  `meshExtend_latticeDiffOp`, `integral_meshExtend_mul`, `eLpNorm_meshExtend_latticeDiffOp_le`,
  `tendsto_integral_meshExtend_latticeDiffOp_testFunction`,
  `tendsto_integral_meshExtend_latticeDiffOp_w1p`, `tendsto_integral_meshExtend_latticeDiffOp_w1p0`.

## References

* S. M. Kozlov, *Averaging of difference schemes*, Math. USSR-Sb. 57(2), 351--369, 1987.
* A. Piatnitski and E. Remy, *Homogenization of elliptic difference operators*, SIAM J. Math.
  Anal. 33(1), 53--83, 2001.
-/

@[expose] public section
namespace EllipticHomogenization
noncomputable section
open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Topology

section LatticeGrid
variable {d : ℕ}
local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)
local notation "ℤᵈ" => Fin d → ℤ

/-- Scaled lattice point $\varepsilon k \in \mathbb{R}^d$ associated with $k \in \mathbb{Z}^d$. -/
def gridPoint (ε : ℝ) (k : ℤᵈ) : ℝᵈ := WithLp.toLp 2 fun i ↦ ε * (k i : ℝ)

lemma gridPoint_def (ε : ℝ) (k : ℤᵈ) : gridPoint ε k = WithLp.toLp 2 fun i ↦ ε * (k i : ℝ) := rfl

@[simp, grind =] lemma gridPoint_apply (ε : ℝ) (k : ℤᵈ) (i : Fin d) :
    gridPoint ε k i = ε * (k i : ℝ) := rfl

@[simp, grind =] lemma gridPoint_zero (ε : ℝ) : gridPoint ε (0 : ℤᵈ) = 0 := by ext i; simp

@[simp, grind =] lemma gridPoint_add (ε : ℝ) (k m : ℤᵈ) :
    gridPoint ε (k + m) = gridPoint ε k + gridPoint ε m := by ext i; simp [mul_add]

@[simp, grind =] lemma gridPoint_neg (ε : ℝ) (k : ℤᵈ) : gridPoint ε (-k) = -gridPoint ε k := by
  ext i; simp

@[simp, grind =] lemma gridPoint_sub (ε : ℝ) (k m : ℤᵈ) :
    gridPoint ε (k - m) = gridPoint ε k - gridPoint ε m := by ext i; simp [mul_sub]

/-- At any nonzero scale $\varepsilon \neq 0$, `gridPoint` is injective on $\mathbb{Z}^d$. -/
theorem gridPoint_injective {ε : ℝ} (hε : ε ≠ 0) : Injective (gridPoint (d := d) ε) := fun _ _ h ↦
  funext fun i ↦ Int.cast_inj.mp (mul_left_cancel₀ hε (by simpa using congr_arg (· i) h))

@[simp, grind =] lemma gridPoint_inj {ε : ℝ} (hε : ε ≠ 0) {k m : ℤᵈ} :
    gridPoint ε k = gridPoint ε m ↔ k = m := (gridPoint_injective hε).eq_iff

/-- Discrete interior grid $Q_\varepsilon = \{k \in \mathbb{Z}^d : \varepsilon k \in Q\}$. -/
def discreteGrid (Q : Set ℝᵈ) (ε : ℝ) : Set ℤᵈ := {k | gridPoint ε k ∈ Q}

lemma discreteGrid_def (Q : Set ℝᵈ) (ε : ℝ) : discreteGrid Q ε = {k | gridPoint ε k ∈ Q} := rfl

@[simp, grind =] lemma mem_discreteGrid {Q : Set ℝᵈ} {ε : ℝ} {k : ℤᵈ} :
    k ∈ discreteGrid Q ε ↔ gridPoint ε k ∈ Q := Iff.rfl

/-- For bounded $Q \subseteq \mathbb{R}^d$ and $\varepsilon > 0$, $Q_\varepsilon$ is finite. -/
theorem finite_discreteGrid {Q : Set ℝᵈ} {ε : ℝ} (hQ : Bornology.IsBounded Q) (hε : 0 < ε) :
    Set.Finite (discreteGrid Q ε) := by
  obtain ⟨R, hR⟩ := hQ.subset_closedBall (0 : ℝᵈ); let B : ℤ := ⌈max R 0 / ε⌉
  refine (Set.Finite.pi fun _ : Fin d ↦ Set.finite_Icc (-B) B).subset fun k hk i _ ↦ ?_
  have hc : ε * |(k i : ℝ)| ≤ max R 0 := by
    rw [← abs_of_pos hε, ← abs_mul]
    simpa only [Real.norm_eq_abs, gridPoint_apply] using (PiLp.norm_apply_le (gridPoint ε k) i)
      |>.trans ((mem_closedBall_zero_iff.mp (hR hk)).trans (le_max_left R 0))
  have hb := abs_le.mp (((le_div_iff₀' hε).mpr hc).trans (Int.le_ceil _))
  exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩

/-- `Finset` presentation of `discreteGrid Q ε` for bounded $Q$ and $\varepsilon > 0$. -/
def discreteGridFinset (Q : Set ℝᵈ) (hQ : Bornology.IsBounded Q) {ε : ℝ} (hε : 0 < ε) : Finset ℤᵈ :=
  (finite_discreteGrid hQ hε).toFinset

lemma discreteGridFinset_def (Q : Set ℝᵈ) (hQ : Bornology.IsBounded Q) {ε : ℝ} (hε : 0 < ε) :
    discreteGridFinset Q hQ hε = (finite_discreteGrid hQ hε).toFinset := rfl

@[simp, grind =] lemma mem_discreteGridFinset {Q : Set ℝᵈ} {hQ : Bornology.IsBounded Q} {ε : ℝ}
    {hε : 0 < ε} {k : ℤᵈ} : k ∈ discreteGridFinset Q hQ hε ↔ k ∈ discreteGrid Q ε :=
  Set.Finite.mem_toFinset _

/-- Symmetry predicate $-\Lambda = \Lambda$ for a finite difference stencil. -/
def IsSymmetricStencil (Λ : Finset ℤᵈ) : Prop := ∀ z ∈ Λ, -z ∈ Λ

lemma isSymmetricStencil_def (Λ : Finset ℤᵈ) : IsSymmetricStencil Λ = (∀ z ∈ Λ, -z ∈ Λ) := rfl

@[simp, grind =] lemma isSymmetricStencil_iff {Λ : Finset ℤᵈ} :
    IsSymmetricStencil Λ ↔ ∀ z ∈ Λ, -z ∈ Λ := Iff.rfl

/-- Predicate that a stencil $\Lambda$ contains all signed coordinate vectors $\pm e_i$. -/
def ContainsCoordBasis (Λ : Finset ℤᵈ) : Prop :=
  ∀ i : Fin d, Pi.single i (1 : ℤ) ∈ Λ ∧ Pi.single i (-1 : ℤ) ∈ Λ

lemma containsCoordBasis_def (Λ : Finset ℤᵈ) : ContainsCoordBasis Λ =
    (∀ i : Fin d, Pi.single i (1 : ℤ) ∈ Λ ∧ Pi.single i (-1 : ℤ) ∈ Λ) := rfl

@[simp, grind =] lemma containsCoordBasis_iff {Λ : Finset ℤᵈ} : ContainsCoordBasis Λ ↔
    ∀ i : Fin d, Pi.single i (1 : ℤ) ∈ Λ ∧ Pi.single i (-1 : ℤ) ∈ Λ := Iff.rfl

/-- Standard nearest-neighbor stencil $\{\pm e_i : i \in \mathrm{Fin}\, d\}$. -/
def nearestNeighborStencil (d : ℕ) : Finset (Fin d → ℤ) :=
  Finset.univ.biUnion fun i : Fin d ↦ {Pi.single i (1 : ℤ), Pi.single i (-1 : ℤ)}

lemma nearestNeighborStencil_def (d : ℕ) : nearestNeighborStencil d =
    Finset.univ.biUnion fun i : Fin d ↦ {Pi.single i (1 : ℤ), Pi.single i (-1 : ℤ)} := rfl

@[simp, grind =] lemma mem_nearestNeighborStencil {z : ℤᵈ} : z ∈ nearestNeighborStencil d ↔
    ∃ i : Fin d, z = Pi.single i (1 : ℤ) ∨ z = Pi.single i (-1 : ℤ) := by
  simp [nearestNeighborStencil]

/-- `nearestNeighborStencil d` is symmetric under negation. -/
theorem isSymmetricStencil_nearestNeighborStencil (d : ℕ) :
    IsSymmetricStencil (nearestNeighborStencil d) := fun z hz ↦ by
  rcases mem_nearestNeighborStencil.mp hz with ⟨i, rfl | rfl⟩
  · exact mem_nearestNeighborStencil.mpr ⟨i, Or.inr (by ext j; by_cases h : j = i <;> simp [h])⟩
  · exact mem_nearestNeighborStencil.mpr ⟨i, Or.inl (by ext j; by_cases h : j = i <;> simp [h])⟩

/-- `nearestNeighborStencil d` contains all signed coordinate basis vectors. -/
theorem containsCoordBasis_nearestNeighborStencil (d : ℕ) :
    ContainsCoordBasis (nearestNeighborStencil d) := fun i ↦
  ⟨mem_nearestNeighborStencil.mpr ⟨i, Or.inl rfl⟩, mem_nearestNeighborStencil.mpr ⟨i, Or.inr rfl⟩⟩

/-- Discrete $\Lambda$-boundary $\partial_\Lambda Q_\varepsilon$ of $Q_\varepsilon$. -/
def discreteBoundary (Q : Set ℝᵈ) (Λ : Finset ℤᵈ) (ε : ℝ) : Set ℤᵈ :=
  {y | (∃ x ∈ discreteGrid Q ε, ∃ z ∈ Λ, y = x + z) ∧ y ∉ discreteGrid Q ε}

lemma discreteBoundary_def (Q : Set ℝᵈ) (Λ : Finset ℤᵈ) (ε : ℝ) : discreteBoundary Q Λ ε =
    {y | (∃ x ∈ discreteGrid Q ε, ∃ z ∈ Λ, y = x + z) ∧ y ∉ discreteGrid Q ε} := rfl

@[simp, grind =] lemma mem_discreteBoundary {Q : Set ℝᵈ} {Λ : Finset ℤᵈ} {ε : ℝ} {y : ℤᵈ} :
    y ∈ discreteBoundary Q Λ ε ↔
      (∃ x ∈ discreteGrid Q ε, ∃ z ∈ Λ, y = x + z) ∧ y ∉ discreteGrid Q ε := Iff.rfl

/-- Discrete closure $\overline{Q}_\varepsilon = Q_\varepsilon \cup \partial_\Lambda Q_\varepsilon$
of $Q_\varepsilon$. -/
def discreteClosure (Q : Set ℝᵈ) (Λ : Finset ℤᵈ) (ε : ℝ) : Set ℤᵈ :=
  discreteGrid Q ε ∪ discreteBoundary Q Λ ε

lemma discreteClosure_def (Q : Set ℝᵈ) (Λ : Finset ℤᵈ) (ε : ℝ) :
    discreteClosure Q Λ ε = discreteGrid Q ε ∪ discreteBoundary Q Λ ε := rfl

@[simp, grind =] lemma mem_discreteClosure {Q : Set ℝᵈ} {Λ : Finset ℤᵈ} {ε : ℝ} {y : ℤᵈ} :
    y ∈ discreteClosure Q Λ ε ↔ y ∈ discreteGrid Q ε ∨ y ∈ discreteBoundary Q Λ ε := Iff.rfl

/-- For bounded $Q$ and $\varepsilon > 0$, $\overline{Q}_\varepsilon$ is finite. -/
theorem finite_discreteClosure {Q : Set ℝᵈ} (Λ : Finset ℤᵈ) {ε : ℝ} (hQ : Bornology.IsBounded Q)
    (hε : 0 < ε) : Set.Finite (discreteClosure Q Λ ε) :=
  (finite_discreteGrid hQ hε).union <| (((finite_discreteGrid hQ hε).prod Λ.finite_toSet).image
    fun p : ℤᵈ × ℤᵈ ↦ p.1 + p.2).subset <| by
      rintro _ ⟨⟨x, hx, z, hz, rfl⟩, -⟩; exact ⟨(x, z), ⟨hx, hz⟩, rfl⟩

/-- `Finset` presentation of `discreteClosure Q Λ ε` for bounded $Q$ and $\varepsilon > 0$. -/
def discreteClosureFinset (Q : Set ℝᵈ) (Λ : Finset ℤᵈ) (hQ : Bornology.IsBounded Q) {ε : ℝ}
    (hε : 0 < ε) : Finset ℤᵈ := (finite_discreteClosure Λ hQ hε).toFinset

lemma discreteClosureFinset_def (Q : Set ℝᵈ) (Λ : Finset ℤᵈ) (hQ : Bornology.IsBounded Q) {ε : ℝ}
    (hε : 0 < ε) : discreteClosureFinset Q Λ hQ hε =
      (finite_discreteClosure Λ hQ hε).toFinset := rfl

@[simp, grind =] lemma mem_discreteClosureFinset {Q : Set ℝᵈ} {Λ : Finset ℤᵈ}
    {hQ : Bornology.IsBounded Q} {ε : ℝ} {hε : 0 < ε} {y : ℤᵈ} :
    y ∈ discreteClosureFinset Q Λ hQ hε ↔ y ∈ discreteClosure Q Λ ε := Set.Finite.mem_toFinset _
end LatticeGrid

section DifferenceOperators
variable {d : ℕ}
local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)
local notation "ℤᵈ" => Fin d → ℤ

/-- Scaled forward difference $\nabla_z^\varepsilon u(k) = (u(k + z) - u(k)) / \varepsilon$. -/
def latticeDiffOp (ε : ℝ) (z : ℤᵈ) (u : ℤᵈ → ℝ) (k : ℤᵈ) : ℝ := (u (k + z) - u k) / ε

lemma latticeDiffOp_def (ε : ℝ) (z : ℤᵈ) (u : ℤᵈ → ℝ) (k : ℤᵈ) :
    latticeDiffOp ε z u k = (u (k + z) - u k) / ε := rfl

@[simp, grind =] lemma latticeDiffOp_zero (ε : ℝ) (z k : ℤᵈ) : latticeDiffOp ε z 0 k = 0 := by
  simp [latticeDiffOp]

@[simp] lemma latticeDiffOp_const (ε : ℝ) (z : ℤᵈ) (c : ℝ) (k : ℤᵈ) :
    latticeDiffOp ε z (fun _ ↦ c) k = 0 := by simp [latticeDiffOp]

@[simp, grind =] lemma latticeDiffOp_zero_step (ε : ℝ) (u : ℤᵈ → ℝ) (k : ℤᵈ) :
    latticeDiffOp ε 0 u k = 0 := by simp [latticeDiffOp]

@[simp, grind =] lemma latticeDiffOp_add (ε : ℝ) (z : ℤᵈ) (u v : ℤᵈ → ℝ) (k : ℤᵈ) :
    latticeDiffOp ε z (u + v) k = latticeDiffOp ε z u k + latticeDiffOp ε z v k := by
  simp only [latticeDiffOp, Pi.add_apply]; ring

@[simp, grind =] lemma latticeDiffOp_sub (ε : ℝ) (z : ℤᵈ) (u v : ℤᵈ → ℝ) (k : ℤᵈ) :
    latticeDiffOp ε z (u - v) k = latticeDiffOp ε z u k - latticeDiffOp ε z v k := by
  simp only [latticeDiffOp, Pi.sub_apply]; ring

@[simp, grind =] lemma latticeDiffOp_neg (ε : ℝ) (z : ℤᵈ) (u : ℤᵈ → ℝ) (k : ℤᵈ) :
    latticeDiffOp ε z (-u) k = -latticeDiffOp ε z u k := by
  simp only [latticeDiffOp, Pi.neg_apply]; ring

@[simp, grind =] lemma latticeDiffOp_smul (ε : ℝ) (z : ℤᵈ) (c : ℝ) (u : ℤᵈ → ℝ) (k : ℤᵈ) :
    latticeDiffOp ε z (c • u) k = c * latticeDiffOp ε z u k := by
  simp only [latticeDiffOp, Pi.smul_apply, smul_eq_mul]; ring

/-- Summation-by-parts adjoint identity for `latticeDiffOp` on finite sets. -/
theorem sum_latticeDiffOp_neg_mul_eq (ε : ℝ) (z : ℤᵈ) (φ v : ℤᵈ → ℝ) {S T : Finset ℤᵈ}
    (hv : ∀ k ∉ S, v k = 0) (hST : S ⊆ T) (hSz : ∀ k ∈ S, k - z ∈ T) :
    ∑ k ∈ T, latticeDiffOp ε (-z) φ k * v k = ∑ k ∈ T, φ k * latticeDiffOp ε z v k := by
  have h1 := (Finset.sum_subset hST fun k _ hk ↦ by rw [hv k hk, mul_zero] :
    ∑ k ∈ S, φ k * v k = ∑ k ∈ T, φ k * v k).symm
  have h2 := (Finset.sum_subset hST fun k _ hk ↦ by rw [hv k hk, mul_zero] :
    ∑ k ∈ S, φ (k - z) * v k = ∑ k ∈ T, φ (k - z) * v k).symm
  let emb : ℤᵈ ↪ ℤᵈ := ⟨fun k ↦ k - z, sub_left_injective⟩
  have hemb : S.map emb ⊆ T := fun m hm ↦ by
    rcases Finset.mem_map.mp hm with ⟨k, hk, rfl⟩; exact hSz k hk
  have h3 : ∑ m ∈ T, φ m * v (m + z) = ∑ k ∈ S, φ (k - z) * v k := by
    rw [← Finset.sum_subset hemb fun m _ hm ↦ by
      rw [hv (m + z) fun hc ↦ hm (Finset.mem_map.mpr ⟨m + z, hc, by simp [emb]⟩), mul_zero]]
    simp [emb]
  rw [show ∑ k ∈ T, latticeDiffOp ε (-z) φ k * v k =
        (∑ k ∈ T, φ (k - z) * v k - ∑ k ∈ T, φ k * v k) / ε by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [latticeDiffOp_def, ← sub_eq_add_neg]; ring,
    show ∑ k ∈ T, φ k * latticeDiffOp ε z v k =
        (∑ k ∈ T, φ k * v (k + z) - ∑ k ∈ T, φ k * v k) / ε by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [latticeDiffOp_def]; ring, h1, h2, h3]

/-- Discrete divergence-form elliptic difference operator. -/
def discreteDivOp (ε : ℝ) (Λ : Finset ℤᵈ) (A : ℤᵈ → Matrix Λ Λ ℝ) (u : ℤᵈ → ℝ) (k : ℤᵈ) : ℝ :=
  ∑ i : Λ, latticeDiffOp ε (-i.1) (fun y ↦ ∑ j : Λ, A y i j * latticeDiffOp ε j.1 u y) k

lemma discreteDivOp_def (ε : ℝ) (Λ : Finset ℤᵈ) (A : ℤᵈ → Matrix Λ Λ ℝ) (u : ℤᵈ → ℝ) (k : ℤᵈ) :
    discreteDivOp ε Λ A u k =
      ∑ i : Λ, latticeDiffOp ε (-i.1) (fun y ↦ ∑ j : Λ, A y i j * latticeDiffOp ε j.1 u y) k := rfl

@[simp, grind =] lemma discreteDivOp_zero (ε : ℝ) (Λ : Finset ℤᵈ) (A : ℤᵈ → Matrix Λ Λ ℝ) (k : ℤᵈ) :
    discreteDivOp ε Λ A 0 k = 0 := by simp [discreteDivOp]

@[simp, grind =] lemma discreteDivOp_add (ε : ℝ) (Λ : Finset ℤᵈ) (A : ℤᵈ → Matrix Λ Λ ℝ)
    (u v : ℤᵈ → ℝ) (k : ℤᵈ) :
    discreteDivOp ε Λ A (u + v) k = discreteDivOp ε Λ A u k + discreteDivOp ε Λ A v k := by
  simp only [discreteDivOp_def, latticeDiffOp_add, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun (i : Λ) _ ↦ latticeDiffOp_add ε (-i.1) _ _ k

@[simp, grind =] lemma discreteDivOp_smul (ε : ℝ) (Λ : Finset ℤᵈ) (A : ℤᵈ → Matrix Λ Λ ℝ) (c : ℝ)
    (u : ℤᵈ → ℝ) (k : ℤᵈ) : discreteDivOp ε Λ A (c • u) k = c * discreteDivOp ε Λ A u k := by
  rw [discreteDivOp_def, discreteDivOp_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (fun y ↦ ∑ j : Λ, A y i j * latticeDiffOp ε j.1 (c • u) y) =
      c • fun y ↦ ∑ j : Λ, A y i j * latticeDiffOp ε j.1 u y by
    ext y; simp [Finset.mul_sum, mul_left_comm], latticeDiffOp_smul]

/-- Macroscopic discrete flux vector in $\mathbb{R}^d$. -/
def discreteFluxVec (ε : ℝ) (Λ : Finset ℤᵈ) (A : ℤᵈ → Matrix Λ Λ ℝ) (u : ℤᵈ → ℝ) (k : ℤᵈ) : ℝᵈ :=
  WithLp.toLp 2 fun r ↦ ∑ i : Λ, ∑ j : Λ, (i.1 r : ℝ) * A k i j * latticeDiffOp ε j.1 u k

lemma discreteFluxVec_def (ε : ℝ) (Λ : Finset ℤᵈ) (A : ℤᵈ → Matrix Λ Λ ℝ) (u : ℤᵈ → ℝ) (k : ℤᵈ) :
    discreteFluxVec ε Λ A u k =
      WithLp.toLp 2 fun r ↦ ∑ i : Λ, ∑ j : Λ, (i.1 r : ℝ) * A k i j * latticeDiffOp ε j.1 u k := rfl

@[simp, grind =] lemma discreteFluxVec_apply (ε : ℝ) (Λ : Finset ℤᵈ) (A : ℤᵈ → Matrix Λ Λ ℝ)
    (u : ℤᵈ → ℝ) (k : ℤᵈ) (r : Fin d) : discreteFluxVec ε Λ A u k r =
      ∑ i : Λ, ∑ j : Λ, (i.1 r : ℝ) * A k i j * latticeDiffOp ε j.1 u k := rfl

/-- Random-walk mean-value identity for symmetric $\Lambda$ and bond-symmetric transition weights
summing to $1$, with halved diagonal conductivity matrix. -/
theorem discreteDivOp_eq_randomWalk {ε : ℝ} (hε : ε ≠ 0) {Λ : Finset ℤᵈ} (hΛ : IsSymmetricStencil Λ)
    (p : ℤᵈ → Λ → ℝ) (hp_sum : ∀ k, ∑ i : Λ, p k i = 1)
    (hp_symm : ∀ (k : ℤᵈ) (i : Λ) (hi : -i.1 ∈ Λ), p k i = p (k + i.1) ⟨-i.1, hi⟩)
    (u : ℤᵈ → ℝ) (k : ℤᵈ) : discreteDivOp ε Λ
      (fun y ↦ Matrix.of fun i j ↦ if i = j ∧ i.1 ≠ 0 then (1 / 2 : ℝ) * p y i else 0) u k =
      (u k - ∑ i : Λ, p k i * u (k + i.1)) / ε ^ 2 := by
  have hinner : ∀ (i : Λ) (y : ℤᵈ), (∑ j : Λ, (Matrix.of fun i' j' : Λ ↦
      if i' = j' ∧ i'.1 ≠ 0 then (1 / 2 : ℝ) * p y i' else 0) i j * latticeDiffOp ε j.1 u y) =
      (1 / 2 : ℝ) * p y i * latticeDiffOp ε i.1 u y := fun i y ↦ by
    rw [Finset.sum_eq_single i]
    · by_cases hi0 : i.1 = 0 <;> simp [hi0]
    · exact fun j _ hji ↦ by simp [hji.symm]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  simp only [discreteDivOp_def, hinner]
  let negEquiv : Λ ≃ Λ := ⟨fun i ↦ ⟨-i.1, hΛ i.1 i.2⟩, fun i ↦ ⟨-i.1, hΛ i.1 i.2⟩,
    fun i ↦ by ext; simp, fun i ↦ by ext; simp⟩
  simp_rw [show ∀ i : Λ, latticeDiffOp ε (-i.1) (fun y ↦ (1 / 2 : ℝ) * p y i *
      latticeDiffOp ε i.1 u y) k = (p (k - i.1) i * (u k - u (k - i.1)) +
        p k i * (u k - u (k + i.1))) / (2 * ε ^ 2) from fun i ↦ by
      simp only [latticeDiffOp_def, ← sub_eq_add_neg, sub_add_cancel]; field_simp [hε]; ring,
    ← Finset.sum_div, Finset.sum_add_distrib]
  have hreindex : ∑ i : Λ, p (k - i.1) i * (u k - u (k - i.1)) =
      ∑ j : Λ, p k j * (u k - u (k + j.1)) := by
    rw [← Equiv.sum_comp negEquiv]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show k - (negEquiv j).1 = k + j.1 by simp [negEquiv, sub_neg_eq_add],
      show negEquiv j = ⟨-j.1, hΛ j.1 j.2⟩ from rfl, ← hp_symm k j (hΛ j.1 j.2)]
  have hsum_diff : ∑ j : Λ, p k j * (u k - u (k + j.1)) = u k - ∑ j : Λ, p k j * u (k + j.1) := by
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum k, one_mul]
  rw [hreindex, hsum_diff]; field_simp [hε]; ring
end DifferenceOperators

section DiscreteSobolev
variable {d : ℕ}
local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)
local notation "ℤᵈ" => Fin d → ℤ

/-- Predicate that $u : \mathbb{Z}^d \to \mathbb{R}$ vanishes outside $Q_\varepsilon$. -/
def IsSupportedOnGrid (Q : Set ℝᵈ) (ε : ℝ) (u : ℤᵈ → ℝ) : Prop := ∀ k ∉ discreteGrid Q ε, u k = 0

lemma isSupportedOnGrid_def (Q : Set ℝᵈ) (ε : ℝ) (u : ℤᵈ → ℝ) :
    IsSupportedOnGrid Q ε u = (∀ k ∉ discreteGrid Q ε, u k = 0) := rfl

@[simp, grind =] lemma isSupportedOnGrid_iff {Q : Set ℝᵈ} {ε : ℝ} {u : ℤᵈ → ℝ} :
    IsSupportedOnGrid Q ε u ↔ ∀ k ∉ discreteGrid Q ε, u k = 0 := Iff.rfl

/-- Scaled discrete $L^2(Q_\varepsilon)$ squared norm. -/
def discreteL2NormSq (Q : Set ℝᵈ) (hQ : Bornology.IsBounded Q) (ε : ℝ) (hε : 0 < ε) (u : ℤᵈ → ℝ) :
    ℝ := ε ^ d * ∑ k ∈ discreteGridFinset Q hQ hε, (u k) ^ 2

lemma discreteL2NormSq_def (Q : Set ℝᵈ) (hQ : Bornology.IsBounded Q) (ε : ℝ) (hε : 0 < ε)
    (u : ℤᵈ → ℝ) : discreteL2NormSq Q hQ ε hε u =
      ε ^ d * ∑ k ∈ discreteGridFinset Q hQ hε, (u k) ^ 2 := rfl

/-- Scaled discrete $W^{1,2}_0(Q_\varepsilon)$ squared seminorm. -/
def discreteH10NormSq (Q : Set ℝᵈ) (Λ : Finset ℤᵈ) (hQ : Bornology.IsBounded Q) (ε : ℝ)
    (hε : 0 < ε) (u : ℤᵈ → ℝ) : ℝ :=
  ε ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQ hε, ∑ i : Λ, (latticeDiffOp ε i.1 u k) ^ 2

lemma discreteH10NormSq_def (Q : Set ℝᵈ) (Λ : Finset ℤᵈ) (hQ : Bornology.IsBounded Q) (ε : ℝ)
    (hε : 0 < ε) (u : ℤᵈ → ℝ) : discreteH10NormSq Q Λ hQ ε hε u =
      ε ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQ hε, ∑ i : Λ, (latticeDiffOp ε i.1 u k) ^ 2 := rfl

private lemma latticeDiffOp_eq_zero_of_notMem_discreteClosure {Q : Set ℝᵈ} {Λ : Finset ℤᵈ}
    (hΛ : IsSymmetricStencil Λ) {ε : ℝ} {u : ℤᵈ → ℝ} (hu : IsSupportedOnGrid Q ε u) {z : ℤᵈ}
    (hz : z ∈ Λ) {k : ℤᵈ} (hk : k ∉ discreteClosure Q Λ ε) : latticeDiffOp ε z u k = 0 := by
  have hk_g : k ∉ discreteGrid Q ε := fun h ↦ hk (Or.inl h)
  simp [latticeDiffOp_def, hu k hk_g, hu (k + z) fun h ↦
    hk (Or.inr ⟨⟨k + z, h, -z, hΛ z hz, by simp⟩, hk_g⟩)]

/-- For symmetric $\Lambda$ and $u$ supported on $Q_\varepsilon$, `discreteH10NormSq` equals the
sum over any finite superset $T \supseteq \overline{Q}_\varepsilon$ on $\mathbb{Z}^d$. -/
theorem discreteH10NormSq_eq_sum_superset {Q : Set ℝᵈ} {Λ : Finset ℤᵈ} (hΛ : IsSymmetricStencil Λ)
    (hQ : Bornology.IsBounded Q) {ε : ℝ} (hε : 0 < ε) {u : ℤᵈ → ℝ} (hu : IsSupportedOnGrid Q ε u)
    {T : Finset ℤᵈ} (hT : discreteClosureFinset Q Λ hQ hε ⊆ T) :
    discreteH10NormSq Q Λ hQ ε hε u = ε ^ d * ∑ k ∈ T, ∑ i : Λ, (latticeDiffOp ε i.1 u k) ^ 2 := by
  rw [discreteH10NormSq_def]; congr 1
  refine Finset.sum_subset hT fun k _ hk ↦ Finset.sum_eq_zero fun i _ ↦ ?_
  rw [latticeDiffOp_eq_zero_of_notMem_discreteClosure hΛ hu i.2
    (fun hc ↦ hk (mem_discreteClosureFinset.mpr hc)), sq, mul_zero]

/-- Discrete weak-form summation-by-parts identity for `discreteDivOp`. -/
theorem sum_discreteDivOp_mul_eq {Q : Set ℝᵈ} {Λ : Finset ℤᵈ} (hΛ : IsSymmetricStencil Λ)
    (hQ : Bornology.IsBounded Q) {ε : ℝ} (hε : 0 < ε) (A : ℤᵈ → Matrix Λ Λ ℝ) (u : ℤᵈ → ℝ)
    {v : ℤᵈ → ℝ} (hv : IsSupportedOnGrid Q ε v) :
    ∑ k ∈ discreteGridFinset Q hQ hε, discreteDivOp ε Λ A u k * v k =
      ∑ k ∈ discreteClosureFinset Q Λ hQ hε,
        ∑ i : Λ, ∑ j : Λ, A k i j * latticeDiffOp ε j.1 u k * latticeDiffOp ε i.1 v k := by
  let S := discreteGridFinset Q hQ hε; let T := discreteClosureFinset Q Λ hQ hε
  have hST : S ⊆ T :=
    fun _ hk ↦ mem_discreteClosureFinset.mpr (Or.inl (mem_discreteGridFinset.mp hk))
  have hvS : ∀ k ∉ S, v k = 0 := fun k hk ↦ hv k fun hc ↦ hk (mem_discreteGridFinset.mpr hc)
  rw [Finset.sum_subset hST fun k _ hk ↦ by rw [hvS k hk, mul_zero]]
  simp_rw [discreteDivOp_def, Finset.sum_mul]; rw [Finset.sum_comm]
  simp_rw [show ∀ i : Λ, ∑ k ∈ T, latticeDiffOp ε (-i.1)
      (fun y ↦ ∑ j : Λ, A y i j * latticeDiffOp ε j.1 u y) k * v k =
      ∑ k ∈ T, (∑ j : Λ, A k i j * latticeDiffOp ε j.1 u k) * latticeDiffOp ε i.1 v k from
    fun i ↦ sum_latticeDiffOp_neg_mul_eq ε i.1 _ v hvS hST fun k hk ↦ mem_discreteClosureFinset.mpr
      <| by by_cases hki : k - i.1 ∈ discreteGrid Q ε
            · exact Or.inl hki
            · exact Or.inr ⟨⟨k, mem_discreteGridFinset.mp hk, -i.1, hΛ i.1 i.2,
                sub_eq_add_neg k i.1⟩, hki⟩, Finset.sum_mul]
  exact Finset.sum_comm

private lemma sum_shift_latticeDiffOp_sq_le {Q : Set ℝᵈ} (hQ : Bornology.IsBounded Q)
    {Λ : Finset ℤᵈ} (hΛ_symm : IsSymmetricStencil Λ) {ε : ℝ} (hε : 0 < ε) {u : ℤᵈ → ℝ}
    (hu : IsSupportedOnGrid Q ε u) {w : ℤᵈ} (hw : w ∈ Λ) (A : Finset ℤᵈ) (p : ℤᵈ) :
    ∑ k ∈ A, (latticeDiffOp ε w u (k + p)) ^ 2 ≤
      ∑ y ∈ discreteClosureFinset Q Λ hQ hε, (latticeDiffOp ε w u y) ^ 2 := by
  classical
  let T := discreteClosureFinset Q Λ hQ hε; let emb : ℤᵈ ↪ ℤᵈ := ⟨(· + p), add_left_injective p⟩
  have hmap : ∑ k ∈ A, (latticeDiffOp ε w u (k + p)) ^ 2 =
      ∑ y ∈ A.map emb, (latticeDiffOp ε w u y) ^ 2 :=
    (Finset.sum_map A emb fun y ↦ (latticeDiffOp ε w u y) ^ 2).symm
  have hinter : ∑ y ∈ A.map emb ∩ T, (latticeDiffOp ε w u y) ^ 2 =
      ∑ y ∈ A.map emb, (latticeDiffOp ε w u y) ^ 2 :=
    Finset.sum_subset Finset.inter_subset_left fun y hy hyT ↦ by
      simp [latticeDiffOp_eq_zero_of_notMem_discreteClosure hΛ_symm hu hw
        fun hc ↦ hyT (Finset.mem_inter.mpr ⟨hy, mem_discreteClosureFinset.mpr hc⟩)]
  rw [hmap, ← hinter]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ ↦ sq_nonneg _

/-- Uniform discrete Poincaré inequality on $Q \subseteq B(0, R)$ for $\varepsilon \in (0, 1]$,
with $\varepsilon$-independent constant $(2 R + 1)^2 > 0$. -/
theorem discreteL2NormSq_le_mul_discreteH10NormSq [NeZero d] {Q : Set ℝᵈ} {R : ℝ} (hR : 0 < R)
    (hQ_ball : Q ⊆ Metric.ball 0 R) (hQ : Bornology.IsBounded Q) {Λ : Finset ℤᵈ}
    (hΛ_symm : IsSymmetricStencil Λ) (hΛ_basis : ContainsCoordBasis Λ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {u : ℤᵈ → ℝ} (hu : IsSupportedOnGrid Q ε u) :
    discreteL2NormSq Q hQ ε hε u ≤ (2 * R + 1) ^ 2 * discreteH10NormSq Q Λ hQ ε hε u := by
  let e₀ : ℤᵈ := Pi.single 0 1; let i₀ : Λ := ⟨e₀, (hΛ_basis 0).1⟩; let N : ℕ := ⌊2 * R / ε⌋₊ + 1
  let S := discreteGridFinset Q hQ hε; let T := discreteClosureFinset Q Λ hQ hε
  have hexit : ∀ k ∈ S, u (k + (N : ℤ) • e₀) = 0 := fun k hk ↦ hu _ fun hmem ↦ by
    have hk0 : |ε * (k 0 : ℝ)| < R := by
      simpa only [Real.norm_eq_abs, gridPoint_apply] using (PiLp.norm_apply_le (gridPoint ε k) 0)
        |>.trans_lt (mem_ball_zero_iff.mp (hQ_ball (mem_discreteGridFinset.mp hk)))
    have hm0 : |gridPoint ε (k + (N : ℤ) • e₀) 0| < R := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (gridPoint ε (k + (N : ℤ) • e₀)) 0)
        |>.trans_lt (mem_ball_zero_iff.mp (hQ_ball hmem))
    have hN_gt : 2 * R < ε * (N : ℝ) :=
      (div_lt_iff₀' hε).mp (by dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _)
    rw [show gridPoint ε (k + (N : ℤ) • e₀) 0 = ε * (k 0 : ℝ) + ε * (N : ℝ) by simp [e₀]] at hm0
    linarith [(abs_lt.mp hk0).1, (abs_lt.mp hm0).2]
  have hpt : ∀ k ∈ S, (u k) ^ 2 ≤
      ε ^ 2 * (N : ℝ) * ∑ m ∈ Finset.range N, (latticeDiffOp ε e₀ u (k + (m : ℤ) • e₀)) ^ 2 := by
    intro k hk
    have htel : ε * ∑ m ∈ Finset.range N, latticeDiffOp ε e₀ u (k + (m : ℤ) • e₀) = -u k := by
      rw [Finset.mul_sum]; simp_rw [show ∀ m : ℕ, ε * latticeDiffOp ε e₀ u (k + (m : ℤ) • e₀) =
          u (k + ((m + 1 : ℕ) : ℤ) • e₀) - u (k + (m : ℤ) • e₀) from fun m ↦ by
        rw [latticeDiffOp_def, mul_div_cancel₀ _ hε.ne', Nat.cast_add, Nat.cast_one, add_smul,
          one_smul, add_assoc]]
      exact (Finset.sum_range_sub (fun m : ℕ ↦ u (k + (m : ℤ) • e₀)) N).trans
        (by rw [hexit k hk, Nat.cast_zero, zero_smul, add_zero, zero_sub])
    rw [show (u k) ^ 2 = ε ^ 2 * (∑ m ∈ Finset.range N,
      latticeDiffOp ε e₀ u (k + (m : ℤ) • e₀)) ^ 2 by rw [← neg_sq, ← htel]; ring, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun _ ↦ (1 : ℝ))
        (fun m ↦ latticeDiffOp ε e₀ u (k + (m : ℤ) • e₀))) (sq_nonneg ε)
  have hsum : ∑ k ∈ S, (u k) ^ 2 ≤
      (ε * (N : ℝ)) ^ 2 * ∑ y ∈ T, ∑ i : Λ, (latticeDiffOp ε i.1 u y) ^ 2 := by
    calc ∑ k ∈ S, (u k) ^ 2 ≤ ε ^ 2 * (N : ℝ) * ∑ m ∈ Finset.range N,
            ∑ k ∈ S, (latticeDiffOp ε e₀ u (k + (m : ℤ) • e₀)) ^ 2 :=
          (Finset.sum_le_sum hpt).trans_eq (by rw [← Finset.mul_sum, Finset.sum_comm])
      _ ≤ ε ^ 2 * (N : ℝ) * ∑ _m ∈ Finset.range N, ∑ y ∈ T, ∑ i : Λ,
            (latticeDiffOp ε i.1 u y) ^ 2 := by
          gcongr with m; exact (sum_shift_latticeDiffOp_sq_le hQ hΛ_symm hε hu i₀.2 S _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.single_le_sum
              (f := fun i : Λ ↦ (latticeDiffOp ε i.1 u _) ^ 2) (fun _ _ ↦ sq_nonneg _)
              (Finset.mem_univ i₀))
      _ = _ := by simp [Finset.sum_const, mul_pow]; ring
  have hεN_le : ε * (N : ℝ) ≤ 2 * R + 1 := by
    have hmul := (le_div_iff₀' hε).mp (Nat.floor_le (show 0 ≤ 2 * R / ε by positivity))
    linarith [show ε * (N : ℝ) = ε * (⌊2 * R / ε⌋₊ : ℝ) + ε by simp [N, mul_add]]
  rw [discreteL2NormSq_def, discreteH10NormSq_def, ← mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hεN_le 2)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))) (pow_nonneg hε.le d)

/-- Pointwise nearest-neighbor coercivity of $A(k)$ implies full discrete energy coercivity on
$W^{1,2}_0(Q_\varepsilon)$ with an explicit $\varepsilon$-independent constant. -/
theorem discreteEnergy_coercive_of_nearestNeighbor {Q : Set ℝᵈ} (hQ : Bornology.IsBounded Q)
    {Λ : Finset ℤᵈ} (hΛ_symm : IsSymmetricStencil Λ) (hΛ_basis : ContainsCoordBasis Λ) {ε : ℝ}
    (hε : 0 < ε) {A : ℤᵈ → Matrix Λ Λ ℝ} {c₂' : ℝ} (hc₂' : 0 < c₂')
    (hnn : ∀ (k : ℤᵈ) (η : Λ → ℝ), c₂' * ∑ r : Fin d,
        (η ⟨Pi.single r 1, (hΛ_basis r).1⟩ ^ 2 + η ⟨Pi.single r (-1), (hΛ_basis r).2⟩ ^ 2) ≤
      ∑ i : Λ, ∑ j : Λ, A k i j * η j * η i) :
    let M : ℝ := 1 + ∑ i : Λ, ((∑ r : Fin d, (i.1 r).natAbs : ℕ) : ℝ) ^ 2
    0 < c₂' / M ∧ ∀ v : ℤᵈ → ℝ, IsSupportedOnGrid Q ε v →
      (c₂' / M) * discreteH10NormSq Q Λ hQ ε hε v ≤
        ε ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQ hε,
          ∑ i : Λ, ∑ j : Λ, A k i j * latticeDiffOp ε j.1 v k * latticeDiffOp ε i.1 v k := by
  intro M
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine ⟨div_pos hc₂' hM_pos, fun v hv ↦ ?_⟩
  let T := discreteClosureFinset Q Λ hQ hε
  let NN : ℝ := ∑ k ∈ T, ∑ r : Fin d,
    ((latticeDiffOp ε (Pi.single r 1) v k) ^ 2 + (latticeDiffOp ε (Pi.single r (-1)) v k) ^ 2)
  have hNN_nn : 0 ≤ NN :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hlist_sq : ∀ (L : List ℤᵈ) (k : ℤᵈ), (latticeDiffOp ε L.sum v k) ^ 2 ≤ (L.length : ℝ) *
      ∑ idx : Fin L.length, (latticeDiffOp ε (L.get idx) v (k + (L.take idx.1).sum)) ^ 2 := by
    intro L k
    have htel : v (k + L.sum) - v k =
        ε * ∑ idx : Fin L.length, latticeDiffOp ε (L.get idx) v (k + (L.take idx.1).sum) := by
      induction L generalizing k with
      | nil => simp
      | cons w ws ih =>
        have hsum_succ : ∑ idx : Fin (w :: ws).length,
            latticeDiffOp ε ((w :: ws).get idx) v (k + (List.take idx.1 (w :: ws)).sum) =
            latticeDiffOp ε w v k + ∑ idx : Fin ws.length,
              latticeDiffOp ε (ws.get idx) v (k + w + (List.take idx.1 ws).sum) :=
          (Fin.sum_univ_succ fun idx : Fin (ws.length + 1) ↦
            latticeDiffOp ε ((w :: ws).get idx) v (k + (List.take idx.1 (w :: ws)).sum)).trans
            (by simp [List.take_succ_cons, add_assoc])
        rw [List.sum_cons, ← add_assoc, show v (k + w + ws.sum) - v k =
            (v (k + w) - v k) + (v (k + w + ws.sum) - v (k + w)) by ring, ih (k + w), hsum_succ,
          show v (k + w) - v k = ε * latticeDiffOp ε w v k by
            rw [latticeDiffOp_def, mul_div_cancel₀ _ hε.ne'], mul_add]
    rw [latticeDiffOp_def, htel, mul_div_cancel_left₀ _ hε.ne']
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ))
      fun idx : Fin L.length ↦ latticeDiffOp ε (L.get idx) v (k + (L.take idx.1).sum)
  have hunit_le : ∀ w : ℤᵈ, (∃ r : Fin d, w = Pi.single r 1 ∨ w = Pi.single r (-1)) →
      ∀ p : ℤᵈ, ∑ k ∈ T, (latticeDiffOp ε w v (k + p)) ^ 2 ≤ NN := by
    rintro w ⟨r, hw⟩ p
    refine (sum_shift_latticeDiffOp_sq_le hQ hΛ_symm hε hv
      (hw.elim (fun h ↦ h ▸ (hΛ_basis r).1) (fun h ↦ h ▸ (hΛ_basis r).2)) T p).trans
      (Finset.sum_le_sum fun y _ ↦ le_trans ?_ (Finset.single_le_sum
        (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ r)))
    rcases hw with rfl | rfl <;>
      [exact le_add_of_nonneg_right (sq_nonneg _); exact le_add_of_nonneg_left (sq_nonneg _)]
  have hstencil : ∀ i : Λ, ∑ k ∈ T, (latticeDiffOp ε i.1 v k) ^ 2 ≤
      ((∑ r : Fin d, (i.1 r).natAbs : ℕ) : ℝ) ^ 2 * NN := fun i ↦ by
    let step (r : Fin d) : ℤᵈ := if 0 ≤ i.1 r then Pi.single r 1 else Pi.single r (-1)
    let L := (List.finRange d).flatMap fun r ↦ List.replicate (i.1 r).natAbs (step r)
    have hflat : ∀ l : List (Fin d), (l.flatMap fun r ↦ List.replicate (i.1 r).natAbs (step r)).sum
        = (l.map fun r ↦ (i.1 r).natAbs • step r).sum := fun l ↦ by
      induction l with | nil => simp | cons a as ih => simp [List.flatMap_cons, ih]
    have hsum : L.sum = i.1 := by
      ext j; rw [hflat, ← Fin.sum_univ_def, Finset.sum_apply, Finset.sum_eq_single j]
      · simp only [Pi.smul_apply, nsmul_eq_mul, step]
        by_cases hz : 0 ≤ i.1 j <;>
          [simp [hz, abs_of_nonneg hz]; simp [hz, abs_of_neg (not_le.mp hz)]]
      · intro r _ hrj; by_cases hz : 0 ≤ i.1 r <;> simp [step, hz, Pi.single_eq_of_ne hrj.symm]
      · exact fun hj ↦ absurd (Finset.mem_univ j) hj
    have hlen : L.length = ∑ r : Fin d, (i.1 r).natAbs := by
      simp [L, List.length_flatMap, ← Fin.sum_univ_def]
    calc ∑ k ∈ T, (latticeDiffOp ε i.1 v k) ^ 2 ≤ (L.length : ℝ) * ∑ idx : Fin L.length,
            ∑ k ∈ T, (latticeDiffOp ε (L.get idx) v (k + (L.take idx.1).sum)) ^ 2 := by
          rw [← hsum]; exact (Finset.sum_le_sum fun k _ ↦ hlist_sq L k).trans_eq
            (by rw [← Finset.mul_sum, Finset.sum_comm])
      _ ≤ (L.length : ℝ) * ∑ _idx : Fin L.length, NN := by
          gcongr with idx
          rcases List.mem_flatMap.mp (List.get_mem L idx) with ⟨r, _, hwr⟩
          rcases List.mem_replicate.mp hwr with ⟨_, hget⟩
          refine hunit_le _ ⟨r, ?_⟩ _; rw [hget]; by_cases hz : 0 ≤ i.1 r <;> simp [step, hz]
      _ = _ := by simp [hlen, sq]; ring
  have hH1_le : ∑ k ∈ T, ∑ i : Λ, (latticeDiffOp ε i.1 v k) ^ 2 ≤ M * NN := by
    rw [Finset.sum_comm]; exact (Finset.sum_le_sum fun i _ ↦ hstencil i).trans <|
      (Finset.sum_mul ..).symm.trans_le <| mul_le_mul_of_nonneg_right (by simp [M]) hNN_nn
  rw [discreteH10NormSq_def, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hε.le d)
  exact ((div_eq_mul_inv c₂' M ▸ mul_assoc c₂' M⁻¹ _ ▸ mul_le_mul_of_nonneg_left
    ((inv_mul_le_iff₀ hM_pos).mpr hH1_le) hc₂'.le)).trans <|
    (Finset.mul_sum ..).trans_le (Finset.sum_le_sum fun k _ ↦ hnn k fun j ↦ latticeDiffOp ε j.1 v k)

/-- Unique solvability and uniform $W^{1,2}_0(Q_\varepsilon)$ estimate for the discrete Dirichlet
problem on $Q \subseteq B(0, R)$ with $\varepsilon \in (0, 1]$. -/
theorem existsUnique_discreteDirichlet [NeZero d] {Q : Set ℝᵈ} {R : ℝ} (hR : 0 < R)
    (hQ_ball : Q ⊆ Metric.ball 0 R) (hQ : Bornology.IsBounded Q) {Λ : Finset ℤᵈ}
    (hΛ_symm : IsSymmetricStencil Λ) (hΛ_basis : ContainsCoordBasis Λ) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {A : ℤᵈ → Matrix Λ Λ ℝ} {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hcoerc : ∀ v : ℤᵈ → ℝ, IsSupportedOnGrid Q ε v → c₂ * discreteH10NormSq Q Λ hQ ε hε v ≤
      ε ^ d * ∑ k ∈ discreteClosureFinset Q Λ hQ hε,
        ∑ i : Λ, ∑ j : Λ, A k i j * latticeDiffOp ε j.1 v k * latticeDiffOp ε i.1 v k) :
    ∃ C > 0, ∀ f : ℤᵈ → ℝ, (∃! u : ℤᵈ → ℝ, IsSupportedOnGrid Q ε u ∧
      ∀ k ∈ discreteGrid Q ε, discreteDivOp ε Λ A u k = f k) ∧
      ∀ u : ℤᵈ → ℝ, IsSupportedOnGrid Q ε u →
        (∀ k ∈ discreteGrid Q ε, discreteDivOp ε Λ A u k = f k) →
        discreteH10NormSq Q Λ hQ ε hε u ≤ C * discreteL2NormSq Q hQ ε hε f := by
  classical
  let S := discreteGridFinset Q hQ hε
  have hapriori : ∀ {f u : ℤᵈ → ℝ}, IsSupportedOnGrid Q ε u →
      (∀ k ∈ discreteGrid Q ε, discreteDivOp ε Λ A u k = f k) →
      discreteH10NormSq Q Λ hQ ε hε u ≤ ((2 * R + 1) / c₂) ^ 2 * discreteL2NormSq Q hQ ε hε f := by
    intro f u hu heq; let H := discreteH10NormSq Q Λ hQ ε hε u
    have hH_nn : 0 ≤ H := mul_nonneg (pow_nonneg hε.le d)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hL2_nn : 0 ≤ discreteL2NormSq Q hQ ε hε f :=
      mul_nonneg (pow_nonneg hε.le d) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    by_cases hH0 : H = 0
    · change H ≤ _; rw [hH0]; exact mul_nonneg (sq_nonneg _) hL2_nn
    have hH_pos : 0 < H := lt_of_le_of_ne hH_nn (Ne.symm hH0)
    have hpair : c₂ * H ≤ ε ^ d * ∑ k ∈ S, f k * u k := (hcoerc u hu).trans <| by
      rw [← sum_discreteDivOp_mul_eq hΛ_symm hQ hε A u hu]
      exact le_of_eq (congr_arg (ε ^ d * ·) (Finset.sum_congr rfl fun k hk ↦ by
        rw [heq k (mem_discreteGridFinset.mp hk)]))
    have hcs : (ε ^ d * ∑ k ∈ S, f k * u k) ^ 2 ≤
        discreteL2NormSq Q hQ ε hε f * discreteL2NormSq Q hQ ε hε u := by
      rw [discreteL2NormSq_def, discreteL2NormSq_def, mul_pow]
      exact (mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq S f u)
        (sq_nonneg _)).trans_eq (by ring)
    have hsq := (pow_le_pow_left₀ (mul_nonneg hc₂.le hH_nn) hpair 2).trans <| hcs.trans <|
      mul_le_mul_of_nonneg_left
        (discreteL2NormSq_le_mul_discreteH10NormSq hR hQ_ball hQ hΛ_symm hΛ_basis hε hε1 hu) hL2_nn
    have hcancel : c₂ ^ 2 * H ≤ (2 * R + 1) ^ 2 * discreteL2NormSq Q hQ ε hε f :=
      le_of_mul_le_mul_right (by linarith [show c₂ ^ 2 * H * H = (c₂ * H) ^ 2 by ring]) hH_pos
    rw [div_pow, div_mul_eq_mul_div]; exact (le_div_iff₀ (pow_pos hc₂ 2)).mpr (by linarith)
  let extGrid : (S → ℝ) →ₗ[ℝ] (ℤᵈ → ℝ) :=
    { toFun := fun w k ↦ if hk : k ∈ S then w ⟨k, hk⟩ else 0
      map_add' := fun _ _ ↦ by ext k; by_cases hk : k ∈ S <;> simp [hk]
      map_smul' := fun _ _ ↦ by ext k; by_cases hk : k ∈ S <;> simp [hk] }
  have hext_supp : ∀ w : S → ℝ, IsSupportedOnGrid Q ε (extGrid w) := fun w k hk ↦ by
    have hkS : k ∉ S := fun hc ↦ hk (mem_discreteGridFinset.mp hc); simp [extGrid, hkS]
  let L : (S → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun w x ↦ discreteDivOp ε Λ A (extGrid w) x.1
      map_add' := fun _ _ ↦ by ext x; simp [map_add]
      map_smul' := fun _ _ ↦ by ext x; simp [map_smul] }
  have hinj : Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw
    have hH0 : discreteH10NormSq Q Λ hQ ε hε (extGrid w) ≤ 0 := by
      simpa [discreteL2NormSq_def] using hapriori (f := 0) (hext_supp w)
        fun k hk ↦ congr_fun hw ⟨k, mem_discreteGridFinset.mpr hk⟩
    have hL2_0 := (discreteL2NormSq_le_mul_discreteH10NormSq hR hQ_ball hQ hΛ_symm hΛ_basis hε hε1
      (hext_supp w)).trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hH0)
    have hsum0 := le_antisymm (nonpos_of_mul_nonpos_right hL2_0 (pow_pos hε d))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    ext x; exact sq_eq_zero_iff.mp ((show extGrid w x.1 = w x by simp [extGrid, x.2]) ▸
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 x.1 x.2)
  refine ⟨((2 * R + 1) / c₂) ^ 2, pow_pos (div_pos (by positivity) hc₂) 2,
    fun f ↦ ⟨?_, fun _ hu_s hu_e ↦ hapriori hu_s hu_e⟩⟩
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.mp hinj fun x : S ↦ f x.1
  refine ⟨extGrid w, ⟨hext_supp w, fun k hk ↦ congr_fun hw ⟨k, mem_discreteGridFinset.mpr hk⟩⟩,
    fun u ⟨hu_supp, hu_eq⟩ ↦ ?_⟩
  have hu_ext : extGrid (fun x : S ↦ u x.1) = u := by
    ext k; by_cases hk : k ∈ S
    · simp [extGrid, hk]
    · simp [extGrid, hk, hu_supp k fun hc ↦ hk (mem_discreteGridFinset.mpr hc)]
  have hw_eq : w = fun x : S ↦ u x.1 := hinj <| by
    ext x; rw [congr_fun hw x]; change f x.1 = discreteDivOp ε Λ A (extGrid fun y : S ↦ u y.1) x.1
    rw [hu_ext, hu_eq x.1 (mem_discreteGridFinset.mp x.2)]
  rw [← hu_ext, hw_eq]
end DiscreteSobolev

section MeshExtension
variable {d : ℕ}
local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)
local notation "ℤᵈ" => Fin d → ℤ

/-- Half-open mesh cell $\varepsilon k + [-\varepsilon/2, \varepsilon/2)^d \subseteq
\mathbb{R}^d$. -/
def gridCell (ε : ℝ) (k : ℤᵈ) : Set ℝᵈ :=
  {x | ∀ r : Fin d, ε * (k r : ℝ) - ε / 2 ≤ x r ∧ x r < ε * (k r : ℝ) + ε / 2}

lemma gridCell_def (ε : ℝ) (k : ℤᵈ) : gridCell ε k =
    {x | ∀ r : Fin d, ε * (k r : ℝ) - ε / 2 ≤ x r ∧ x r < ε * (k r : ℝ) + ε / 2} := rfl

@[simp, grind =] lemma mem_gridCell {ε : ℝ} {k : ℤᵈ} {x : ℝᵈ} : x ∈ gridCell ε k ↔
    ∀ r : Fin d, ε * (k r : ℝ) - ε / 2 ≤ x r ∧ x r < ε * (k r : ℝ) + ε / 2 := Iff.rfl

/-- Lattice cell index $\lfloor x_r / \varepsilon + 1 / 2 \rfloor$ of $x \in \mathbb{R}^d$. -/
def meshIndex (ε : ℝ) (x : ℝᵈ) : ℤᵈ := fun r ↦ ⌊x r / ε + 1 / 2⌋

lemma meshIndex_def (ε : ℝ) (x : ℝᵈ) : meshIndex ε x = fun r ↦ ⌊x r / ε + 1 / 2⌋ := rfl

@[simp, grind =] lemma meshIndex_apply (ε : ℝ) (x : ℝᵈ) (r : Fin d) :
    meshIndex ε x r = ⌊x r / ε + 1 / 2⌋ := rfl

/-- For $\varepsilon > 0$, $x \in \mathrm{gridCell}\,\varepsilon\,k$ iff $\mathrm{meshIndex}\,
\varepsilon\,x = k$. -/
theorem mem_gridCell_iff_meshIndex_eq {ε : ℝ} (hε : 0 < ε) (x : ℝᵈ) (k : ℤᵈ) :
    x ∈ gridCell ε k ↔ meshIndex ε x = k := by
  rw [mem_gridCell, funext_iff]; refine forall_congr' fun r ↦ ?_
  rw [meshIndex_apply, Int.floor_eq_iff]; constructor <;> rintro ⟨h1, h2⟩
  · exact ⟨le_of_mul_le_mul_left ((show ε * (k r : ℝ) ≤ x r + ε / 2 by linarith).trans_eq
        (by field_simp [hε.ne'])) hε,
      lt_of_mul_lt_mul_left ((show ε * (x r / ε + 1 / 2) = x r + ε / 2 by
        field_simp [hε.ne']).trans_lt (by linarith)) hε.le⟩
  · have h1' : ε * (k r : ℝ) ≤ x r + ε / 2 :=
      (mul_le_mul_of_nonneg_left h1 hε.le).trans_eq (by field_simp [hε.ne'])
    have h2' : x r + ε / 2 < ε * (k r : ℝ) + ε :=
      (show x r + ε / 2 = ε * (x r / ε + 1 / 2) by field_simp [hε.ne']).trans_lt
        ((mul_lt_mul_of_pos_left h2 hε).trans_eq (by ring))
    exact ⟨by linarith, by linarith⟩

/-- Distinct lattice cells are pairwise disjoint for $\varepsilon > 0$. -/
theorem pairwiseDisjoint_gridCell {ε : ℝ} (hε : 0 < ε) :
    Pairwise (Disjoint on gridCell (d := d) ε) := fun k m hkm ↦
  Set.disjoint_left.mpr fun x hxk hxm ↦ hkm <|
    ((mem_gridCell_iff_meshIndex_eq hε x k).mp hxk).symm.trans
      ((mem_gridCell_iff_meshIndex_eq hε x m).mp hxm)

/-- The half-open cells `gridCell ε k` cover $\mathbb{R}^d$ for $\varepsilon > 0$. -/
theorem iUnion_gridCell {ε : ℝ} (hε : 0 < ε) : (⋃ k : ℤᵈ, gridCell ε k) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦
    Set.mem_iUnion.mpr ⟨meshIndex ε x, (mem_gridCell_iff_meshIndex_eq hε x _).mpr rfl⟩

private lemma measurableSet_gridCell (ε : ℝ) (k : ℤᵈ) : MeasurableSet (gridCell ε k) := by
  rw [show gridCell ε k = ⋂ r : Fin d, (fun x : ℝᵈ ↦ x r) ⁻¹'
      Set.Ico (ε * (k r : ℝ) - ε / 2) (ε * (k r : ℝ) + ε / 2) by ext x; simp [gridCell]]
  exact MeasurableSet.iInter fun r ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) r).measurable measurableSet_Ico

/-- Lebesgue volume of `gridCell ε k` equals $\varepsilon^d$ for $\varepsilon > 0$. -/
theorem volume_gridCell {ε : ℝ} (hε : 0 < ε) (k : ℤᵈ) :
    volume (gridCell ε k) = ENNReal.ofReal (ε ^ d) := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      (measurableSet_gridCell ε k).nullMeasurableSet,
    show (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' gridCell ε k = Set.univ.pi fun r : Fin d ↦
      Set.Ico (ε * (k r : ℝ) - ε / 2) (ε * (k r : ℝ) + ε / 2) by ext y; simp [gridCell],
    Real.volume_pi_Ico]
  simp_rw [show ∀ r : Fin d, (ε * (k r : ℝ) + ε / 2) - (ε * (k r : ℝ) - ε / 2) = ε
    from fun _ ↦ by ring]
  simp [ENNReal.ofReal_pow hε.le]

/-- Piecewise-constant mesh extension $(P_\varepsilon u)(x) = u(\mathrm{meshIndex}\,\varepsilon\,x)$
on $\mathbb{R}^d$. -/
def meshExtend (ε : ℝ) (u : ℤᵈ → ℝ) (x : ℝᵈ) : ℝ := u (meshIndex ε x)

lemma meshExtend_def (ε : ℝ) (u : ℤᵈ → ℝ) (x : ℝᵈ) : meshExtend ε u x = u (meshIndex ε x) := rfl

/-- `meshExtend ε u` is Borel measurable on $\mathbb{R}^d$. -/
theorem measurable_meshExtend (ε : ℝ) (u : ℤᵈ → ℝ) : Measurable (meshExtend ε u) :=
  (measurable_of_countable u).comp <| measurable_pi_iff.mpr fun r ↦ Int.measurable_floor.comp
    (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) r).div_const ε).add continuous_const).measurable

/-- Exact continuum difference-quotient identity for `meshExtend`. -/
theorem meshExtend_latticeDiffOp {ε : ℝ} (hε : 0 < ε) (z : ℤᵈ) (u : ℤᵈ → ℝ) (x : ℝᵈ) :
    meshExtend ε (latticeDiffOp ε z u) x =
      (meshExtend ε u (x + gridPoint ε z) - meshExtend ε u x) / ε := by
  have hshift : meshIndex ε (x + gridPoint ε z) = meshIndex ε x + z := by
    ext r; simp only [meshIndex_apply, PiLp.add_apply, gridPoint_apply, Pi.add_apply]
    rw [show (x r + ε * (z r : ℝ)) / ε + 1 / 2 = (x r / ε + 1 / 2) + (z r : ℝ) by
      field_simp [hε.ne']; ring, Int.floor_add_intCast]
  simp only [meshExtend_def, latticeDiffOp_def, hshift]

private lemma integrable_and_integral_meshExtend {ε : ℝ} (hε : 0 < ε) {u : ℤᵈ → ℝ} {S : Finset ℤᵈ}
    (hu : ∀ k ∉ S, u k = 0) :
    Integrable (meshExtend ε u) volume ∧ ∫ x, meshExtend ε u x = ε ^ d * ∑ k ∈ S, u k := by
  classical
  have hind : meshExtend ε u = fun x ↦ ∑ k ∈ S, (gridCell ε k).indicator (fun _ ↦ u k) x := by
    ext x; by_cases hm : meshIndex ε x ∈ S
    · rw [Finset.sum_eq_single (meshIndex ε x),
        Set.indicator_of_mem ((mem_gridCell_iff_meshIndex_eq hε x _).mpr rfl), meshExtend_def]
      · exact fun k _ hkm ↦ Set.indicator_of_notMem (f := fun _ ↦ u k) fun hxk ↦
          hkm ((mem_gridCell_iff_meshIndex_eq hε x k).mp hxk).symm
      · exact fun hnot ↦ absurd hm hnot
    · rw [meshExtend_def, hu _ hm, Finset.sum_eq_zero]; exact fun k hk ↦
        Set.indicator_of_notMem (f := fun _ ↦ u k) fun hxk ↦
          hm (((mem_gridCell_iff_meshIndex_eq hε x k).mp hxk) ▸ hk)
  have hcell : ∀ k : ℤᵈ, Integrable ((gridCell ε k).indicator fun _ ↦ u k) volume := fun k ↦
    (integrable_indicator_iff (measurableSet_gridCell ε k)).mpr <|
      integrableOn_const (hs := by rw [volume_gridCell hε k]; exact ENNReal.ofReal_ne_top)
  rw [hind]; refine ⟨integrable_finsetSum S fun k _ ↦ hcell k, ?_⟩
  rw [integral_finsetSum S fun k _ ↦ hcell k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_indicator (measurableSet_gridCell ε k), setIntegral_const, smul_eq_mul, Measure.real,
    volume_gridCell hε k, ENNReal.toReal_ofReal (pow_nonneg hε.le d), mul_comm]

/-- Exact $L^2(\mathbb{R}^d)$ inner-product identity for `meshExtend` of finitely supported lattice
functions. -/
theorem integral_meshExtend_mul {ε : ℝ} (hε : 0 < ε) {u v : ℤᵈ → ℝ} {S : Finset ℤᵈ}
    (hu : ∀ k ∉ S, u k = 0) :
    ∫ x, meshExtend ε u x * meshExtend ε v x = ε ^ d * ∑ k ∈ S, u k * v k :=
  (integrable_and_integral_meshExtend hε (u := fun k ↦ u k * v k) fun k hk ↦ by
    rw [hu k hk, zero_mul]).2

/-- Bound on the $L^2(Q)$ extended norm of `meshExtend` of a stencil difference via
`discreteH10NormSq`. -/
theorem eLpNorm_meshExtend_latticeDiffOp_le {Q : Set ℝᵈ} (hQ : Bornology.IsBounded Q)
    {Λ : Finset ℤᵈ} (hΛ_symm : IsSymmetricStencil Λ) {ε : ℝ} (hε : 0 < ε) {u : ℤᵈ → ℝ}
    (hu : IsSupportedOnGrid Q ε u) {z : ℤᵈ} (hz : z ∈ Λ) :
    eLpNorm (meshExtend ε (latticeDiffOp ε z u)) 2 (volume.restrict Q) ≤
      ENNReal.ofReal (Real.sqrt (discreteH10NormSq Q Λ hQ ε hε u)) := by
  let T := discreteClosureFinset Q Λ hQ hε; let w := latticeDiffOp ε z u
  have hwT : ∀ k ∉ T, w k = 0 := fun k hk ↦ latticeDiffOp_eq_zero_of_notMem_discreteClosure
    hΛ_symm hu hz fun hc ↦ hk (mem_discreteClosureFinset.mpr hc)
  have hmem : MemLp (meshExtend ε w) 2 volume :=
    (memLp_two_iff_integrable_sq (measurable_meshExtend ε w).aestronglyMeasurable).mpr <|
      (integrable_and_integral_meshExtend hε (u := fun k ↦ (w k) ^ 2) fun k hk ↦ by
        rw [hwT k hk]; ring).1
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
  have hnorm_sq : (eLpNorm (meshExtend ε w) 2 volume).toReal ^ 2 = ∫ x, (meshExtend ε w x) ^ 2 := by
    rw [← Lp.norm_toLp (meshExtend ε w) hmem, ← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (hmem.coeFn_toLp.mono fun x hx ↦ by simp [hx, Real.norm_eq_abs, sq_abs])
  have hsum_le : ∫ x, (meshExtend ε w x) ^ 2 ≤ discreteH10NormSq Q Λ hQ ε hε u := by
    rw [show ∫ x, (meshExtend ε w x) ^ 2 = ε ^ d * ∑ k ∈ T, (w k) ^ 2 by
      simp_rw [sq]; exact integral_meshExtend_mul hε hwT, discreteH10NormSq_def]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ Finset.single_le_sum
      (f := fun i : Λ ↦ (latticeDiffOp ε i.1 u k) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ ⟨z, hz⟩)) (pow_nonneg hε.le d)
  rw [← ENNReal.ofReal_toReal hmem.eLpNorm_lt_top.ne]
  exact ENNReal.ofReal_le_ofReal (by
    rw [← Real.sqrt_sq ENNReal.toReal_nonneg, hnorm_sq]; exact Real.sqrt_le_sqrt hsum_le)

private lemma memLp_meshExtend_on_bounded {K : Set ℝᵈ} (hK_bdd : Bornology.IsBounded K)
    (hK_meas : MeasurableSet K) {ε : ℝ} (hε : 0 < ε) (u : ℤᵈ → ℝ) :
    MemLp (meshExtend ε u) 2 (volume.restrict K) := by
  obtain ⟨R, hR⟩ := hK_bdd.subset_closedBall (0 : ℝᵈ); let B : ℤ := ⌈(max R 0 + ε) / ε⌉
  have hfin : Set.Finite (Set.univ.pi fun _ : Fin d ↦ Set.Icc (-B) B) :=
    Set.Finite.pi fun _ ↦ Set.finite_Icc (-B) B
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK_bdd.measure_lt_top]⟩
  refine MemLp.of_bound (measurable_meshExtend ε u).aestronglyMeasurable
    (∑ k ∈ hfin.toFinset, |u k|) (ae_restrict_of_forall_mem hK_meas fun x hx ↦ ?_)
  have hmemS : meshIndex ε x ∈ hfin.toFinset := hfin.mem_toFinset.mpr fun r _ ↦ by
    have hxr : |x r| ≤ max R 0 := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le x r).trans
        ((mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 0))
    have hB_ge : (max R 0 + ε) / ε ≤ (B : ℝ) := Int.le_ceil _
    have hup : (meshIndex ε x r : ℝ) ≤ (B : ℝ) := (Int.floor_le _).trans <| le_trans (by
      rw [show x r / ε + 1 / 2 = (x r + ε / 2) / ε by field_simp [hε.ne']]
      exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hxr).2]) hε.le) hB_ge
    have hlow : -(B : ℝ) ≤ (meshIndex ε x r : ℝ) := le_trans (by
      calc -(B : ℝ) ≤ -(max R 0 + ε) / ε := (neg_le_neg hB_ge).trans_eq (neg_div _ _).symm
        _ ≤ (x r - ε / 2) / ε := div_le_div_of_nonneg_right (by linarith [(abs_le.mp hxr).1]) hε.le
        _ = x r / ε + 1 / 2 - 1 := by field_simp [hε.ne']; ring) (Int.sub_one_lt_floor _).le
    exact ⟨by exact_mod_cast hlow, by exact_mod_cast hup⟩
  rw [Real.norm_eq_abs, meshExtend_def]
  exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (u k)) hmemS

private lemma setIntegral_eq_of_subset {Q K : Set ℝᵈ} (hQ : MeasurableSet Q)
    (hK : MeasurableSet K) (hKQ : K ⊆ Q) {f : ℝᵈ → ℝ} (hf : ∀ x ∉ K, f x = 0) :
    ∫ x in Q, f x = ∫ x in K, f x := by
  rw [← integral_indicator hQ, ← integral_indicator hK]
  refine congr_arg (integral volume) (funext fun x ↦ ?_)
  by_cases hxK : x ∈ K
  · simp [Set.indicator_of_mem hxK, Set.indicator_of_mem (hKQ hxK)]
  · by_cases hxQ : x ∈ Q <;> simp [hxQ, Set.indicator_of_notMem hxK, hf x hxK]

private lemma setIntegral_mul_eq_inner {Q : Set ℝᵈ} {f g : ℝᵈ → ℝ}
    (hf : MemLp f 2 (volume.restrict Q)) {G : Lp ℝ 2 (volume.restrict Q)}
    (hG : (G : ℝᵈ → ℝ) =ᵐ[volume.restrict Q] g) : ∫ x in Q, f x * g x = ⟪hf.toLp f, G⟫_ℝ := by
  rw [L2.inner_def]
  exact integral_congr_ae ((hf.coeFn_toLp.and hG).mono fun x ⟨hfx, hgx⟩ ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, hfx, hgx, mul_comm])

/-- Kozlov's weak-derivative preservation theorem against smooth test functions: if
$P_\varepsilon u_\varepsilon \rightharpoonup u_0$ weakly in $L^2(Q)$ as $\varepsilon \to 0^+$,
then $P_\varepsilon(\nabla_{e_r}^\varepsilon u_\varepsilon) \to \partial_r u_0$ in
$\mathcal{D}'(Q)$. -/
theorem tendsto_integral_meshExtend_latticeDiffOp_testFunction {Q : Set ℝᵈ} (hQ : IsOpen Q)
    {u_fam : ℝ → ℤᵈ → ℝ} {u₀ : ℝᵈ → ℝ} (hweak : ∀ g : ℝᵈ → ℝ, MemLp g 2 (volume.restrict Q) →
      Tendsto (fun ε ↦ ∫ x in Q, meshExtend ε (u_fam ε) x * g x) (𝓝[>] 0)
        (𝓝 (∫ x in Q, u₀ x * g x))) (φ : 𝓓(⟨Q, hQ⟩, ℝ)) (r : Fin d) :
    Tendsto (fun ε ↦ ∫ x in Q, meshExtend ε (latticeDiffOp ε (Pi.single r 1) (u_fam ε)) x * φ x)
      (𝓝[>] 0) (𝓝 (-∫ x in Q, u₀ x * fderiv ℝ (φ : ℝᵈ → ℝ) x (EuclideanSpace.single r 1))) := by
  let er : ℝᵈ := EuclideanSpace.single r 1; have her_norm : ‖er‖ = 1 := by simp [er]
  obtain ⟨δ, hδ_pos, hK₁_sub⟩ :=
    φ.hasCompactSupport.isCompact.exists_cthickening_subset_open hQ φ.tsupport_subset
  let K₁ : Set ℝᵈ := Metric.cthickening δ (tsupport φ)
  have hK₁_meas : MeasurableSet K₁ := Metric.isClosed_cthickening.measurableSet
  have hK₁_bdd : Bornology.IsBounded K₁ := φ.hasCompactSupport.isCompact.isBounded.cthickening
  have hK₁_cpt : IsCompact K₁ :=
    Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening hK₁_bdd
  have htsupp_K₁ : tsupport (φ : ℝᵈ → ℝ) ⊆ K₁ := Metric.self_subset_cthickening _
  have : IsFiniteMeasure (volume.restrict K₁) := ⟨by simp [hK₁_bdd.measure_lt_top]⟩
  have hU_ev_bdd : ∃ C ≥ (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∃ hmem : MemLp (meshExtend ε (u_fam ε)) 2 (volume.restrict K₁),
        ‖hmem.toLp (meshExtend ε (u_fam ε))‖ ≤ C := by
    by_contra! hcontra
    have hex : ∀ n : ℕ, ∃ ε ∈ Set.Ioo (0 : ℝ) (1 / (n + 1 : ℝ)),
        ∀ hmem : MemLp (meshExtend ε (u_fam ε)) 2 (volume.restrict K₁),
          (n : ℝ) < ‖hmem.toLp (meshExtend ε (u_fam ε))‖ := fun n ↦ by
      obtain ⟨ε, hε_mem, hε_gt⟩ := ((Filter.not_eventually.mp (hcontra (n : ℝ) (Nat.cast_nonneg n)))
        |>.and_eventually (Ioo_mem_nhdsGT (one_div_pos.mpr (Nat.cast_add_one_pos n)))).exists
      exact ⟨ε, hε_gt, Classical.not_not.mp hε_mem⟩
    choose εseq hεseq hnorm_gt using hex
    have htend : Tendsto εseq atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero (fun n ↦ (hεseq n).1.le) (fun n ↦ (hεseq n).2.le)
        tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n ↦ (hεseq n).1⟩
    let w : ℕ → Lp ℝ 2 (volume.restrict K₁) := fun n ↦
      (memLp_meshExtend_on_bounded hK₁_bdd hK₁_meas (hεseq n).1 (u_fam (εseq n))).toLp _
    let g : ℕ → (Lp ℝ 2 (volume.restrict K₁) →L[ℝ] ℝ) := fun n ↦ innerSL ℝ (w n)
    have hpointwise : ∀ ψ : Lp ℝ 2 (volume.restrict K₁), ∃ C, ∀ n : ℕ, ‖g n ψ‖ ≤ C := fun ψ ↦ by
      have hconv := (hweak (K₁.indicator ψ) (((memLp_indicator_iff_restrict
        hK₁_meas.nullMeasurableSet).mpr (Lp.memLp ψ)).restrict Q)).comp htend
      have hgn_eq : ∀ n : ℕ, g n ψ = ∫ x in Q, meshExtend (εseq n) (u_fam (εseq n)) x *
          K₁.indicator ψ x := fun n ↦ by
        change ⟪w n, ψ⟫_ℝ = _
        rw [← setIntegral_mul_eq_inner (memLp_meshExtend_on_bounded hK₁_bdd hK₁_meas (hεseq n).1 _)
            EventuallyEq.rfl, setIntegral_congr_fun hK₁_meas fun x hx ↦ by
              rw [← Set.indicator_of_mem hx ψ]]
        exact (setIntegral_eq_of_subset hQ.measurableSet hK₁_meas hK₁_sub fun x hx ↦ by
          rw [Set.indicator_of_notMem hx, mul_zero]).symm
      simp_rw [Function.comp_def, ← hgn_eq] at hconv
      exact hconv.norm.bddAbove_range.imp fun C hC n ↦ hC ⟨n, rfl⟩
    obtain ⟨C', hC'⟩ := banach_steinhaus hpointwise; let N : ℕ := ⌊max C' 0⌋₊ + 1
    have hN_gt : C' < (N : ℝ) :=
      (le_max_left C' 0).trans_lt (by exact_mod_cast Nat.lt_floor_add_one (max C' 0))
    have hgn_norm : ‖g N‖ = ‖w N‖ :=
      LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ _) (w N)
    linarith [hC' N, hnorm_gt N (memLp_meshExtend_on_bounded hK₁_bdd hK₁_meas (hεseq N).1 _)]
  obtain ⟨M, hM_nn, hM_ev⟩ := hU_ev_bdd
  let g₀ : ℝᵈ → ℝ := fun x ↦ -fderiv ℝ (φ : ℝᵈ → ℝ) x er
  have hg₀_cont : Continuous g₀ :=
    ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).neg
  have hg₀_K₁ : ∀ x ∉ K₁, g₀ x = 0 := fun x hx ↦ by
    simp [g₀, (notMem_tsupport_iff_eventuallyEq.mp fun hc ↦ hx (htsupp_K₁ hc)).fderiv_eq]
  have hweak_g₀ := hweak g₀ (hg₀_cont.memLp_of_hasCompactSupport <|
    HasCompactSupport.intro φ.hasCompactSupport.isCompact fun x hx ↦ by
      simp [g₀, (notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq])
  rw [show -∫ x in Q, u₀ x * fderiv ℝ (φ : ℝᵈ → ℝ) x er = ∫ x in Q, u₀ x * g₀ x by
    simp only [g₀, mul_neg, integral_neg]]
  have hfderiv_uc : UniformContinuous (fderiv ℝ (φ : ℝᵈ → ℝ)) :=
    (φ.hasCompactSupport.fderiv ℝ).uniformContinuous_of_continuous
      (φ.contDiff.continuous_fderiv (by simp))
  let D : ℝ → ℝᵈ → ℝ := fun ε x ↦ (φ (x - ε • er) - φ x) / ε
  have hφ_K₁ : ∀ x ∉ K₁, (φ : ℝᵈ → ℝ) x = 0 :=
    fun x hx ↦ image_eq_zero_of_notMem_tsupport fun hc ↦ hx (htsupp_K₁ hc)
  have hφs_K₁ : ∀ {ε : ℝ}, 0 < ε → ε ≤ δ → ∀ x ∉ K₁, φ (x - ε • er) = 0 :=
    fun {ε} hε hεδ x hx ↦ image_eq_zero_of_notMem_tsupport fun hc ↦ hx <|
      Metric.closedBall_subset_cthickening hc δ (by
        rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
          abs_of_pos hε, her_norm, mul_one]; exact hεδ)
  have hD_K₁ : ∀ {ε : ℝ}, 0 < ε → ε ≤ δ → ∀ x ∉ K₁, D ε x = 0 :=
    fun hε hεδ x hx ↦ by simp [D, hφ_K₁ x hx, hφs_K₁ hε hεδ x hx]
  have hIntU : ∀ {ε : ℝ} (hε : 0 < ε) {h : ℝᵈ → ℝ}, Continuous h → (∀ x ∉ K₁, h x = 0) →
      Integrable (fun x ↦ meshExtend ε (u_fam ε) x * h x) volume := by
    intro ε hε h hcont hsupp
    have hs : Function.support (fun x ↦ meshExtend ε (u_fam ε) x * h x) ⊆ K₁ := fun x hx ↦ by
      by_contra hxK; exact hx (by simp [hsupp x hxK])
    rw [← Set.indicator_eq_self.mpr hs, integrable_indicator_iff hK₁_meas]
    exact (memLp_meshExtend_on_bounded hK₁_bdd hK₁_meas hε (u_fam ε)).integrable_mul
      (hcont.memLp_of_hasCompactSupport (HasCompactSupport.intro hK₁_cpt hsupp) :
        MemLp h 2 (volume.restrict K₁))
  have hIBP : ∀ {ε : ℝ}, 0 < ε → ε ≤ δ →
      ∫ x in Q, meshExtend ε (latticeDiffOp ε (Pi.single r 1) (u_fam ε)) x * φ x =
        ∫ x in Q, meshExtend ε (u_fam ε) x * D ε x := by
    intro ε hε hεδ; let U := meshExtend ε (u_fam ε); have hintB := hIntU hε φ.continuous hφ_K₁
    have hintBs := hIntU hε (h := fun y ↦ φ (y - ε • er))
      (φ.continuous.comp (continuous_id.sub continuous_const)) (hφs_K₁ hε hεδ)
    have hmp := measurePreserving_add_right volume (ε • er)
    have hemb := (MeasurableEquiv.addRight (ε • er)).measurableEmbedding
    have hintA : Integrable (fun x ↦ U (x + ε • er) * φ x) volume := by
      simpa only [Function.comp_def, add_sub_cancel_right] using
        (hmp.integrable_comp_emb hemb).mpr hintBs
    have hgp : gridPoint ε (Pi.single r 1) = ε • er := by
      ext i; by_cases h : i = r <;> [subst h; skip] <;> simp [er, EuclideanSpace.single, *]
    rw [show ∫ x in Q, meshExtend ε (latticeDiffOp ε (Pi.single r 1) (u_fam ε)) x * φ x =
          ∫ x, (1 / ε) * (U (x + ε • er) * φ x - U x * φ x) by
        rw [← integral_indicator hQ.measurableSet]
        refine congr_arg (integral volume) (funext fun x ↦ ?_)
        by_cases hxQ : x ∈ Q
        · rw [Set.indicator_of_mem hxQ, meshExtend_latticeDiffOp hε, hgp]; simp [U]; ring
        · simp [Set.indicator_of_notMem hxQ, φ.zero_on_compl hxQ],
      show ∫ x in Q, U x * D ε x = ∫ x, (1 / ε) * (U x * φ (x - ε • er) - U x * φ x) by
        rw [← integral_indicator hQ.measurableSet]
        refine congr_arg (integral volume) (funext fun x ↦ ?_)
        by_cases hxQ : x ∈ Q
        · simp [Set.indicator_of_mem hxQ, D]; ring
        · simp [Set.indicator_of_notMem hxQ, hφ_K₁ x fun hc ↦ hxQ (hK₁_sub hc),
            hφs_K₁ hε hεδ x fun hc ↦ hxQ (hK₁_sub hc)],
      integral_const_mul, integral_const_mul, integral_sub hintA hintB, integral_sub hintBs hintB]
    congr 2; simpa only [Function.comp_def, add_sub_cancel_right] using
      hmp.integral_comp hemb (fun y ↦ U y * φ (y - ε • er))
  suffices hdiff_zero : Tendsto
      (fun ε ↦ ∫ x in Q, meshExtend ε (u_fam ε) x * (D ε x - g₀ x)) (𝓝[>] 0) (𝓝 0) by
    simpa only [zero_add] using (hdiff_zero.add hweak_g₀).congr' (by
      filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε ⟨hε_pos, hε_lt⟩
      have hD_cont : Continuous (D ε) :=
        ((φ.continuous.comp (continuous_id.sub continuous_const)).sub φ.continuous).div_const ε
      rw [hIBP hε_pos hε_lt.le, ← integral_add ((hIntU hε_pos (h := fun x ↦ D ε x - g₀ x)
          (hD_cont.sub hg₀_cont) fun x hx ↦ by simp [hD_K₁ hε_pos hε_lt.le x hx, hg₀_K₁ x hx]
          ).integrableOn (s := Q)) ((hIntU hε_pos hg₀_cont hg₀_K₁).integrableOn (s := Q))]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring))
  rw [Metric.tendsto_nhds]; intro η hη
  let V := Real.sqrt (volume.real K₁); let η' := η / (2 * (M + 1) * (V + 1))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuous_iff.mp hfderiv_uc η' (by positivity)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ_pos hδ₁_pos), hM_ev] with ε ⟨hε_pos, hε_lt⟩ ⟨hmemU, hU⟩
  have hεδ : ε ≤ δ := (hε_lt.trans_le (min_le_left _ _)).le
  have hεδ₁ : ε < δ₁ := hε_lt.trans_le (min_le_right _ _)
  have hpt_bound : ∀ x : ℝᵈ, ‖D ε x - g₀ x‖ ≤ η' := fun x ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := (φ : ℝᵈ → ℝ))
      (φ := fderiv ℝ (φ : ℝᵈ → ℝ) x) (C := η') (s := segment ℝ x (x - ε • er))
      (fun y _ ↦ (φ.contDiff.differentiable (by simp)).differentiableAt)
      (fun y hy ↦ by
        rw [segment_eq_image] at hy; rcases hy with ⟨t, ⟨ht0, ht1⟩, rfl⟩; rw [← dist_eq_norm]
        refine (hδ₁ ?_).le
        rw [dist_eq_norm, show (1 - t) • x + t • (x - ε • er) - x = (-(t * ε)) • er by module,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg ht0 hε_pos.le),
          her_norm, mul_one]
        exact (mul_le_of_le_one_left hε_pos.le ht1).trans_lt hεδ₁)
      (convex_segment _ _) (left_mem_segment _ _ _) (right_mem_segment _ _ _)
    rw [show φ (x - ε • er) - φ x - fderiv ℝ (φ : ℝᵈ → ℝ) x ((x - ε • er) - x) =
          ε * (D ε x - g₀ x) by
        rw [show (x - ε • er) - x = -(ε • er) by abel, map_neg, map_smul]
        simp [D, g₀, smul_eq_mul]; field_simp [hε_pos.ne'],
      show η' * ‖(x - ε • er) - x‖ = η' * ε by
        rw [show (x - ε • er) - x = -(ε • er) by abel, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos hε_pos, her_norm, mul_one],
      Real.norm_eq_abs, abs_mul, abs_of_pos hε_pos, ← Real.norm_eq_abs] at hmvt
    exact le_of_mul_le_mul_left (by linarith) hε_pos
  have hmemR : MemLp (fun x ↦ D ε x - g₀ x) 2 (volume.restrict K₁) :=
    MemLp.of_bound ((((φ.continuous.comp (continuous_id.sub continuous_const)).sub
      φ.continuous).div_const ε).sub hg₀_cont).aestronglyMeasurable η'
      (Eventually.of_forall hpt_bound)
  have hnormR : ‖hmemR.toLp (fun x ↦ D ε x - g₀ x)‖ ≤ η' * V := by
    refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
    have hsq_int : ‖hmemR.toLp (fun x ↦ D ε x - g₀ x)‖ ^ 2 =
        ∫ x in K₁, ‖D ε x - g₀ x‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      exact integral_congr_ae (hmemR.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    have hint_le : ∫ x in K₁, ‖D ε x - g₀ x‖ ^ 2 ≤ (η' * V) ^ 2 := by
      dsimp only [V]
      rw [mul_pow, Real.sq_sqrt measureReal_nonneg]
      exact (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (integrable_const (η' ^ 2)) (Eventually.of_forall fun x ↦
          pow_le_pow_left₀ (norm_nonneg _) (hpt_bound x) 2)).trans_eq
        (by simp [Measure.real, Measure.restrict_apply, mul_comm])
    simpa only [sq] using hsq_int.trans_le hint_le
  rw [dist_zero_right, Real.norm_eq_abs, setIntegral_eq_of_subset hQ.measurableSet hK₁_meas
    hK₁_sub fun x hx ↦ by simp [hD_K₁ hε_pos hεδ x hx, hg₀_K₁ x hx],
    setIntegral_mul_eq_inner hmemU hmemR.coeFn_toLp]
  refine ((abs_real_inner_le_norm (hmemU.toLp _) (hmemR.toLp _)).trans
    (mul_le_mul hU hnormR (norm_nonneg _) hM_nn)).trans_lt ?_
  have hV_nn : 0 ≤ V := Real.sqrt_nonneg _; have hprod : M * V < (M + 1) * (V + 1) := by nlinarith
  have hpos : 0 < (M + 1) * (V + 1) := by positivity
  calc M * (η' * V) = η * (M * V) / (2 * ((M + 1) * (V + 1))) := by simp [η']; ring
    _ < η * ((M + 1) * (V + 1)) / (2 * ((M + 1) * (V + 1))) := by gcongr
    _ = η / 2 := by field_simp [hpos.ne']
    _ < η := half_lt_self hη

/-- Kozlov's weak-$L^2(Q)$ difference-derivative convergence theorem for Sobolev limits
$u_0 \in W^{1,2}(Q)$ under an eventual $L^2(Q)$ bound on the difference quotients. -/
theorem tendsto_integral_meshExtend_latticeDiffOp_w1p {Q : Set ℝᵈ} (hQ : IsOpen Q)
    {u_fam : ℝ → ℤᵈ → ℝ} (u₀ : W1p volume ⟨Q, hQ⟩ 2)
    (hweak : ∀ g : ℝᵈ → ℝ, MemLp g 2 (volume.restrict Q) →
      Tendsto (fun ε ↦ ∫ x in Q, meshExtend ε (u_fam ε) x * g x)
        (𝓝[>] 0) (𝓝 (∫ x in Q, W1p.value u₀ x * g x))) (r : Fin d)
    (hbdd : ∃ B : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      eLpNorm (meshExtend ε (latticeDiffOp ε (Pi.single r 1) (u_fam ε))) 2
        (volume.restrict Q) ≤ ENNReal.ofReal B)
    {g : ℝᵈ → ℝ} (hg : MemLp g 2 (volume.restrict Q)) :
    Tendsto (fun ε ↦ ∫ x in Q, meshExtend ε (latticeDiffOp ε (Pi.single r 1) (u_fam ε)) x * g x)
      (𝓝[>] 0) (𝓝 (∫ x in Q, W1p.gradient u₀ x r * g x)) := by
  let Ω : Opens ℝᵈ := ⟨Q, hQ⟩; let er : ℝᵈ := EuclideanSpace.single r 1
  have htest : ∀ φ : 𝓓(Ω, ℝ), Tendsto
      (fun ε ↦ ∫ x in Q, meshExtend ε (latticeDiffOp ε (Pi.single r 1) (u_fam ε)) x * φ x) (𝓝[>] 0)
      (𝓝 (∫ x in Q, W1p.gradient u₀ x r * φ x)) := fun φ ↦ by
    have hkoz := tendsto_integral_meshExtend_latticeDiffOp_testFunction hQ hweak φ r
    have hw := (hasWeakFDerivOn_iff.mp (W1p.hasWeakFDerivOn u₀) er)
      |>.integral_lineDeriv_smul_eq_neg_integral_smul φ
    rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
      ← setIntegral_smul_eq_integral_smul] at hw
    have hlhs : ∫ x in Q, lineDeriv ℝ (φ : ℝᵈ → ℝ) x er • W1p.value u₀ x =
        ∫ x in Q, W1p.value u₀ x * fderiv ℝ (φ : ℝᵈ → ℝ) x er :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [(φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv,
          smul_eq_mul, mul_comm])
    have hrhs : ∫ x in Q, (φ : ℝᵈ → ℝ) x • innerSL ℝ (W1p.gradient u₀ x) er =
        ∫ x in Q, W1p.gradient u₀ x r * φ x :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        change (φ : ℝᵈ → ℝ) x • ⟪W1p.gradient u₀ x, EuclideanSpace.single r (1 : ℝ)⟫_ℝ =
          W1p.gradient u₀ x r * φ x
        rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul, smul_eq_mul, mul_comm])
    change ∫ x in Q, _ = -∫ x in Q, _ at hw
    rwa [show -∫ x in Q, W1p.value u₀ x * fderiv ℝ (φ : ℝᵈ → ℝ) x er =
      ∫ x in Q, W1p.gradient u₀ x r * φ x by linarith] at hkoz
  have hdense : DenseRange (testFunctionLp (mu := volume) (Omega := Ω) 2) := by
    have hdense_ι : DenseRange (fun φ : 𝓓(Ω, ℝ) ↦
        (⟨W1p.ofTestFunctionₗ volume Ω 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ :
          W1p0 volume Ω 2)) :=
      Metric.denseRange_iff.mpr fun v η hη ↦ by
        have hv_cl : (v : W1p volume Ω 2) ∈ closure (Set.range (W1p.ofTestFunctionₗ volume Ω 2)) :=
          by rw [← coe_w1p0Submodule]; exact v.2
        obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hv_cl η hη; exact ⟨φ, hdist⟩
    convert (W1p0.denseRange_valueL_two (mu := volume) (Omega := Ω)).comp hdense_ι
      W1p0.valueL.continuous using 1
    ext φ; simp
  have hw₀_mem := (EuclideanSpace.proj (𝕜 := ℝ) r).comp_memLp (W1p.gradient u₀)
  let w₀ := hw₀_mem.toLp _; let G : Lp ℝ 2 (volume.restrict Ω) := hg.toLp g
  obtain ⟨B, hB_ev⟩ := hbdd; let B₀ := max B 0; rw [Metric.tendsto_nhds]; intro η hη
  let B' := B₀ + ‖w₀‖ + 1; have hB'_pos : 0 < B' := by positivity
  obtain ⟨φ, hφ_dist⟩ := Metric.denseRange_iff.mp hdense G (η / (2 * B')) (by positivity)
  filter_upwards [hB_ev, Metric.tendsto_nhds.mp (htest φ) (η / 2) (half_pos hη)] with ε hε_B hε_φ
  let Dε := meshExtend ε (latticeDiffOp ε (Pi.single r 1) (u_fam ε))
  have hD_mem : MemLp Dε 2 (volume.restrict Ω) :=
    memLp_iff.mpr (hε_B.trans_lt ENNReal.ofReal_lt_top)
  let Wε : Lp ℝ 2 (volume.restrict Ω) := hD_mem.toLp Dε
  have hW_norm : ‖Wε‖ ≤ B₀ := (Lp.norm_toLp _ _).trans_le <|
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hε_B.trans (ENNReal.ofReal_le_ofReal (le_max_left B 0)))).trans_eq
      (ENNReal.toReal_ofReal (le_max_right B 0))
  have hpair_lp : ∀ (f_raw : ℝᵈ → ℝ) (F : Lp ℝ 2 (volume.restrict Ω)),
      (F : ℝᵈ → ℝ) =ᵐ[volume.restrict Ω] f_raw →
      (∫ x in Q, Dε x * f_raw x) - (∫ x in Q, W1p.gradient u₀ x r * f_raw x) = ⟪Wε - w₀, F⟫_ℝ := by
    intro f_raw F hF; rw [inner_sub_left, ← setIntegral_mul_eq_inner hD_mem hF,
      ← setIntegral_mul_eq_inner hw₀_mem hF]; rfl
  rw [Real.dist_eq, show (∫ x in Q, meshExtend ε (latticeDiffOp ε (Pi.single r 1) (u_fam ε)) x *
      g x) - ∫ x in Q, W1p.gradient u₀ x r * g x = ⟪Wε - w₀, G - testFunctionLp 2 φ⟫_ℝ +
        ((∫ x in Q, Dε x * φ x) - (∫ x in Q, W1p.gradient u₀ x r * φ x)) by
      rw [show meshExtend ε (latticeDiffOp ε (Pi.single r 1) (u_fam ε)) = Dε from rfl,
        hpair_lp g G hg.coeFn_toLp, hpair_lp φ _ (testFunctionLp_apply_ae 2 φ),
        ← inner_add_right, sub_add_cancel]]
  have hn : ‖Wε - w₀‖ ≤ B₀ + ‖w₀‖ := (norm_sub_le Wε w₀).trans (by linarith)
  have hterm1 : |⟪Wε - w₀, G - testFunctionLp 2 φ⟫_ℝ| < η / 2 :=
    calc |⟪Wε - w₀, G - testFunctionLp 2 φ⟫_ℝ|
        ≤ (B₀ + ‖w₀‖) * (η / (2 * B')) := (abs_real_inner_le_norm _ _).trans
          (mul_le_mul hn (dist_eq_norm G _ ▸ hφ_dist.le) (norm_nonneg _) (by positivity))
      _ < B' * (η / (2 * B')) := mul_lt_mul_of_pos_right (by simp [B']) (by positivity)
      _ = η / 2 := by field_simp [hB'_pos.ne']
  exact (abs_add_le _ _).trans_lt (by linarith [Real.dist_eq _ _ ▸ hε_φ])

/-- Specialization of Kozlov's weak-$L^2(Q)$ difference-derivative theorem to zero-boundary
Sobolev limits $u_0 \in W^{1,2}_0(Q)$. -/
theorem tendsto_integral_meshExtend_latticeDiffOp_w1p0 {Q : Set ℝᵈ} (hQ : IsOpen Q)
    {u_fam : ℝ → ℤᵈ → ℝ} (u₀ : W1p0 volume ⟨Q, hQ⟩ 2)
    (hweak : ∀ g : ℝᵈ → ℝ, MemLp g 2 (volume.restrict Q) →
      Tendsto (fun ε ↦ ∫ x in Q, meshExtend ε (u_fam ε) x * g x)
        (𝓝[>] 0) (𝓝 (∫ x in Q, W1p.value (u₀ : W1p volume ⟨Q, hQ⟩ 2) x * g x))) (r : Fin d)
    (hbdd : ∃ B : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      eLpNorm (meshExtend ε (latticeDiffOp ε (Pi.single r 1) (u_fam ε))) 2
        (volume.restrict Q) ≤ ENNReal.ofReal B)
    {g : ℝᵈ → ℝ} (hg : MemLp g 2 (volume.restrict Q)) :
    Tendsto (fun ε ↦ ∫ x in Q, meshExtend ε (latticeDiffOp ε (Pi.single r 1) (u_fam ε)) x * g x)
      (𝓝[>] 0) (𝓝 (∫ x in Q, W1p.gradient (u₀ : W1p volume ⟨Q, hQ⟩ 2) x r * g x)) :=
  tendsto_integral_meshExtend_latticeDiffOp_w1p hQ (u₀ : W1p volume ⟨Q, hQ⟩ 2) hweak r hbdd hg
end MeshExtension
end
end EllipticHomogenization
