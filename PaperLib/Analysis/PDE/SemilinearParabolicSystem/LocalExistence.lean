/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SemilinearParabolicSystem.Defs
public import PaperLib.Meta.Megatheorem

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Short-Time Classical Existence for Semilinear Reaction–Diffusion Systems

Unified canonical `megatheorem` pillar for uniform short-time classical solvability of weakly
coupled `m`-component semilinear reaction–diffusion systems `∂ₜuᵢ - dᵢ Δ uᵢ = Fᵢ(x, u)` on bounded
`C²` Euclidean domains `Ω ⊆ ℝⁿ` (`n ≥ 1`) under general componentwise homogeneous linear
Robin–Dirichlet–Neumann boundary conditions `αᵢ uᵢ + βᵢ ⟪∇uᵢ, ν⟫ = 0` on `frontier Ω` with
`(αᵢ, βᵢ) ≠ (0, 0)`, together with specialization corollaries for homogeneous Dirichlet (`α = 1`,
`β = 0`) and homogeneous Neumann (`α = 0`, `β = 1`) boundary conditions and single-datum
interfaces.

All structural lemmas, specializations, base-case witnesses, and hypothesis-sharpness checks are
proved under standard Lean axioms; the sole `megatheorem` declaration in this module is
`PaperLib.PDE.exists_local_classical_robin_system_solution`.

## Main definitions

* `PaperLib.PDE.IsClassicalRobinSystemSolutionOn`: classical solution on `[0, T)` of an
  `m`-component semilinear reaction–diffusion system with componentwise homogeneous linear
  Robin–Dirichlet–Neumann boundary condition `αᵢ uᵢ + βᵢ ⟪∇uᵢ, ν⟫ = 0` on `(0, T) × frontier Ω`.

## Main results

* `PaperLib.PDE.IsClassicalRobinSystemSolutionOn.to_dirichlet`,
  `PaperLib.PDE.IsClassicalRobinSystemSolutionOn.to_neumann`,
  `PaperLib.PDE.IsClassicalRobinSystemSolutionOn.of_neumann`: standard Lean axioms specializations
  relating Robin–Dirichlet–Neumann solutions to classical Dirichlet and Neumann solutions.
* `PaperLib.PDE.exists_local_classical_robin_system_solution` (`megatheorem`): uniform short-time
  classical existence across `L^∞`-bounded balls of compatible continuous initial data for mixed
  Robin–Dirichlet–Neumann reaction–diffusion systems.
* `PaperLib.PDE.exists_local_classical_robin_system_solution_of_continuousOn`
  (`@[megatheorem_corollary]`): single-datum Robin–Dirichlet–Neumann local existence.
* `PaperLib.PDE.exists_local_classical_dirichlet_system_solution`,
  `PaperLib.PDE.exists_local_classical_neumann_system_solution` (`@[megatheorem_corollary]`):
  uniform short-time Dirichlet and Neumann existence deduced from the unified Robin–Dirichlet–
  Neumann pillar.
* `PaperLib.PDE.exists_local_classical_dirichlet_system_solution_of_continuousOn`,
  `PaperLib.PDE.exists_local_classical_neumann_system_solution_of_continuousOn`
  (`@[megatheorem_corollary]`): single-datum Dirichlet and Neumann local existence.

## References

* H. Amann, *Global existence theorems for semilinear parabolic systems and their applications*,
  J. Reine Angew. Math. 360 (1985), 47–83, Section 1 & Theorem 1,
  DOI: `10.1515/crll.1985.360.47`.
* H. Amann, *Dynamic theory of quasilinear parabolic systems*, Math. Z. 202 (1989), no. 2,
  219–250, DOI: `10.1007/BF01215256`.
* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Birkhäuser,
  Basel, 1995, Ch. 3 (Thm. 3.1.7, Cor. 3.1.21), Ch. 4 (Thm. 4.3.1), and Ch. 7 (Thm. 7.1.2,
  Thm. 7.1.3, Thm. 7.3.1), DOI: `10.1007/978-3-0348-9234-6`, ISBN `978-3-0348-9956-7`.
* H. B. Stewart, *Generation of analytic semigroups by strongly elliptic operators*, Trans. Amer.
  Math. Soc. 199 (1974), 141–162, DOI: `10.1090/S0002-9947-1974-0358067-4`.
* H. B. Stewart, *Generation of analytic semigroups by strongly elliptic operators under general
  boundary conditions*, Trans. Amer. Math. Soc. 259 (1980), no. 1, 299–310, Theorems 1–2,
  DOI: `10.1090/S0002-9947-1980-0561838-5`.
* C. V. Pao, *Nonlinear Parabolic and Elliptic Equations*, Plenum/Springer, New York, 1993,
  Ch. 2 & Ch. 8 (§8.1–8.3), DOI: `10.1007/978-1-4615-3034-3`, ISBN `978-0-306-44343-5`.
* P. Quittner and P. Souplet, *Superlinear Parabolic Problems*, Birkhäuser, Basel, 2007 (2nd ed.
  2019), Prop. 48.4, Prop. 48.5, Thm. 51.7, and Prop. 51.40,
  DOI: `10.1007/978-3-7643-8442-5`, ISBN `978-3-7643-8441-8`.
* O. A. Ladyzhenskaya, V. A. Solonnikov, and N. N. Ural'ceva, *Linear and Quasilinear Equations
  of Parabolic Type*, Translations of Mathematical Monographs, vol. 23, AMS, Providence, RI,
  1968, Ch. IV, ISBN `978-0-8218-1573-1`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter InnerProductSpace Laplacian Metric Set Topology
open scoped ContDiff RealInnerProductSpace

section RobinSolutions

variable {n m : ℕ}

/-- Classical solution `u : ℝ → ℝⁿ → (Fin m → ℝ)` on `[0, T)` of the weakly coupled `m`-component
semilinear reaction–diffusion system `∂ₜuᵢ - dᵢ Δ uᵢ = Fᵢ(x, u)` in `(0, T) × Ω` with componentwise
homogeneous linear Robin–Dirichlet–Neumann boundary condition
`αᵢ uᵢ(t, y) + βᵢ ⟪∇uᵢ(t, y), ν(y)⟫ = 0` on `(0, T) × frontier Ω`, `C¹(closure Ω)` spatial
regularity on `(0, T)`, and initial datum `u₀` on `closure Ω`. -/
def IsClassicalRobinSystemSolutionOn (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (d : Fin m → ℝ) (F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ))
    (α β : Fin m → ℝ) (u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) : Prop :=
  0 < T ∧
  (∀ i, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ u p.1 p.2 i)
    (Ico 0 T ×ˢ closure Ω)) ∧
  (∀ x ∈ closure Ω, ∀ i, u 0 x i = u₀ x i) ∧
  (∀ t ∈ Ioo 0 T, ∀ i,
    ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ContinuousOn g (closure Ω) ∧
      (∀ x ∈ Ω, gradient (fun y ↦ u t y i) x = g x) ∧
      (∀ y ∈ frontier Ω, ∀ ν, IsOuterUnitNormal Ω y ν →
        α i * u t y i + β i * ⟪g y, ν⟫_ℝ = 0)) ∧
  (∀ t ∈ Ioo 0 T, ∀ i, ContDiffOn ℝ 2 (fun x ↦ u t x i) Ω) ∧
  (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, ∀ i,
    HasDerivAt (fun s ↦ u s x i)
      (d i * Laplacian.laplacian (fun y ↦ u t y i) x + F x (u t x) i) t) ∧
  (∀ t ∈ Ioo 0 T, ∃ ε > 0, Icc (t - ε) (t + ε) ⊆ Ioo 0 T ∧
    ∃ B : ℝ, ∀ s ∈ Icc (t - ε) (t + ε), ∀ x ∈ Ω, ∀ i,
      |deriv (fun τ ↦ u τ x i) s| ≤ B ∧ |Laplacian.laplacian (fun y ↦ u s y i) x| ≤ B)

/-- Definitional unfolding of `PaperLib.PDE.IsClassicalRobinSystemSolutionOn`. -/
theorem isClassicalRobinSystemSolutionOn_def (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (d : Fin m → ℝ) (F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ))
    (α β : Fin m → ℝ) (u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) :
    IsClassicalRobinSystemSolutionOn Ω d F α β u₀ T u =
      (0 < T ∧
      (∀ i, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ u p.1 p.2 i)
        (Ico 0 T ×ˢ closure Ω)) ∧
      (∀ x ∈ closure Ω, ∀ i, u 0 x i = u₀ x i) ∧
      (∀ t ∈ Ioo 0 T, ∀ i,
        ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ContinuousOn g (closure Ω) ∧
          (∀ x ∈ Ω, gradient (fun y ↦ u t y i) x = g x) ∧
          (∀ y ∈ frontier Ω, ∀ ν, IsOuterUnitNormal Ω y ν →
            α i * u t y i + β i * ⟪g y, ν⟫_ℝ = 0)) ∧
      (∀ t ∈ Ioo 0 T, ∀ i, ContDiffOn ℝ 2 (fun x ↦ u t x i) Ω) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, ∀ i,
        HasDerivAt (fun s ↦ u s x i)
          (d i * Laplacian.laplacian (fun y ↦ u t y i) x + F x (u t x) i) t) ∧
      (∀ t ∈ Ioo 0 T, ∃ ε > 0, Icc (t - ε) (t + ε) ⊆ Ioo 0 T ∧
        ∃ B : ℝ, ∀ s ∈ Icc (t - ε) (t + ε), ∀ x ∈ Ω, ∀ i,
          |deriv (fun τ ↦ u τ x i) s| ≤ B ∧ |Laplacian.laplacian (fun y ↦ u s y i) x| ≤ B)) := by
  rw [IsClassicalRobinSystemSolutionOn]

/-- Characterization of `PaperLib.PDE.IsClassicalRobinSystemSolutionOn`. -/
theorem isClassicalRobinSystemSolutionOn_iff (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (d : Fin m → ℝ) (F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ))
    (α β : Fin m → ℝ) (u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) :
    IsClassicalRobinSystemSolutionOn Ω d F α β u₀ T u ↔
      0 < T ∧
      (∀ i, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ u p.1 p.2 i)
        (Ico 0 T ×ˢ closure Ω)) ∧
      (∀ x ∈ closure Ω, ∀ i, u 0 x i = u₀ x i) ∧
      (∀ t ∈ Ioo 0 T, ∀ i,
        ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ContinuousOn g (closure Ω) ∧
          (∀ x ∈ Ω, gradient (fun y ↦ u t y i) x = g x) ∧
          (∀ y ∈ frontier Ω, ∀ ν, IsOuterUnitNormal Ω y ν →
            α i * u t y i + β i * ⟪g y, ν⟫_ℝ = 0)) ∧
      (∀ t ∈ Ioo 0 T, ∀ i, ContDiffOn ℝ 2 (fun x ↦ u t x i) Ω) ∧
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, ∀ i,
        HasDerivAt (fun s ↦ u s x i)
          (d i * Laplacian.laplacian (fun y ↦ u t y i) x + F x (u t x) i) t) ∧
      (∀ t ∈ Ioo 0 T, ∃ ε > 0, Icc (t - ε) (t + ε) ⊆ Ioo 0 T ∧
        ∃ B : ℝ, ∀ s ∈ Icc (t - ε) (t + ε), ∀ x ∈ Ω, ∀ i,
          |deriv (fun τ ↦ u τ x i) s| ≤ B ∧ |Laplacian.laplacian (fun y ↦ u s y i) x| ≤ B) := by
  rw [IsClassicalRobinSystemSolutionOn]

/-- Every boundary point of a bounded `C²` domain admits an outward unit normal, constructed
directly from a local `C²` boundary-flattening chart. -/
private lemma exists_isOuterUnitNormal_of_isC2BoundedDomain {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2BoundedDomain hn Ω)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ frontier Ω) :
    ∃ ν : EuclideanSpace ℝ (Fin n), IsOuterUnitNormal Ω y ν := by
  obtain ⟨_, _, _, hch⟩ := (isC2BoundedDomain_iff hn Ω).mp hΩ
  obtain ⟨U, V, Φ, Ψ, hU, hV, hyU, hΦ, hΨ, hΦUV, _, hL, hR, hΩU, hfrU⟩ := hch y hy
  let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hn⟩
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ -(proj (Φ x))
  have hΦ_diff : DifferentiableAt ℝ Φ y :=
    (hΦ.contDiffAt (hU.mem_nhds hyU)).differentiableAt two_ne_zero
  have hΨ_diff : DifferentiableAt ℝ Ψ (Φ y) :=
    (hΨ.contDiffAt (hV.mem_nhds (hΦUV hyU))).differentiableAt two_ne_zero
  have hcomp_ev : (Φ ∘ Ψ) =ᶠ[𝓝 (Φ y)] id :=
    Filter.eventually_of_mem (hV.mem_nhds (hΦUV hyU)) fun z hz ↦ hR hz
  have hderiv_comp : (fderiv ℝ Φ y).comp (fderiv ℝ Ψ (Φ y)) = ContinuousLinearMap.id ℝ _ := by
    have hΦ_at : HasFDerivAt Φ (fderiv ℝ Φ y) (Ψ (Φ y)) := by
      rw [hL hyU]; exact hΦ_diff.hasFDerivAt
    have h1 : HasFDerivAt (Φ ∘ Ψ) ((fderiv ℝ Φ y).comp (fderiv ℝ Ψ (Φ y))) (Φ y) :=
      hΦ_at.comp (Φ y) hΨ_diff.hasFDerivAt
    have h2 : HasFDerivAt (Φ ∘ Ψ) (ContinuousLinearMap.id ℝ _) (Φ y) :=
      (hasFDerivAt_id (Φ y)).congr_of_eventuallyEq hcomp_ev
    exact h1.unique h2
  have hψ_fderiv : HasFDerivAt ψ ((-proj).comp (fderiv ℝ Φ y)) y :=
    (-proj).hasFDerivAt.comp y hΦ_diff.hasFDerivAt
  have hgrad_ne : gradient ψ y ≠ 0 := by
    intro h0
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
    let v : EuclideanSpace ℝ (Fin n) := fderiv ℝ Ψ (Φ y) e₀
    have hv : ⟪gradient ψ y, v⟫_ℝ = -1 := by
      rw [inner_gradient_left, hψ_fderiv.fderiv]
      change -(proj ((fderiv ℝ Φ y) (fderiv ℝ Ψ (Φ y) e₀))) = -1
      have happly : (fderiv ℝ Φ y) (fderiv ℝ Ψ (Φ y) e₀) = e₀ := by
        simpa [ContinuousLinearMap.comp_apply] using
          congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ L e₀)
            hderiv_comp
      rw [happly]
      simp [proj, e₀]
    rw [h0, inner_zero_left] at hv
    norm_num at hv
  refine ⟨‖gradient ψ y‖⁻¹ • gradient ψ y, ?_⟩
  rw [isOuterUnitNormal_iff]
  refine ⟨hy, ?_, U, ψ, hU, hyU, ?_, hgrad_ne, ?_, ?_, rfl⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgrad_ne)]
  · exact (-proj).contDiff.comp_contDiffOn (hΦ.of_le (by norm_num))
  · rw [hΩU]
    ext x
    simp [ψ, proj]
  · rw [hfrU]
    ext x
    simp [ψ, proj]

/-- On a bounded `C²` domain, every classical Robin–Dirichlet–Neumann system solution with
`α = 1`, `β = 0`, and boundary-vanishing initial datum `u₀` is a classical Dirichlet system
solution. -/
theorem IsClassicalRobinSystemSolutionOn.to_dirichlet {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2BoundedDomain hn Ω)
    {d : Fin m → ℝ} {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hu : IsClassicalRobinSystemSolutionOn Ω d F (fun _ ↦ 1) (fun _ ↦ 0) u₀ T u)
    (hu₀_bc : ∀ y ∈ frontier Ω, ∀ i, u₀ y i = 0) :
    IsClassicalDirichletSystemSolutionOn Ω d F u₀ T u := by
  rw [isClassicalRobinSystemSolutionOn_iff] at hu
  rw [isClassicalDirichletSystemSolutionOn_iff]
  obtain ⟨hT, hcont, hu0, hbc, hcd, hpde, hloc⟩ := hu
  refine ⟨hT, hcont, hu0, fun t ht y hy i ↦ ?_, fun t ht i ↦ ?_, hcd, hpde, hloc⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact (hu0 y (frontier_subset_closure hy) i).trans (hu₀_bc y hy i)
    · obtain ⟨g, _, _, hgb⟩ := hbc t ⟨ht_pos, ht.2⟩ i
      obtain ⟨ν, hν⟩ := exists_isOuterUnitNormal_of_isC2BoundedDomain hΩ hy
      have h1 := hgb y hy ν hν
      simpa using h1
  · obtain ⟨g, hg_cont, hg_eq, _⟩ := hbc t ht i
    exact ⟨g, hg_cont, hg_eq⟩

/-- Every classical Robin–Dirichlet–Neumann system solution with `α = 0` and `β = 1` is a
classical Neumann system solution. -/
theorem IsClassicalRobinSystemSolutionOn.to_neumann
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {d : Fin m → ℝ} {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hu : IsClassicalRobinSystemSolutionOn Ω d F (fun _ ↦ 0) (fun _ ↦ 1) u₀ T u) :
    IsClassicalNeumannSystemSolutionOn Ω d F u₀ T u := by
  rw [isClassicalRobinSystemSolutionOn_iff] at hu
  rw [isClassicalNeumannSystemSolutionOn_iff]
  obtain ⟨hT, hcont, hu0, hbc, hcd, hpde, hloc⟩ := hu
  refine ⟨hT, hcont, hu0, fun t ht i ↦ ?_, hcd, hpde, hloc⟩
  obtain ⟨g, hg_cont, hg_eq, hgb⟩ := hbc t ht i
  refine ⟨g, hg_cont, hg_eq, fun y hy ν hν ↦ ?_⟩
  simpa using hgb y hy ν hν

/-- Every classical Neumann system solution is a classical Robin–Dirichlet–Neumann system solution
with `α = 0` and `β = 1`. -/
theorem IsClassicalRobinSystemSolutionOn.of_neumann
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {d : Fin m → ℝ} {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)} {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hu : IsClassicalNeumannSystemSolutionOn Ω d F u₀ T u) :
    IsClassicalRobinSystemSolutionOn Ω d F (fun _ ↦ 0) (fun _ ↦ 1) u₀ T u := by
  rw [isClassicalNeumannSystemSolutionOn_iff] at hu
  rw [isClassicalRobinSystemSolutionOn_iff]
  obtain ⟨hT, hcont, hu0, hbc, hcd, hpde, hloc⟩ := hu
  refine ⟨hT, hcont, hu0, fun t ht i ↦ ?_, hcd, hpde, hloc⟩
  obtain ⟨g, hg_cont, hg_eq, hgb⟩ := hbc t ht i
  refine ⟨g, hg_cont, hg_eq, fun y hy ν hν ↦ ?_⟩
  simpa using hgb y hy ν hν

end RobinSolutions

section Megatheorem

variable {n m : ℕ}

/-- **Uniform short-time classical existence for mixed Robin–Dirichlet–Neumann reaction–diffusion
systems** (Amann 1985, *Global existence theorems for semilinear parabolic systems and their
applications*, J. Reine Angew. Math. 360, 47–83, §1 & Thm. 1, DOI `10.1515/crll.1985.360.47`;
Amann 1989, *Dynamic theory of quasilinear parabolic systems*, Math. Z. 202(2), 219–250,
DOI `10.1007/BF01215256`; Lunardi 1995, *Analytic Semigroups and Optimal Regularity in Parabolic
Problems*, Birkhäuser, Thm. 3.1.7, Cor. 3.1.21, Thm. 4.3.1, Thm. 7.1.2, Thm. 7.1.3 & Thm. 7.3.1,
DOI `10.1007/978-3-0348-9234-6`, ISBN `978-3-0348-9956-7`; Stewart 1974, Trans. Amer. Math. Soc.
199, 141–162, DOI `10.1090/S0002-9947-1974-0358067-4`; Stewart 1980, Trans. Amer. Math. Soc.
259(1), 299–310, Thms. 1–2, DOI `10.1090/S0002-9947-1980-0561838-5`; Pao 1993, *Nonlinear
Parabolic and Elliptic Equations*, Springer, Ch. 2 & Ch. 8, DOI `10.1007/978-1-4615-3034-3`,
ISBN `978-0-306-44343-5`; Quittner–Souplet 2007/2019, *Superlinear Parabolic Problems*,
Birkhäuser, Prop. 48.4, Prop. 48.5, Thm. 51.7 & Prop. 51.40, DOI `10.1007/978-3-7643-8442-5`;
Ladyzhenskaya–Solonnikov–Ural'ceva 1968, Ch. IV): on any bounded `C²` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`),
with positive diffusions `dᵢ > 0`, regular componentwise boundary coefficients `(αᵢ, βᵢ) ≠ (0, 0)`,
and an admissible Hölder–Lipschitz reaction `F` on `Ω`, for every radius `R ≥ 0` there exists a
uniform lifespan `δ > 0` such that every initial datum `u₀ ∈ C(closure Ω; ℝ^m)` satisfying
`u₀ y i = 0` on `frontier Ω` for every Dirichlet component (`βᵢ = 0`) and `|u₀ x i| ≤ R` on
`closure Ω` admits a classical Robin–Dirichlet–Neumann system solution on `[0, δ)`. -/
megatheorem exists_local_classical_robin_system_solution
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {d α β : Fin m → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)} {R : ℝ}
    (hn : 0 < n) (hΩ : IsC2BoundedDomain hn Ω) (hd : ∀ i, 0 < d i)
    (hbc : ∀ i, α i ≠ 0 ∨ β i ≠ 0)
    (hF : IsAdmissibleParabolicReactionOn Ω F) (hR : 0 ≤ R) :
    ∃ δ > 0, ∀ u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ),
      (∀ i, ContinuousOn (fun x ↦ u₀ x i) (closure Ω)) →
      (∀ y ∈ frontier Ω, ∀ i, β i = 0 → u₀ y i = 0) →
      (∀ x ∈ closure Ω, ∀ i, |u₀ x i| ≤ R) →
      ∃ u, IsClassicalRobinSystemSolutionOn Ω d F α β u₀ δ u

end Megatheorem

section SingleDatumAndChecks

variable {n m : ℕ}

/-- Compactness helper extracting a uniform componentwise bound `R ≥ 0` on `closure Ω` for any
continuous vector field `u₀ : ℝⁿ → (Fin m → ℝ)`. -/
private lemma exists_component_bound_on_closure {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2BoundedDomain hn Ω)
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hu₀ : ∀ i, ContinuousOn (fun x ↦ u₀ x i) (closure Ω)) :
    ∃ R ≥ 0, ∀ x ∈ closure Ω, ∀ i, |u₀ x i| ≤ R := by
  have hcont_pi : ContinuousOn u₀ (closure Ω) := continuousOn_pi.mpr hu₀
  obtain ⟨R₀, hR₀⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hcont_pi
  refine ⟨max R₀ 0, le_max_right R₀ 0, fun x hx i ↦ ?_⟩
  exact (Real.norm_eq_abs (u₀ x i) ▸ norm_le_pi_norm (u₀ x) i).trans
    ((hR₀ x hx).trans (le_max_left R₀ 0))

/-- Single-datum short-time classical Robin–Dirichlet–Neumann existence corollary: every compatible
initial datum `u₀ ∈ C(closure Ω; ℝ^m)` vanishing on `frontier Ω` in every Dirichlet component
(`βᵢ = 0`) admits a classical Robin–Dirichlet–Neumann system solution on some `[0, δ)`
(`δ > 0`). -/
@[megatheorem_corollary]
theorem exists_local_classical_robin_system_solution_of_continuousOn
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {d α β : Fin m → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hn : 0 < n) (hΩ : IsC2BoundedDomain hn Ω) (hd : ∀ i, 0 < d i)
    (hbc : ∀ i, α i ≠ 0 ∨ β i ≠ 0)
    (hF : IsAdmissibleParabolicReactionOn Ω F)
    (hu₀_cont : ∀ i, ContinuousOn (fun x ↦ u₀ x i) (closure Ω))
    (hu₀_bc : ∀ y ∈ frontier Ω, ∀ i, β i = 0 → u₀ y i = 0) :
    ∃ δ > 0, ∃ u, IsClassicalRobinSystemSolutionOn Ω d F α β u₀ δ u := by
  obtain ⟨R, hR, hbound⟩ := exists_component_bound_on_closure hΩ hu₀_cont
  obtain ⟨δ, hδ, hex⟩ := exists_local_classical_robin_system_solution hn hΩ hd hbc hF hR
  exact ⟨δ, hδ, hex u₀ hu₀_cont hu₀_bc hbound⟩

/-- Unconditional base-case check (standard Lean axioms): `u(t, x) = 2 R² - ‖x‖²` is a non-trivial
classical dissipative Robin solution (`α = 2 > 0`, `β = R > 0`) on `ball 0 R ⊆ ℝⁿ` (`n ≥ 1`,
`R > 0`) for constant reaction `F = 2 n d₀`. -/
private lemma robin_ball_stationary_witness (hn : 0 < n) {R d₀ : ℝ} (hR : 0 < R) :
    IsClassicalRobinSystemSolutionOn (ball (0 : EuclideanSpace ℝ (Fin n)) R)
      (fun _ : Fin 1 ↦ d₀) (fun _ _ _ ↦ 2 * (n : ℝ) * d₀)
      (fun _ ↦ 2) (fun _ ↦ R)
      (fun x _ ↦ 2 * R ^ 2 - ‖x‖ ^ 2) 1 (fun _ x _ ↦ 2 * R ^ 2 - ‖x‖ ^ 2) := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hfront : frontier (ball (0 : EuclideanSpace ℝ (Fin n)) R) = sphere 0 R :=
    frontier_ball 0 hR.ne'
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ 2 * R ^ 2 - ‖y‖ ^ 2
  have hφ_cont : Continuous φ := continuous_const.sub (continuous_norm.pow 2)
  have hfd_fn : ∀ x : EuclideanSpace ℝ (Fin n),
      HasFDerivAt φ ((-2 : ℝ) • innerSL ℝ x) x := fun x ↦ by
    have h1 := (hasFDerivAt_const (2 * R ^ 2) x).sub (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    convert h1 using 1
    ext v
    simp
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin n), gradient φ x = (-2 : ℝ) • x := fun x ↦ by
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [inner_gradient_left, (hfd_fn x).fderiv]
    simp [real_inner_smul_left]
  have hlap : ∀ x : EuclideanSpace ℝ (Fin n),
      Laplacian.laplacian φ x = -(2 * (n : ℝ)) := fun x ↦ by
    have hf1 : fderiv ℝ φ = fun y ↦ (-2 : ℝ) • innerSL ℝ y := by
      ext y v
      rw [(hfd_fn y).fderiv]
    have hf2 : fderiv ℝ (fderiv ℝ φ) x = (-2 : ℝ) • innerSL ℝ := by
      rw [hf1]
      exact ((-2 : ℝ) • innerSL ℝ).hasFDerivAt.fderiv
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    have hlap_eq := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (f := φ) b) x
    rw [hlap_eq]
    have hterm : ∀ j : Fin n, iteratedFDeriv ℝ 2 φ x ![b j, b j] = -2 := fun j ↦ by
      rw [iteratedFDeriv_two_apply, hf2]
      simp only [smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      change -2 * ⟪b j, b j⟫_ℝ = -2
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, mul_one]
    simp [hterm]
    ring
  rw [isClassicalRobinSystemSolutionOn_iff]
  refine ⟨one_pos, fun _ ↦ (hφ_cont.comp continuous_snd).continuousOn, fun _ _ _ ↦ rfl,
    fun _ _ _ ↦ ?_, fun _ _ _ ↦ ?_, fun _ _ x _ _ ↦ ?_, fun t ht ↦ ?_⟩
  · refine ⟨fun x ↦ (-2 : ℝ) • x, (continuous_id.const_smul (-2 : ℝ)).continuousOn,
      fun x _ ↦ hgrad x, fun y hy ν hν ↦ ?_⟩
    have hy_sp : y ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) R := hfront ▸ hy
    have hν_eq : ν = R⁻¹ • (y - 0) :=
      hν.unique (isOuterUnitNormal_ball hn 0 hR hy_sp)
    have hyn : ‖y‖ = R := by simpa [mem_sphere, dist_zero_right] using hy_sp
    rw [hν_eq, sub_zero, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hyn]
    field_simp [hR.ne']
    ring
  · exact (contDiff_const.sub ((contDiff_norm_sq ℝ (n := ∞)).of_le (by norm_num))).contDiffOn
  · change HasDerivAt (fun _ : ℝ ↦ φ x) (d₀ * Laplacian.laplacian φ x + 2 * ↑n * d₀) _
    rw [hlap x]
    exact (hasDerivAt_const _ (φ x)).congr_deriv (by ring)
  · refine ⟨min t (1 - t) / 2, half_pos (lt_min ht.1 (sub_pos.mpr ht.2)), fun s hs ↦ ?_,
      2 * (n : ℝ), fun s _ x _ _ ↦ ?_⟩
    · exact ⟨by linarith [hs.1, ht.1, min_le_left t (1 - t)],
        by linarith [hs.2, ht.2, min_le_right t (1 - t)]⟩
    · change |deriv (fun _ : ℝ ↦ φ x) s| ≤ 2 * ↑n ∧ |Laplacian.laplacian φ x| ≤ 2 * ↑n
      rw [deriv_const, abs_zero, hlap x, abs_neg, abs_of_nonneg (by positivity)]
      exact ⟨by positivity, le_rfl⟩

/-- Hypothesis-sharpness check (standard Lean axioms): dropping the Dirichlet boundary
compatibility hypothesis `β i₀ = 0 → u₀ y₀ i₀ = 0` in
`exists_local_classical_robin_system_solution` destroys short-time classical solvability whenever
`α i₀ ≠ 0`, `β i₀ = 0`, `y₀ ∈ frontier Ω`, and `u₀ y₀ i₀ ≠ 0`. -/
private lemma not_exists_robin_solution_of_nonzero_dirichlet_boundary_datum {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2BoundedDomain hn Ω)
    {d α β : Fin m → ℝ} {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    {y₀ : EuclideanSpace ℝ (Fin n)} {i₀ : Fin m}
    (hy₀ : y₀ ∈ frontier Ω) (hα : α i₀ ≠ 0) (hβ : β i₀ = 0) (hne : u₀ y₀ i₀ ≠ 0) :
    ¬ ∃ δ > 0, ∃ u, IsClassicalRobinSystemSolutionOn Ω d F α β u₀ δ u := by
  rintro ⟨δ, _, u, hu⟩
  obtain ⟨hδ, hcont, hu0, hbc, _, _, _⟩ := (isClassicalRobinSystemSolutionOn_iff ..).mp hu
  obtain ⟨ν, hν⟩ := exists_isOuterUnitNormal_of_isC2BoundedDomain hΩ hy₀
  have hzero_pos : ∀ t ∈ Ioo 0 δ, u t y₀ i₀ = 0 := fun t ht ↦ by
    obtain ⟨g, _, _, hgb⟩ := hbc t ht i₀
    have h1 := hgb y₀ hy₀ ν hν
    rw [hβ, zero_mul, add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hα
  have hslice : ContinuousWithinAt (fun t ↦ u t y₀ i₀) (Ico 0 δ) 0 :=
    ((hcont i₀).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht ↦ ⟨ht, frontier_subset_closure hy₀⟩)) 0 ⟨le_rfl, hδ⟩
  have hlim_u : Tendsto (fun t ↦ u t y₀ i₀) (𝓝[Ioo 0 δ] 0) (𝓝 (u 0 y₀ i₀)) :=
    hslice.tendsto.mono_left (nhdsWithin_mono 0 Ioo_subset_Ico_self)
  have hlim_zero : Tendsto (fun t ↦ u t y₀ i₀) (𝓝[Ioo 0 δ] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hzero_pos t ht).symm)
  have _ : (𝓝[Ioo 0 δ] (0 : ℝ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hδ.ne]; exact ⟨le_rfl, hδ.le⟩)
  have hu0_zero : u 0 y₀ i₀ = 0 := tendsto_nhds_unique hlim_u hlim_zero
  exact hne ((hu0 y₀ (frontier_subset_closure hy₀) i₀).symm.trans hu0_zero)

end SingleDatumAndChecks

section DirichletAndNeumannCorollaries

variable {n m : ℕ}

/-- **Uniform short-time classical existence for Dirichlet reaction–diffusion systems**
(Quittner–Souplet 2019, Prop. 48.4, Thm. 51.7 & Prop. 51.40; Amann 1985, J. Reine Angew. Math. 360,
47–83; Lunardi 1995, Ch. 3, 4 & 7; Stewart 1974, Trans. AMS 199, 141–162;
Ladyzhenskaya–Solonnikov–Ural'ceva 1968, Ch. IV): deduced from the unified mixed
Robin–Dirichlet–Neumann pillar `PaperLib.PDE.exists_local_classical_robin_system_solution` by
specializing to `α = 1`, `β = 0`. -/
@[megatheorem_corollary]
theorem exists_local_classical_dirichlet_system_solution
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {d : Fin m → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)} {R : ℝ}
    (hn : 0 < n) (hΩ : IsC2BoundedDomain hn Ω) (hd : ∀ i, 0 < d i)
    (hF : IsAdmissibleParabolicReactionOn Ω F) (hR : 0 ≤ R) :
    ∃ δ > 0, ∀ u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ),
      (∀ i, ContinuousOn (fun x ↦ u₀ x i) (closure Ω)) →
      (∀ y ∈ frontier Ω, ∀ i, u₀ y i = 0) →
      (∀ x ∈ closure Ω, ∀ i, |u₀ x i| ≤ R) →
      ∃ u, IsClassicalDirichletSystemSolutionOn Ω d F u₀ δ u := by
  obtain ⟨δ, hδ, hex⟩ := exists_local_classical_robin_system_solution
    (α := fun _ ↦ 1) (β := fun _ ↦ 0) hn hΩ hd (fun _ ↦ Or.inl one_ne_zero) hF hR
  refine ⟨δ, hδ, fun u₀ hu₀_cont hu₀_bc hbound ↦ ?_⟩
  obtain ⟨u, hu⟩ := hex u₀ hu₀_cont (fun y hy i _ ↦ hu₀_bc y hy i) hbound
  exact ⟨u, hu.to_dirichlet hΩ hu₀_bc⟩

/-- **Uniform short-time classical existence for Neumann reaction–diffusion systems**
(Quittner–Souplet 2019, Prop. 48.5 & Prop. 51.40; Amann 1985, J. Reine Angew. Math. 360, 47–83;
Lunardi 1995, Ch. 3, 4 & 7; Stewart 1980, Trans. AMS 259, 299–310;
Ladyzhenskaya–Solonnikov–Ural'ceva 1968, Ch. IV): deduced from the unified mixed
Robin–Dirichlet–Neumann pillar `PaperLib.PDE.exists_local_classical_robin_system_solution` by
specializing to `α = 0`, `β = 1`. -/
@[megatheorem_corollary]
theorem exists_local_classical_neumann_system_solution
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {d : Fin m → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)} {R : ℝ}
    (hn : 0 < n) (hΩ : IsC2BoundedDomain hn Ω) (hd : ∀ i, 0 < d i)
    (hF : IsAdmissibleParabolicReactionOn Ω F) (hR : 0 ≤ R) :
    ∃ δ > 0, ∀ u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ),
      (∀ i, ContinuousOn (fun x ↦ u₀ x i) (closure Ω)) →
      (∀ x ∈ closure Ω, ∀ i, |u₀ x i| ≤ R) →
      ∃ u, IsClassicalNeumannSystemSolutionOn Ω d F u₀ δ u := by
  obtain ⟨δ, hδ, hex⟩ := exists_local_classical_robin_system_solution
    (α := fun _ ↦ 0) (β := fun _ ↦ 1) hn hΩ hd (fun _ ↦ Or.inr one_ne_zero) hF hR
  refine ⟨δ, hδ, fun u₀ hu₀_cont hbound ↦ ?_⟩
  obtain ⟨u, hu⟩ := hex u₀ hu₀_cont (fun _ _ _ h0 ↦ absurd h0 one_ne_zero) hbound
  exact ⟨u, hu.to_neumann⟩

end DirichletAndNeumannCorollaries

section SingleDatumInterfaces

variable {n m : ℕ}

/-- Single-datum short-time classical Dirichlet existence corollary: every compatible initial datum
`u₀ ∈ C(closure Ω; ℝ^m)` vanishing on `frontier Ω` admits a classical Dirichlet system solution on
some `[0, δ)` (`δ > 0`). -/
@[megatheorem_corollary]
theorem exists_local_classical_dirichlet_system_solution_of_continuousOn
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {d : Fin m → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hn : 0 < n) (hΩ : IsC2BoundedDomain hn Ω) (hd : ∀ i, 0 < d i)
    (hF : IsAdmissibleParabolicReactionOn Ω F)
    (hu₀_cont : ∀ i, ContinuousOn (fun x ↦ u₀ x i) (closure Ω))
    (hu₀_bc : ∀ y ∈ frontier Ω, ∀ i, u₀ y i = 0) :
    ∃ δ > 0, ∃ u, IsClassicalDirichletSystemSolutionOn Ω d F u₀ δ u := by
  obtain ⟨R, hR, hbound⟩ := exists_component_bound_on_closure hΩ hu₀_cont
  obtain ⟨δ, hδ, hex⟩ := exists_local_classical_dirichlet_system_solution hn hΩ hd hF hR
  exact ⟨δ, hδ, hex u₀ hu₀_cont hu₀_bc hbound⟩

/-- Single-datum short-time classical Neumann existence corollary: every initial datum
`u₀ ∈ C(closure Ω; ℝ^m)` admits a classical Neumann system solution on some `[0, δ)` (`δ > 0`). -/
@[megatheorem_corollary]
theorem exists_local_classical_neumann_system_solution_of_continuousOn
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {d : Fin m → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) → (Fin m → ℝ)}
    {u₀ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)}
    (hn : 0 < n) (hΩ : IsC2BoundedDomain hn Ω) (hd : ∀ i, 0 < d i)
    (hF : IsAdmissibleParabolicReactionOn Ω F)
    (hu₀_cont : ∀ i, ContinuousOn (fun x ↦ u₀ x i) (closure Ω)) :
    ∃ δ > 0, ∃ u, IsClassicalNeumannSystemSolutionOn Ω d F u₀ δ u := by
  obtain ⟨R, hR, hbound⟩ := exists_component_bound_on_closure hΩ hu₀_cont
  obtain ⟨δ, hδ, hex⟩ := exists_local_classical_neumann_system_solution hn hΩ hd hF hR
  exact ⟨δ, hδ, hex u₀ hu₀_cont hbound⟩

end SingleDatumInterfaces

end PaperLib.PDE

end
