module

public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import PaperLib.Analysis.PDE.SemilinearNeumannProof.SemilinearBootstrap

/-!
# Semilinear Parabolic Homogeneous Neumann Existence on Uniformly Smooth Domains

This module develops the intrinsic classical solution theory, base-case witnesses,
superlinear blow-up sharpness counterexample, and canonical Friedman /
Ladyženskaja–Solonnikov–Ural'ceva global existence theorem (proved unconditionally under standard
Lean axioms) for second-order semilinear parabolic homogeneous Neumann initial-boundary value
problems on uniformly $C^{3,\alpha}$ Euclidean domains:
$$
\partial_t u = \frac{1}{2} \Delta u + \langle b(z), \nabla u \rangle + F(z, u)
  \quad \text{in } (0, T] \times \Omega,
\qquad
\langle \nabla u, \nu_\Omega \rangle = 0 \quad \text{on } (0, T] \times \partial\Omega,
\qquad
u(0, z) = u_0(z) \quad \text{on } \overline{\Omega}.
$$

1. **Intrinsic classical semilinear homogeneous Neumann solution API**
   (`PaperLib.PDE.IsClassicalNeumannParabolicSolution`): models bounded continuous solutions on
   `[0, T] × closure Ω` admitting bounded spatial $C^2_b(\mathbb{R}^d)$ slice extensions `U` and
   bounded continuous time derivatives `dt_u` on every positive-time slice `[η, T]` (`0 < η ≤ T`),
   depending only on the restriction of `u` to `Set.Icc 0 T ×ˢ closure Ω` (`congr_on`), projecting
   to the intrinsic interior equation without `U` whenever `Ω` is open (`interior_pde`), and
   admitting a direct global $C^{1,2}_b$ sufficient criterion
   (`isClassicalNeumannParabolicSolution_of_global`).
2. **Base-case witnesses and superlinear blow-up sharpness**:
   `isClassicalNeumannParabolicSolution_const_linear` proves that spatially homogeneous exponential
   modes `u(t, z) = c₀ * exp(a * t)` solve `∂_t u = (1/2) Δ u + ⟪b, ∇u⟫ + a * u` on arbitrary
   domains; `isClassicalNeumannParabolicSolution_cos_slab_fin1` proves that the non-constant
   Neumann eigenfunction `u(t, z) = exp(-(π^2 / 2) * t) * cos(π * z 0)` solves the homogeneous
   Neumann heat equation on the unit interval `{z : ℝ^1 | 0 < z 0 ∧ z 0 < 1}`; and
   `not_exists_isClassicalNeumannParabolicSolution_quadratic_blowup` proves via spatial
   integration by parts and Riccati comparison that `F(z, r) = r^2` with `u₀ = 2` admits no
   classical Neumann solution on `[0, 1] × [0, 1]`, demonstrating that the linear growth bound
   `|F x r| ≤ MF * (1 + |r|)` cannot be omitted.
3. **Canonical Friedman / Ladyženskaja–Solonnikov–Ural'ceva existence theorem**
   (`exists_classicalSemilinearNeumannSolution`) and specializations for
   drift-free reaction-diffusion equations (`exists_classicalSemilinearNeumannSolution_zero_drift`),
   whole-space Cauchy problems (`exists_classicalSemilinearCauchySolution_univ`), and rotated
   graph-chart $C^{3,\alpha}$ domains
   (`exists_classicalSemilinearNeumannSolution_of_hasCkHolderBoundary`).

## Main declarations

* `PaperLib.PDE.IsClassicalNeumannParabolicSolution`,
  `PaperLib.PDE.isClassicalNeumannParabolicSolution_def`,
  `PaperLib.PDE.isClassicalNeumannParabolicSolution_iff`,
  `PaperLib.PDE.IsClassicalNeumannParabolicSolution.horizon_pos`,
  `PaperLib.PDE.IsClassicalNeumannParabolicSolution.continuousOn`,
  `PaperLib.PDE.IsClassicalNeumannParabolicSolution.bdd`,
  `PaperLib.PDE.IsClassicalNeumannParabolicSolution.init`,
  `PaperLib.PDE.IsClassicalNeumannParabolicSolution.exists_slice_extension`,
  `PaperLib.PDE.IsClassicalNeumannParabolicSolution.of_eqOn`,
  `PaperLib.PDE.IsClassicalNeumannParabolicSolution.congr_on`,
  `PaperLib.PDE.IsClassicalNeumannParabolicSolution.interior_pde`,
  `PaperLib.PDE.IsClassicalNeumannParabolicSolution.interior_pde_hasDerivAt`,
  `PaperLib.PDE.isClassicalNeumannParabolicSolution_of_global`.
* `PaperLib.PDE.isClassicalNeumannParabolicSolution_const_linear`,
  `PaperLib.PDE.isClassicalNeumannParabolicSolution_cos_slab_fin1`,
  `PaperLib.PDE.not_exists_isClassicalNeumannParabolicSolution_quadratic_blowup`.
* `PaperLib.PDE.exists_classicalSemilinearNeumannSolution`,
  `PaperLib.PDE.exists_classicalSemilinearNeumannSolution_zero_drift`,
  `PaperLib.PDE.exists_classicalSemilinearCauchySolution_univ`,
  `PaperLib.PDE.exists_classicalSemilinearNeumannSolution_of_hasCkHolderBoundary`.

## References

* A. Friedman, *Partial Differential Equations of Parabolic Type*, Prentice-Hall, 1964, Ch. 5
  (§3–§4, Theorem 2) and Ch. 7 (§4, Theorem 4).
* O. A. Ladyženskaja, V. A. Solonnikov, and N. N. Ural'ceva, *Linear and Quasilinear Equations of
  Parabolic Type*, Transl. Math. Monogr. **23**, Amer. Math. Soc., 1968, Ch. IV (Theorem 5.3) and
  Ch. V (§7, Theorem 7.4).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Laplacian

namespace PaperLib.PDE

open TauCeti.PDE

/-! ### 1. Intrinsic Classical Semilinear Parabolic Homogeneous Neumann Solution API -/

section ClassicalSolutionAPI

variable {d : ℕ}

/-- Classical bounded solution on `[0, T] × closure Ω` of the semilinear parabolic homogeneous
Neumann initial-boundary value problem
`∂_t u = (1/2) Δ u + ⟪b z, ∇u⟫ + F z u` in `(0, T] × Ω`, `⟪∇u, ν_Ω⟫ = 0` on `(0, T] × ∂Ω`,
`u(0, z) = u₀(z)` on `closure Ω`, formulated via bounded spatial $C^2_b(\mathbb{R}^d)$ extensions on
each positive-time slice `[η, T]` (`0 < η ≤ T`). -/
def IsClassicalNeumannParabolicSolution (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < T ∧ ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ closure Ω) ∧
    (∃ Mu : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ z ∈ closure Ω, |u t z| ≤ Mu) ∧
    (∀ z ∈ closure Ω, u 0 z = u₀ z) ∧
    ∀ η : ℝ, 0 < η → η ≤ T →
      ∃ (dt_u U : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (Mη : ℝ),
        (∀ t ∈ Set.Icc η T, ∀ z ∈ closure Ω, U t z = u t z) ∧
        (∀ t ∈ Set.Icc η T, ContDiff ℝ 2 (U t)) ∧
        (∀ t ∈ Set.Icc η T, ∀ x : EuclideanSpace ℝ (Fin d),
          |U t x| ≤ Mη ∧ ‖gradient (U t) x‖ ≤ Mη ∧ |Δ (U t) x| ≤ Mη) ∧
        ContinuousOn (Function.uncurry dt_u) (Set.Icc η T ×ˢ closure Ω) ∧
        ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradient (U p.1) p.2)
          (Set.Icc η T ×ˢ closure Ω) ∧
        ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Δ (U p.1) p.2)
          (Set.Icc η T ×ˢ closure Ω) ∧
        (∀ t ∈ Set.Icc η T, ∀ z ∈ closure Ω, |dt_u t z| ≤ Mη) ∧
        (∀ z ∈ closure Ω, ∀ t ∈ Set.Icc η T,
          HasDerivWithinAt (fun τ ↦ u τ z) (dt_u t z) (Set.Icc η T) t) ∧
        (∀ t ∈ Set.Icc η T, ∀ z ∈ closure Ω,
          dt_u t z = (1 / 2 : ℝ) * Δ (U t) z + ⟪b z, gradient (U t) z⟫_ℝ + F z (u t z)) ∧
        (∀ t ∈ Set.Icc η T, ∀ q ∈ frontier Ω, ⟪gradient (U t) q, inwardUnitNormal Ω q⟫_ℝ = 0)

/-- Definitional unfolding of `IsClassicalNeumannParabolicSolution`. -/
theorem isClassicalNeumannParabolicSolution_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsClassicalNeumannParabolicSolution Ω b F u₀ T u =
      (0 < T ∧ ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ closure Ω) ∧
        (∃ Mu : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ z ∈ closure Ω, |u t z| ≤ Mu) ∧
        (∀ z ∈ closure Ω, u 0 z = u₀ z) ∧
        ∀ η : ℝ, 0 < η → η ≤ T →
          ∃ (dt_u U : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (Mη : ℝ),
            (∀ t ∈ Set.Icc η T, ∀ z ∈ closure Ω, U t z = u t z) ∧
            (∀ t ∈ Set.Icc η T, ContDiff ℝ 2 (U t)) ∧
            (∀ t ∈ Set.Icc η T, ∀ x : EuclideanSpace ℝ (Fin d),
              |U t x| ≤ Mη ∧ ‖gradient (U t) x‖ ≤ Mη ∧ |Δ (U t) x| ≤ Mη) ∧
            ContinuousOn (Function.uncurry dt_u) (Set.Icc η T ×ˢ closure Ω) ∧
            ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradient (U p.1) p.2)
              (Set.Icc η T ×ˢ closure Ω) ∧
            ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Δ (U p.1) p.2)
              (Set.Icc η T ×ˢ closure Ω) ∧
            (∀ t ∈ Set.Icc η T, ∀ z ∈ closure Ω, |dt_u t z| ≤ Mη) ∧
            (∀ z ∈ closure Ω, ∀ t ∈ Set.Icc η T,
              HasDerivWithinAt (fun τ ↦ u τ z) (dt_u t z) (Set.Icc η T) t) ∧
            (∀ t ∈ Set.Icc η T, ∀ z ∈ closure Ω,
              dt_u t z = (1 / 2 : ℝ) * Δ (U t) z + ⟪b z, gradient (U t) z⟫_ℝ + F z (u t z)) ∧
            (∀ t ∈ Set.Icc η T, ∀ q ∈ frontier Ω,
              ⟪gradient (U t) q, inwardUnitNormal Ω q⟫_ℝ = 0)) := by rfl

private lemma gradient_eq_of_eventuallyEq {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (h : f₁ =ᶠ[𝓝 z] f₂) : gradient f₁ z = gradient f₂ z := by
  change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ f₁ z) =
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ f₂ z)
  rw [h.fderiv_eq]

section Projections

variable {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
  {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {T : ℝ}

/-- Characterization of `IsClassicalNeumannParabolicSolution`. -/
@[grind =]
theorem isClassicalNeumannParabolicSolution_iff {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsClassicalNeumannParabolicSolution Ω b F u₀ T u ↔
      0 < T ∧ ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ closure Ω) ∧
        (∃ Mu : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ z ∈ closure Ω, |u t z| ≤ Mu) ∧
        (∀ z ∈ closure Ω, u 0 z = u₀ z) ∧
        ∀ η : ℝ, 0 < η → η ≤ T →
          ∃ (dt_u U : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (Mη : ℝ),
            (∀ t ∈ Set.Icc η T, ∀ z ∈ closure Ω, U t z = u t z) ∧
            (∀ t ∈ Set.Icc η T, ContDiff ℝ 2 (U t)) ∧
            (∀ t ∈ Set.Icc η T, ∀ x : EuclideanSpace ℝ (Fin d),
              |U t x| ≤ Mη ∧ ‖gradient (U t) x‖ ≤ Mη ∧ |Δ (U t) x| ≤ Mη) ∧
            ContinuousOn (Function.uncurry dt_u) (Set.Icc η T ×ˢ closure Ω) ∧
            ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradient (U p.1) p.2)
              (Set.Icc η T ×ˢ closure Ω) ∧
            ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Δ (U p.1) p.2)
              (Set.Icc η T ×ˢ closure Ω) ∧
            (∀ t ∈ Set.Icc η T, ∀ z ∈ closure Ω, |dt_u t z| ≤ Mη) ∧
            (∀ z ∈ closure Ω, ∀ t ∈ Set.Icc η T,
              HasDerivWithinAt (fun τ ↦ u τ z) (dt_u t z) (Set.Icc η T) t) ∧
            (∀ t ∈ Set.Icc η T, ∀ z ∈ closure Ω,
              dt_u t z = (1 / 2 : ℝ) * Δ (U t) z + ⟪b z, gradient (U t) z⟫_ℝ + F z (u t z)) ∧
            (∀ t ∈ Set.Icc η T, ∀ q ∈ frontier Ω,
              ⟪gradient (U t) q, inwardUnitNormal Ω q⟫_ℝ = 0) := by rfl

/-- Positivity `0 < T` of the time horizon from `IsClassicalNeumannParabolicSolution`. -/
theorem IsClassicalNeumannParabolicSolution.horizon_pos {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsClassicalNeumannParabolicSolution Ω b F u₀ T u) : 0 < T := by exact h.1

/-- Joint space-time continuity of `u` on `[0, T] × closure Ω` from
`IsClassicalNeumannParabolicSolution`. -/
theorem IsClassicalNeumannParabolicSolution.continuousOn {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsClassicalNeumannParabolicSolution Ω b F u₀ T u) :
    ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ closure Ω) := by exact h.2.1

/-- Uniform boundedness of `u` on `[0, T] × closure Ω` from
`IsClassicalNeumannParabolicSolution`. -/
theorem IsClassicalNeumannParabolicSolution.bdd {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsClassicalNeumannParabolicSolution Ω b F u₀ T u) :
    ∃ Mu : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ z ∈ closure Ω, |u t z| ≤ Mu := by exact h.2.2.1

/-- Initial trace `u 0 z = u₀ z` on `closure Ω` from `IsClassicalNeumannParabolicSolution`. -/
theorem IsClassicalNeumannParabolicSolution.init {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsClassicalNeumannParabolicSolution Ω b F u₀ T u)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ closure Ω) : u 0 z = u₀ z := by exact h.2.2.2.1 z hz

/-- Positive-time slice $C^2_b(\mathbb{R}^d)$ extension witness on `[η, T]` (`0 < η ≤ T`) from
`IsClassicalNeumannParabolicSolution`. -/
theorem IsClassicalNeumannParabolicSolution.exists_slice_extension
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsClassicalNeumannParabolicSolution Ω b F u₀ T u) {η : ℝ} (hη : 0 < η) (hηT : η ≤ T) :
    ∃ (dt_u U : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (Mη : ℝ),
      (∀ t ∈ Set.Icc η T, ∀ z ∈ closure Ω, U t z = u t z) ∧
      (∀ t ∈ Set.Icc η T, ContDiff ℝ 2 (U t)) ∧
      (∀ t ∈ Set.Icc η T, ∀ x : EuclideanSpace ℝ (Fin d),
        |U t x| ≤ Mη ∧ ‖gradient (U t) x‖ ≤ Mη ∧ |Δ (U t) x| ≤ Mη) ∧
      ContinuousOn (Function.uncurry dt_u) (Set.Icc η T ×ˢ closure Ω) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradient (U p.1) p.2)
        (Set.Icc η T ×ˢ closure Ω) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Δ (U p.1) p.2)
        (Set.Icc η T ×ˢ closure Ω) ∧
      (∀ t ∈ Set.Icc η T, ∀ z ∈ closure Ω, |dt_u t z| ≤ Mη) ∧
      (∀ z ∈ closure Ω, ∀ t ∈ Set.Icc η T,
        HasDerivWithinAt (fun τ ↦ u τ z) (dt_u t z) (Set.Icc η T) t) ∧
      (∀ t ∈ Set.Icc η T, ∀ z ∈ closure Ω,
        dt_u t z = (1 / 2 : ℝ) * Δ (U t) z + ⟪b z, gradient (U t) z⟫_ℝ + F z (u t z)) ∧
      (∀ t ∈ Set.Icc η T, ∀ q ∈ frontier Ω,
        ⟪gradient (U t) q, inwardUnitNormal Ω q⟫_ℝ = 0) := by exact h.2.2.2.2 η hη hηT

/-- Pointwise congruence transfer for `IsClassicalNeumannParabolicSolution` on
`Set.Icc 0 T ×ˢ closure Ω`. -/
theorem IsClassicalNeumannParabolicSolution.of_eqOn {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsClassicalNeumannParabolicSolution Ω b F u₀ T u₁)
    (heq : ∀ t ∈ Set.Icc 0 T, ∀ z ∈ closure Ω, u₁ t z = u₂ t z) :
    IsClassicalNeumannParabolicSolution Ω b F u₀ T u₂ := by
  rcases h with ⟨hT, hcont, ⟨Mu, hMu⟩, hinit, hslice⟩
  have heq_on : Set.EqOn (Function.uncurry u₂) (Function.uncurry u₁)
      (Set.Icc 0 T ×ˢ closure Ω) := fun ⟨t, z⟩ ⟨ht, hz⟩ ↦ (heq t ht z hz).symm
  refine ⟨hT, hcont.congr heq_on, ⟨Mu, fun t ht z hz ↦ heq t ht z hz ▸ hMu t ht z hz⟩,
    fun z hz ↦ (heq 0 ⟨le_rfl, hT.le⟩ z hz).symm.trans (hinit z hz), fun η hη hηT ↦ ?_⟩
  obtain ⟨dt_u, U, Mη, hU_eq, hU_cd, hU_bdd, hdt_c, hgr_c, hlap_c, hdt_bdd, hdt_der, hpde, hbc⟩ :=
    hslice η hη hηT
  have hsub : Set.Icc η T ⊆ Set.Icc 0 T := Set.Icc_subset_Icc hη.le le_rfl
  refine ⟨dt_u, U, Mη, fun t ht z hz ↦ (hU_eq t ht z hz).trans (heq t (hsub ht) z hz),
    hU_cd, hU_bdd, hdt_c, hgr_c, hlap_c, hdt_bdd,
    fun z hz t ht ↦ (hdt_der z hz t ht).congr
      (fun τ hτ ↦ (heq τ (hsub hτ) z hz).symm) (heq t (hsub ht) z hz).symm,
    fun t ht z hz ↦ heq t (hsub ht) z hz ▸ hpde t ht z hz, hbc⟩

/-- Invariance of `IsClassicalNeumannParabolicSolution` under equality on
`Set.Icc 0 T ×ˢ closure Ω`: `IsClassicalNeumannParabolicSolution` depends only on the values of `u`
on `[0, T] × closure Ω`. -/
theorem IsClassicalNeumannParabolicSolution.congr_on {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (heq : Set.EqOn (Function.uncurry u₁) (Function.uncurry u₂) (Set.Icc 0 T ×ˢ closure Ω)) :
    IsClassicalNeumannParabolicSolution Ω b F u₀ T u₁ ↔
      IsClassicalNeumannParabolicSolution Ω b F u₀ T u₂ := by
  exact ⟨fun h ↦ h.of_eqOn fun t ht z hz ↦ @heq (t, z) ⟨ht, hz⟩,
    fun h ↦ h.of_eqOn fun t ht z hz ↦ (@heq (t, z) ⟨ht, hz⟩).symm⟩

/-- **Intrinsic interior PDE projection**: when `Ω` is open, at every `(t, z) ∈ (0, T] × Ω`, any
`IsClassicalNeumannParabolicSolution` is spatially $C^2$ in a neighborhood of `z` and satisfies
`∂_t u = (1/2) Δ u + ⟪b z, ∇u⟫ + F z u` within `(0, T]` directly in terms of `u` (without
mentioning any extension `U`). -/
theorem IsClassicalNeumannParabolicSolution.interior_pde {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsClassicalNeumannParabolicSolution Ω b F u₀ T u)
    (hΩ : IsOpen Ω) {t : ℝ} (ht : t ∈ Set.Ioc 0 T) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Ω) :
    ContDiffAt ℝ 2 (u t) z ∧
      HasDerivWithinAt (fun τ ↦ u τ z)
        ((1 / 2 : ℝ) * Δ (u t) z + ⟪b z, gradient (u t) z⟫_ℝ + F z (u t z))
        (Set.Ioc 0 T) t := by
  let η : ℝ := t / 2
  have hη_pos : 0 < η := half_pos ht.1
  have hη_lt : η < t := half_lt_self ht.1
  have hη_le : η ≤ T := hη_lt.le.trans ht.2
  have ht_Icc : t ∈ Set.Icc η T := ⟨hη_lt.le, ht.2⟩
  have hz_cl : z ∈ closure Ω := subset_closure hz
  obtain ⟨dt_u, U, _, hU_eq, hU_cd, _, _, _, _, _, hdt_der, hpde, _⟩ :=
    h.exists_slice_extension hη_pos hη_le
  have hev : U t =ᶠ[𝓝 z] u t := by
    filter_upwards [hΩ.mem_nhds hz] with w hw
    exact hU_eq t ht_Icc w (subset_closure hw)
  have hcd_u : ContDiffAt ℝ 2 (u t) z :=
    (hU_cd t ht_Icc).contDiffAt.congr_of_eventuallyEq hev.symm
  have hgrad_eq : gradient (U t) z = gradient (u t) z := gradient_eq_of_eventuallyEq hev
  have hlap_eq : Δ (U t) z = Δ (u t) z := (InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds
  have hnhds : Set.Icc η T ∈ 𝓝[Set.Ioc 0 T] t := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hη_lt)] with τ hτ₁ hτ₂
    exact ⟨hτ₂.le, hτ₁.2⟩
  have hder_Ioc : HasDerivWithinAt (fun τ ↦ u τ z) (dt_u t z) (Set.Ioc 0 T) t :=
    (hdt_der z hz_cl t ht_Icc).mono_of_mem_nhdsWithin hnhds
  rw [hpde t ht_Icc z hz_cl, hgrad_eq, hlap_eq] at hder_Ioc
  exact ⟨hcd_u, hder_Ioc⟩

/-- Two-sided interior time-derivative corollary on `(0, T) × Ω` when `Ω` is open. -/
theorem IsClassicalNeumannParabolicSolution.interior_pde_hasDerivAt
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsClassicalNeumannParabolicSolution Ω b F u₀ T u)
    (hΩ : IsOpen Ω) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ Ω) :
    HasDerivAt (fun τ ↦ u τ z)
      ((1 / 2 : ℝ) * Δ (u t) z + ⟪b z, gradient (u t) z⟫_ℝ + F z (u t z)) t := by
  exact (h.interior_pde hΩ ⟨ht.1, ht.2.le⟩ hz).2.hasDerivAt
    (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Ioc_self)

/-- **Global smooth sufficient criterion**: if `u` is already defined on `[0, T] × ℝ^d` with
bounded spatial $C^2_b(\mathbb{R}^d)$ slices, continuous space-time derivatives on
`[0, T] × closure Ω`, and homogeneous Neumann boundary trace on `[0, T] × frontier Ω`, then `u`
satisfies `IsClassicalNeumannParabolicSolution` with `U = u` on every slice `[η, T]`. -/
theorem isClassicalNeumannParabolicSolution_of_global
    {u dt_u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hT : 0 < T) (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ closure Ω))
    (hu_init : ∀ z ∈ closure Ω, u 0 z = u₀ z) (hu_c2 : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (u t))
    (hM : ∃ M : ℝ,
      (∀ t ∈ Set.Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
        |u t x| ≤ M ∧ ‖gradient (u t) x‖ ≤ M ∧ |Δ (u t) x| ≤ M) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ z ∈ closure Ω, |dt_u t z| ≤ M))
    (hdt_cont : ContinuousOn (Function.uncurry dt_u) (Set.Icc 0 T ×ˢ closure Ω))
    (hgrad_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradient (u p.1) p.2)
      (Set.Icc 0 T ×ˢ closure Ω))
    (hlap_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Δ (u p.1) p.2)
      (Set.Icc 0 T ×ˢ closure Ω))
    (hderiv : ∀ z ∈ closure Ω, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun τ ↦ u τ z) (dt_u t z) (Set.Icc 0 T) t)
    (hpde : ∀ t ∈ Set.Icc 0 T, ∀ z ∈ closure Ω,
      dt_u t z = (1 / 2 : ℝ) * Δ (u t) z + ⟪b z, gradient (u t) z⟫_ℝ + F z (u t z))
    (hbc : ∀ t ∈ Set.Icc 0 T, ∀ q ∈ frontier Ω,
      ⟪gradient (u t) q, inwardUnitNormal Ω q⟫_ℝ = 0) :
    IsClassicalNeumannParabolicSolution Ω b F u₀ T u := by
  obtain ⟨M, hMu_bdd, hMdt_bdd⟩ := hM
  refine ⟨hT, hu_cont, ⟨M, fun t ht z _ ↦ (hMu_bdd t ht z).1⟩, hu_init, fun η hη _ ↦ ?_⟩
  have hsub : Set.Icc η T ⊆ Set.Icc 0 T := Set.Icc_subset_Icc hη.le le_rfl
  have hprod : Set.Icc η T ×ˢ closure Ω ⊆ Set.Icc 0 T ×ˢ closure Ω :=
    Set.prod_mono hsub Subset.rfl
  exact ⟨dt_u, u, M, fun _ _ _ _ ↦ rfl, fun t ht ↦ hu_c2 t (hsub ht),
    fun t ht x ↦ hMu_bdd t (hsub ht) x, hdt_cont.mono hprod, hgrad_cont.mono hprod,
    hlap_cont.mono hprod, fun t ht z hz ↦ hMdt_bdd t (hsub ht) z hz,
    fun z hz t ht ↦ (hderiv z hz t (hsub ht)).mono hsub,
    fun t ht z hz ↦ hpde t (hsub ht) z hz, fun t ht q hq ↦ hbc t (hsub ht) q hq⟩

end Projections

end ClassicalSolutionAPI

/-! ### 2. Base-Case (under standard Lean axioms) Witnesses & Superlinear Blow-Up Sharpness
  Counterexample -/

section WitnessesAndSharpness

/-- **Positive Witness 1 (spatially homogeneous linear ODE mode)**: for any domain
`Ω ⊆ EuclideanSpace ℝ (Fin d)`, any drift `b`, any constants `c₀, a ∈ ℝ`, and any `T > 0`, the
spatially constant exponential mode `u(t, z) = c₀ * Real.exp (a * t)` solves
`∂_t u = (1/2) Δ u + ⟪b, ∇u⟫ + a * u` with initial value `c₀` and homogeneous Neumann trace. -/
theorem isClassicalNeumannParabolicSolution_const_linear {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c₀ a : ℝ) {T : ℝ} (hT : 0 < T) :
    IsClassicalNeumannParabolicSolution Ω b (fun _ r ↦ a * r) (fun _ ↦ c₀) T
      (fun t _ ↦ c₀ * Real.exp (a * t)) := by
  let u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t _ ↦ c₀ * Real.exp (a * t)
  let dt_u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t _ ↦ a * (c₀ * Real.exp (a * t))
  have hu_cont : Continuous (Function.uncurry u) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst))
  have hdt_cont : Continuous (Function.uncurry dt_u) :=
    continuous_const.mul hu_cont
  have hgrad_zero : ∀ t, gradient (u t) = 0 := fun t ↦ by
    ext x i; simp [u, gradient_fun_const]
  have hlap_zero : ∀ t, Δ (u t) = 0 := fun t ↦ by
    simp [u]
  let M : ℝ := (1 + |a|) * (|c₀| * Real.exp (|a| * T))
  have hM_nn : 0 ≤ M := by positivity
  have hexp_le : ∀ t ∈ Set.Icc 0 T, |c₀ * Real.exp (a * t)| ≤ |c₀| * Real.exp (|a| * T) := by
    intro t ht
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg c₀)
    calc a * t ≤ |a * t| := le_abs_self _
      _ = |a| * |t| := abs_mul a t
      _ = |a| * t := by rw [abs_of_nonneg ht.1]
      _ ≤ |a| * T := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg a)
  refine isClassicalNeumannParabolicSolution_of_global (dt_u := dt_u) hT
    hu_cont.continuousOn
    (fun _ _ ↦ by simp)
    (fun _ _ ↦ contDiff_const)
    ⟨M, fun t ht x ↦ ?_, fun t ht _ _ ↦ ?_⟩
    hdt_cont.continuousOn
    (by
      simpa [hgrad_zero] using
        (continuous_const :
          Continuous (fun _ : ℝ × EuclideanSpace ℝ (Fin d) ↦
            (0 : EuclideanSpace ℝ (Fin d)))).continuousOn)
    (by
      simpa [hlap_zero] using
        (continuous_const :
          Continuous (fun _ : ℝ × EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ))).continuousOn)
    (fun _ _ t _ ↦ ?_)
    (fun t _ _ _ ↦ ?_)
    (fun t _ q _ ↦ by rw [hgrad_zero]; simp)
  · refine ⟨?_, by rw [hgrad_zero]; simp [hM_nn], by rw [hlap_zero]; simp [hM_nn]⟩
    calc |u t x| ≤ 1 * (|c₀| * Real.exp (|a| * T)) := by simpa [u] using hexp_le t ht
      _ ≤ M := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg a]) (by positivity)
  · dsimp [dt_u]
    rw [abs_mul]
    calc |a| * |c₀ * Real.exp (a * t)|
        ≤ |a| * (|c₀| * Real.exp (|a| * T)) :=
          mul_le_mul_of_nonneg_left (hexp_le t ht) (abs_nonneg a)
      _ ≤ M := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hd : HasDerivAt (fun τ ↦ c₀ * Real.exp (a * τ)) (a * (c₀ * Real.exp (a * t))) t := by
      have h1 : HasDerivAt (fun τ ↦ a * τ) a t := by
        simpa using (hasDerivAt_id t).const_mul a
      exact (h1.exp.const_mul c₀).congr_deriv (by ring)
    exact hd.hasDerivWithinAt
  · simp [hgrad_zero, hlap_zero, u, dt_u]

private noncomputable def fin1Iso : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun s := EuclideanSpace.single 0 s
  map_add' a b := by ext i; fin_cases i; simp [EuclideanSpace.single]
  map_smul' r a := by ext i; fin_cases i; simp [EuclideanSpace.single]
  invFun x := x 0
  left_inv s := by simp
  right_inv x := by ext i; fin_cases i; simp [EuclideanSpace.single]
  norm_map' s := by simp [EuclideanSpace.single]

private lemma fin1Iso_apply (s : ℝ) : fin1Iso s = EuclideanSpace.single 0 s := rfl

private lemma hasDerivAt_comp_fin1Iso {H : EuclideanSpace ℝ (Fin 1) → ℝ} {s : ℝ}
    (hH : DifferentiableAt ℝ H (fin1Iso s)) :
    HasDerivAt (fun r ↦ H (fin1Iso r))
      ⟪gradient H (fin1Iso s), EuclideanSpace.single (0 : Fin 1) (1 : ℝ)⟫_ℝ s := by
  have hlin : HasDerivAt fin1Iso (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) s := by
    have hfd := fin1Iso.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := s)
    simpa [fin1Iso_apply] using hfd.hasDerivAt
  refine (hH.hasFDerivAt.comp_hasDerivAt s hlin).congr_deriv ?_
  rw [inner_gradient_left]

private lemma gradient_comp_proj0_fin1 {g : ℝ → ℝ} {g' : ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hg : HasDerivAt g g' (x 0)) :
    gradient (fun w : EuclideanSpace ℝ (Fin 1) ↦ g (w 0)) x =
      g' • EuclideanSpace.single 0 (1 : ℝ) := by
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hfd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ g (w 0)) (g' • p₀) x := by
    have hg_p₀ : HasDerivAt g g' (p₀ x) := hg
    have hcomp := hg_p₀.hasFDerivAt.comp x p₀.hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext v; simp [p₀, mul_comm]
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, hfd.fderiv, real_inner_smul_left, EuclideanSpace.inner_single_left]
  simp [p₀]

private lemma laplacian_comp_fin1Iso {H : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hH : ContDiff ℝ 2 H) (s : ℝ) :
    Δ H (fin1Iso s) = iteratedDeriv 2 (H ∘ fin1Iso) s := by
  let bE : OrthonormalBasis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    EuclideanSpace.basisFun (Fin 1) ℝ
  have hbE0 : bE 0 = fin1Iso 1 := by simp [bE, fin1Iso_apply]
  rw [← InnerProductSpace.laplacian_eq_iteratedDeriv_real,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis H bE,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (H ∘ fin1Iso)
      (OrthonormalBasis.singleton (Fin 1) ℝ)]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    OrthonormalBasis.singleton_apply, hbE0]
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := fin1Iso.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp := L.iteratedFDeriv_comp_right hH s (i := 2) le_rfl
  change iteratedFDeriv ℝ 2 H (fin1Iso s) ![fin1Iso 1, fin1Iso 1] =
    iteratedFDeriv ℝ 2 (H ∘ L) s ![1, 1]
  rw [hcomp]
  change iteratedFDeriv ℝ 2 H (fin1Iso s) ![fin1Iso 1, fin1Iso 1] =
    iteratedFDeriv ℝ 2 H (fin1Iso s) (fun j : Fin 2 ↦ fin1Iso (![(1 : ℝ), 1] j))
  congr 1; ext j; fin_cases j <;> rfl

private lemma closure_unitInterval_fin1 :
    closure {z : EuclideanSpace ℝ (Fin 1) | 0 < z 0 ∧ z 0 < 1} =
      {z : EuclideanSpace ℝ (Fin 1) | 0 ≤ z 0 ∧ z 0 ≤ 1} := by
  change closure (fin1Iso.symm.toHomeomorph ⁻¹' Set.Ioo (0 : ℝ) 1) =
    fin1Iso.symm.toHomeomorph ⁻¹' Set.Icc (0 : ℝ) 1
  rw [← fin1Iso.symm.toHomeomorph.preimage_closure, closure_Ioo zero_ne_one]

private lemma frontier_unitInterval_fin1_eq :
    frontier {z : EuclideanSpace ℝ (Fin 1) | 0 < z 0 ∧ z 0 < 1} =
      {z : EuclideanSpace ℝ (Fin 1) | z 0 = 0 ∨ z 0 = 1} := by
  change frontier (fin1Iso.symm.toHomeomorph ⁻¹' Set.Ioo (0 : ℝ) 1) =
    fin1Iso.symm.toHomeomorph ⁻¹' ({0, 1} : Set ℝ)
  rw [← fin1Iso.symm.toHomeomorph.preimage_frontier, frontier_Ioo zero_lt_one]

/-- **Positive Witness 2 (non-constant spatial Neumann eigenfunction)**: on the 1D open unit
interval `Ω = {z : EuclideanSpace ℝ (Fin 1) | 0 < z 0 ∧ z 0 < 1}` with `b = 0`, `F = 0`, and
`T > 0`, the heat eigenmode `u(t, z) = Real.exp (-(Real.pi ^ 2 / 2) * t) * Real.cos (Real.pi * z 0)`
satisfies `IsClassicalNeumannParabolicSolution`. -/
theorem isClassicalNeumannParabolicSolution_cos_slab_fin1 {T : ℝ} (hT : 0 < T) :
    IsClassicalNeumannParabolicSolution
      {z : EuclideanSpace ℝ (Fin 1) | 0 < z 0 ∧ z 0 < 1}
      0 (fun _ _ ↦ 0) (fun z ↦ Real.cos (Real.pi * z 0)) T
      (fun t z ↦ Real.exp (-(Real.pi ^ 2 / 2) * t) * Real.cos (Real.pi * z 0)) := by
  let lam : ℝ := Real.pi ^ 2 / 2
  let u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun t z ↦ Real.exp (-lam * t) * Real.cos (Real.pi * z 0)
  let dt_u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun t z ↦ -lam * Real.exp (-lam * t) * Real.cos (Real.pi * z 0)
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hlam_nn : 0 ≤ lam := by positivity
  have hexp_le1 : ∀ t ∈ Set.Icc 0 T, Real.exp (-lam * t) ≤ 1 := fun t ht ↦
    Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
  have hu_cont : Continuous (Function.uncurry u) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
      (Real.continuous_cos.comp (continuous_const.mul (p₀.continuous.comp continuous_snd)))
  have hdt_cont : Continuous (Function.uncurry dt_u) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_fst))).mul
      (Real.continuous_cos.comp (continuous_const.mul (p₀.continuous.comp continuous_snd)))
  have hgrad_eq : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      gradient (u t) x =
        (-Real.pi * Real.exp (-lam * t) * Real.sin (Real.pi * x 0)) •
          EuclideanSpace.single 0 (1 : ℝ) := by
    intro t x
    have hg : HasDerivAt (fun s : ℝ ↦ Real.exp (-lam * t) * Real.cos (Real.pi * s))
        (-Real.pi * Real.exp (-lam * t) * Real.sin (Real.pi * x 0)) (x 0) := by
      have h1 : HasDerivAt (fun s : ℝ ↦ Real.pi * s) Real.pi (x 0) := by
        simpa using (hasDerivAt_id (x 0)).const_mul Real.pi
      exact (h1.cos.const_mul (Real.exp (-lam * t))).congr_deriv (by ring)
    exact gradient_comp_proj0_fin1 hg
  have hu_c2 : ∀ t, ContDiff ℝ 2 (u t) :=
    fun _ ↦ contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul p₀.contDiff))
  have hlap_eq : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      Δ (u t) x = -Real.pi ^ 2 * Real.exp (-lam * t) * Real.cos (Real.pi * x 0) := by
    intro t x
    let g : ℝ → ℝ := fun s ↦ Real.exp (-lam * t) * Real.cos (Real.pi * s)
    have hx : x = fin1Iso (x 0) := (fin1Iso.right_inv x).symm
    rw [hx, laplacian_comp_fin1Iso (hu_c2 t) (x 0)]
    have hcomp_eq : u t ∘ fin1Iso = g := by ext s; simp [u, g, fin1Iso_apply, EuclideanSpace.single]
    rw [hcomp_eq, iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv g = fun s ↦ -Real.pi * Real.exp (-lam * t) * Real.sin (Real.pi * s) := by
      ext s
      have h1 : HasDerivAt (fun r : ℝ ↦ Real.pi * r) Real.pi s := by
        simpa using (hasDerivAt_id s).const_mul Real.pi
      exact ((h1.cos.const_mul (Real.exp (-lam * t))).congr_deriv (by ring)).deriv
    have hd2 : HasDerivAt (fun s : ℝ ↦ -Real.pi * Real.exp (-lam * t) * Real.sin (Real.pi * s))
        (-Real.pi ^ 2 * Real.exp (-lam * t) * Real.cos (Real.pi * x 0)) (x 0) := by
      have h1 : HasDerivAt (fun r : ℝ ↦ Real.pi * r) Real.pi (x 0) := by
        simpa using (hasDerivAt_id (x 0)).const_mul Real.pi
      exact ((h1.sin.const_mul (-Real.pi * Real.exp (-lam * t))).congr_deriv (by ring))
    rw [hd1, hd2.deriv, fin1Iso_apply]; simp [EuclideanSpace.single]
  let M : ℝ := 1 + Real.pi + Real.pi ^ 2
  refine isClassicalNeumannParabolicSolution_of_global (dt_u := dt_u) hT
    hu_cont.continuousOn
    (fun _ _ ↦ by simp)
    (fun t _ ↦ contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul p₀.contDiff)))
    ⟨M, fun t ht x ↦ ?_, fun t ht z _ ↦ ?_⟩
    hdt_cont.continuousOn
    (by
      have hc : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ gradient (u p.1) p.2) := by
        simp_rw [hgrad_eq]
        exact (((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_fst))).mul
          (Real.continuous_sin.comp (continuous_const.mul
            (p₀.continuous.comp continuous_snd)))).smul continuous_const)
      exact hc.continuousOn)
    (by
      have hc : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ Δ (u p.1) p.2) := by
        simp_rw [hlap_eq]
        exact ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_fst))).mul
          (Real.continuous_cos.comp (continuous_const.mul (p₀.continuous.comp continuous_snd))))
      exact hc.continuousOn)
    (fun z _ t _ ↦ ?_)
    (fun t _ z _ ↦ ?_)
    (fun t _ q hq ↦ ?_)
  · have hexp := hexp_le1 t ht
    have hexp_pos := (Real.exp_pos (-lam * t)).le
    have hpi_nn := Real.pi_pos.le
    refine ⟨?_, ?_, ?_⟩
    · dsimp [u, M]
      rw [abs_mul, abs_of_nonneg hexp_pos]
      have h1 : Real.exp (-lam * t) * |Real.cos (Real.pi * x 0)| ≤ 1 * 1 :=
        mul_le_mul hexp (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
      nlinarith [sq_nonneg Real.pi]
    · rw [hgrad_eq, norm_smul, show ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 by simp,
        mul_one, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg hpi_nn,
        abs_of_nonneg hexp_pos]
      have h1 : Real.pi * Real.exp (-lam * t) * |Real.sin (Real.pi * x 0)| ≤ Real.pi * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp hpi_nn) (Real.abs_sin_le_one _)
          (abs_nonneg _) (by positivity)
      dsimp [M]; nlinarith [sq_nonneg Real.pi]
    · rw [hlap_eq, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg Real.pi),
        abs_of_nonneg hexp_pos]
      have h1 : Real.pi ^ 2 * Real.exp (-lam * t) * |Real.cos (Real.pi * x 0)| ≤
          Real.pi ^ 2 * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexp (sq_nonneg Real.pi)) (Real.abs_cos_le_one _)
          (abs_nonneg _) (by positivity)
      dsimp [M]; linarith
  · dsimp [dt_u, M, lam]
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ Real.pi ^ 2 / 2),
      abs_of_nonneg (Real.exp_pos _).le]
    have h1 : Real.pi ^ 2 / 2 * Real.exp (-(Real.pi ^ 2 / 2) * t) *
        |Real.cos (Real.pi * z 0)| ≤ Real.pi ^ 2 / 2 * 1 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hexp_le1 t ht) (by positivity))
        (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
    nlinarith [Real.pi_pos, sq_nonneg Real.pi]
  · have h1 : HasDerivAt (fun τ ↦ -lam * τ) (-lam) t := by
      simpa using (hasDerivAt_id t).const_mul (-lam)
    have hd : HasDerivAt (fun τ ↦ Real.exp (-lam * τ) * Real.cos (Real.pi * z 0))
        (dt_u t z) t :=
      (h1.exp.mul_const (Real.cos (Real.pi * z 0))).congr_deriv (by dsimp [dt_u]; ring)
    exact hd.hasDerivWithinAt
  · rw [hlap_eq]; simp only [Pi.zero_apply, inner_zero_left, add_zero]
    dsimp [dt_u, lam]; ring
  · rw [frontier_unitInterval_fin1_eq, mem_ofPred_eq] at hq
    rw [hgrad_eq]
    rcases hq with hq0 | hq1
    · simp [hq0]
    · simp [hq1, Real.sin_pi]

private lemma continuousOn_intervalIntegral_Icc01 {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (Function.uncurry g) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) :
    ContinuousOn (fun t ↦ ∫ x in (0 : ℝ)..1, g t x) (Set.Icc 0 1) := by
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg
  rw [Metric.uniformContinuousOn_iff_le] at huc
  have hint : ∀ t ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable (g t) volume 0 1 := fun t ht ↦ by
    have hc : ContinuousOn (g t) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      exact hg.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht, hx⟩
    exact hc.intervalIntegrable
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hdist⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun t ht htd ↦ ?_⟩
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hint t ht) (hint t₀ ht₀), ← Real.norm_eq_abs]
  have hle : ‖∫ x in (0 : ℝ)..1, (g t x - g t₀ x)‖ ≤ (ε / 2) * |1 - (0 : ℝ)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hx' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    have hd : dist (t, x) (t₀, x) ≤ δ := by
      simpa [Prod.dist_eq] using htd.le
    simpa [Real.dist_eq] using hdist (t, x) ⟨ht, hx'⟩ (t₀, x) ⟨ht₀, hx'⟩ hd
  linarith [show |(1 : ℝ) - 0| = 1 by norm_num]

private lemma sq_integral_le_integral_sq_Icc01 {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 1)) :
    (∫ x in (0 : ℝ)..1, w x) ^ 2 ≤ ∫ x in (0 : ℝ)..1, (w x) ^ 2 := by
  let m : ℝ := ∫ x in (0 : ℝ)..1, w x
  have hw_u : ContinuousOn w (Set.uIcc 0 1) := by rwa [Set.uIcc_of_le zero_le_one]
  have hint_w : IntervalIntegrable w volume 0 1 := hw_u.intervalIntegrable
  have hint_sq : IntervalIntegrable (fun x ↦ (w x) ^ 2) volume 0 1 :=
    (hw_u.pow 2).intervalIntegrable
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, (w x - m) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg _
  have hexp : (∫ x in (0 : ℝ)..1, (w x - m) ^ 2) =
      (∫ x in (0 : ℝ)..1, (w x) ^ 2) - m ^ 2 := by
    have hcongr : (fun x ↦ (w x - m) ^ 2) =
        fun x ↦ ((w x) ^ 2 - 2 * m * w x) + m ^ 2 := by ext x; ring
    rw [hcongr,
      intervalIntegral.integral_add (hint_sq.sub (hint_w.const_mul (2 * m)))
        intervalIntegrable_const,
      intervalIntegral.integral_sub hint_sq (hint_w.const_mul (2 * m)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, one_mul, m]
    ring
  linarith

/-- **Superlinear Blow-Up Sharpness Counterexample**: on the smooth bounded 1D interval
`Ω = {z : EuclideanSpace ℝ (Fin 1) | 0 < z 0 ∧ z 0 < 1}` with `b = 0`, locally Lipschitz reaction
`F(z, r) = r ^ 2` (violating only the linear growth hypothesis `|F x r| ≤ MF * (1 + |r|)`),
constant initial datum `u₀ = 2`, and horizon `T = 1`, no classical homogeneous Neumann solution
exists on `[0, 1] × closure Ω`. -/
theorem not_exists_isClassicalNeumannParabolicSolution_quadratic_blowup :
    ¬ ∃ u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ,
      IsClassicalNeumannParabolicSolution
        {z : EuclideanSpace ℝ (Fin 1) | 0 < z 0 ∧ z 0 < 1}
        0 (fun _ r ↦ r ^ 2) (fun _ ↦ 2) 1 u := by
  rintro ⟨u, hu⟩
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {z | 0 < z 0 ∧ z 0 < 1}
  have hι_cl : ∀ x ∈ Set.Icc (0 : ℝ) 1, fin1Iso x ∈ closure Ω := fun x hx ↦ by
    rw [closure_unitInterval_fin1, mem_ofPred_eq, fin1Iso_apply]
    simpa [EuclideanSpace.single] using hx
  have h0_fr : fin1Iso 0 ∈ frontier Ω := by
    rw [frontier_unitInterval_fin1_eq, mem_ofPred_eq, fin1Iso_apply]
    exact Or.inl (by simp [EuclideanSpace.single])
  have h1_fr : fin1Iso 1 ∈ frontier Ω := by
    rw [frontier_unitInterval_fin1_eq, mem_ofPred_eq, fin1Iso_apply]
    exact Or.inr (by simp [EuclideanSpace.single])
  let g : ℝ → ℝ → ℝ := fun t x ↦ u t (fin1Iso x)
  have hg_cont : ContinuousOn (Function.uncurry g) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    hu.continuousOn.comp
      (continuous_fst.prodMk (fin1Iso.continuous.comp continuous_snd)).continuousOn
      fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ ⟨ht, hι_cl x hx⟩
  let m : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..1, g t x
  have hm_cont : ContinuousOn m (Set.Icc 0 1) := continuousOn_intervalIntegral_Icc01 hg_cont
  have hm0 : m 0 = 2 := by
    have heq : Set.EqOn (g 0) (fun _ ↦ (2 : ℝ)) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      intro x hx; exact hu.init (hι_cl x hx)
    dsimp only [m]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const]
    norm_num
  -- By continuity of `m` at `0` within `[0, 1]`, choose `η ∈ (0, 1 / 4)` with `m η ≥ 3 / 2`.
  have hcont0 : ContinuousWithinAt m (Set.Icc 0 1) 0 := hm_cont 0 ⟨le_rfl, zero_le_one⟩
  rw [Metric.continuousWithinAt_iff] at hcont0
  obtain ⟨δ, hδ, hδ_close⟩ := hcont0 (1 / 2) (by norm_num)
  let η : ℝ := min (1 / 5) (δ / 2)
  have hη_pos : 0 < η := by positivity
  have hη_lt_q : η < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hη_lt1 : η < 1 := hη_lt_q.trans (by norm_num)
  have hη_Icc : η ∈ Set.Icc (0 : ℝ) 1 := ⟨hη_pos.le, hη_lt1.le⟩
  have hmη_ge : (3 / 2 : ℝ) ≤ m η := by
    have hd : dist η 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    have hcl := hδ_close hη_Icc hd
    rw [Real.dist_eq, hm0, abs_lt] at hcl
    linarith
  obtain ⟨dt_u, U, Mη, _, hU_cd, _, hdt_c, _, _, hdt_bdd, hdt_der, hpde, hbc⟩ :=
    hu.exists_slice_extension hη_pos hη_lt1.le
  -- On `(η, 1)`, differentiate `m` under the integral sign and apply integration by parts + Jensen.
  have hm_deriv : ∀ t₀ ∈ Set.Ioo η 1,
      HasDerivAt m (∫ x in (0 : ℝ)..1, dt_u t₀ (fin1Iso x)) t₀ := by
    intro t₀ ht₀
    have ht₀_Icc01 : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨(hη_pos.trans ht₀.1).le, ht₀.2.le⟩
    have ht₀_Iccη : t₀ ∈ Set.Icc η 1 := ⟨ht₀.1.le, ht₀.2.le⟩
    have hs : Set.Ioo η 1 ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht₀
    have hg_int : ∀ t ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable (g t) volume 0 1 := fun t ht ↦ by
      have hc : ContinuousOn (g t) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact hg_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht, hx⟩
      exact hc.intervalIntegrable
    have hdt_int : IntervalIntegrable (fun x ↦ dt_u t₀ (fin1Iso x)) volume 0 1 := by
      have hc : ContinuousOn (fun x ↦ dt_u t₀ (fin1Iso x)) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        exact hdt_c.comp (continuousOn_const.prodMk fin1Iso.continuous.continuousOn)
          fun x hx ↦ ⟨ht₀_Iccη, hι_cl x hx⟩
      exact hc.intervalIntegrable
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := g) (F' := fun t x ↦ dt_u t (fin1Iso x)) (bound := fun _ ↦ Mη)
      hs
      (by
        filter_upwards [hs] with t ht
        rw [Set.uIoc_of_le (zero_le_one' ℝ)]
        exact (hg_int t ⟨(hη_pos.trans ht.1).le, ht.2.le⟩).1.aestronglyMeasurable)
      (hg_int t₀ ht₀_Icc01)
      (by rw [Set.uIoc_of_le (zero_le_one' ℝ)]; exact hdt_int.1.aestronglyMeasurable)
      (.of_forall fun x hx t ht ↦ by
        rw [Set.uIoc_of_le (zero_le_one' ℝ)] at hx
        rw [Real.norm_eq_abs]
        exact hdt_bdd t ⟨ht.1.le, ht.2.le⟩ (fin1Iso x) (hι_cl x ⟨hx.1.le, hx.2⟩))
      intervalIntegrable_const
      (.of_forall fun x hx t ht ↦ by
        rw [Set.uIoc_of_le (zero_le_one' ℝ)] at hx
        exact (hdt_der (fin1Iso x) (hι_cl x ⟨hx.1.le, hx.2⟩) t ⟨ht.1.le, ht.2.le⟩).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2))).2
  have hm'_ge_sq : ∀ t₀ ∈ Set.Ioo η 1, (m t₀) ^ 2 ≤ deriv m t₀ := by
    intro t₀ ht₀
    have ht₀_Icc : t₀ ∈ Set.Icc η 1 := ⟨ht₀.1.le, ht₀.2.le⟩
    rw [(hm_deriv t₀ ht₀).deriv]
    let w : ℝ → ℝ := U t₀ ∘ fin1Iso
    have hw_cd : ContDiff ℝ (1 + 1 : ℕ) w := (hU_cd t₀ ht₀_Icc).comp fin1Iso.contDiff
    have hw_c1 : ContDiff ℝ 1 (deriv w) := (contDiff_succ_iff_deriv.mp hw_cd).2.2
    have hw_diff : ∀ s, DifferentiableAt ℝ (U t₀) (fin1Iso s) :=
      fun s ↦ (hU_cd t₀ ht₀_Icc).differentiable (by norm_num) (fin1Iso s)
    have hderiv_w : ∀ s, deriv w s =
        ⟪gradient (U t₀) (fin1Iso s), EuclideanSpace.single 0 1⟫_ℝ :=
      fun s ↦ (hasDerivAt_comp_fin1Iso (hw_diff s)).deriv
    have hw'0 : deriv w 0 = 0 := by
      rw [hderiv_w 0]
      have hn0 := inwardUnitNormal_slab_of_eq_left (0 : Fin 1) zero_lt_one (z := fin1Iso 0)
        (by simp [fin1Iso_apply, EuclideanSpace.single])
      have hbc0 := hbc t₀ ht₀_Icc (fin1Iso 0) h0_fr
      rwa [hn0] at hbc0
    have hw'1 : deriv w 1 = 0 := by
      rw [hderiv_w 1]
      have hn1 := inwardUnitNormal_slab_of_eq_right (0 : Fin 1) zero_lt_one (z := fin1Iso 1)
        (by simp [fin1Iso_apply, EuclideanSpace.single])
      have hbc1 := hbc t₀ ht₀_Icc (fin1Iso 1) h1_fr
      rw [hn1, inner_neg_right, neg_eq_zero] at hbc1
      exact hbc1
    have hlap_eq_w : (fun x ↦ Δ (U t₀) (fin1Iso x)) = deriv (deriv w) := by
      ext x; rw [laplacian_comp_fin1Iso (hU_cd t₀ ht₀_Icc), iteratedDeriv_succ, iteratedDeriv_one]
    have hlap_int : ∫ x in (0 : ℝ)..1, Δ (U t₀) (fin1Iso x) = 0 := by
      rw [hlap_eq_w, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ (hw_c1.differentiable one_ne_zero x).hasDerivAt)
        ((hw_c1.continuous_deriv le_rfl).intervalIntegrable 0 1), hw'1, hw'0, sub_self]
    have hpde_eq : Set.EqOn (fun x ↦ dt_u t₀ (fin1Iso x))
        (fun x ↦ (1 / 2 : ℝ) * Δ (U t₀) (fin1Iso x) + (g t₀ x) ^ 2) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      intro x hx
      have hp := hpde t₀ ht₀_Icc (fin1Iso x) (hι_cl x hx)
      simpa [g] using hp
    have hlap_ii : IntervalIntegrable (fun x ↦ Δ (U t₀) (fin1Iso x)) volume 0 1 := by
      rw [hlap_eq_w]; exact (hw_c1.continuous_deriv le_rfl).intervalIntegrable 0 1
    have hg_cont_t₀ : ContinuousOn (g t₀) (Set.Icc 0 1) :=
      hg_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun x hx ↦ ⟨⟨(hη_pos.trans ht₀.1).le, ht₀.2.le⟩, hx⟩
    have hg2_ii : IntervalIntegrable (fun x ↦ (g t₀ x) ^ 2) volume 0 1 := by
      have hc : ContinuousOn (fun x ↦ (g t₀ x) ^ 2) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]; exact hg_cont_t₀.pow 2
      exact hc.intervalIntegrable
    rw [intervalIntegral.integral_congr hpde_eq,
      intervalIntegral.integral_add (hlap_ii.const_mul (1 / 2)) hg2_ii,
      intervalIntegral.integral_const_mul, hlap_int, mul_zero, zero_add]
    exact sq_integral_le_integral_sq_Icc01 hg_cont_t₀
  have hm_cont_η : ContinuousOn m (Set.Icc η 1) :=
    hm_cont.mono (Set.Icc_subset_Icc hη_pos.le le_rfl)
  have hm_diff_int : DifferentiableOn ℝ m (interior (Set.Icc η 1)) := by
    rw [interior_Icc]
    exact fun t ht ↦ (hm_deriv t ht).differentiableAt.differentiableWithinAt
  have hm_mono : MonotoneOn m (Set.Icc η 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc η 1) hm_cont_η hm_diff_int fun t ht ↦ by
      rw [interior_Icc] at ht
      exact (sq_nonneg (m t)).trans (hm'_ge_sq t ht)
  have hm_ge : ∀ t ∈ Set.Icc η 1, (3 / 2 : ℝ) ≤ m t := fun t ht ↦
    hmη_ge.trans (hm_mono ⟨le_rfl, hη_lt1.le⟩ ht ht.1)
  have hm_pos : ∀ t ∈ Set.Icc η 1, 0 < m t := fun t ht ↦ by linarith [hm_ge t ht]
  let q : ℝ → ℝ := fun t ↦ -(m t)⁻¹
  have hq_cont : ContinuousOn q (Set.Icc η 1) :=
    (hm_cont_η.inv₀ fun t ht ↦ (hm_pos t ht).ne').neg
  have hq_deriv : ∀ t ∈ Set.Ioo η 1,
      HasDerivAt q (deriv m t / (m t) ^ 2) t := by
    intro t ht
    have hm_at : HasDerivAt m (deriv m t) t := (hm_deriv t ht).differentiableAt.hasDerivAt
    have hne : m t ≠ 0 := (hm_pos t ⟨ht.1.le, ht.2.le⟩).ne'
    exact (hm_at.inv hne).neg.congr_deriv (by ring)
  have hq_diff_int : DifferentiableOn ℝ q (interior (Set.Icc η 1)) := by
    rw [interior_Icc]
    exact fun t ht ↦ (hq_deriv t ht).differentiableAt.differentiableWithinAt
  have hq_ge_one : ∀ t ∈ interior (Set.Icc η 1), (1 : ℝ) ≤ deriv q t := by
    rw [interior_Icc]
    intro t ht
    rw [(hq_deriv t ht).deriv]
    have hpos_sq : 0 < (m t) ^ 2 := sq_pos_of_pos (hm_pos t ⟨ht.1.le, ht.2.le⟩)
    rw [le_div_iff₀ hpos_sq, one_mul]
    exact hm'_ge_sq t ht
  have hstep := (convex_Icc η 1).mul_sub_le_image_sub_of_le_deriv hq_cont hq_diff_int hq_ge_one
    η ⟨le_rfl, hη_lt1.le⟩ 1 ⟨hη_lt1.le, le_rfl⟩ hη_lt1.le
  dsimp [q] at hstep
  have hinv_η : (m η)⁻¹ ≤ 2 / 3 := by
    rw [inv_le_comm₀ (hm_pos η ⟨le_rfl, hη_lt1.le⟩) (by norm_num)]
    linarith
  have hinv_1 : 0 < (m 1)⁻¹ := inv_pos.mpr (hm_pos 1 ⟨hη_lt1.le, le_rfl⟩)
  linarith

end WitnessesAndSharpness

/-! ### 3. Canonical Friedman / Ladyženskaja–Solonnikov–Ural'ceva Existence Theorem -/

section ExistenceTheorem

/-- **Friedman / Ladyženskaja–Solonnikov–Ural'ceva Semilinear Parabolic Homogeneous Neumann
Existence Theorem**: let `Ω ⊆ EuclideanSpace ℝ (Fin d)` be an open domain with uniformly
$C^{3,\alpha}$ defining-function boundary (`0 < α < 1`, `r₀ > 0`, `M > 0`), let `T > 0`, let
`b : ℝ^d → ℝ^d` be bounded and uniformly $\alpha$-Hölder on `closure Ω`, let `F : ℝ^d → ℝ → ℝ`
have at most linear growth in `r` uniformly on `closure Ω` and be uniformly $\alpha$-Hölder in `x`
and locally Lipschitz in `r` on `closure Ω × [-R, R]` for every `R > 0`, and let `u₀ : ℝ^d → ℝ` be
bounded and continuous on `closure Ω`. Then there exists a classical bounded solution
`u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ` satisfying
`IsClassicalNeumannParabolicSolution Ω b F u₀ T u`.

References:
* A. Friedman, *Partial Differential Equations of Parabolic Type*, Prentice-Hall, 1964, Ch. 5
  (§3–§4, Theorem 2) and Ch. 7 (§4, Theorem 4).
* O. A. Ladyženskaja, V. A. Solonnikov, and N. N. Ural'ceva, *Linear and Quasilinear Equations of
  Parabolic Type*, Transl. Math. Monogr. **23**, Amer. Math. Soc., 1968, Ch. IV (Theorem 5.3) and
  Ch. V (§7, Theorem 7.4). -/
theorem exists_classicalSemilinearNeumannSolution {d : ℕ} {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 3 α r₀ M Ω) (hα : 0 < α ∧ α < 1)
    {T : ℝ} (hT : 0 < T)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∃ Mb : ℝ, (∀ x ∈ closure Ω, ‖b x‖ ≤ Mb) ∧
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖b x - b y‖ ≤ Mb * ‖x - y‖ ^ α))
    {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hF_lin : ∃ MF : ℝ, 0 ≤ MF ∧ ∀ x ∈ closure Ω, ∀ r : ℝ, |F x r| ≤ MF * (1 + |r|))
    (hF_reg : ∀ R : ℝ, 0 < R → ∃ KR : ℝ, 0 ≤ KR ∧
      ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
        ∀ r₁ ∈ Set.Icc (-R) R, ∀ r₂ ∈ Set.Icc (-R) R,
          |F x r₁ - F y r₂| ≤ KR * (‖x - y‖ ^ α + |r₁ - r₂|))
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀_cont : ContinuousOn u₀ (closure Ω))
    (hu₀_bdd : ∃ M₀ : ℝ, ∀ x ∈ closure Ω, |u₀ x| ≤ M₀) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      IsClassicalNeumannParabolicSolution Ω b F u₀ T u := by
  obtain ⟨u, hu⟩ :=
    exists_classicalSemilinearNeumannSolution_proof hΩ hα hT hb hF_lin hF_reg hu₀_cont hu₀_bdd
  exact ⟨u, isClassicalNeumannParabolicSolution_iff.mpr hu⟩

end ExistenceTheorem

/-! ### 4. Specializations -/

section ExistenceCorollaries

/-- **Drift-free reaction-diffusion homogeneous Neumann existence (`b = 0`)**: under the domain,
linear-growth, local Hölder–Lipschitz, and bounded continuous initial-data hypotheses of
`exists_classicalSemilinearNeumannSolution`, the drift-free semilinear heat equation
`∂_t u = (1/2) Δ u + F(z, u)` with homogeneous Neumann boundary trace admits a classical bounded
solution on `[0, T] × closure Ω`. -/
theorem exists_classicalSemilinearNeumannSolution_zero_drift {d : ℕ} {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : HasCkHolderDefiningBoundary 3 α r₀ M Ω) (hα : 0 < α ∧ α < 1)
    {T : ℝ} (hT : 0 < T)
    {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hF_lin : ∃ MF : ℝ, 0 ≤ MF ∧ ∀ x ∈ closure Ω, ∀ r : ℝ, |F x r| ≤ MF * (1 + |r|))
    (hF_reg : ∀ R : ℝ, 0 < R → ∃ KR : ℝ, 0 ≤ KR ∧
      ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
        ∀ r₁ ∈ Set.Icc (-R) R, ∀ r₂ ∈ Set.Icc (-R) R,
          |F x r₁ - F y r₂| ≤ KR * (‖x - y‖ ^ α + |r₁ - r₂|))
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀_cont : ContinuousOn u₀ (closure Ω))
    (hu₀_bdd : ∃ M₀ : ℝ, ∀ x ∈ closure Ω, |u₀ x| ≤ M₀) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      IsClassicalNeumannParabolicSolution Ω 0 F u₀ T u := by
  exact exists_classicalSemilinearNeumannSolution hΩ hα hT
    ⟨0, fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩
    hF_lin hF_reg hu₀_cont hu₀_bdd

/-- **Whole-space semilinear parabolic Cauchy existence (`Ω = Set.univ`, `1 ≤ d`)**: for `1 ≤ d`,
`0 < α < 1`, `T > 0`, bounded $\alpha$-Hölder drift `b` on `ℝ^d`, linearly bounded locally
$\alpha$-Hölder–Lipschitz nonlinearity `F` on `ℝ^d × ℝ`, and bounded continuous initial datum `u₀`
on `ℝ^d`, there exists a classical bounded Cauchy solution `u` satisfying
`IsClassicalNeumannParabolicSolution Set.univ b F u₀ T u`. -/
theorem exists_classicalSemilinearCauchySolution_univ {d : ℕ} (hd : 1 ≤ d)
    {α : ℝ} (hα : 0 < α ∧ α < 1) {T : ℝ} (hT : 0 < T)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∃ Mb : ℝ, (∀ x, ‖b x‖ ≤ Mb) ∧
      (∀ x y, ‖b x - b y‖ ≤ Mb * ‖x - y‖ ^ α))
    {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hF_lin : ∃ MF : ℝ, 0 ≤ MF ∧ ∀ x (r : ℝ), |F x r| ≤ MF * (1 + |r|))
    (hF_reg : ∀ R : ℝ, 0 < R → ∃ KR : ℝ, 0 ≤ KR ∧
      ∀ x y, ∀ r₁ ∈ Set.Icc (-R) R, ∀ r₂ ∈ Set.Icc (-R) R,
        |F x r₁ - F y r₂| ≤ KR * (‖x - y‖ ^ α + |r₁ - r₂|))
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀_cont : Continuous u₀)
    (hu₀_bdd : ∃ M₀ : ℝ, ∀ x, |u₀ x| ≤ M₀) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      IsClassicalNeumannParabolicSolution Set.univ b F u₀ T u := by
  obtain ⟨Mb, hb1, hb2⟩ := hb
  obtain ⟨MF, hMF0, hMF⟩ := hF_lin
  obtain ⟨M₀, hM₀⟩ := hu₀_bdd
  refine exists_classicalSemilinearNeumannSolution
    (hasCkHolderDefiningBoundary_univ hd (by decide : 1 ≤ 3) ⟨hα.1.le, hα.2.le⟩)
    hα hT
    ⟨Mb, fun x _ ↦ hb1 x, fun x _ y _ ↦ hb2 x y⟩
    ⟨MF, hMF0, fun x _ r ↦ hMF x r⟩
    (fun R hR ↦ let ⟨KR, hKR0, hKR⟩ := hF_reg R hR; ⟨KR, hKR0, fun x _ y _ ↦ hKR x y⟩)
    hu₀_cont.continuousOn
    ⟨M₀, fun x _ ↦ hM₀ x⟩

/-- **Rotated graph-chart $C^{3,\alpha}$ domain wrapper**: every domain `Ω` satisfying
`MeasureTheory.HasCkHolderBoundary 3 α r₀ M Ω` (`0 < α < 1`) inherits classical semilinear
parabolic homogeneous Neumann solvability via the defining-function bridge
`MeasureTheory.HasCkHolderBoundary.exists_hasCkHolderDefiningBoundary`. -/
theorem exists_classicalSemilinearNeumannSolution_of_hasCkHolderBoundary {d : ℕ} {α r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.HasCkHolderBoundary 3 α r₀ M Ω) (hα : 0 < α ∧ α < 1)
    {T : ℝ} (hT : 0 < T)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∃ Mb : ℝ, (∀ x ∈ closure Ω, ‖b x‖ ≤ Mb) ∧
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖b x - b y‖ ≤ Mb * ‖x - y‖ ^ α))
    {F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hF_lin : ∃ MF : ℝ, 0 ≤ MF ∧ ∀ x ∈ closure Ω, ∀ r : ℝ, |F x r| ≤ MF * (1 + |r|))
    (hF_reg : ∀ R : ℝ, 0 < R → ∃ KR : ℝ, 0 ≤ KR ∧
      ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
        ∀ r₁ ∈ Set.Icc (-R) R, ∀ r₂ ∈ Set.Icc (-R) R,
          |F x r₁ - F y r₂| ≤ KR * (‖x - y‖ ^ α + |r₁ - r₂|))
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu₀_cont : ContinuousOn u₀ (closure Ω))
    (hu₀_bdd : ∃ M₀ : ℝ, ∀ x ∈ closure Ω, |u₀ x| ≤ M₀) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      IsClassicalNeumannParabolicSolution Ω b F u₀ T u := by
  obtain ⟨_, _, hdef⟩ := hΩ.exists_hasCkHolderDefiningBoundary
  exact exists_classicalSemilinearNeumannSolution hdef hα hT hb hF_lin hF_reg hu₀_cont hu₀_bdd

end ExistenceCorollaries

end PaperLib.PDE
