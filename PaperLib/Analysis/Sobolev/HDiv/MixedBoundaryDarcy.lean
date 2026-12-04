/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.MixedPoincareTrace
public import PaperLib.Analysis.Sobolev.HDiv.NormalTrace
public import PaperLib.Analysis.Variational.Hemivariational.ConvexBoxDomain

import TauCeti.MeasureTheory.Function.L2Space

/-!
# Mixed-Boundary Divergence Lifting, LBB Inf--Sup, and Mixed Darcy Flow on `H_{0, Γ_N}(div; Ω)`

Under standard Lean axioms, this module develops the mixed Dirichlet--Neumann boundary theory for
the divergence operator and mixed Darcy saddle-point problems on preconnected bounded Lipschitz
domains $\Omega \subseteq \mathbb{R}^d$ ($0 < d$) when the Dirichlet part $\Gamma_D =
\partial\Omega \setminus \Gamma_N$ has strictly positive surface measure:

1. **Mixed-Boundary Divergence Right Inverse on $H_{0,\Gamma_N}(\mathrm{div}; \Omega)$**:
   solving the coercive mixed Dirichlet--Neumann Poisson problem on $H^1(\Omega, \Gamma_D)$ yields
   a bounded right inverse $q \mapsto z \in H_{0,\Gamma_N}(\mathrm{div}; \Omega)$ satisfying
   $\mathrm{div}\, z = q$ and $\|z\|_{H(\mathrm{div}; \Omega)} \le C \|q\|_{L^2(\Omega)}$.
2. **Continuous LBB Inf--Sup Condition on $(H_{0,\Gamma_N}(\mathrm{div}; \Omega), L^2(\Omega))$**:
   the right inverse immediately yields a positive inf--sup constant $\beta > 0$ for the divergence
   coupling `PaperLib.PDE.darcyDivBilin Ω` restricted to
   `PaperLib.PDE.hDivPartialZeroSubmodule hd hΩ Γ_N × ⊤`.
3. **Mixed-Boundary Darcy Well-Posedness**:
   introduces the distributional boundary pairing `PaperLib.PDE.mixedDarcyBoundaryFunctional`
   (showing trace invariance on `H_{0,\Gamma_N}(\mathrm{div}; \Omega)`) and the mixed-boundary
   Darcy variational predicate `PaperLib.PDE.SatisfiesMixedBoundaryDarcy`, establishing unique
   solvability for arbitrary Neumann lifts `u_lift ∈ H(div; Ω)`, boundary pressure functionals, and
   `L²(Ω)` sources.
4. **Non-Vacuity and Sharpness Witnesses**:
   instantiates mixed-boundary Darcy well-posedness and nontriviality on the 2D unit square
   $(0, 1) \times (0, 1)$ with top/bottom no-flow boundaries and left/right Dirichlet boundaries,
   proves sharpness of the positive-Dirichlet-measure condition by refuting inf--sup when
   $\Gamma_N = \partial\Omega$, and exhibits a non-zero-forcing sharpness witness.

## Main declarations

* `PaperLib.PDE.exists_hDivPartialZero_rightInverse`
* `PaperLib.PDE.satisfiesInfSupWith_hDivPartialZero_l2`
* `PaperLib.PDE.mixedDarcyBoundaryFunctional`, `PaperLib.PDE.mixedDarcyBoundaryFunctional_def`,
  `PaperLib.PDE.mixedDarcyBoundaryFunctional_apply`,
  `PaperLib.PDE.norm_mixedDarcyBoundaryFunctional_le`,
  `PaperLib.PDE.mixedDarcyBoundaryFunctional_eq_of_eq_trace`
* `PaperLib.PDE.SatisfiesMixedBoundaryDarcy`, `PaperLib.PDE.satisfiesMixedBoundaryDarcy_def`,
  `PaperLib.PDE.satisfiesMixedBoundaryDarcy_iff`, `PaperLib.PDE.mixedBoundaryDarcy_div_eq`,
  `PaperLib.PDE.existsUnique_mixedBoundaryDarcy`,
  `PaperLib.PDE.existsUnique_mixedBoundaryDarcy_of_w1p`
* `PaperLib.PDE.euclideanSurfaceMeasure_unitSquare_sdiff_topBottom_pos`,
  `PaperLib.PDE.nontrivial_hDivPartialZero_unitSquare`,
  `PaperLib.PDE.existsUnique_mixedBoundaryDarcy_unitSquare`,
  `PaperLib.PDE.not_satisfiesInfSupWith_hDivPartialZero_frontier`,
  `PaperLib.PDE.not_satisfiesMixedBoundaryDarcy_zero_unitSquare`

## References

* V. Girault and P.-A. Raviart, *Finite Element Methods for Navier-Stokes Equations*,
  Springer, 1986. DOI: `10.1007/978-3-642-61623-5`.
* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier-Stokes Equations*,
  Springer, 1994. DOI: `10.1007/978-1-4757-3866-7`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Bornology MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace

/-! ### Section 1: Mixed-Boundary Divergence Right Inverse on `H_{0, Γ_N}(div; Ω)` -/

section RightInverse

variable {d : ℕ}

private lemma hdiv_ibp_of_neg_grad_mixed {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (G : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (ψ : 𝓓(Ω, ℝ))
    (h0 : ⟪G, gradientTestFunctionLp (mu := volume) (Omega := Ω) 2 ψ⟫_ℝ =
      ⟪q, testFunctionLp (mu := volume) (Omega := Ω) 2 ψ⟫_ℝ) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x, (-G) x⟫_ℝ =
      -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x * q x := by
  have hlhs : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ⟪∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x, (-G) x⟫_ℝ =
      -⟪G, gradientTestFunctionLp (mu := volume) (Omega := Ω) 2 ψ⟫_ℝ := by
    rw [L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg G,
      gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 ψ] with x hx1 hx2
    rw [hx1, hx2, Pi.neg_apply, inner_neg_right, real_inner_comm]
  have hrhs : ⟪q, testFunctionLp (mu := volume) (Omega := Ω) 2 ψ⟫_ℝ =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x * q x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 ψ] with x hx
    rw [hx, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  rw [hlhs, h0, hrhs]

private lemma sq_le_inv_mul_sq_of_poincare {cP g u q : ℝ} (hcP : 0 < cP) (hu : 0 ≤ u)
    (hq : 0 ≤ q) (h1 : g ^ 2 ≤ q * u) (h2 : cP * u ^ 2 ≤ g ^ 2) :
    g ^ 2 ≤ cP⁻¹ * q ^ 2 := by
  by_cases hu0 : u = 0
  · rw [hu0, mul_zero] at h1
    exact h1.trans (by positivity)
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hmul : cP * u * u ≤ q * u := by
      nlinarith [h2.trans h1, sq u]
    have hlin : cP * u ≤ q := le_of_mul_le_mul_right hmul hu_pos
    have hu_le : u ≤ cP⁻¹ * q := (le_inv_mul_iff₀ hcP).mpr hlin
    calc g ^ 2 ≤ q * u := h1
      _ ≤ q * (cP⁻¹ * q) := mul_le_mul_of_nonneg_left hu_le hq
      _ = cP⁻¹ * q ^ 2 := by ring

private lemma hdiv_mk_norm_le_of_bound {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (G : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hproof : ∀ ψ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x, (-G) x⟫_ℝ =
      -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x * q x)
    {cP : ℝ} (hcP : 0 < cP) (hG : ‖G‖ ^ 2 ≤ cP⁻¹ * ‖q‖ ^ 2) :
    ‖HDiv.mk (-G) q hproof‖ ≤ Real.sqrt (cP⁻¹ + 1) * ‖q‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg q))
  have hsq : ‖HDiv.mk (-G) q hproof‖ ^ 2 = ‖G‖ ^ 2 + ‖q‖ ^ 2 := by
    rw [norm_sq_hdiv_eq, HDiv.value_mk (-G) q hproof, HDiv.div_mk (-G) q hproof, norm_neg]
  rw [hsq, mul_pow, Real.sq_sqrt (by positivity), add_mul, one_mul]
  exact add_le_add_left hG (‖q‖ ^ 2)

private lemma exists_mixedPoisson_solution (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ_D : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) Γ_D)
    (q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃ φ : W1p volume Ω 2,
      partialBoundaryTraceL hd hΩ Γ_D φ = 0 ∧
      ∀ w : W1p volume Ω 2,
        partialBoundaryTraceL hd hΩ Γ_D w = 0 →
          ⟪W1p.gradient φ, W1p.gradient w⟫_ℝ = ⟪q, W1p.value w⟫_ℝ := by
  have ha₀ : IsCoercive (ContinuousLinearMap.zeroTraceForm (dirichletEnergyForm Ω)
      (partialBoundaryTraceL hd hΩ Γ_D)) :=
    isCoercive_zeroTraceForm_partialBoundaryTrace hd hΩ hconn hΓD
  let ℓ : StrongDual ℝ (partialBoundaryTraceL hd hΩ Γ_D).ker :=
    (innerSL ℝ q).comp
      ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).comp
        (partialBoundaryTraceL hd hΩ Γ_D).ker.subtypeL)
  obtain ⟨φ, hφ_eq, -⟩ := ha₀.existsUnique_forall_eq ℓ
  refine ⟨φ.1, LinearMap.mem_ker.mp φ.2, fun w hw ↦ ?_⟩
  have h := hφ_eq ⟨w, LinearMap.mem_ker.mpr hw⟩
  simpa only [ContinuousLinearMap.zeroTraceForm_apply, dirichletEnergyForm_apply,
    ℓ, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
    W1p.valueL_apply, innerSL_apply_apply] using h

/-- **Mixed-boundary divergence right inverse on `H_{0, Γ_N}(div; Ω)`**:
on any preconnected bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`) whose Dirichlet boundary
`Γ_D = ∂Ω \ Γ_N` has strictly positive surface measure, there exists `C > 0` such that every
`q ∈ L²(Ω)` admits `z ∈ H_{0, Γ_N}(div; Ω)` with `div z = q` and `‖z‖ ≤ C * ‖q‖`. -/
theorem exists_hDivPartialZero_rightInverse (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ_N : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) \ Γ_N)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
        ∃ z ∈ hDivPartialZeroSubmodule hd hΩ Γ_N, HDiv.div z = q ∧ ‖z‖ ≤ C * ‖q‖ := by
  obtain ⟨cP, hcP, hpoinc⟩ := exists_poincare_scalarMixedDirichlet hd hΩ hconn hΓD
  refine ⟨Real.sqrt (cP⁻¹ + 1), Real.sqrt_pos.mpr (by positivity), fun q ↦ ?_⟩
  obtain ⟨φ, hφ_tr, hvar⟩ := exists_mixedPoisson_solution hd hΩ hconn hΓD q
  have hz_proof : ∀ ψ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x, (-(W1p.gradient φ)) x⟫_ℝ =
      -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x * q x := fun ψ ↦ by
    have hmem : W1p.ofTestFunctionₗ volume Ω 2 ψ ∈
        scalarMixedDirichletSubmodule hd hΩ
          (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) \ Γ_N) :=
      w1p0Submodule_le_scalarMixedDirichletSubmodule hd hΩ _
        (W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ)
    have h0 := hvar (W1p.ofTestFunctionₗ volume Ω 2 ψ)
      ((mem_scalarMixedDirichletSubmodule_iff hd hΩ _ _).mp hmem)
    rw [W1p.gradient_ofTestFunctionₗ, W1p.value_ofTestFunctionₗ] at h0
    exact hdiv_ibp_of_neg_grad_mixed (W1p.gradient φ) q ψ h0
  have hz_mem : HDiv.mk (-(W1p.gradient φ)) q hz_proof ∈ hDivPartialZeroSubmodule hd hΩ Γ_N := by
    rw [mem_hDivPartialZeroSubmodule_iff]
    intro w hw
    rw [HDiv.normalTraceFunctional_apply, HDiv.value_mk (-(W1p.gradient φ)) q hz_proof,
      HDiv.div_mk (-(W1p.gradient φ)) q hz_proof, inner_neg_left, hvar w hw, neg_add_cancel]
  have hgrad_sq_eq : ‖W1p.gradient φ‖ ^ 2 = ⟪q, W1p.value φ⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    exact hvar φ hφ_tr
  have hgrad_le_mul : ‖W1p.gradient φ‖ ^ 2 ≤ ‖q‖ * ‖φ‖ := by
    rw [hgrad_sq_eq]
    exact ((le_abs_self _).trans (abs_real_inner_le_norm q (W1p.value φ))).trans
      (mul_le_mul_of_nonneg_left (W1p.norm_value_le φ) (norm_nonneg q))
  have hpoinc_φ : cP * ‖φ‖ ^ 2 ≤ ‖W1p.gradient φ‖ ^ 2 :=
    hpoinc φ ((mem_scalarMixedDirichletSubmodule_iff hd hΩ _ φ).mpr hφ_tr)
  have hgrad_sq_le : ‖W1p.gradient φ‖ ^ 2 ≤ cP⁻¹ * ‖q‖ ^ 2 :=
    sq_le_inv_mul_sq_of_poincare hcP (norm_nonneg φ) (norm_nonneg q) hgrad_le_mul hpoinc_φ
  exact ⟨HDiv.mk (-(W1p.gradient φ)) q hz_proof, hz_mem,
    HDiv.div_mk (-(W1p.gradient φ)) q hz_proof,
    hdiv_mk_norm_le_of_bound (W1p.gradient φ) q hz_proof hcP hgrad_sq_le⟩

end RightInverse

/-! ### Section 2: LBB Inf--Sup Condition on `(H_{0, Γ_N}(div; Ω), L²(Ω))` -/

section InfSup

variable {d : ℕ}

private lemma satisfiesInfSupWith_of_rightInverse_mixed {V Q : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup Q] [NormedSpace ℝ Q] {b : V →L[ℝ] Q →L[ℝ] ℝ} {β : ℝ}
    (hβ : 0 < β) (h : ∀ q : Q, ∃ v : V, b v q = ‖q‖ ^ 2 ∧ ‖v‖ ≤ β⁻¹ * ‖q‖) :
    b.flip.SatisfiesInfSupWith β := by
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨hβ, fun q ↦ ?_⟩
  by_cases hq : q = 0
  · subst hq; simp
  obtain ⟨v, hv_eq, hv_le⟩ := h q
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have h1 : ‖q‖ ^ 2 ≤ ‖b.flip q‖ * ‖v‖ := by
    rw [← hv_eq, ← b.flip_apply]
    exact (le_abs_self _).trans ((b.flip q).le_opNorm v)
  have h3 : ‖q‖ ^ 2 ≤ ‖b.flip q‖ * (β⁻¹ * ‖q‖) :=
    h1.trans (mul_le_mul_of_nonneg_left hv_le (norm_nonneg _))
  have h2 : β * ‖q‖ * ‖q‖ ≤ ‖b.flip q‖ * ‖q‖ := by
    have hmul := mul_le_mul_of_nonneg_left h3 hβ.le
    calc β * ‖q‖ * ‖q‖ = β * ‖q‖ ^ 2 := by ring
      _ ≤ β * (‖b.flip q‖ * (β⁻¹ * ‖q‖)) := hmul
      _ = ‖b.flip q‖ * ‖q‖ := by field_simp [hβ.ne']
  exact le_of_mul_le_mul_right h2 hq_pos

/-- **Continuous mixed-boundary LBB inf--sup condition**:
on any preconnected bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`) with
`0 < euclideanSurfaceMeasure Ω (frontier Ω \ Γ_N)`, the divergence coupling `darcyDivBilin Ω`
satisfies `SatisfiesInfSupWith β` on `(H_{0, Γ_N}(div; Ω), L²(Ω))` for some `β > 0`. -/
theorem satisfiesInfSupWith_hDivPartialZero_l2 (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ_N : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) \ Γ_N)) :
    ∃ β : ℝ,
      ((darcyDivBilin Ω).bilinearComp (hDivPartialZeroSubmodule hd hΩ Γ_N).subtypeL
        (⊤ : Submodule ℝ
          (Lp ℝ 2 (volume.restrict
            (Ω : Set (EuclideanSpace ℝ (Fin d)))))).subtypeL).flip.SatisfiesInfSupWith
        β := by
  obtain ⟨C, hC, hinv⟩ := exists_hDivPartialZero_rightInverse hd hΩ hconn hΓD
  refine ⟨C⁻¹, satisfiesInfSupWith_of_rightInverse_mixed (inv_pos.mpr hC) fun q ↦ ?_⟩
  obtain ⟨z, hz_mem, hz_div, hz_norm⟩ := hinv q.1
  refine ⟨⟨z, hz_mem⟩, ?_, ?_⟩
  · rw [ContinuousLinearMap.bilinearComp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      Submodule.coe_subtypeL, Submodule.coe_subtype, darcyDivBilin_apply, hz_div,
      real_inner_self_eq_norm_sq, ← Submodule.norm_coe q]
  · rw [inv_inv, ← Submodule.norm_coe q]
    exact hz_norm

end InfSup

/-! ### Section 3: Mixed-Boundary Darcy Functional, Formulation, and Well-Posedness -/

section MixedBoundaryDarcy

variable {d : ℕ}

/-- Distributional boundary pressure functional `v ↦ ⟨γ_n v, g_p⟩` in `(H(div; Ω))^*` associated to
a scalar lift `g_p ∈ W^{1,2}(Ω)`. On `v ∈ H_{0, Γ_N}(div; Ω)` this represents the boundary pairing
`⟨g_p, v · n̂⟩_{∂Ω \ Γ_N}`. -/
def mixedDarcyBoundaryFunctional (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g_p : W1p volume Ω 2) : StrongDual ℝ (HDiv Ω) :=
  (HDiv.normalTraceFunctional Ω).flip g_p

/-- Definitional unfolding of `PaperLib.PDE.mixedDarcyBoundaryFunctional`. -/
theorem mixedDarcyBoundaryFunctional_def (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g_p : W1p volume Ω 2) :
    mixedDarcyBoundaryFunctional Ω g_p = (HDiv.normalTraceFunctional Ω).flip g_p := by rfl

/-- Pointwise evaluation of `PaperLib.PDE.mixedDarcyBoundaryFunctional`. -/
@[simp, grind =]
theorem mixedDarcyBoundaryFunctional_apply (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g_p : W1p volume Ω 2) (v : HDiv Ω) :
    mixedDarcyBoundaryFunctional Ω g_p v = HDiv.normalTraceFunctional Ω v g_p := by rfl

/-- Operator-norm bound `‖mixedDarcyBoundaryFunctional Ω g_p‖ ≤ ‖g_p‖`. -/
theorem norm_mixedDarcyBoundaryFunctional_le (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (g_p : W1p volume Ω 2) :
    ‖mixedDarcyBoundaryFunctional Ω g_p‖ ≤ ‖g_p‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g_p) fun v ↦ ?_
  rw [mixedDarcyBoundaryFunctional_apply, mul_comm]
  exact ((HDiv.normalTraceFunctional Ω v).le_opNorm g_p).trans
    (mul_le_mul_of_nonneg_right (norm_normalTraceFunctional_apply_le v) (norm_nonneg g_p))

/-- **Boundary trace invariance**: for any `v ∈ H_{0, Γ_N}(div; Ω)`, the pairing
`mixedDarcyBoundaryFunctional Ω g_p v` depends on `g_p ∈ W^{1,2}(Ω)` only through its boundary
trace on `∂Ω \ Γ_N`. -/
theorem mixedDarcyBoundaryFunctional_eq_of_eq_trace (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ_N : Set (EuclideanSpace ℝ (Fin d))} {g₁ g₂ : W1p volume Ω 2}
    (htr : partialBoundaryTraceL hd hΩ (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) \ Γ_N) g₁ =
      partialBoundaryTraceL hd hΩ (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) \ Γ_N) g₂)
    {v : HDiv Ω} (hv : v ∈ hDivPartialZeroSubmodule hd hΩ Γ_N) :
    mixedDarcyBoundaryFunctional Ω g₁ v = mixedDarcyBoundaryFunctional Ω g₂ v := by
  have hdiff : partialBoundaryTraceL hd hΩ
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) \ Γ_N) (g₁ - g₂) = 0 := by
    rw [map_sub, htr, sub_self]
  have hzero : HDiv.normalTraceFunctional Ω v (g₁ - g₂) = 0 :=
    (mem_hDivPartialZeroSubmodule_iff hd hΩ Γ_N v).mp hv (g₁ - g₂) hdiff
  rw [map_sub] at hzero
  simpa only [mixedDarcyBoundaryFunctional_apply] using sub_eq_zero.mp hzero

/-- Mixed-boundary Darcy weak variational formulation on `(H_{0, Γ_N}(div; Ω), L²(Ω))` with
Neumann flux lift `u_lift ∈ H(div; Ω)`, boundary pressure functional
`g_p_dual ∈ (H_{0, Γ_N}(div; Ω))^*`, and source `f ∈ L²(Ω)`. -/
def SatisfiesMixedBoundaryDarcy (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ_N : Set (EuclideanSpace ℝ (Fin d))) {kMin kMax : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    (u_lift : HDiv Ω)
    (g_p_dual : StrongDual ℝ (hDivPartialZeroSubmodule hd hΩ Γ_N))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (up : hDivPartialZeroSubmodule hd hΩ Γ_N ×
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : Prop :=
  (∀ w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
    ⟪HDiv.div (u_lift + up.1.1), w⟫_ℝ = ⟪f, w⟫_ℝ) ∧
  (∀ v : hDivPartialZeroSubmodule hd hΩ Γ_N,
    ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value (u_lift + up.1.1)), HDiv.value v.1⟫_ℝ -
      ⟪up.2, HDiv.div v.1⟫_ℝ + g_p_dual v = 0)

/-- Definitional unfolding of `PaperLib.PDE.SatisfiesMixedBoundaryDarcy`. -/
theorem satisfiesMixedBoundaryDarcy_def (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ_N : Set (EuclideanSpace ℝ (Fin d))) {kMin kMax : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    (u_lift : HDiv Ω)
    (g_p_dual : StrongDual ℝ (hDivPartialZeroSubmodule hd hΩ Γ_N))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (up : hDivPartialZeroSubmodule hd hΩ Γ_N ×
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    SatisfiesMixedBoundaryDarcy hd hΩ Γ_N hK u_lift g_p_dual f up =
      ((∀ w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
          ⟪HDiv.div (u_lift + up.1.1), w⟫_ℝ = ⟪f, w⟫_ℝ) ∧
        (∀ v : hDivPartialZeroSubmodule hd hΩ Γ_N,
          ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value (u_lift + up.1.1)), HDiv.value v.1⟫_ℝ -
            ⟪up.2, HDiv.div v.1⟫_ℝ + g_p_dual v = 0)) := by rfl

/-- Characterization of `PaperLib.PDE.SatisfiesMixedBoundaryDarcy`. -/
@[grind =]
theorem satisfiesMixedBoundaryDarcy_iff (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (Γ_N : Set (EuclideanSpace ℝ (Fin d))) {kMin kMax : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    (u_lift : HDiv Ω)
    (g_p_dual : StrongDual ℝ (hDivPartialZeroSubmodule hd hΩ Γ_N))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (up : hDivPartialZeroSubmodule hd hΩ Γ_N ×
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    SatisfiesMixedBoundaryDarcy hd hΩ Γ_N hK u_lift g_p_dual f up ↔
      (∀ w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
          ⟪HDiv.div (u_lift + up.1.1), w⟫_ℝ = ⟪f, w⟫_ℝ) ∧
        (∀ v : hDivPartialZeroSubmodule hd hΩ Γ_N,
          ⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value (u_lift + up.1.1)), HDiv.value v.1⟫_ℝ -
            ⟪up.2, HDiv.div v.1⟫_ℝ + g_p_dual v = 0) := by rfl

/-- Strong mass conservation: any solution `(u₀, p)` of `SatisfiesMixedBoundaryDarcy` satisfies
`HDiv.div (u_lift + u₀.1) = f` in `L²(Ω)`. -/
theorem mixedBoundaryDarcy_div_eq {hd : 0 < d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {Γ_N : Set (EuclideanSpace ℝ (Fin d))} {kMin kMax : ℝ}
    {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K}
    {u_lift : HDiv Ω}
    {g_p_dual : StrongDual ℝ (hDivPartialZeroSubmodule hd hΩ Γ_N)}
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    {up : hDivPartialZeroSubmodule hd hΩ Γ_N ×
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hsol : SatisfiesMixedBoundaryDarcy hd hΩ Γ_N hK u_lift g_p_dual f up) :
    HDiv.div (u_lift + up.1.1) = f := by
  have hmass := (satisfiesMixedBoundaryDarcy_iff hd hΩ Γ_N hK u_lift g_p_dual f up).mp hsol |>.1
  have h0 : ⟪HDiv.div (u_lift + up.1.1) - f, HDiv.div (u_lift + up.1.1) - f⟫_ℝ = 0 := by
    rw [inner_sub_left, hmass, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- **Mixed-boundary Darcy well-posedness on `(H_{0, Γ_N}(div; Ω), L²(Ω))`**:
on any preconnected bounded Lipschitz domain `Ω ⊆ ℝ^d` (`0 < d`) with
`0 < euclideanSurfaceMeasure Ω (frontier Ω \ Γ_N)` and uniformly SPD permeability `K`, the
mixed-boundary Darcy variational problem admits a unique solution `(u₀, p)` for every Neumann
lift `u_lift ∈ H(div; Ω)`, boundary functional `g_p_dual ∈ (H_{0, Γ_N}(div; Ω))^*`, and
source `f ∈ L²(Ω)`. -/
theorem existsUnique_mixedBoundaryDarcy (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ_N : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) \ Γ_N))
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    (u_lift : HDiv Ω)
    (g_p_dual : StrongDual ℝ (hDivPartialZeroSubmodule hd hΩ Γ_N))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! up : hDivPartialZeroSubmodule hd hΩ Γ_N ×
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      SatisfiesMixedBoundaryDarcy hd hΩ Γ_N hK u_lift g_p_dual f up := by
  let Z := hDivPartialZeroSubmodule hd hΩ Γ_N
  let Q : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) := ⊤
  obtain ⟨β, hβ⟩ := satisfiesInfSupWith_hDivPartialZero_l2 hd hΩ hconn hΓD
  let f_rhs : StrongDual ℝ Z := -((darcyFluxBilin hK u_lift).comp Z.subtypeL) - g_p_dual
  let g_rhs : StrongDual ℝ Q := (innerSL ℝ (f - HDiv.div u_lift)).comp Q.subtypeL
  have hf_rhs (v : Z) :
      f_rhs v = -⟪invPermOp hK Ω.isOpen.measurableSet (HDiv.value u_lift), HDiv.value v.1⟫_ℝ -
        g_p_dual v := by
    simp only [f_rhs, sub_apply, neg_apply, ContinuousLinearMap.comp_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, darcyFluxBilin_apply]
  have hg_rhs (q : Q) : g_rhs q = ⟪f - HDiv.div u_lift, q.1⟫_ℝ := by
    simp only [g_rhs, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, innerSL_apply_apply]
  obtain ⟨⟨u₀, p₀⟩, ⟨h1, h2⟩, huniq⟩ := existsUnique_mixedDarcy_of_div_subset (Ω := Ω) hK
    (isClosed_hDivPartialZeroSubmodule hd hΩ Γ_N) isClosed_univ
    (fun _ _ ↦ Submodule.mem_top) hβ f_rhs g_rhs
  refine ⟨(u₀, p₀.1), ?_, ?_⟩
  · dsimp only
    rw [satisfiesMixedBoundaryDarcy_iff]
    refine ⟨fun w ↦ ?_, fun v ↦ ?_⟩
    · have hw := h2 ⟨w, Submodule.mem_top⟩
      dsimp only at hw ⊢
      rw [hg_rhs, inner_sub_left] at hw
      rw [HDiv.div_add, inner_add_left]
      linarith
    · have hv := h1 v
      dsimp only at hv ⊢
      rw [hf_rhs] at hv
      have hcomm : ⟪p₀.1, HDiv.div v.1⟫_ℝ = ⟪HDiv.div v.1, p₀.1⟫_ℝ := real_inner_comm _ _
      rw [HDiv.value_add, map_add, inner_add_left, hcomm]
      linarith
  · rintro ⟨u', p'⟩ hsol
    rw [satisfiesMixedBoundaryDarcy_iff] at hsol
    have hpair : (u', (⟨p', Submodule.mem_top⟩ : Q)) = (u₀, p₀) := by
      refine huniq (u', ⟨p', Submodule.mem_top⟩) ⟨fun v ↦ ?_, fun q ↦ ?_⟩
      · have hv := hsol.2 v
        dsimp only at hv ⊢
        have hcomm : ⟪p', HDiv.div v.1⟫_ℝ = ⟪HDiv.div v.1, p'⟫_ℝ := real_inner_comm _ _
        rw [HDiv.value_add, map_add, inner_add_left, hcomm] at hv
        rw [hf_rhs]
        linarith
      · have hq := hsol.1 q.1
        dsimp only at hq ⊢
        rw [HDiv.div_add, inner_add_left] at hq
        rw [hg_rhs, inner_sub_left]
        linarith
    have hfst : u' = u₀ := congrArg Prod.fst hpair
    have hsnd : p' = p₀.1 := congrArg (fun x : Z × Q ↦ x.2.1) hpair
    exact Prod.ext hfst hsnd

/-- Specialization of `existsUnique_mixedBoundaryDarcy` to a boundary pressure datum lifted by
`g_p ∈ W^{1,2}(Ω)` via `mixedDarcyBoundaryFunctional Ω g_p`. -/
theorem existsUnique_mixedBoundaryDarcy_of_w1p (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ_N : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) \ Γ_N))
    {kMin kMax : ℝ} {K : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUniformlySPDOn (Ω : Set (EuclideanSpace ℝ (Fin d))) kMin kMax K)
    (u_lift : HDiv Ω) (g_p : W1p volume Ω 2)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃! up : hDivPartialZeroSubmodule hd hΩ Γ_N ×
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      SatisfiesMixedBoundaryDarcy hd hΩ Γ_N hK u_lift
        ((mixedDarcyBoundaryFunctional Ω g_p).comp (hDivPartialZeroSubmodule hd hΩ Γ_N).subtypeL)
        f up :=
  existsUnique_mixedBoundaryDarcy hd hΩ hconn hΓD hK u_lift
    ((mixedDarcyBoundaryFunctional Ω g_p).comp (hDivPartialZeroSubmodule hd hΩ Γ_N).subtypeL) f

end MixedBoundaryDarcy

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

open PaperLib.Variational.Hemivariational

/-- On the 2D unit square `(0, 1) × (0, 1)`, removing the open bottom and top edges from the
frontier leaves a boundary set of strictly positive surface measure (containing the left and right
open edges). -/
theorem euclideanSurfaceMeasure_unitSquare_sdiff_topBottom_pos :
    0 < euclideanSurfaceMeasure
      (openRect 0 1 0 1 : Set (EuclideanSpace ℝ (Fin 2)))
      (frontier (openRect 0 1 0 1 : Set (EuclideanSpace ℝ (Fin 2))) \
        (rectBottomEdge 0 1 0 ∪ rectTopEdge 0 1 1)) := by
  have hsub : rectLeftEdge 0 0 1 ⊆
      frontier (openRect 0 1 0 1 : Set (EuclideanSpace ℝ (Fin 2))) \
        (rectBottomEdge 0 1 0 ∪ rectTopEdge 0 1 1) := by
    intro x hx
    refine ⟨rectLeftEdge_subset_frontier zero_lt_one zero_lt_one hx, ?_⟩
    rintro (hbot | htop)
    · exact (disjoint_rectBottomEdge_rectLeftEdge 0 1 0 1).le_bot ⟨hbot, hx⟩
    · exact (disjoint_rectTopEdge_rectLeftEdge 0 1 0 1).le_bot ⟨htop, hx⟩
  exact (euclideanSurfaceMeasure_rectLeftEdge_pos zero_lt_one zero_lt_one).trans_le
    (measure_mono hsub)

/-- On the 2D unit square `(0, 1) × (0, 1)` with no-flow bottom and top edges, the partial
zero-normal-trace space `H_{0, Γ_N}(div; (0, 1)²)` is nontrivial. -/
theorem nontrivial_hDivPartialZero_unitSquare :
    Nontrivial (hDivPartialZeroSubmodule zero_lt_two
      (isBoundedLipschitzDomain_openRect 0 1 0 1)
      (rectBottomEdge 0 1 0 ∪ rectTopEdge 0 1 1)) := by
  have hne : (openRect 0 1 0 1 : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
    (isConnected_openRect zero_lt_one zero_lt_one).nonempty
  have : Nontrivial (HDivZero (openRect 0 1 0 1)) :=
    nontrivial_hDivZero zero_lt_two hne
  obtain ⟨z, hz_ne⟩ := exists_ne (0 : HDivZero (openRect 0 1 0 1))
  let z' : hDivPartialZeroSubmodule zero_lt_two
      (isBoundedLipschitzDomain_openRect 0 1 0 1)
      (rectBottomEdge 0 1 0 ∪ rectTopEdge 0 1 1) :=
    ⟨z.1, hDivZeroSubmodule_le_hDivPartialZeroSubmodule zero_lt_two _ _ z.2⟩
  refine ⟨⟨z', 0, fun h0 ↦ hz_ne (Subtype.ext ?_)⟩⟩
  have hval : z'.1 = 0 := congrArg Subtype.val h0
  exact hval

/-- **Concrete infinite-dimensional mixed-boundary Darcy well-posedness witness**:
on the 2D unit square `Ω = (0, 1) × (0, 1)` with unit permeability `K = I`, no-flow bottom/top
edges `Γ_N`, and Dirichlet left/right edges, the mixed-boundary Darcy system has a unique solution
for every Neumann lift `u_lift`, boundary pressure functional `g_p_dual`, and source `f ∈ L²(Ω)`. -/
theorem existsUnique_mixedBoundaryDarcy_unitSquare
    (u_lift : HDiv (openRect 0 1 0 1))
    (g_p_dual : StrongDual ℝ (hDivPartialZeroSubmodule zero_lt_two
      (isBoundedLipschitzDomain_openRect 0 1 0 1)
      (rectBottomEdge 0 1 0 ∪ rectTopEdge 0 1 1)))
    (f : Lp ℝ 2 (volume.restrict
      (openRect 0 1 0 1 : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∃! up : hDivPartialZeroSubmodule zero_lt_two
        (isBoundedLipschitzDomain_openRect 0 1 0 1)
        (rectBottomEdge 0 1 0 ∪ rectTopEdge 0 1 1) ×
        Lp ℝ 2 (volume.restrict
          (openRect 0 1 0 1 : Set (EuclideanSpace ℝ (Fin 2)))),
      SatisfiesMixedBoundaryDarcy zero_lt_two
        (isBoundedLipschitzDomain_openRect 0 1 0 1)
        (rectBottomEdge 0 1 0 ∪ rectTopEdge 0 1 1)
        (isUniformlySPDOn_one (openRect 0 1 0 1 : Set (EuclideanSpace ℝ (Fin 2))))
        u_lift g_p_dual f up :=
  existsUnique_mixedBoundaryDarcy zero_lt_two
    (isBoundedLipschitzDomain_openRect 0 1 0 1)
    (isConnected_openRect zero_lt_one zero_lt_one).isPreconnected
    euclideanSurfaceMeasure_unitSquare_sdiff_topBottom_pos
    (isUniformlySPDOn_one _) u_lift g_p_dual f

/-- **Sharpness of the positive-Dirichlet-measure condition**: when `Γ_N = ∂Ω` (so the Dirichlet
boundary `∂Ω \ Γ_N = ∅` has surface measure zero) on any nonempty bounded Lipschitz domain
`Ω ⊆ ℝ^d` (`0 < d`), the constant pressure `1 ∈ L²(Ω)` lies in the kernel of the transposed
divergence operator on `H_{0, ∂Ω}(div; Ω) = H₀(div; Ω)`, so the LBB inf--sup condition fails for
every `β : ℝ`. -/
theorem not_satisfiesInfSupWith_hDivPartialZero_frontier {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (β : ℝ) :
    ¬ ((darcyDivBilin Ω).bilinearComp
        (hDivPartialZeroSubmodule hd hΩ
          (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))).subtypeL
        (⊤ : Submodule ℝ
          (Lp ℝ 2 (volume.restrict
            (Ω : Set (EuclideanSpace ℝ (Fin d)))))).subtypeL).flip.SatisfiesInfSupWith
        β := by
  intro hβ
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) < ⊤ :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top
  have hvol_pos : 0 < volume (Ω : Set (EuclideanSpace ℝ (Fin d))) := Ω.isOpen.measure_pos volume hne
  let w1 : W1p volume Ω 2 := constW1p hfin 1
  let q1 : (⊤ : Submodule ℝ
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) :=
    ⟨W1p.value w1, Submodule.mem_top⟩
  have hq1_norm_sq : ‖q1‖ ^ 2 = (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal := by
    rw [← Submodule.norm_coe q1]
    have hw1 : ‖w1‖ ^ 2 = ‖W1p.value w1‖ ^ 2 + ‖W1p.gradient w1‖ ^ 2 :=
      W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w1
    rw [gradient_constW1p hfin 1, norm_zero, zero_pow two_ne_zero, add_zero,
      norm_constW1p_sq hfin 1, one_pow, one_mul] at hw1
    exact hw1.symm
  have hq1_pos : 0 < ‖q1‖ := by
    have hpos_sq : 0 < ‖q1‖ ^ 2 := by
      rw [hq1_norm_sq]
      exact ENNReal.toReal_pos hvol_pos.ne' hfin.ne
    nlinarith [norm_nonneg q1]
  have hzero : (((darcyDivBilin Ω).bilinearComp
      (hDivPartialZeroSubmodule hd hΩ (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))).subtypeL
      (⊤ : Submodule ℝ (Lp ℝ 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))).subtypeL).flip) q1 = 0 := by
    ext v
    rw [zero_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.bilinearComp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      Submodule.coe_subtypeL, Submodule.coe_subtype, darcyDivBilin_apply]
    have hv0 : v.1 ∈ hDivZeroSubmodule Ω := by
      rw [← hDivPartialZeroSubmodule_frontier_eq hd hΩ]
      exact v.2
    have hibp := inner_hDiv_gradient_add_div_value_eq_zero_of_mem_hDivZero hv0 w1
    rw [gradient_constW1p hfin 1, inner_zero_right, zero_add] at hibp
    exact hibp
  have hle := hβ.mul_norm_le q1
  rw [hzero, norm_zero] at hle
  linarith [mul_pos hβ.pos hq1_pos]

/-- **Non-triviality / negative solution witness**: on the 2D unit square with zero Neumann lift and
constant unit source `f = 1 ≠ 0`, the trivial pair `(0, 0)` does not solve
`SatisfiesMixedBoundaryDarcy`. -/
theorem not_satisfiesMixedBoundaryDarcy_zero_unitSquare
    (g_p_dual : StrongDual ℝ (hDivPartialZeroSubmodule zero_lt_two
      (isBoundedLipschitzDomain_openRect 0 1 0 1)
      (rectBottomEdge 0 1 0 ∪ rectTopEdge 0 1 1))) :
    let Ω := openRect 0 1 0 1
    let hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ :=
      (isBoundedLipschitzDomain_iff.mp
        (isBoundedLipschitzDomain_openRect 0 1 0 1)).1.measure_lt_top
    ¬ SatisfiesMixedBoundaryDarcy zero_lt_two
        (isBoundedLipschitzDomain_openRect 0 1 0 1)
        (rectBottomEdge 0 1 0 ∪ rectTopEdge 0 1 1)
        (isUniformlySPDOn_one (Ω : Set (EuclideanSpace ℝ (Fin 2))))
        0 g_p_dual (W1p.value (constW1p hfin 1)) (0, 0) := by
  intro Ω hfin hsol
  have hdiv : HDiv.div ((0 : HDiv Ω) + (0 : HDiv Ω)) = W1p.value (constW1p hfin 1) :=
    mixedBoundaryDarcy_div_eq hsol
  rw [add_zero, HDiv.div_zero] at hdiv
  have hsq : ‖constW1p hfin 1‖ ^ 2 = (volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal := by
    simpa only [one_pow, one_mul] using norm_constW1p_sq hfin 1
  have hw0 : ‖constW1p hfin 1‖ ^ 2 = 0 := by
    simp only [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, ← hdiv, gradient_constW1p hfin 1,
      norm_zero, zero_pow two_ne_zero, add_zero]
  have hvol : (volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toReal = 1 := by
    rw [volume_openRect_eq zero_le_one]
    norm_num
  linarith

end Witnesses

end PaperLib.PDE
