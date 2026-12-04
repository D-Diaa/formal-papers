/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.Duality.Basic
public import PaperLib.Analysis.Sobolev.H1Domain.Basic
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.PDE.MaximumPrinciple.Weak

/-!
# Divergence-Form Elliptic Weak Solutions on `H¹₀(Ω)`

This module packages second-order divergence-form uniformly elliptic operators
`L u = -div(A ∇u) + b · ∇u + c u` on open Euclidean domains `Ω ⊆ EuclideanSpace ℝ ι` into a
unified Hilbert-space weak-solution API on `SobolevH1.DomainH1 Ω` and `SobolevH1.DomainH1Zero Ω`,
built directly on `TauCeti.PDE` and `PaperLib.Analysis.Sobolev.Duality.Basic`.

## Main definitions

* `SobolevH1.DivergenceEllipticOperator`: bundled uniformly elliptic principal matrix `A`, bounded
  measurable drift `b`, and bounded measurable reaction `c` on an open set
  `Ω ⊆ EuclideanSpace ℝ ι`.
* `SobolevH1.DivergenceEllipticOperator.bilinearFormH1` and
  `SobolevH1.DivergenceEllipticOperator.bilinearForm`: continuous bilinear energy forms on `H¹(Ω)`
  and `H¹₀(Ω)` associated to `DivergenceEllipticOperator`.
* `SobolevH1.divergenceForcing` and `SobolevH1.l2Forcing`: continuous linear functionals in
  `H⁻¹(Ω) = StrongDual ℝ (DomainH1Zero Ω)` representing `f - div F` and `f ∈ L²(Ω)`.
* `SobolevH1.IsDirichletWeakSolution`: weak-solution predicate `B(u, v) = ℓ v` for all
  `v ∈ H¹₀(Ω)`.
* `SobolevH1.weakSolutionL`: continuous linear Lax–Milgram solution operator
  `H⁻¹(Ω) →L[ℝ] H¹₀(Ω)` for coercive elliptic operators.
* `SobolevH1.laplacianOperator`, `SobolevH1.helmholtzOperator`, and `SobolevH1.driftBallOperator`:
  canonical elliptic operator witnesses (`-Δ`, `-Δ + c₀`, and `-Δ + b₀ · ∇`).

## Main theorems

* `SobolevH1.DivergenceEllipticOperator.bilinearForm_apply_eq_setIntegral`,
  `SobolevH1.DivergenceEllipticOperator.abs_bilinearForm_le`: explicit integral formula and operator
  boundedness for the energy bilinear form.
* `SobolevH1.isDirichletWeakSolution_iff_forall_testFunction`,
  `SobolevH1.isDirichletWeakSolution_divergence_iff`,
  `SobolevH1.isDirichletWeakSolution_l2Forcing_iff_tauCeti`: density equivalence with testing on
  `C_c^∞(Ω)`, explicit divergence-form integral characterization, and bridge to
  `TauCeti.PDE.IsWeakSolutionDirichlet`.
* `SobolevH1.garding_inequality`, `SobolevH1.isCoercive_of_zero_drift_poincare`,
  `SobolevH1.isCoercive_of_zero_drift_subset_ball`,
  `SobolevH1.isCoercive_of_mass_lower_bound`,
  `SobolevH1.isCoercive_of_small_drift_poincare`,
  `SobolevH1.isCoercive_of_small_drift_subset_ball`: Gårding inequality and coercivity criteria
  across zero-drift, strict-mass-floor, and Poincaré small-drift regimes.
* `SobolevH1.existsUnique_isDirichletWeakSolution`,
  `SobolevH1.norm_le_of_isDirichletWeakSolution`,
  `SobolevH1.norm_le_of_isDirichletWeakSolution_divergence`,
  `SobolevH1.norm_sub_le_of_isDirichletWeakSolution`: Lax–Milgram well-posedness and a priori
  energy stability estimates.
* `SobolevH1.bilinearForm_negPart_right`,
  `SobolevH1.value_nonneg_of_isDirichletWeakSolution`,
  `SobolevH1.value_nonneg_of_l2Forcing_nonneg`,
  `SobolevH1.value_le_of_isDirichletWeakSolution`,
  `SobolevH1.value_le_of_l2Forcing_le`: Stampacchia negative-part identity, weak nonnegativity,
  and weak comparison principles.
* `SobolevH1.existsUnique_nontrivial_nonneg_laplacian_unitBall_witness`: nontrivial nonnegative
  weak solution witness for `-Δ u = 1` on the Euclidean unit ball.
-/

public section

noncomputable section

namespace SobolevH1

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Divergence-Form Uniformly Elliptic Operator Data -/

section EllipticData

/-- Second-order divergence-form uniformly elliptic operator data on an open Euclidean domain
`Ω ⊆ EuclideanSpace ℝ ι`, representing `L u = -div(A ∇u) + b · ∇u + c u` with bounded measurable
coefficients `A`, `b`, `c` and uniform ellipticity constants `0 < lam ≤ Lam`. -/
@[ext]
structure DivergenceEllipticOperator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Opens (EuclideanSpace ℝ ι)) where
  /-- Diffusion (principal part) matrix field `A(x)`. -/
  A : EuclideanSpace ℝ ι → Matrix ι ι ℝ
  /-- First-order drift vector field `b(x)`. -/
  b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι
  /-- Zeroth-order reaction/potential scalar coefficient `c(x)`. -/
  c : EuclideanSpace ℝ ι → ℝ
  /-- Uniform lower ellipticity constant `λ > 0`. -/
  lam : ℝ
  /-- Uniform upper ellipticity constant `Λ ≥ λ`. -/
  Lam : ℝ
  /-- Essential supremum bound `β ≥ 0` on `‖b(x)‖`. -/
  beta : ℝ
  /-- Essential supremum bound `γ ≥ 0` on `|c(x)|`. -/
  gamma : ℝ
  /-- Uniform ellipticity and upper boundedness of `A` on `Ω`. -/
  elliptic : TauCeti.PDE.UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ ι)) A lam Lam
  /-- Strong measurability of `A` on `Ω`. -/
  measurableA : AEStronglyMeasurable A (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))
  /-- Strong measurability of `b` on `Ω`. -/
  measurableB : AEStronglyMeasurable b (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))
  /-- Strong measurability of `c` on `Ω`. -/
  measurableC : AEStronglyMeasurable c (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))
  /-- Nonnegativity of the drift bound `β`. -/
  beta_nonneg : 0 ≤ beta
  /-- Nonnegativity of the reaction bound `γ`. -/
  gamma_nonneg : 0 ≤ gamma
  /-- Almost-everywhere drift bound `‖b(x)‖ ≤ β` on `Ω`. -/
  boundB : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)), ‖b x‖ ≤ beta
  /-- Almost-everywhere reaction bound `|c(x)| ≤ γ` on `Ω`. -/
  boundC : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)), |c x| ≤ gamma

namespace DivergenceEllipticOperator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Opens (EuclideanSpace ℝ ι)}

/-- The pointwise energy integrand associated to `DivergenceEllipticOperator` belongs to
`L^∞(Ω)`. -/
theorem memLp_energyIntegrand (data : DivergenceEllipticOperator Ω) :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (data.A x) (data.b x) (data.c x))
      ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) := by
  refine memLp_top_of_bound
    (TauCeti.PDE.aestronglyMeasurable_energyIntegrand
      data.measurableA data.measurableB data.measurableC)
    (data.Lam + data.beta + data.gamma) ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, data.boundB, data.boundC]
    with x hx hbx hcx
  exact TauCeti.PDE.opNorm_energyIntegrand_le_of_bounds data.elliptic.upper_nonneg
    (data.elliptic.upper_bound hx) hbx (by simpa [Real.norm_eq_abs] using hcx)

/-- The continuous bilinear energy form on `H¹(Ω)` associated to `data`. -/
def bilinearFormH1 (data : DivergenceEllipticOperator Ω) :
    DomainH1 Ω →L[ℝ] StrongDual ℝ (DomainH1 Ω) :=
  TauCeti.PDE.energyFormH1L data.memLp_energyIntegrand

/-- Definition unfolding lemma for `DivergenceEllipticOperator.bilinearFormH1`. -/
theorem bilinearFormH1_def (data : DivergenceEllipticOperator Ω) :
    data.bilinearFormH1 = TauCeti.PDE.energyFormH1L data.memLp_energyIntegrand := by
  rfl

/-- Evaluation of `data.bilinearFormH1` coincides with `TauCeti.PDE.energyFormH1`. -/
@[simp]
theorem bilinearFormH1_apply (data : DivergenceEllipticOperator Ω) (u v : DomainH1 Ω) :
    data.bilinearFormH1 u v = TauCeti.PDE.energyFormH1 data.A data.b data.c u v :=
  TauCeti.PDE.energyFormH1L_apply data.memLp_energyIntegrand u v

/-- The continuous bilinear energy form on `H¹₀(Ω)` associated to `data`. -/
def bilinearForm (data : DivergenceEllipticOperator Ω) :
    DomainH1Zero Ω →L[ℝ] StrongDual ℝ (DomainH1Zero Ω) :=
  TauCeti.PDE.energyFormH1L0 data.memLp_energyIntegrand

/-- Definition unfolding lemma for `DivergenceEllipticOperator.bilinearForm`. -/
theorem bilinearForm_def (data : DivergenceEllipticOperator Ω) :
    data.bilinearForm = TauCeti.PDE.energyFormH1L0 data.memLp_energyIntegrand := by
  rfl

/-- Evaluation of `data.bilinearForm` coincides with `TauCeti.PDE.energyFormH1` on the
underlying `H¹(Ω)` functions. -/
@[simp]
theorem bilinearForm_apply (data : DivergenceEllipticOperator Ω) (u v : DomainH1Zero Ω) :
    data.bilinearForm u v =
      TauCeti.PDE.energyFormH1 data.A data.b data.c (u : DomainH1 Ω) (v : DomainH1 Ω) :=
  TauCeti.PDE.energyFormH1L0_apply data.memLp_energyIntegrand u v

/-- `data.bilinearForm` is the restriction of `data.bilinearFormH1` to `H¹₀(Ω)`. -/
theorem bilinearForm_eq_bilinearFormH1 (data : DivergenceEllipticOperator Ω)
    (u v : DomainH1Zero Ω) :
    data.bilinearForm u v = data.bilinearFormH1 (u : DomainH1 Ω) (v : DomainH1 Ω) := by
  rw [bilinearForm_apply, bilinearFormH1_apply]

/-- Explicit Bochner integral formula for `data.bilinearFormH1 u v`:
`∫_Ω ((∇v)ᵀ A (∇u) + ⟪b, ∇u⟫ v + c u v)`. Note that `matrixBilinearForm (A x) (∇v x) (∇u x)`
equals `(∇v x) ⬝ᵥ (A x *ᵥ ∇u x)`, matching integration by parts of `-div(A ∇u) v`. -/
theorem bilinearFormH1_apply_eq_setIntegral (data : DivergenceEllipticOperator Ω)
    (u v : DomainH1 Ω) :
    data.bilinearFormH1 u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
        (TauCeti.PDE.matrixBilinearForm (data.A x)
            (TauCeti.W1p.gradient v x) (TauCeti.W1p.gradient u x) +
          ⟪data.b x, TauCeti.W1p.gradient u x⟫_ℝ * TauCeti.W1p.value v x +
          data.c x * TauCeti.W1p.value u x * TauCeti.W1p.value v x) := by
  rw [bilinearFormH1_apply, TauCeti.PDE.energyFormH1_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply, TauCeti.PDE.jetField_apply,
    TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply]

/-- Explicit Bochner integral formula for `data.bilinearForm u v` on `H¹₀(Ω)`. -/
theorem bilinearForm_apply_eq_setIntegral (data : DivergenceEllipticOperator Ω)
    (u v : DomainH1Zero Ω) :
    data.bilinearForm u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
        (TauCeti.PDE.matrixBilinearForm (data.A x)
            (TauCeti.W1p.gradient (v : DomainH1 Ω) x)
            (TauCeti.W1p.gradient (u : DomainH1 Ω) x) +
          ⟪data.b x, TauCeti.W1p.gradient (u : DomainH1 Ω) x⟫_ℝ *
            TauCeti.W1p.value (v : DomainH1 Ω) x +
          data.c x * TauCeti.W1p.value (u : DomainH1 Ω) x *
            TauCeti.W1p.value (v : DomainH1 Ω) x) := by
  rw [bilinearForm_eq_bilinearFormH1, bilinearFormH1_apply_eq_setIntegral]

/-- Operator-norm bound `‖data.bilinearFormH1‖ ≤ Λ + β + γ` on `H¹(Ω)`. -/
theorem norm_bilinearFormH1_le (data : DivergenceEllipticOperator Ω) :
    ‖data.bilinearFormH1‖ ≤ data.Lam + data.beta + data.gamma := by
  rw [bilinearFormH1_def]
  refine TauCeti.PDE.norm_energyFormH1L_le_of_bounds data.memLp_energyIntegrand
    data.elliptic.upper_nonneg ?_ data.beta_nonneg data.gamma_nonneg data.boundB ?_
  · exact (ae_restrict_mem Ω.isOpen.measurableSet).mono fun _x hx ↦ data.elliptic.upper_bound hx
  · exact data.boundC.mono fun _x hcx ↦ by simpa [Real.norm_eq_abs] using hcx

/-- Continuity estimate `|B(u, v)| ≤ (Λ + β + γ) ‖u‖ ‖v‖` on `H¹(Ω)`. -/
theorem abs_bilinearFormH1_le (data : DivergenceEllipticOperator Ω) (u v : DomainH1 Ω) :
    |data.bilinearFormH1 u v| ≤ (data.Lam + data.beta + data.gamma) * ‖u‖ * ‖v‖ := by
  rw [bilinearFormH1_apply, ← Real.norm_eq_abs, mul_assoc]
  exact TauCeti.PDE.norm_energyFormH1_le_of_bounds data.elliptic.upper_nonneg
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun _x hx ↦ data.elliptic.upper_bound hx)
    data.boundB (data.boundC.mono fun _x hcx ↦ by simpa [Real.norm_eq_abs] using hcx) u v

/-- Continuity estimate `|B(u, v)| ≤ (Λ + β + γ) ‖u‖ ‖v‖` on `H¹₀(Ω)`. -/
theorem abs_bilinearForm_le (data : DivergenceEllipticOperator Ω) (u v : DomainH1Zero Ω) :
    |data.bilinearForm u v| ≤ (data.Lam + data.beta + data.gamma) * ‖u‖ * ‖v‖ := by
  rw [bilinearForm_eq_bilinearFormH1]
  exact data.abs_bilinearFormH1_le (u : DomainH1 Ω) (v : DomainH1 Ω)

/-- Operator-norm bound `‖data.bilinearForm‖ ≤ Λ + β + γ` on `H¹₀(Ω)`. -/
theorem norm_bilinearForm_le (data : DivergenceEllipticOperator Ω) :
    ‖data.bilinearForm‖ ≤ data.Lam + data.beta + data.gamma := by
  have hnonneg : 0 ≤ data.Lam + data.beta + data.gamma := by
    linarith [data.elliptic.upper_nonneg, data.beta_nonneg, data.gamma_nonneg]
  refine data.bilinearForm.opNorm_le_bound₂ hnonneg fun u v ↦ ?_
  simpa [Real.norm_eq_abs] using data.abs_bilinearForm_le u v

end DivergenceEllipticOperator

end EllipticData

/-! ### Divergence-Form Forcing in `H⁻¹(Ω)` and Weak Solutions -/

section Forcing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Divergence-form forcing functional in `H⁻¹(Ω) = StrongDual ℝ (DomainH1Zero Ω)` representing
`f - div F`: `v ↦ ∫_Ω f v + ∫_Ω ⟪F, ∇v⟫`. -/
def divergenceForcing (Ω : Opens E) (f : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (F : Lp E 2 (volume.restrict (Ω : Set E))) : StrongDual ℝ (DomainH1Zero Ω) :=
  TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Ω) 2 2 (f, F)

/-- Definition unfolding lemma for `divergenceForcing`. -/
theorem divergenceForcing_def (Ω : Opens E) (f : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (F : Lp E 2 (volume.restrict (Ω : Set E))) :
    divergenceForcing Ω f F =
      TauCeti.W1p0.divergencePairing (mu := volume) (Omega := Ω) 2 2 (f, F) := by
  rfl

/-- Integral evaluation formula for `divergenceForcing Ω f F v`. -/
@[simp]
theorem divergenceForcing_apply (Ω : Opens E) (f : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (F : Lp E 2 (volume.restrict (Ω : Set E))) (v : DomainH1Zero Ω) :
    divergenceForcing Ω f F v =
      (∫ x in (Ω : Set E), f x * TauCeti.W1p.value (v : DomainH1 Ω) x) +
        ∫ x in (Ω : Set E), ⟪F x, TauCeti.W1p.gradient (v : DomainH1 Ω) x⟫_ℝ :=
  TauCeti.W1p0.divergencePairing_apply (mu := volume) (Omega := Ω) 2 2 f F v

/-- Evaluation of `divergenceForcing` on a smooth compactly supported test function
`φ ∈ C_c^∞(Ω)`. -/
theorem divergenceForcing_apply_ofTestFunctionₗ (Ω : Opens E)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) (F : Lp E 2 (volume.restrict (Ω : Set E)))
    (φ : 𝓓(Ω, ℝ)) :
    divergenceForcing Ω f F
        ⟨TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ,
          TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ =
      (∫ x in (Ω : Set E), f x * φ x) +
        ∫ x in (Ω : Set E), ⟪F x, _root_.gradient (φ : E → ℝ) x⟫_ℝ :=
  TauCeti.W1p0.divergencePairing_apply_ofTestFunctionₗ
    (mu := volume) (Omega := Ω) 2 2 f F φ

/-- Pointwise dual pairing estimate `|⟨f - div F, v⟩| ≤ (‖f‖ + ‖F‖) ‖v‖`. -/
theorem abs_divergenceForcing_apply_le (Ω : Opens E)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) (F : Lp E 2 (volume.restrict (Ω : Set E)))
    (v : DomainH1Zero Ω) :
    |divergenceForcing Ω f F v| ≤ (‖f‖ + ‖F‖) * ‖v‖ := by
  rw [divergenceForcing_apply]
  have h1 : ∫ x in (Ω : Set E), f x * TauCeti.W1p.value (v : DomainH1 Ω) x =
      ⟪f, TauCeti.W1p.value (v : DomainH1 Ω)⟫_ℝ := by
    rw [L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp [RCLike.inner_apply, mul_comm])
  have h2 : ∫ x in (Ω : Set E), ⟪F x, TauCeti.W1p.gradient (v : DomainH1 Ω) x⟫_ℝ =
      ⟪F, TauCeti.W1p.gradient (v : DomainH1 Ω)⟫_ℝ :=
    (L2.inner_def F (TauCeti.W1p.gradient (v : DomainH1 Ω))).symm
  rw [h1, h2]
  have hb1 : |⟪f, TauCeti.W1p.value (v : DomainH1 Ω)⟫_ℝ| ≤ ‖f‖ * ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le (v : DomainH1 Ω)) (norm_nonneg f))
  have hb2 : |⟪F, TauCeti.W1p.gradient (v : DomainH1 Ω)⟫_ℝ| ≤ ‖F‖ * ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_gradient_le (v : DomainH1 Ω)) (norm_nonneg F))
  calc |⟪f, TauCeti.W1p.value (v : DomainH1 Ω)⟫_ℝ + ⟪F, TauCeti.W1p.gradient (v : DomainH1 Ω)⟫_ℝ|
      ≤ |⟪f, TauCeti.W1p.value (v : DomainH1 Ω)⟫_ℝ| +
          |⟪F, TauCeti.W1p.gradient (v : DomainH1 Ω)⟫_ℝ| := abs_add_le _ _
    _ ≤ ‖f‖ * ‖v‖ + ‖F‖ * ‖v‖ := add_le_add hb1 hb2
    _ = (‖f‖ + ‖F‖) * ‖v‖ := by ring

/-- Operator-norm bound `‖divergenceForcing Ω f F‖ ≤ ‖f‖ + ‖F‖` in `H⁻¹(Ω)`. -/
theorem norm_divergenceForcing_le (Ω : Opens E)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) (F : Lp E 2 (volume.restrict (Ω : Set E))) :
    ‖divergenceForcing Ω f F‖ ≤ ‖f‖ + ‖F‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg f) (norm_nonneg F)) fun v ↦ by
    simpa [Real.norm_eq_abs] using abs_divergenceForcing_apply_le Ω f F v

/-- Pure `L²(Ω)` forcing functional `v ↦ ∫_Ω f v` in `H⁻¹(Ω)`, defined as
`divergenceForcing Ω f 0`. -/
def l2Forcing (Ω : Opens E) (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    StrongDual ℝ (DomainH1Zero Ω) :=
  divergenceForcing Ω f 0

/-- Definition unfolding lemma for `l2Forcing`. -/
theorem l2Forcing_def (Ω : Opens E) (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    l2Forcing Ω f = divergenceForcing Ω f 0 := by
  rfl

/-- Evaluation formula `l2Forcing Ω f v = ∫_Ω f(x) v(x) dx`. -/
@[simp]
theorem l2Forcing_apply (Ω : Opens E) (f : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (v : DomainH1Zero Ω) :
    l2Forcing Ω f v = ∫ x in (Ω : Set E), f x * TauCeti.W1p.value (v : DomainH1 Ω) x := by
  rw [l2Forcing_def, divergenceForcing_apply]
  have hzero : ∫ x in (Ω : Set E),
      ⟪(0 : Lp E 2 (volume.restrict (Ω : Set E))) x,
        TauCeti.W1p.gradient (v : DomainH1 Ω) x⟫_ℝ = 0 := by
    have hcoe : (0 : Lp E 2 (volume.restrict (Ω : Set E))) =ᵐ[volume.restrict (Ω : Set E)] 0 :=
      Lp.coeFn_zero E 2 (volume.restrict (Ω : Set E))
    calc ∫ x in (Ω : Set E),
            ⟪(0 : Lp E 2 (volume.restrict (Ω : Set E))) x,
              TauCeti.W1p.gradient (v : DomainH1 Ω) x⟫_ℝ
        = ∫ _x in (Ω : Set E), (0 : ℝ) := by
          refine integral_congr_ae ?_
          filter_upwards [hcoe] with x hx
          rw [hx, Pi.zero_apply, inner_zero_left]
      _ = 0 := by simp
  rw [hzero, add_zero]

/-- Operator-norm bound `‖l2Forcing Ω f‖ ≤ ‖f‖` in `H⁻¹(Ω)`. -/
theorem norm_l2Forcing_le (Ω : Opens E) (f : Lp ℝ 2 (volume.restrict (Ω : Set E))) :
    ‖l2Forcing Ω f‖ ≤ ‖f‖ := by
  rw [l2Forcing_def]
  simpa using norm_divergenceForcing_le Ω f 0

/-- An almost-everywhere nonnegative `L²(Ω)` forcing yields a nonnegative functional on
nonnegative test functions in `H¹₀(Ω)`. -/
theorem l2Forcing_nonneg_of_ae_nonneg (Ω : Opens E)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set E))}
    (hf : ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ f x)
    {v : DomainH1Zero Ω}
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set E), 0 ≤ TauCeti.W1p.value (v : DomainH1 Ω) x) :
    0 ≤ l2Forcing Ω f v := by
  rw [l2Forcing_apply]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hf, hv] with x hfx hvx
  exact mul_nonneg hfx hvx

end Forcing

/-! ### Weak Solution Predicate and Formulations -/

section WeakSolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Opens (EuclideanSpace ℝ ι)}

omit [DecidableEq ι] in
/-- `l2Forcing Ω f` agrees with `TauCeti.PDE.dirichletForcing f` on Euclidean domains. -/
theorem l2Forcing_eq_dirichletForcing (Ω : Opens (EuclideanSpace ℝ ι))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))) :
    l2Forcing Ω f = TauCeti.PDE.dirichletForcing f := by
  ext v
  rw [l2Forcing_apply, TauCeti.PDE.dirichletForcing_apply_eq_setIntegral]

/-- Weak solution predicate for the homogeneous Dirichlet problem `L u = ℓ` in `Ω`, `u ∈ H¹₀(Ω)`,
where `ℓ ∈ H⁻¹(Ω)`: `B(u, v) = ℓ v` for every test function `v ∈ H¹₀(Ω)`. -/
def IsDirichletWeakSolution (data : DivergenceEllipticOperator Ω)
    (ℓ : StrongDual ℝ (DomainH1Zero Ω)) (u : DomainH1Zero Ω) : Prop :=
  ∀ v : DomainH1Zero Ω, data.bilinearForm u v = ℓ v

/-- Unfolding characterization of `IsDirichletWeakSolution`. -/
theorem isDirichletWeakSolution_def (data : DivergenceEllipticOperator Ω)
    (ℓ : StrongDual ℝ (DomainH1Zero Ω)) (u : DomainH1Zero Ω) :
    IsDirichletWeakSolution data ℓ u ↔ ∀ v : DomainH1Zero Ω, data.bilinearForm u v = ℓ v :=
  Iff.rfl

/-- Density equivalence: `u ∈ H¹₀(Ω)` is a weak solution of `L u = ℓ` if and only if
`B(u, φ) = ℓ φ` holds for every compactly supported smooth test function `φ ∈ C_c^∞(Ω)`. -/
theorem isDirichletWeakSolution_iff_forall_testFunction (data : DivergenceEllipticOperator Ω)
    (ℓ : StrongDual ℝ (DomainH1Zero Ω)) (u : DomainH1Zero Ω) :
    IsDirichletWeakSolution data ℓ u ↔
      ∀ φ : 𝓓(Ω, ℝ),
        data.bilinearForm u ⟨ofTestFunction Ω φ, ofTestFunction_mem_domainH1Zero Ω φ⟩ =
          ℓ ⟨ofTestFunction Ω φ, ofTestFunction_mem_domainH1Zero Ω φ⟩ := by
  refine ⟨fun hu φ ↦ hu ⟨ofTestFunction Ω φ, ofTestFunction_mem_domainH1Zero Ω φ⟩, fun hφ v ↦ ?_⟩
  let K : Set (DomainH1Zero Ω) := {w : DomainH1Zero Ω | data.bilinearForm u w = ℓ w}
  have hK : IsClosed K := isClosed_eq (data.bilinearForm u).continuous ℓ.continuous
  have hclosed : IsClosed ((Subtype.val : DomainH1Zero Ω → DomainH1 Ω) '' K) :=
    (domainH1ZeroSubmodule Ω).isClosed.isClosedEmbedding_subtypeVal.isClosedMap K hK
  have hrange : Set.range (ofTestFunction Ω) ⊆
      (Subtype.val : DomainH1Zero Ω → DomainH1 Ω) '' K := by
    rintro _ ⟨φ, rfl⟩
    exact ⟨⟨ofTestFunction Ω φ, ofTestFunction_mem_domainH1Zero Ω φ⟩, hφ φ, rfl⟩
  have hcl : (domainH1ZeroSubmodule Ω : Set (DomainH1 Ω)) ⊆
      (Subtype.val : DomainH1Zero Ω → DomainH1 Ω) '' K := by
    rw [coe_domainH1ZeroSubmodule_eq_closure]
    exact closure_minimal hrange hclosed
  obtain ⟨w, hwK, hwval⟩ := hcl v.2
  have hwv : w = v := Subtype.ext hwval
  rw [← hwv]
  exact hwK

/-- Explicit integral formulation of `IsDirichletWeakSolution` for divergence-form forcing
`f - div F`: `-div(A ∇u) + b · ∇u + c u = f - div F` in the weak sense on `H¹₀(Ω)`. -/
theorem isDirichletWeakSolution_divergence_iff (data : DivergenceEllipticOperator Ω)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))))
    (F : Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))))
    (u : DomainH1Zero Ω) :
    IsDirichletWeakSolution data (divergenceForcing Ω f F) u ↔
      ∀ v : DomainH1Zero Ω,
        (∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
          (TauCeti.PDE.matrixBilinearForm (data.A x)
              (TauCeti.W1p.gradient (v : DomainH1 Ω) x)
              (TauCeti.W1p.gradient (u : DomainH1 Ω) x) +
            ⟪data.b x, TauCeti.W1p.gradient (u : DomainH1 Ω) x⟫_ℝ *
              TauCeti.W1p.value (v : DomainH1 Ω) x +
            data.c x * TauCeti.W1p.value (u : DomainH1 Ω) x *
              TauCeti.W1p.value (v : DomainH1 Ω) x)) =
        (∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
          f x * TauCeti.W1p.value (v : DomainH1 Ω) x) +
          ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
            ⟪F x, TauCeti.W1p.gradient (v : DomainH1 Ω) x⟫_ℝ := by
  simp only [isDirichletWeakSolution_def,
    DivergenceEllipticOperator.bilinearForm_apply_eq_setIntegral, divergenceForcing_apply]

/-- Bridge to `TauCeti.PDE.IsWeakSolutionDirichlet` for pure `L²(Ω)` forcing. -/
theorem isDirichletWeakSolution_l2Forcing_iff_tauCeti (data : DivergenceEllipticOperator Ω)
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))) (u : DomainH1Zero Ω) :
    IsDirichletWeakSolution data (l2Forcing Ω f) u ↔
      TauCeti.PDE.IsWeakSolutionDirichlet data.A data.b data.c f u := by
  simp only [isDirichletWeakSolution_def, DivergenceEllipticOperator.bilinearForm_apply,
    l2Forcing_apply, TauCeti.PDE.isWeakSolutionDirichlet_iff]

end WeakSolution

/-! ### Gårding Inequality and Coercivity Criteria -/

section Coercivity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Opens (EuclideanSpace ℝ ι)}

/-- **Gårding inequality with a reaction lower bound `c_min`**: if `c(x) ≥ c_min` a.e. on `Ω`,
then `(λ/2) ‖∇v‖² + (c_min - β²/(2λ)) ‖v‖² ≤ B(v, v)` for every `v ∈ H¹(Ω)`. -/
theorem garding_inequality_of_mass_lower_bound (data : DivergenceEllipticOperator Ω) {c_min : ℝ}
    (hc_min : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)), c_min ≤ data.c x)
    (v : DomainH1 Ω) :
    (data.lam / 2) * ‖TauCeti.W1p.gradient v‖ ^ 2 +
      (c_min - data.beta ^ 2 / (2 * data.lam)) * ‖TauCeti.W1p.value v‖ ^ 2 ≤
        data.bilinearFormH1 v v := by
  have hgrad := TauCeti.PDE.integrable_norm_jetField_snd_sq v
  have hval := TauCeti.PDE.integrable_jetField_fst_sq v
  have hlower := (hgrad.const_mul (data.lam / 2)).add
    (hval.const_mul (c_min - data.beta ^ 2 / (2 * data.lam)))
  have henergy := TauCeti.PDE.integrable_energyIntegrand_jetField data.memLp_energyIntegrand v v
  have hha : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      ∀ ξ : EuclideanSpace ℝ ι, data.lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ Matrix.mulVec (data.A x) ξ := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx ξ
    simpa [Matrix.toQuadraticForm'_apply] using data.elliptic.lower_bound hx ξ
  have key := TauCeti.PDE.garding_energyFormIntegral_self_of_mass_lower_bound_of_bounds
    (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))
    (a := data.A) (b := data.b) (c := data.c) (U := TauCeti.PDE.jetField v)
    data.elliptic.pos hha data.boundB hc_min hlower henergy
  rw [data.bilinearFormH1_apply, TauCeti.PDE.energyFormH1_def,
    ← TauCeti.PDE.energyFormIntegral_def]
  refine le_trans (le_of_eq ?_) key
  rw [integral_add (hgrad.const_mul _) (hval.const_mul _), integral_const_mul, integral_const_mul,
    TauCeti.PDE.integral_norm_jetField_snd_sq_eq_norm_gradient_sq,
    TauCeti.PDE.integral_jetField_fst_sq_eq_norm_value_sq]

/-- **Gårding inequality on `H¹₀(Ω)`**:
`(λ/2) ‖∇v‖² - (β²/(2λ) + γ) ‖v‖² ≤ B(v, v)` for every `v ∈ H¹₀(Ω)`. -/
theorem garding_inequality (data : DivergenceEllipticOperator Ω) (v : DomainH1Zero Ω) :
    (data.lam / 2) * ‖TauCeti.W1p.gradient (v : DomainH1 Ω)‖ ^ 2 -
      (data.beta ^ 2 / (2 * data.lam) + data.gamma) *
        ‖TauCeti.W1p.value (v : DomainH1 Ω)‖ ^ 2 ≤ data.bilinearForm v v := by
  have hc_min : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)), -data.gamma ≤ data.c x :=
    data.boundC.mono fun _x hcx ↦ neg_le_of_abs_le hcx
  have h := garding_inequality_of_mass_lower_bound data hc_min (v : DomainH1 Ω)
  rw [data.bilinearForm_eq_bilinearFormH1]
  linarith

/-- Explicit diagonal coercivity bound in the zero-drift, nonnegative-reaction Poincaré regime:
`(λ / (C_P² + 1)) ‖v‖² ≤ B(v, v)` for every `v ∈ H¹₀(Ω)`. -/
theorem zero_drift_poincare_lower_bound (data : DivergenceEllipticOperator Ω)
    (hb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)), data.b x = 0)
    (hc : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)), 0 ≤ data.c x)
    {C_P : ℝ}
    (hPoinc : ∀ v : DomainH1Zero Ω,
      ‖TauCeti.W1p.value (v : DomainH1 Ω)‖ ≤ C_P * ‖TauCeti.W1p.gradient (v : DomainH1 Ω)‖)
    (v : DomainH1Zero Ω) :
    (data.lam / (C_P ^ 2 + 1)) * ‖v‖ ^ 2 ≤ data.bilinearForm v v := by
  have hha : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      ∀ ξ : EuclideanSpace ℝ ι, data.lam * ‖ξ‖ ^ 2 ≤ ξ ⬝ᵥ Matrix.mulVec (data.A x) ξ := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx ξ
    simpa [Matrix.toQuadraticForm'_apply] using data.elliptic.lower_bound hx ξ
  have henergy_b := TauCeti.PDE.integrable_energyIntegrand_jetField
    data.memLp_energyIntegrand (v : DomainH1 Ω) (v : DomainH1 Ω)
  have henergy_zero : Integrable
      (fun x ↦ TauCeti.PDE.energyIntegrand (data.A x) 0 (data.c x)
        (TauCeti.PDE.jetField (v : DomainH1 Ω) x) (TauCeti.PDE.jetField (v : DomainH1 Ω) x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ ι))) := by
    refine henergy_b.congr ?_
    filter_upwards [hb] with x hbx
    simp [hbx]
  have hgrad_bound : data.lam * ‖TauCeti.W1p.gradient (v : DomainH1 Ω)‖ ^ 2 ≤
      data.bilinearForm v v := by
    have key := TauCeti.PDE.integral_mul_norm_snd_sq_le_energyFormIntegral_zero_drift_self
      (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))
      (a := data.A) (c := data.c) (U := TauCeti.PDE.jetField (v : DomainH1 Ω))
      hha hc ((TauCeti.PDE.integrable_norm_jetField_snd_sq (v : DomainH1 Ω)).const_mul data.lam)
      henergy_zero
    rw [integral_const_mul, TauCeti.PDE.integral_norm_jetField_snd_sq_eq_norm_gradient_sq] at key
    rw [data.bilinearForm_apply, TauCeti.PDE.energyFormH1_def,
      ← TauCeti.PDE.energyFormIntegral_def]
    refine key.trans_eq ?_
    exact TauCeti.PDE.energyFormIntegral_congr_ae _ _ _ _ _ _
      EventuallyEq.rfl (hb.mono fun _x hx ↦ hx.symm) EventuallyEq.rfl EventuallyEq.rfl
      EventuallyEq.rfl
  have hnorm := norm_sq_le_mul_norm_gradient_sq_of_poincare (hPoinc v)
  have hden : 0 < C_P ^ 2 + 1 := by positivity
  calc (data.lam / (C_P ^ 2 + 1)) * ‖v‖ ^ 2
      ≤ (data.lam / (C_P ^ 2 + 1)) *
          ((C_P ^ 2 + 1) * ‖TauCeti.W1p.gradient (v : DomainH1 Ω)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm (div_nonneg data.elliptic.pos.le hden.le)
    _ = data.lam * ‖TauCeti.W1p.gradient (v : DomainH1 Ω)‖ ^ 2 := by
        field_simp
    _ ≤ data.bilinearForm v v := hgrad_bound

/-- Coercivity on `H¹₀(Ω)` under zero drift (`b = 0` a.e.), nonnegative reaction (`c ≥ 0` a.e.),
and a Poincaré inequality `‖v‖_{L²} ≤ C_P ‖∇v‖_{L²}`. -/
theorem isCoercive_of_zero_drift_poincare (data : DivergenceEllipticOperator Ω)
    (hb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)), data.b x = 0)
    (hc : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)), 0 ≤ data.c x)
    {C_P : ℝ}
    (hPoinc : ∀ v : DomainH1Zero Ω,
      ‖TauCeti.W1p.value (v : DomainH1 Ω)‖ ≤ C_P * ‖TauCeti.W1p.gradient (v : DomainH1 Ω)‖) :
    IsCoercive data.bilinearForm := by
  have hpos : 0 < data.lam / (C_P ^ 2 + 1) := div_pos data.elliptic.pos (by positivity)
  refine ⟨data.lam / (C_P ^ 2 + 1), hpos, fun v ↦ ?_⟩
  simpa [sq, mul_assoc] using zero_drift_poincare_lower_bound data hb hc hPoinc v

/-- Coercivity on `H¹₀(Ω)` for zero drift and nonnegative reaction when
`Ω ⊆ B(z, R) ⊆ ℝ^{n+1}`. -/
theorem isCoercive_of_zero_drift_subset_ball {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (data : DivergenceEllipticOperator Ω)
    (hb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), data.b x = 0)
    (hc : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), 0 ≤ data.c x)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R) :
    IsCoercive data.bilinearForm :=
  isCoercive_of_zero_drift_poincare data hb hc
    (fun v ↦ norm_value_le_mul_norm_gradient_of_subset_ball hball v)

/-- Coercivity on `H¹₀(Ω)` for zero drift and nonnegative reaction on any bounded open set
`Ω ⊆ ℝ^d` (`d ≥ 1`). -/
theorem isCoercive_of_zero_drift_isBounded {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (data : DivergenceEllipticOperator Ω)
    (hb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), data.b x = 0)
    (hc : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ data.c x)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCoercive data.bilinearForm := by
  obtain ⟨C_P, _, hPoinc⟩ := exists_poincare_const_of_isBounded hΩ
  exact isCoercive_of_zero_drift_poincare data hb hc hPoinc

/-- Explicit diagonal coercivity bound on all of `H¹(Ω)` (no boundedness of `Ω` required) under
zero drift and a strict reaction floor `c(x) ≥ c₀ > 0` a.e.:
`min λ c₀ · ‖v‖² ≤ B(v, v)`. -/
theorem mass_lower_bound_coercive_bound (data : DivergenceEllipticOperator Ω)
    (hb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)), data.b x = 0)
    {c₀ : ℝ} (hc : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)), c₀ ≤ data.c x)
    (v : DomainH1 Ω) :
    min data.lam c₀ * ‖v‖ ^ 2 ≤ data.bilinearFormH1 v v := by
  have hgrad := TauCeti.PDE.integrable_norm_jetField_snd_sq v
  have hval := TauCeti.PDE.integrable_jetField_fst_sq v
  have hlower := (hgrad.const_mul data.lam).add (hval.const_mul c₀)
  have henergy := TauCeti.PDE.integrable_energyIntegrand_jetField data.memLp_energyIntegrand v v
  have hstep : data.lam * ‖TauCeti.W1p.gradient v‖ ^ 2 + c₀ * ‖TauCeti.W1p.value v‖ ^ 2 ≤
      data.bilinearFormH1 v v := by
    rw [data.bilinearFormH1_apply, TauCeti.PDE.energyFormH1_def]
    have hsplit :
        data.lam * ‖TauCeti.W1p.gradient v‖ ^ 2 + c₀ * ‖TauCeti.W1p.value v‖ ^ 2 =
          ∫ x in (Ω : Set (EuclideanSpace ℝ ι)),
            (data.lam * ‖(TauCeti.PDE.jetField v x).2‖ ^ 2 +
              c₀ * (TauCeti.PDE.jetField v x).1 ^ 2) := by
      rw [integral_add (hgrad.const_mul _) (hval.const_mul _), integral_const_mul,
        integral_const_mul, TauCeti.PDE.integral_norm_jetField_snd_sq_eq_norm_gradient_sq,
        TauCeti.PDE.integral_jetField_fst_sq_eq_norm_value_sq]
    rw [hsplit]
    refine integral_mono_ae hlower henergy ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hb, hc] with x hx hbx hcx
    rw [TauCeti.PDE.energyIntegrand_self, hbx, inner_zero_left, zero_mul, add_zero]
    exact add_le_add (data.elliptic.lower_bound hx _)
      (mul_le_mul_of_nonneg_right hcx (sq_nonneg _))
  refine le_trans ?_ hstep
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, mul_add, add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))

/-- Coercivity on the full Sobolev space `H¹(Ω)` under zero drift and a strict reaction floor
`c ≥ c₀ > 0` a.e., on an arbitrary open set `Ω ⊆ ℝ^ι`. -/
theorem isCoercive_bilinearFormH1_of_mass_lower_bound (data : DivergenceEllipticOperator Ω)
    (hb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)), data.b x = 0)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hc : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)), c₀ ≤ data.c x) :
    IsCoercive data.bilinearFormH1 := by
  refine ⟨min data.lam c₀, lt_min data.elliptic.pos hc₀, fun v ↦ ?_⟩
  simpa [sq, mul_assoc] using mass_lower_bound_coercive_bound data hb hc v

/-- Coercivity on `H¹₀(Ω)` under zero drift and a strict reaction floor `c ≥ c₀ > 0` a.e.,
valid on an arbitrary open set `Ω ⊆ ℝ^ι` without boundedness assumptions. -/
theorem isCoercive_of_mass_lower_bound (data : DivergenceEllipticOperator Ω)
    (hb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)), data.b x = 0)
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hc : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)), c₀ ≤ data.c x) :
    IsCoercive data.bilinearForm := by
  refine ⟨min data.lam c₀, lt_min data.elliptic.pos hc₀, fun v ↦ ?_⟩
  rw [data.bilinearForm_eq_bilinearFormH1]
  simpa [sq, mul_assoc] using mass_lower_bound_coercive_bound data hb hc (v : DomainH1 Ω)

/-- Explicit diagonal coercivity bound in the general nonsymmetric Poincaré small-drift regime:
if `c ≥ c_min` a.e., `‖v‖_{L²} ≤ C_P ‖∇v‖_{L²}`, and
`(β²/(2λ) - c_min) C_P² < λ/2`, then
`((λ/2 - max (β²/(2λ) - c_min) 0 · C_P²) / (C_P² + 1)) ‖v‖² ≤ B(v, v)`. -/
theorem small_drift_poincare_lower_bound (data : DivergenceEllipticOperator Ω) {c_min C_P : ℝ}
    (hc_min : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)), c_min ≤ data.c x)
    (hPoinc : ∀ v : DomainH1Zero Ω,
      ‖TauCeti.W1p.value (v : DomainH1 Ω)‖ ≤ C_P * ‖TauCeti.W1p.gradient (v : DomainH1 Ω)‖)
    (hsmall : (data.beta ^ 2 / (2 * data.lam) - c_min) * C_P ^ 2 < data.lam / 2)
    (v : DomainH1Zero Ω) :
    ((data.lam / 2 - max (data.beta ^ 2 / (2 * data.lam) - c_min) 0 * C_P ^ 2) /
        (C_P ^ 2 + 1)) * ‖v‖ ^ 2 ≤ data.bilinearForm v v := by
  let κ : ℝ := max (data.beta ^ 2 / (2 * data.lam) - c_min) 0
  change ((data.lam / 2 - κ * C_P ^ 2) / (C_P ^ 2 + 1)) * ‖v‖ ^ 2 ≤ data.bilinearForm v v
  have hκ_nonneg : 0 ≤ κ := le_max_right _ _
  have hκ_ge : data.beta ^ 2 / (2 * data.lam) - c_min ≤ κ := le_max_left _ _
  have hnum_pos : 0 < data.lam / 2 - κ * C_P ^ 2 := by
    rcases le_total (data.beta ^ 2 / (2 * data.lam) - c_min) 0 with hle | hge
    · have hκ0 : κ = 0 := max_eq_right hle
      rw [hκ0, zero_mul, sub_zero]
      exact half_pos data.elliptic.pos
    · have hκeq : κ = data.beta ^ 2 / (2 * data.lam) - c_min := max_eq_left hge
      rw [hκeq]
      linarith
  have hgard := garding_inequality_of_mass_lower_bound data hc_min (v : DomainH1 Ω)
  have hval_sq : ‖TauCeti.W1p.value (v : DomainH1 Ω)‖ ^ 2 ≤
      C_P ^ 2 * ‖TauCeti.W1p.gradient (v : DomainH1 Ω)‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hPoinc v) 2
    simpa [mul_pow] using hsq
  have hgrad_bound : (data.lam / 2 - κ * C_P ^ 2) * ‖TauCeti.W1p.gradient (v : DomainH1 Ω)‖ ^ 2 ≤
      data.bilinearForm v v := by
    rw [data.bilinearForm_eq_bilinearFormH1]
    have h1 : -κ * ‖TauCeti.W1p.value (v : DomainH1 Ω)‖ ^ 2 ≤
        (c_min - data.beta ^ 2 / (2 * data.lam)) * ‖TauCeti.W1p.value (v : DomainH1 Ω)‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      linarith
    have h2 : κ * ‖TauCeti.W1p.value (v : DomainH1 Ω)‖ ^ 2 ≤
        κ * (C_P ^ 2 * ‖TauCeti.W1p.gradient (v : DomainH1 Ω)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hval_sq hκ_nonneg
    linarith
  have hnorm := norm_sq_le_mul_norm_gradient_sq_of_poincare (hPoinc v)
  have hden : 0 < C_P ^ 2 + 1 := by positivity
  calc ((data.lam / 2 - κ * C_P ^ 2) / (C_P ^ 2 + 1)) * ‖v‖ ^ 2
      ≤ ((data.lam / 2 - κ * C_P ^ 2) / (C_P ^ 2 + 1)) *
          ((C_P ^ 2 + 1) * ‖TauCeti.W1p.gradient (v : DomainH1 Ω)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm (div_nonneg hnum_pos.le hden.le)
    _ = (data.lam / 2 - κ * C_P ^ 2) * ‖TauCeti.W1p.gradient (v : DomainH1 Ω)‖ ^ 2 := by
        field_simp
    _ ≤ data.bilinearForm v v := hgrad_bound

/-- Coercivity on `H¹₀(Ω)` in the general nonsymmetric Poincaré small-drift regime
`c ≥ c_min` a.e. with `(β²/(2λ) - c_min) C_P² < λ/2`. -/
theorem isCoercive_of_small_drift_poincare (data : DivergenceEllipticOperator Ω) {c_min C_P : ℝ}
    (hc_min : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)), c_min ≤ data.c x)
    (hPoinc : ∀ v : DomainH1Zero Ω,
      ‖TauCeti.W1p.value (v : DomainH1 Ω)‖ ≤ C_P * ‖TauCeti.W1p.gradient (v : DomainH1 Ω)‖)
    (hsmall : (data.beta ^ 2 / (2 * data.lam) - c_min) * C_P ^ 2 < data.lam / 2) :
    IsCoercive data.bilinearForm := by
  have hnum_pos :
      0 < data.lam / 2 - max (data.beta ^ 2 / (2 * data.lam) - c_min) 0 * C_P ^ 2 := by
    rcases le_total (data.beta ^ 2 / (2 * data.lam) - c_min) 0 with hle | hge
    · rw [max_eq_right hle, zero_mul, sub_zero]
      exact half_pos data.elliptic.pos
    · rw [max_eq_left hge]
      linarith
  have hpos :
      0 < (data.lam / 2 - max (data.beta ^ 2 / (2 * data.lam) - c_min) 0 * C_P ^ 2) /
        (C_P ^ 2 + 1) :=
    div_pos hnum_pos (by positivity)
  refine ⟨_, hpos, fun v ↦ ?_⟩
  simpa [sq, mul_assoc] using small_drift_poincare_lower_bound data hc_min hPoinc hsmall v

/-- Coercivity on `H¹₀(Ω)` in the nonsymmetric small-drift regime for a ball-contained domain
`Ω ⊆ B(z, R) ⊆ ℝ^{n+1}` with reaction floor `c ≥ c_min` a.e. -/
theorem isCoercive_of_small_drift_subset_ball {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (data : DivergenceEllipticOperator Ω)
    {c_min : ℝ}
    (hc_min : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      c_min ≤ data.c x)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (hsmall : (data.beta ^ 2 / (2 * data.lam) - c_min) * (2 * R) ^ 2 < data.lam / 2) :
    IsCoercive data.bilinearForm :=
  isCoercive_of_small_drift_poincare data hc_min
    (fun v ↦ norm_value_le_mul_norm_gradient_of_subset_ball hball v) hsmall

/-- Specialization of `isCoercive_of_small_drift_subset_ball` for nonnegative reaction `c ≥ 0`
a.e. under the direct small-drift condition `2 β R < λ` (`0 ≤ R`). -/
theorem isCoercive_of_small_drift_nonneg_subset_ball {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} (data : DivergenceEllipticOperator Ω)
    (hc : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), 0 ≤ data.c x)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 ≤ R)
    (hball : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R)
    (hsmall : data.beta * (2 * R) < data.lam) :
    IsCoercive data.bilinearForm := by
  have hlam : 0 < data.lam := data.elliptic.pos
  have hprod : 0 ≤ data.beta * (2 * R) := mul_nonneg data.beta_nonneg (by linarith)
  have hsq : (data.beta * (2 * R)) ^ 2 < data.lam ^ 2 := by nlinarith
  have hsmall' : (data.beta ^ 2 / (2 * data.lam) - 0) * (2 * R) ^ 2 < data.lam / 2 := by
    rw [sub_zero, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  exact isCoercive_of_small_drift_subset_ball data hc hball hsmall'

end Coercivity

/-! ### Lax–Milgram Well-Posedness and A Priori Energy Stability -/

section LaxMilgram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Opens (EuclideanSpace ℝ ι)}

/-- **Lax–Milgram existence and uniqueness** for `IsDirichletWeakSolution` with arbitrary
`H⁻¹(Ω)` forcing `ℓ`. -/
theorem existsUnique_isDirichletWeakSolution {data : DivergenceEllipticOperator Ω}
    (hC : IsCoercive data.bilinearForm) (ℓ : StrongDual ℝ (DomainH1Zero Ω)) :
    ∃! u : DomainH1Zero Ω, IsDirichletWeakSolution data ℓ u :=
  hC.existsUnique_forall_eq ℓ

/-- Continuous linear solution operator `H⁻¹(Ω) →L[ℝ] H¹₀(Ω)` induced by Lax–Milgram for coercive
elliptic data. -/
def weakSolutionL {data : DivergenceEllipticOperator Ω} (hC : IsCoercive data.bilinearForm) :
    StrongDual ℝ (DomainH1Zero Ω) →L[ℝ] DomainH1Zero Ω :=
  hC.solutionOfFunctional

/-- Definition unfolding lemma for `weakSolutionL`. -/
theorem weakSolutionL_def {data : DivergenceEllipticOperator Ω}
    (hC : IsCoercive data.bilinearForm) :
    weakSolutionL hC = hC.solutionOfFunctional := by
  rfl

/-- `weakSolutionL hC ℓ` is a Dirichlet weak solution for forcing `ℓ`. -/
theorem isDirichletWeakSolution_weakSolutionL {data : DivergenceEllipticOperator Ω}
    (hC : IsCoercive data.bilinearForm) (ℓ : StrongDual ℝ (DomainH1Zero Ω)) :
    IsDirichletWeakSolution data ℓ (weakSolutionL hC ℓ) :=
  hC.apply_solutionOfFunctional_eq ℓ

/-- Uniqueness characterization: every Dirichlet weak solution equals `weakSolutionL hC ℓ`. -/
theorem eq_weakSolutionL {data : DivergenceEllipticOperator Ω} (hC : IsCoercive data.bilinearForm)
    {ℓ : StrongDual ℝ (DomainH1Zero Ω)} {u : DomainH1Zero Ω}
    (hu : IsDirichletWeakSolution data ℓ u) :
    u = weakSolutionL hC ℓ :=
  hC.eq_solutionOfFunctional hu

/-- **A priori energy stability estimate**: if `C ‖v‖² ≤ B(v, v)` with `C > 0` and `u` solves
`B(u, ·) = ℓ`, then `‖u‖_{H¹} ≤ ‖ℓ‖_{H⁻¹} / C`. -/
theorem norm_le_of_isDirichletWeakSolution {data : DivergenceEllipticOperator Ω} {C : ℝ}
    (hC : 0 < C) (hlower : ∀ v : DomainH1Zero Ω, C * ‖v‖ ^ 2 ≤ data.bilinearForm v v)
    {ℓ : StrongDual ℝ (DomainH1Zero Ω)} {u : DomainH1Zero Ω}
    (hu : IsDirichletWeakSolution data ℓ u) :
    ‖u‖ ≤ ‖ℓ‖ / C := by
  have hkey : C * ‖u‖ ^ 2 ≤ ‖ℓ‖ * ‖u‖ :=
    ((hlower u).trans_eq (hu u)).trans ((le_abs_self _).trans (by
      simpa [Real.norm_eq_abs] using ℓ.le_opNorm u))
  rcases eq_or_lt_of_le (norm_nonneg u) with hzero | hpos
  · rw [← hzero]
    exact div_nonneg (norm_nonneg ℓ) hC.le
  · rw [le_div_iff₀ hC]
    nlinarith

/-- Operator-norm bound `‖weakSolutionL hcoercive‖ ≤ C⁻¹` from an explicit coercivity constant
`C > 0`. -/
theorem norm_weakSolutionL_le {data : DivergenceEllipticOperator Ω} {C : ℝ} (hC : 0 < C)
    (hlower : ∀ v : DomainH1Zero Ω, C * ‖v‖ ^ 2 ≤ data.bilinearForm v v)
    (hcoercive : IsCoercive data.bilinearForm) :
    ‖weakSolutionL hcoercive‖ ≤ C⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hC.le) fun ℓ ↦ ?_
  have h := norm_le_of_isDirichletWeakSolution hC hlower
    (isDirichletWeakSolution_weakSolutionL hcoercive ℓ)
  simpa [div_eq_mul_inv, mul_comm] using h

/-- **A priori energy stability for divergence-form forcing `f - div F`**:
`‖u‖_{H¹} ≤ (‖f‖_{L²} + ‖F‖_{L²}) / C`. -/
theorem norm_le_of_isDirichletWeakSolution_divergence {data : DivergenceEllipticOperator Ω} {C : ℝ}
    (hC : 0 < C) (hlower : ∀ v : DomainH1Zero Ω, C * ‖v‖ ^ 2 ≤ data.bilinearForm v v)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))}
    {F : Lp (EuclideanSpace ℝ ι) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))}
    {u : DomainH1Zero Ω} (hu : IsDirichletWeakSolution data (divergenceForcing Ω f F) u) :
    ‖u‖ ≤ (‖f‖ + ‖F‖) / C :=
  (norm_le_of_isDirichletWeakSolution hC hlower hu).trans
    (div_le_div_of_nonneg_right (norm_divergenceForcing_le Ω f F) hC.le)

/-- **Continuous dependence on forcing**:
`‖u₁ - u₂‖_{H¹} ≤ ‖ℓ₁ - ℓ₂‖_{H⁻¹} / C`. -/
theorem norm_sub_le_of_isDirichletWeakSolution {data : DivergenceEllipticOperator Ω} {C : ℝ}
    (hC : 0 < C) (hlower : ∀ v : DomainH1Zero Ω, C * ‖v‖ ^ 2 ≤ data.bilinearForm v v)
    {ℓ₁ ℓ₂ : StrongDual ℝ (DomainH1Zero Ω)} {u₁ u₂ : DomainH1Zero Ω}
    (hu₁ : IsDirichletWeakSolution data ℓ₁ u₁) (hu₂ : IsDirichletWeakSolution data ℓ₂ u₂) :
    ‖u₁ - u₂‖ ≤ ‖ℓ₁ - ℓ₂‖ / C := by
  have hdiff : IsDirichletWeakSolution data (ℓ₁ - ℓ₂) (u₁ - u₂) := fun v ↦ by
    have h1 : TauCeti.PDE.energyFormH1 data.A data.b data.c (u₁ : DomainH1 Ω) (v : DomainH1 Ω) =
        ℓ₁ v := (data.bilinearForm_apply u₁ v).symm.trans (hu₁ v)
    have h2 : TauCeti.PDE.energyFormH1 data.A data.b data.c (u₂ : DomainH1 Ω) (v : DomainH1 Ω) =
        ℓ₂ v := (data.bilinearForm_apply u₂ v).symm.trans (hu₂ v)
    have hlin := TauCeti.PDE.energyFormH1_sub_left data.memLp_energyIntegrand
      (u₁ : DomainH1 Ω) (v : DomainH1 Ω) (u₂ : DomainH1 Ω)
    rw [h1, h2] at hlin
    exact (data.bilinearForm_apply (u₁ - u₂) v).trans hlin
  exact norm_le_of_isDirichletWeakSolution hC hlower hdiff

end LaxMilgram

/-! ### Weak Nonnegativity and Comparison Principles via Negative-Part Testing -/

section Comparison

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Opens (EuclideanSpace ℝ ι)}

/-- **Stampacchia negative-part testing identity on `H¹(Ω)`**:
`B(u, u⁻) = -B(u⁻, u⁻)` for every `u ∈ H¹(Ω)`. -/
theorem bilinearFormH1_negPart_right (data : DivergenceEllipticOperator Ω) (u : DomainH1 Ω) :
    data.bilinearFormH1 u (negPart u) = -data.bilinearFormH1 (negPart u) (negPart u) := by
  rw [data.bilinearFormH1_apply, data.bilinearFormH1_apply, TauCeti.PDE.energyFormH1_def,
    TauCeti.PDE.energyFormH1_def, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [value_negPart_ae u, gradient_negPart_ae u] with x hv hg
  by_cases hx : TauCeti.W1p.value u x < 0
  · have hjet : TauCeti.PDE.jetField (negPart u) x = -TauCeti.PDE.jetField u x := by
      rw [TauCeti.PDE.jetField_apply, hv, hg, max_eq_left (neg_nonneg.2 hx.le),
        indicator_of_mem (s := {y | TauCeti.W1p.value u y < 0}) hx, TauCeti.PDE.jetField_apply]
      rfl
    have hjet' : TauCeti.PDE.jetField u x = -TauCeti.PDE.jetField (negPart u) x := by
      rw [hjet, neg_neg]
    rw [hjet', map_neg]
    rfl
  · have hjet : TauCeti.PDE.jetField (negPart u) x = 0 := by
      rw [TauCeti.PDE.jetField_apply, hv, hg,
        max_eq_right (neg_nonpos.2 (le_of_not_gt hx)),
        indicator_of_notMem (s := {y | TauCeti.W1p.value u y < 0}) hx]
      simp
    rw [hjet]
    simp

/-- **Stampacchia negative-part testing identity on `H¹₀(Ω)`**:
`B(u, u⁻) = -B(u⁻, u⁻)` for every `u ∈ H¹₀(Ω)`. -/
theorem bilinearForm_negPart_right (data : DivergenceEllipticOperator Ω) (u : DomainH1Zero Ω) :
    data.bilinearForm u ⟨negPart (u : DomainH1 Ω), negPart_mem_domainH1Zero u.2⟩ =
      -data.bilinearForm ⟨negPart (u : DomainH1 Ω), negPart_mem_domainH1Zero u.2⟩
        ⟨negPart (u : DomainH1 Ω), negPart_mem_domainH1Zero u.2⟩ :=
  (data.bilinearForm_eq_bilinearFormH1 u
      ⟨negPart (u : DomainH1 Ω), negPart_mem_domainH1Zero u.2⟩).trans
    ((bilinearFormH1_negPart_right data (u : DomainH1 Ω)).trans
      (congrArg Neg.neg
        (data.bilinearForm_eq_bilinearFormH1
          ⟨negPart (u : DomainH1 Ω), negPart_mem_domainH1Zero u.2⟩
          ⟨negPart (u : DomainH1 Ω), negPart_mem_domainH1Zero u.2⟩).symm))

/-- **General `H⁻¹(Ω)` weak nonnegativity principle**: if `B` is coercive on `H¹₀(Ω)` with
constant `C > 0` and `ℓ v ≥ 0` for all a.e. nonnegative `v ∈ H¹₀(Ω)`, then every weak solution
`u ∈ H¹₀(Ω)` of `B(u, ·) = ℓ` satisfies `u ≥ 0` almost everywhere on `Ω`. -/
theorem value_nonneg_of_isDirichletWeakSolution {data : DivergenceEllipticOperator Ω} {C : ℝ}
    (hC : 0 < C) (hlower : ∀ v : DomainH1Zero Ω, C * ‖v‖ ^ 2 ≤ data.bilinearForm v v)
    {ℓ : StrongDual ℝ (DomainH1Zero Ω)} {u : DomainH1Zero Ω}
    (hu : IsDirichletWeakSolution data ℓ u)
    (hℓ : ∀ v : DomainH1Zero Ω,
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
        0 ≤ TauCeti.W1p.value (v : DomainH1 Ω) x) → 0 ≤ ℓ v) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      0 ≤ TauCeti.W1p.value (u : DomainH1 Ω) x := by
  let w : DomainH1Zero Ω := ⟨negPart (u : DomainH1 Ω), negPart_mem_domainH1Zero u.2⟩
  have hw_ae : TauCeti.W1p.value (w : DomainH1 Ω) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ ι))]
      fun x ↦ max (-TauCeti.W1p.value (u : DomainH1 Ω) x) 0 :=
    value_negPart_ae (u : DomainH1 Ω)
  have hw_nonneg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      0 ≤ TauCeti.W1p.value (w : DomainH1 Ω) x :=
    hw_ae.mono fun _x hx ↦ hx.symm ▸ le_max_right _ _
  have hBww_nonpos : data.bilinearForm w w ≤ 0 := by
    have h0 : 0 ≤ data.bilinearForm u w := (hu w).symm ▸ hℓ w hw_nonneg
    have hneg : data.bilinearForm u w = -data.bilinearForm w w := bilinearForm_negPart_right data u
    linarith
  have hw_zero : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      TauCeti.W1p.value (w : DomainH1 Ω) x = 0 :=
    TauCeti.PDE.value_eq_zero_of_energyFormH1_self_nonpos hC
      (fun v ↦ by simpa [DivergenceEllipticOperator.bilinearForm_apply] using hlower v)
      (by simpa [DivergenceEllipticOperator.bilinearForm_apply] using hBww_nonpos)
  filter_upwards [hw_ae, hw_zero] with x hx hz
  rw [hz] at hx
  have hneg : -TauCeti.W1p.value (u : DomainH1 Ω) x ≤ 0 := (le_max_left _ _).trans hx.symm.le
  linarith

/-- **`L²(Ω)` weak nonnegativity principle**: if `f ≥ 0` a.e. on `Ω`, then any weak solution
`u ∈ H¹₀(Ω)` of `L u = f` satisfies `u ≥ 0` a.e. on `Ω`. -/
theorem value_nonneg_of_l2Forcing_nonneg {data : DivergenceEllipticOperator Ω} {C : ℝ} (hC : 0 < C)
    (hlower : ∀ v : DomainH1Zero Ω, C * ‖v‖ ^ 2 ≤ data.bilinearForm v v)
    {f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))}
    (hf : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)), 0 ≤ f x)
    {u : DomainH1Zero Ω} (hu : IsDirichletWeakSolution data (l2Forcing Ω f) u) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      0 ≤ TauCeti.W1p.value (u : DomainH1 Ω) x :=
  value_nonneg_of_isDirichletWeakSolution hC hlower hu fun _v hv ↦
    l2Forcing_nonneg_of_ae_nonneg Ω hf hv

/-- **General `H⁻¹(Ω)` weak comparison principle**: if `ℓ₁ v ≤ ℓ₂ v` for all a.e. nonnegative
`v ∈ H¹₀(Ω)`, then the corresponding weak solutions satisfy `u₁ ≤ u₂` a.e. on `Ω`. -/
theorem value_le_of_isDirichletWeakSolution {data : DivergenceEllipticOperator Ω} {C : ℝ}
    (hC : 0 < C) (hlower : ∀ v : DomainH1Zero Ω, C * ‖v‖ ^ 2 ≤ data.bilinearForm v v)
    {ℓ₁ ℓ₂ : StrongDual ℝ (DomainH1Zero Ω)} {u₁ u₂ : DomainH1Zero Ω}
    (hu₁ : IsDirichletWeakSolution data ℓ₁ u₁) (hu₂ : IsDirichletWeakSolution data ℓ₂ u₂)
    (hℓ : ∀ v : DomainH1Zero Ω,
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
        0 ≤ TauCeti.W1p.value (v : DomainH1 Ω) x) → ℓ₁ v ≤ ℓ₂ v) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      TauCeti.W1p.value (u₁ : DomainH1 Ω) x ≤ TauCeti.W1p.value (u₂ : DomainH1 Ω) x := by
  have hdiff : IsDirichletWeakSolution data (ℓ₂ - ℓ₁) (u₂ - u₁) := fun v ↦ by
    have h2 : TauCeti.PDE.energyFormH1 data.A data.b data.c (u₂ : DomainH1 Ω) (v : DomainH1 Ω) =
        ℓ₂ v := (data.bilinearForm_apply u₂ v).symm.trans (hu₂ v)
    have h1 : TauCeti.PDE.energyFormH1 data.A data.b data.c (u₁ : DomainH1 Ω) (v : DomainH1 Ω) =
        ℓ₁ v := (data.bilinearForm_apply u₁ v).symm.trans (hu₁ v)
    have hlin := TauCeti.PDE.energyFormH1_sub_left data.memLp_energyIntegrand
      (u₂ : DomainH1 Ω) (v : DomainH1 Ω) (u₁ : DomainH1 Ω)
    rw [h2, h1] at hlin
    exact (data.bilinearForm_apply (u₂ - u₁) v).trans hlin
  have hnonneg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      0 ≤ TauCeti.W1p.value ((u₂ - u₁ : DomainH1Zero Ω) : DomainH1 Ω) x :=
    value_nonneg_of_isDirichletWeakSolution hC hlower hdiff fun v hv ↦ sub_nonneg.2 (hℓ v hv)
  have hsub : TauCeti.W1p.value ((u₂ - u₁ : DomainH1Zero Ω) : DomainH1 Ω) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ ι))]
      fun x ↦ TauCeti.W1p.value (u₂ : DomainH1 Ω) x - TauCeti.W1p.value (u₁ : DomainH1 Ω) x := by
    change TauCeti.W1p.value ((u₂ : DomainH1 Ω) - (u₁ : DomainH1 Ω)) =ᵐ[_] _
    exact TauCeti.W1p.value_sub_ae (u₂ : DomainH1 Ω) (u₁ : DomainH1 Ω)
  filter_upwards [hnonneg, hsub] with x h0 hs
  rw [hs] at h0
  linarith

/-- **`L²(Ω)` weak comparison principle**: `f₁ ≤ f₂` a.e. on `Ω` implies `u₁ ≤ u₂` a.e. on `Ω`. -/
theorem value_le_of_l2Forcing_le {data : DivergenceEllipticOperator Ω} {C : ℝ} (hC : 0 < C)
    (hlower : ∀ v : DomainH1Zero Ω, C * ‖v‖ ^ 2 ≤ data.bilinearForm v v)
    {f₁ f₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ ι)))}
    (hf : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)), f₁ x ≤ f₂ x)
    {u₁ u₂ : DomainH1Zero Ω}
    (hu₁ : IsDirichletWeakSolution data (l2Forcing Ω f₁) u₁)
    (hu₂ : IsDirichletWeakSolution data (l2Forcing Ω f₂) u₂) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ ι)),
      TauCeti.W1p.value (u₁ : DomainH1 Ω) x ≤ TauCeti.W1p.value (u₂ : DomainH1 Ω) x := by
  refine value_le_of_isDirichletWeakSolution hC hlower hu₁ hu₂ fun v hv ↦ ?_
  rw [l2Forcing_apply, l2Forcing_apply]
  refine integral_mono_ae
    ((Lp.memLp f₁).integrable_mul (Lp.memLp (TauCeti.W1p.value (v : DomainH1 Ω))))
    ((Lp.memLp f₂).integrable_mul (Lp.memLp (TauCeti.W1p.value (v : DomainH1 Ω)))) ?_
  filter_upwards [hf, hv] with x hfx hvx
  exact mul_le_mul_of_nonneg_right hfx hvx

end Comparison

/-! ### Canonical Operator Witnesses and Non-Vacuity -/

section Witnesses

/-- Canonical Laplacian operator `-Δ` (`A = I`, `b = 0`, `c = 0`) on an open set
`Ω ⊆ EuclideanSpace ℝ ι`. -/
def laplacianOperator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Opens (EuclideanSpace ℝ ι)) : DivergenceEllipticOperator Ω where
  A := fun _ ↦ (1 : Matrix ι ι ℝ)
  b := fun _ ↦ 0
  c := fun _ ↦ 0
  lam := 1
  Lam := 1
  beta := 0
  gamma := 0
  elliptic := TauCeti.PDE.uniformlyEllipticOn_const_one_one _
  measurableA := aestronglyMeasurable_const
  measurableB := aestronglyMeasurable_const
  measurableC := aestronglyMeasurable_const
  beta_nonneg := le_refl 0
  gamma_nonneg := le_refl 0
  boundB := Filter.Eventually.of_forall fun _ ↦ by simp
  boundC := Filter.Eventually.of_forall fun _ ↦ by simp

/-- The bilinear form of `laplacianOperator Ω` is the Dirichlet inner product `⟪∇u, ∇v⟫_{L²}`. -/
theorem laplacianOperator_bilinearForm_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Opens (EuclideanSpace ℝ ι)) (u v : DomainH1Zero Ω) :
    (laplacianOperator Ω).bilinearForm u v =
      ⟪TauCeti.W1p.gradient (u : DomainH1 Ω), TauCeti.W1p.gradient (v : DomainH1 Ω)⟫_ℝ := by
  rw [DivergenceEllipticOperator.bilinearForm_apply]
  exact TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner (u : DomainH1 Ω) (v : DomainH1 Ω)

/-- `laplacianOperator Ω` is coercive on `H¹₀(Ω)` whenever `Ω ⊆ B(z, R) ⊆ ℝ^{n+1}`. -/
theorem isCoercive_laplacianOperator_of_subset_ball {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball z R) :
    IsCoercive (laplacianOperator Ω).bilinearForm :=
  isCoercive_of_zero_drift_subset_ball (laplacianOperator Ω)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
    (Filter.Eventually.of_forall fun _ ↦ le_refl 0) hball

/-- `laplacianOperator Ω` is coercive on `H¹₀(Ω)` for every bounded open domain
`Ω ⊆ ℝ^{n+1}`. -/
theorem isCoercive_laplacianOperator_of_isBounded {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    IsCoercive (laplacianOperator Ω).bilinearForm :=
  isCoercive_of_zero_drift_isBounded (laplacianOperator Ω)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
    (Filter.Eventually.of_forall fun _ ↦ le_refl 0) hΩ

/-- Canonical screened-Laplacian (Helmholtz) operator `-Δ + c₀` (`c₀ > 0`) on an arbitrary
open domain `Ω ⊆ EuclideanSpace ℝ ι`. -/
def helmholtzOperator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Opens (EuclideanSpace ℝ ι)) {c₀ : ℝ} (hc₀ : 0 < c₀) : DivergenceEllipticOperator Ω where
  A := fun _ ↦ (1 : Matrix ι ι ℝ)
  b := fun _ ↦ 0
  c := fun _ ↦ c₀
  lam := 1
  Lam := 1
  beta := 0
  gamma := c₀
  elliptic := TauCeti.PDE.uniformlyEllipticOn_const_one_one _
  measurableA := aestronglyMeasurable_const
  measurableB := aestronglyMeasurable_const
  measurableC := aestronglyMeasurable_const
  beta_nonneg := le_refl 0
  gamma_nonneg := hc₀.le
  boundB := Filter.Eventually.of_forall fun _ ↦ by simp
  boundC := Filter.Eventually.of_forall fun _ ↦ by simp [abs_of_pos hc₀]

/-- `helmholtzOperator Ω hc₀` is coercive on `H¹₀(Ω)` for every open set `Ω ⊆ EuclideanSpace ℝ ι`,
without any boundedness hypothesis on `Ω`. -/
theorem isCoercive_helmholtzOperator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : Opens (EuclideanSpace ℝ ι)) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    IsCoercive (helmholtzOperator Ω hc₀).bilinearForm :=
  isCoercive_of_mass_lower_bound (helmholtzOperator Ω hc₀)
    (Filter.Eventually.of_forall fun _ ↦ rfl) hc₀
    (Filter.Eventually.of_forall fun _ ↦ le_refl c₀)

/-- Nonsymmetric constant-drift operator `-Δ + b₀ · ∇` on the Euclidean unit ball
`B(0, 1) ⊆ ℝ^{n+1}`. -/
def driftBallOperator (n : ℕ) (b₀ : EuclideanSpace ℝ (Fin (n + 1))) :
    DivergenceEllipticOperator
      (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, Metric.isOpen_ball⟩ :
        Opens (EuclideanSpace ℝ (Fin (n + 1)))) where
  A := fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
  b := fun _ ↦ b₀
  c := fun _ ↦ 0
  lam := 1
  Lam := 1
  beta := ‖b₀‖
  gamma := 0
  elliptic := TauCeti.PDE.uniformlyEllipticOn_const_one_one _
  measurableA := aestronglyMeasurable_const
  measurableB := aestronglyMeasurable_const
  measurableC := aestronglyMeasurable_const
  beta_nonneg := norm_nonneg b₀
  gamma_nonneg := le_refl 0
  boundB := Filter.Eventually.of_forall fun _ ↦ le_refl ‖b₀‖
  boundC := Filter.Eventually.of_forall fun _ ↦ by simp

/-- `driftBallOperator n b₀` is coercive on `H¹₀(B(0, 1))` whenever `‖b₀‖ < 1 / 4`. -/
theorem isCoercive_driftBallOperator (n : ℕ) (b₀ : EuclideanSpace ℝ (Fin (n + 1)))
    (hb₀ : ‖b₀‖ < 1 / 4) :
    IsCoercive (driftBallOperator n b₀).bilinearForm :=
  isCoercive_of_small_drift_nonneg_subset_ball (driftBallOperator n b₀)
    (Filter.Eventually.of_forall fun _ ↦ le_refl 0) zero_le_one Subset.rfl (by
      change ‖b₀‖ * (2 * 1) < 1
      linarith)

/-- Concrete non-vacuity witness for the nonsymmetric small-drift regime: on `B(0, 1) ⊆ ℝ^{n+1}`,
there exists a nonzero constant drift `b₀ ≠ 0` with `‖b₀‖ < 1 / 4` whose associated elliptic form
is coercive on `H¹₀(B(0, 1))`. -/
theorem exists_coercive_nonzero_drift_unitBall (n : ℕ) :
    ∃ b₀ : EuclideanSpace ℝ (Fin (n + 1)),
      ‖b₀‖ < 1 / 4 ∧ b₀ ≠ 0 ∧ IsCoercive (driftBallOperator n b₀).bilinearForm := by
  let b₀ : EuclideanSpace ℝ (Fin (n + 1)) :=
    (1 / 8 : ℝ) • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
  have hnorm : ‖b₀‖ = 1 / 8 := by
    simp [b₀, norm_smul]
  have hb₀ : ‖b₀‖ < 1 / 4 := by linarith
  have hne : b₀ ≠ 0 := by
    intro h0
    have : ‖b₀‖ = 0 := by rw [h0, norm_zero]
    linarith
  exact ⟨b₀, hb₀, hne, isCoercive_driftBallOperator n b₀ hb₀⟩

/-- **Nontrivial nonnegative weak solution witness on the Euclidean unit ball**: on
`Ω = B(0, 1) ⊆ ℝ^{n+1}`, the constant forcing `f = 1 ∈ L²(Ω)` admits a unique weak solution
`u ∈ H¹₀(Ω)` of `-Δ u = 1`, and this solution satisfies `u ≠ 0` and `0 ≤ u` almost everywhere on
`Ω`. -/
theorem existsUnique_nontrivial_nonneg_laplacian_unitBall_witness (n : ℕ) :
    let Ω : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ f₁ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))),
      (f₁ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))] fun _ ↦ (1 : ℝ)) ∧
      (∃! u : DomainH1Zero Ω,
        IsDirichletWeakSolution (laplacianOperator Ω) (l2Forcing Ω f₁) u) ∧
      ∀ u : DomainH1Zero Ω, IsDirichletWeakSolution (laplacianOperator Ω) (l2Forcing Ω f₁) u →
        u ≠ 0 ∧
          ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
            0 ≤ TauCeti.W1p.value (u : DomainH1 Ω) x := by
  intro Ω
  have hfin : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
    refine ⟨?_⟩
    simpa [Ω] using MeasureTheory.measure_ball_lt_top
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))) (x := 0) (r := 1)
  have hf₁ : MemLp (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ (1 : ℝ)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    memLp_const (1 : ℝ)
  let f₁ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    hf₁.toLp (fun _ ↦ (1 : ℝ))
  have hf₁_ae : f₁ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      fun _ ↦ (1 : ℝ) :=
    hf₁.coeFn_toLp
  have hcoerc : IsCoercive (laplacianOperator Ω).bilinearForm :=
    isCoercive_laplacianOperator_of_subset_ball (z := 0) (R := 1) Subset.rfl
  refine ⟨f₁, hf₁_ae, existsUnique_isDirichletWeakSolution hcoerc (l2Forcing Ω f₁), fun u hu ↦ ?_⟩
  have hlower : ∀ v : DomainH1Zero Ω,
      ((1 : ℝ) / ((2 * (1 : ℝ)) ^ 2 + 1)) * ‖v‖ ^ 2 ≤ (laplacianOperator Ω).bilinearForm v v :=
    zero_drift_poincare_lower_bound (laplacianOperator Ω)
      (Filter.Eventually.of_forall fun _ ↦ rfl)
      (Filter.Eventually.of_forall fun _ ↦ le_refl 0)
      (fun v ↦ norm_value_le_mul_norm_gradient_of_subset_ball (c := 0) (R := 1) Subset.rfl v)
  have hnonneg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      0 ≤ TauCeti.W1p.value (u : DomainH1 Ω) x :=
    value_nonneg_of_l2Forcing_nonneg (by norm_num) hlower
      (hf₁_ae.mono fun _x hx ↦ by rw [hx]; norm_num) hu
  refine ⟨?_, hnonneg⟩
  intro hu0
  have hΩne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty :=
    ⟨0, Metric.mem_ball_self zero_lt_one⟩
  obtain ⟨w, hwne⟩ := exists_nontrivial_domainH1Zero hΩne
  have hint_zero : ∀ v : DomainH1Zero Ω,
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        TauCeti.W1p.value (v : DomainH1 Ω) x = 0 := fun v ↦ by
    have h0 : l2Forcing Ω f₁ v = 0 := by
      rw [← hu v, hu0, (laplacianOperator Ω).bilinearForm_apply]
      exact TauCeti.PDE.energyFormH1_zero_left _ _ _ _
    rw [l2Forcing_apply] at h0
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [hf₁_ae] with x hx
    rw [hx, one_mul]
  have hpos_zero : TauCeti.W1p.value (posPart (w : DomainH1 Ω)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))] 0 := by
    let vp : DomainH1Zero Ω := ⟨posPart (w : DomainH1 Ω), posPart_mem_domainH1Zero w.2⟩
    have hvp_nonneg : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))]
        (TauCeti.W1p.value (vp : DomainH1 Ω) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :=
      (value_posPart_ae (w : DomainH1 Ω)).mono fun _x hx ↦ hx.symm ▸ le_max_right _ _
    have hvp_int : Integrable (TauCeti.W1p.value (vp : DomainH1 Ω))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
      (Lp.memLp (TauCeti.W1p.value (vp : DomainH1 Ω))).integrable one_le_two
    exact (integral_eq_zero_iff_of_nonneg_ae hvp_nonneg hvp_int).1 (hint_zero vp)
  have hneg_zero : TauCeti.W1p.value (negPart (w : DomainH1 Ω)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))] 0 := by
    let vn : DomainH1Zero Ω := ⟨negPart (w : DomainH1 Ω), negPart_mem_domainH1Zero w.2⟩
    have hvn_nonneg : 0 ≤ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))]
        (TauCeti.W1p.value (vn : DomainH1 Ω) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :=
      (value_negPart_ae (w : DomainH1 Ω)).mono fun _x hx ↦ hx.symm ▸ le_max_right _ _
    have hvn_int : Integrable (TauCeti.W1p.value (vn : DomainH1 Ω))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
      (Lp.memLp (TauCeti.W1p.value (vn : DomainH1 Ω))).integrable one_le_two
    exact (integral_eq_zero_iff_of_nonneg_ae hvn_nonneg hvn_int).1 (hint_zero vn)
  have hw_ae_zero : TauCeti.W1p.value (w : DomainH1 Ω) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      (0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) := by
    filter_upwards [value_posPart_ae (w : DomainH1 Ω), value_negPart_ae (w : DomainH1 Ω),
      hpos_zero, hneg_zero,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))]
      with x hpa hna hp hn h0
    have hle : TauCeti.W1p.value (w : DomainH1 Ω) x ≤ 0 := by
      have : max (TauCeti.W1p.value (w : DomainH1 Ω) x) 0 = 0 := hpa.symm.trans hp
      exact (le_max_left _ _).trans this.le
    have hge : 0 ≤ TauCeti.W1p.value (w : DomainH1 Ω) x := by
      have : max (-TauCeti.W1p.value (w : DomainH1 Ω) x) 0 = 0 := hna.symm.trans hn
      have : -TauCeti.W1p.value (w : DomainH1 Ω) x ≤ 0 := (le_max_left _ _).trans this.le
      linarith
    exact (le_antisymm hle hge).trans h0.symm
  exact hwne (Lp.ext hw_ae_zero)

end Witnesses

end SobolevH1

end
end
