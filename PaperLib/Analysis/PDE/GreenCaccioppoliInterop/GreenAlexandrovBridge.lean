/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.GreenCaccioppoliInterop.CaccioppoliHoleFilling
public import TauCeti.Analysis.Green.Affine.Basic
public import TauCeti.Analysis.Green.Approximation
public import PaperLib.Analysis.PDE.AlexandrovDirichlet.ConvexEnvelope
public import PaperLib.Analysis.PDE.AlexandrovDirichlet.Existence
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.PDE.MaximumPrinciple.ContactSet
public import TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.MongeAmpere.Affine
import TauCeti.Analysis.Convex.MongeAmpere.Comparison
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.MaximumPrinciple.Weak
import TauCeti.Analysis.Sobolev.W1p.Extension

/-!
# Elliptic Green Function Approximations, Affine Covariance, and Alexandrov Bridges

This module bridges three analytical stacks under standard Lean axioms inside
`namespace Analysis.EllipticGreenInterop`:

1. **Approximated elliptic Green functions** (`TauCeti.Analysis.PDE.DirichletProblem`,
   `MaximumPrinciple.Weak`, and `CaccioppoliHoleFilling`): normalized ball-average
   Dirichlet solutions `IsApproxGreenFunction`, adjoint reciprocity and positivity transfer
   (`greenApprox_symmetry_positivity_transfer`), and off-diagonal `H¹` Caccioppoli/Widman
   energy decay away from the pole (`green_caccioppoli_offDiagonal_energy_le`).
2. **Affine covariance of planar Green maps and convex-envelope functionals**
   (`TauCeti.Analysis.Green.{Affine.Basic,Approximation}` and
   `PaperLib.Analysis.PDE.AlexandrovDirichlet.{ConvexEnvelope,Existence}`): invariance of
   `HasStrictSupportingHyperplanes`, `boundaryConvexEnvelope`, `boundaryCone`, and
   `mongeAmpereMeasure` area ratios under real affine equivalences and planar
   `TauCeti.Green.affineMap`, together with affine transport of polygonal winding
   approximations.
3. **Lower convex envelope, contact-set Monge–Ampère bounds, and ABP maximum bounds**
   (`TauCeti.Analysis.Convex.MongeAmpere.{Basic,Comparison}` and
   `TauCeti.Analysis.PDE.MaximumPrinciple.{ContactSet,AleksandrovBakelmanPucci.Basic}`):
   vanishing of the Monge–Ampère measure off the lower contact set, determinant upper bounds
   (`convexEnvelope_contactSet_mongeAmpere_le`), Alexandrov–Dirichlet barrier comparison,
   and quantitative Alexandrov–Bakelman–Pucci bounds via the convex-envelope bridge
   (`abp_maximumBound_via_convexEnvelope_bridge`).
-/

public section

noncomputable section

open MeasureTheory Measure Set Filter Metric Module TopologicalSpace Bornology
open scoped Topology ENNReal InnerProductSpace Matrix

namespace Analysis.EllipticGreenInterop

/-! ### 1. Approximated elliptic Green functions: symmetry and positivity transfer -/

section ApproxGreen

variable {ι : Type*} [Fintype ι]

/-- Normalized indicator density `(μ.real B(x₀, ρ))⁻¹ · 1_{B(x₀, ρ)}` representing the ball-average
functional `v ↦ ⨍_{B(x₀, ρ)} v dμ` in `L²(Ω)`. -/
def ballAverageDensity (mu : Measure (EuclideanSpace ℝ ι))
    (x₀ : EuclideanSpace ℝ ι) (ρ : ℝ) : EuclideanSpace ℝ ι → ℝ :=
  (mu.real (ball x₀ ρ))⁻¹ • indicator (ball x₀ ρ) (fun _ => (1 : ℝ))

lemma ballAverageDensity_def (mu : Measure (EuclideanSpace ℝ ι))
    (x₀ : EuclideanSpace ℝ ι) (ρ : ℝ) :
    ballAverageDensity mu x₀ ρ =
      (mu.real (ball x₀ ρ))⁻¹ • indicator (ball x₀ ρ) (fun _ => (1 : ℝ)) := by
  rw [ballAverageDensity]

@[simp, grind =]
lemma ballAverageDensity_apply (mu : Measure (EuclideanSpace ℝ ι))
    (x₀ : EuclideanSpace ℝ ι) (ρ : ℝ) (x : EuclideanSpace ℝ ι) :
    ballAverageDensity mu x₀ ρ x =
      (mu.real (ball x₀ ρ))⁻¹ * indicator (ball x₀ ρ) (fun _ => (1 : ℝ)) x := by
  rw [ballAverageDensity_def, Pi.smul_apply, smul_eq_mul]

lemma ballAverageDensity_nonneg (mu : Measure (EuclideanSpace ℝ ι))
    (x₀ : EuclideanSpace ℝ ι) (ρ : ℝ) (x : EuclideanSpace ℝ ι) :
    0 ≤ ballAverageDensity mu x₀ ρ x := by
  rw [ballAverageDensity_apply]
  refine mul_nonneg (inv_nonneg.2 measureReal_nonneg) ?_
  by_cases hx : x ∈ ball x₀ ρ
  · simp [hx]
  · simp [hx]

lemma memLp_ballAverageDensity (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (Omega : Opens (EuclideanSpace ℝ ι)) (x₀ : EuclideanSpace ℝ ι) (ρ : ℝ) :
    MemLp (ballAverageDensity mu x₀ ρ) 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))) := by
  rw [ballAverageDensity_def]
  have hind : MemLp (indicator (ball x₀ ρ) (fun _ : EuclideanSpace ℝ ι => (1 : ℝ))) 2 mu :=
    memLp_indicator_const 2 (measurableSet_ball (x := x₀) (ε := ρ)).nullMeasurableSet (1 : ℝ)
      (Or.inr measure_ball_lt_top.ne)
  exact (hind.mono_measure Measure.restrict_le_self).const_smul _

/-- The ball-average forcing datum in `L²(Ω)` defining the approximated elliptic Green function
at pole `x₀` and radius `ρ`. -/
def ballAverageForcing (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (Omega : Opens (EuclideanSpace ℝ ι)) (x₀ : EuclideanSpace ℝ ι) (ρ : ℝ) :
    Lp ℝ 2 (mu.restrict (Omega : Set (EuclideanSpace ℝ ι))) :=
  (memLp_ballAverageDensity mu Omega x₀ ρ).toLp (ballAverageDensity mu x₀ ρ)

lemma ballAverageForcing_coeFn_ae (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (Omega : Opens (EuclideanSpace ℝ ι)) (x₀ : EuclideanSpace ℝ ι) (ρ : ℝ) :
    (ballAverageForcing mu Omega x₀ ρ : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega]
      ballAverageDensity mu x₀ ρ :=
  (memLp_ballAverageDensity mu Omega x₀ ρ).coeFn_toLp

lemma ballAverageForcing_nonneg_ae (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (Omega : Opens (EuclideanSpace ℝ ι)) (x₀ : EuclideanSpace ℝ ι) (ρ : ℝ) :
    ∀ᵐ x ∂mu.restrict Omega, 0 ≤ ballAverageForcing mu Omega x₀ ρ x := by
  filter_upwards [ballAverageForcing_coeFn_ae mu Omega x₀ ρ] with x hx
  rw [hx]
  exact ballAverageDensity_nonneg mu x₀ ρ x

lemma setIntegral_ballAverageForcing_mul {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)} {x₀ : EuclideanSpace ℝ ι} {ρ : ℝ}
    (hball : ball x₀ ρ ⊆ (Omega : Set (EuclideanSpace ℝ ι)))
    (g : EuclideanSpace ℝ ι → ℝ) :
    ∫ x in Omega, ballAverageForcing mu Omega x₀ ρ x * g x ∂mu =
      ⨍ x in ball x₀ ρ, g x ∂mu := by
  have hae : (fun x => ballAverageForcing mu Omega x₀ ρ x * g x) =ᵐ[mu.restrict Omega]
      (fun x => (mu.real (ball x₀ ρ))⁻¹ * indicator (ball x₀ ρ) g x) := by
    filter_upwards [ballAverageForcing_coeFn_ae mu Omega x₀ ρ] with x hx
    rw [hx, ballAverageDensity_apply]
    by_cases hxb : x ∈ ball x₀ ρ
    · simp [hxb]
    · simp [hxb]
  rw [integral_congr_ae hae, integral_const_mul,
    setIntegral_indicator measurableSet_ball, inter_eq_right.2 hball,
    setAverage_eq, smul_eq_mul]

/-- An element `g ∈ H¹₀(Ω)` is an **approximated elliptic Green function** for `-div(a ∇·)` with
pole `x₀` and averaging radius `ρ` if it solves the homogeneous Dirichlet problem with forcing
`ballAverageForcing mu Omega x₀ ρ`. -/
def IsApproxGreenFunction {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (x₀ : EuclideanSpace ℝ ι) (ρ : ℝ)
    (g : TauCeti.W1p0 mu Omega 2) : Prop :=
  TauCeti.PDE.IsWeakSolutionDirichlet a 0 0 (ballAverageForcing mu Omega x₀ ρ) g

lemma isApproxGreenFunction_def {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (x₀ : EuclideanSpace ℝ ι) (ρ : ℝ)
    (g : TauCeti.W1p0 mu Omega 2) :
    IsApproxGreenFunction a x₀ ρ g =
      TauCeti.PDE.IsWeakSolutionDirichlet a 0 0 (ballAverageForcing mu Omega x₀ ρ) g := by
  rw [IsApproxGreenFunction]

@[simp, grind =]
lemma isApproxGreenFunction_iff {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {x₀ : EuclideanSpace ℝ ι} {ρ : ℝ}
    {g : TauCeti.W1p0 mu Omega 2} :
    IsApproxGreenFunction a x₀ ρ g ↔
      ∀ v : TauCeti.W1p0 mu Omega 2,
        TauCeti.PDE.energyFormH1 a 0 0 (g : TauCeti.W1p mu Omega 2)
            (v : TauCeti.W1p mu Omega 2) =
          ∫ x in Omega,
            ballAverageForcing mu Omega x₀ ρ x *
              TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu := by
  rw [isApproxGreenFunction_def, TauCeti.PDE.isWeakSolutionDirichlet_iff]

lemma isApproxGreenFunction_iff_setAverage {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {x₀ : EuclideanSpace ℝ ι} {ρ : ℝ}
    (hball : ball x₀ ρ ⊆ (Omega : Set (EuclideanSpace ℝ ι)))
    {g : TauCeti.W1p0 mu Omega 2} :
    IsApproxGreenFunction a x₀ ρ g ↔
      ∀ v : TauCeti.W1p0 mu Omega 2,
        TauCeti.PDE.energyFormH1 a 0 0 (g : TauCeti.W1p mu Omega 2)
            (v : TauCeti.W1p mu Omega 2) =
          ⨍ x in ball x₀ ρ, TauCeti.W1p.value (v : TauCeti.W1p mu Omega 2) x ∂mu := by
  rw [isApproxGreenFunction_iff]
  constructor <;> intro h v <;>
    simpa [setIntegral_ballAverageForcing_mul hball] using h v

/-- Transposing the coefficient matrix swaps the two arguments of the principal-part `H¹` energy
form `energyFormH1 a 0 0`. -/
theorem energyFormH1_transpose_zero_zero
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (a : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (u v : TauCeti.W1p mu Omega 2) :
    TauCeti.PDE.energyFormH1 (fun x => (a x)ᵀ) 0 0 u v =
      TauCeti.PDE.energyFormH1 a 0 0 v u := by
  rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral,
    TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
  refine setIntegral_congr_fun Omega.isOpen.measurableSet fun x _ => ?_
  exact TauCeti.PDE.matrixBilinearForm_transpose_apply (a x) _ _

/-- **Existence and uniqueness of the approximated elliptic Green function** on any bounded open
domain `Ω ⊆ B(z, R) ⊆ ℝ^{n+1}`. -/
theorem existsUnique_isApproxGreenFunction_of_subset_ball {n : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {lam Lam : ℝ} {z : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (h : TauCeti.PDE.UniformlyEllipticOn (Omega : Set _) a lam Lam)
    (ha : AEStronglyMeasurable a (volume.restrict Omega))
    (hsub : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball z R)
    (x₀ : EuclideanSpace ℝ (Fin (n + 1))) (ρ : ℝ) :
    ∃! g : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) Omega 2,
      IsApproxGreenFunction a x₀ ρ g := by
  simpa [isApproxGreenFunction_def] using
    h.existsUnique_isWeakSolutionDirichlet_of_subset_ball (b := 0) (c := 0) ha
      aestronglyMeasurable_const aestronglyMeasurable_const
      (beta := 0) (gamma := 0) (fun _ _ => by simp) (fun _ _ => by simp)
      (fun _ _ => le_rfl) hsub (by simpa using h.pos)
      (ballAverageForcing volume Omega x₀ ρ)

/-- **Positivity of an approximated elliptic Green function** under a quadratic coercivity bound
on `H¹₀(Ω)`. -/
theorem isApproxGreenFunction_nonneg_ae
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {x₀ : EuclideanSpace ℝ ι} {ρ : ℝ}
    {g : TauCeti.W1p0 mu Omega 2}
    (hg : IsApproxGreenFunction a x₀ ρ g)
    {C : ℝ} (hC : 0 < C)
    (hlower : ∀ w : TauCeti.W1p0 mu Omega 2,
      C * ‖w‖ ^ 2 ≤
        TauCeti.PDE.energyFormH1 a 0 0 (w : TauCeti.W1p mu Omega 2)
          (w : TauCeti.W1p mu Omega 2)) :
    ∀ᵐ x ∂mu.restrict Omega, 0 ≤ TauCeti.W1p.value (g : TauCeti.W1p mu Omega 2) x := by
  have hneg_sol : TauCeti.PDE.IsWeakSolutionDirichlet a 0 0
      (-ballAverageForcing mu Omega x₀ ρ) (-g) := by
    rw [TauCeti.PDE.isWeakSolutionDirichlet_iff]
    intro v
    have h1 := (isApproxGreenFunction_iff.1 hg) v
    have hcoe : ((-g : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) =
        (-1 : ℝ) • (g : TauCeti.W1p mu Omega 2) := by
      simp
    rw [hcoe, TauCeti.PDE.energyFormH1_smul_left, h1, neg_one_mul, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg (ballAverageForcing mu Omega x₀ ρ)] with x hx
    rw [hx, Pi.neg_apply, neg_mul]
  have hneg_f : ∀ᵐ x ∂mu.restrict Omega, (-ballAverageForcing mu Omega x₀ ρ) x ≤ 0 := by
    filter_upwards [Lp.coeFn_neg (ballAverageForcing mu Omega x₀ ρ),
      ballAverageForcing_nonneg_ae mu Omega x₀ ρ] with x hx hnn
    rw [hx, Pi.neg_apply]
    linarith
  have hnonpos := hneg_sol.value_nonpos_of_energy_bound hC hlower hneg_f
  have hval_neg : TauCeti.W1p.value ((-g : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) =
      -TauCeti.W1p.value (g : TauCeti.W1p mu Omega 2) := by
    simp
  rw [hval_neg] at hnonpos
  filter_upwards [hnonpos, Lp.coeFn_neg (TauCeti.W1p.value (g : TauCeti.W1p mu Omega 2))]
    with x hx hneg
  rw [hneg, Pi.neg_apply] at hx
  linarith

/-- **Symmetry (adjoint reciprocity) and positivity transfer for approximated elliptic Green
functions.** Let `g₁ ∈ H¹₀(Ω)` be an approximated Green function for `-div(a ∇·)` at
`(x₁, ρ₁)` and `g₂ ∈ H¹₀(Ω)` be an approximated Green function for the adjoint operator
`-div(aᵀ ∇·)` at `(x₂, ρ₂)`, with `B(x₁, ρ₁), B(x₂, ρ₂) ⊆ Ω`. Under a quadratic coercivity
lower bound for `a` on `H¹₀(Ω)`:
1. **Reciprocity**: `⨍_{B(x₁, ρ₁)} g₂ = ⨍_{B(x₂, ρ₂)} g₁`.
2. **Positivity transfer**: both `g₁` and `g₂` are almost everywhere nonnegative on `Ω`, and
   their common average `⨍_{B(x₁, ρ₁)} g₂` is nonnegative. -/
theorem greenApprox_symmetry_positivity_transfer
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {x₁ x₂ : EuclideanSpace ℝ ι} {ρ₁ ρ₂ : ℝ}
    {g₁ g₂ : TauCeti.W1p0 mu Omega 2}
    (hball₁ : ball x₁ ρ₁ ⊆ (Omega : Set (EuclideanSpace ℝ ι)))
    (hball₂ : ball x₂ ρ₂ ⊆ (Omega : Set (EuclideanSpace ℝ ι)))
    (hg₁ : IsApproxGreenFunction a x₁ ρ₁ g₁)
    (hg₂ : IsApproxGreenFunction (fun x => (a x)ᵀ) x₂ ρ₂ g₂)
    {C : ℝ} (hC : 0 < C)
    (hlower : ∀ w : TauCeti.W1p0 mu Omega 2,
      C * ‖w‖ ^ 2 ≤
        TauCeti.PDE.energyFormH1 a 0 0 (w : TauCeti.W1p mu Omega 2)
          (w : TauCeti.W1p mu Omega 2)) :
    (⨍ x in ball x₁ ρ₁, TauCeti.W1p.value (g₂ : TauCeti.W1p mu Omega 2) x ∂mu =
      ⨍ y in ball x₂ ρ₂, TauCeti.W1p.value (g₁ : TauCeti.W1p mu Omega 2) y ∂mu) ∧
    (0 ≤ ⨍ x in ball x₁ ρ₁, TauCeti.W1p.value (g₂ : TauCeti.W1p mu Omega 2) x ∂mu) ∧
    (∀ᵐ x ∂mu.restrict Omega, 0 ≤ TauCeti.W1p.value (g₁ : TauCeti.W1p mu Omega 2) x) ∧
    (∀ᵐ x ∂mu.restrict Omega, 0 ≤ TauCeti.W1p.value (g₂ : TauCeti.W1p mu Omega 2) x) := by
  have hrec :
      ⨍ x in ball x₁ ρ₁, TauCeti.W1p.value (g₂ : TauCeti.W1p mu Omega 2) x ∂mu =
        ⨍ y in ball x₂ ρ₂, TauCeti.W1p.value (g₁ : TauCeti.W1p mu Omega 2) y ∂mu := by
    calc ⨍ x in ball x₁ ρ₁, TauCeti.W1p.value (g₂ : TauCeti.W1p mu Omega 2) x ∂mu
        = TauCeti.PDE.energyFormH1 a 0 0 (g₁ : TauCeti.W1p mu Omega 2)
            (g₂ : TauCeti.W1p mu Omega 2) :=
          ((isApproxGreenFunction_iff_setAverage hball₁).1 hg₁ g₂).symm
      _ = TauCeti.PDE.energyFormH1 (fun x => (a x)ᵀ) 0 0 (g₂ : TauCeti.W1p mu Omega 2)
            (g₁ : TauCeti.W1p mu Omega 2) :=
          (energyFormH1_transpose_zero_zero a _ _).symm
      _ = ⨍ y in ball x₂ ρ₂, TauCeti.W1p.value (g₁ : TauCeti.W1p mu Omega 2) y ∂mu :=
          (isApproxGreenFunction_iff_setAverage hball₂).1 hg₂ g₁
  have hlower_T : ∀ w : TauCeti.W1p0 mu Omega 2,
      C * ‖w‖ ^ 2 ≤
        TauCeti.PDE.energyFormH1 (fun x => (a x)ᵀ) 0 0 (w : TauCeti.W1p mu Omega 2)
          (w : TauCeti.W1p mu Omega 2) := fun w => by
    rw [energyFormH1_transpose_zero_zero]
    exact hlower w
  have hg₁_nn := isApproxGreenFunction_nonneg_ae hg₁ hC hlower
  have hg₂_nn := isApproxGreenFunction_nonneg_ae hg₂ hC hlower_T
  have havg_nn : 0 ≤ ⨍ x in ball x₁ ρ₁, TauCeti.W1p.value (g₂ : TauCeti.W1p mu Omega 2) x ∂mu := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset hball₁ hg₂_nn))
  exact ⟨hrec, havg_nn, hg₁_nn, hg₂_nn⟩

end ApproxGreen

/-! ### 2. Off-diagonal Caccioppoli and Widman `H¹` energy decay for approximated Green functions -/

section OffDiagonalEnergy

variable {ι : Type*} [Fintype ι]

/-- Away from the pole ball `B(x₀, ρ)`, an approximated elliptic Green function is locally
`a`-harmonic on every open subdomain `U ⊆ Ω` disjoint from `B(x₀, ρ)`. -/
theorem isApproxGreenFunction_energyFormH1_eq_zero_offDiagonal
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega U : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {x₀ : EuclideanSpace ℝ ι} {ρ : ℝ}
    {g : TauCeti.W1p0 mu Omega 2}
    (hU : U ≤ Omega)
    (hdisj : Disjoint (U : Set (EuclideanSpace ℝ ι)) (ball x₀ ρ))
    (hg : IsApproxGreenFunction a x₀ ρ g) :
    ∀ v : TauCeti.W1p0 mu U 2,
      TauCeti.PDE.energyFormH1 a 0 0
        (TauCeti.W1p.restrictL hU (g : TauCeti.W1p mu Omega 2))
        (v : TauCeti.W1p mu U 2) = 0 := by
  intro v
  rw [TauCeti.PDE.energyFormH1_restrictL,
    (isApproxGreenFunction_iff.1 hg) (TauCeti.W1p0.extendByZeroL hU v)]
  refine integral_eq_zero_of_ae ?_
  have hval_ext :
      ∀ᵐ x ∂mu.restrict (Omega : Set (EuclideanSpace ℝ ι)),
        x ∉ (U : Set (EuclideanSpace ℝ ι)) →
          TauCeti.W1p.value
            ((TauCeti.W1p0.extendByZeroL hU v : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2)
            x = 0 := by
    have htop := TauCeti.W1p0.value_extendByZeroL_ae_eq_zero_compl v
    have hcomp : TauCeti.W1p0.extendByZeroL (le_top : Omega ≤ ⊤)
        (TauCeti.W1p0.extendByZeroL hU v) = TauCeti.W1p0.extendByZeroL (le_top : U ≤ ⊤) v :=
      TauCeti.W1p0.extendByZeroL_extendByZeroL hU le_top v
    have hres := TauCeti.W1p.value_restrictL_ae (le_top : Omega ≤ ⊤)
      ((TauCeti.W1p0.extendByZeroL (le_top : Omega ≤ ⊤)
        (TauCeti.W1p0.extendByZeroL hU v) : TauCeti.W1p0 mu ⊤ 2) : TauCeti.W1p mu ⊤ 2)
    rw [TauCeti.W1p0.restrictL_extendByZeroL, hcomp] at hres
    filter_upwards [hres, ae_restrict_of_ae htop] with x hx h0 hnotU
    rw [hx, h0 hnotU]
  filter_upwards [ballAverageForcing_coeFn_ae mu Omega x₀ ρ, hval_ext] with x hfx hvx
  rw [hfx, ballAverageDensity_apply]
  by_cases hxU : x ∈ (U : Set (EuclideanSpace ℝ ι))
  · have hxnot : x ∉ ball x₀ ρ := Set.disjoint_left.1 hdisj hxU
    simp [hxnot]
  · rw [hvx hxU, mul_zero]; rfl

variable [DecidableEq ι]

/-- **Off-diagonal `H¹` energy decay for approximated elliptic Green functions (`n ≥ 2`).**
There exists a dimensional constant `C > 0` such that whenever `g ∈ H¹₀(Ω)` is an approximated
elliptic Green function for `-div(a ∇·)` (`0 < λ ≤ Λ`) with pole ball `B(x₀, ρ)`, on every ball
`B(y, R) ⊆ Ω` disjoint from `B(x₀, ρ)` and every `0 < r ≤ R`, writing
`K = C * ((2 Λ / λ)² + 1)`,

`∫_{B(y, r)} ‖∇g‖² ≤ ((K + 1) / K) * (r / R) ^ (2 * holeFillingExponent K) * ∫_{B(y, R)} ‖∇g‖²`.
-/
theorem green_caccioppoli_offDiagonal_energy_le (hdim : 2 ≤ Fintype.card ι) :
    ∃ C : ℝ, 0 < C ∧ ∀ {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
      {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {lam Lam : ℝ} {x₀ y : EuclideanSpace ℝ ι} {ρ r R : ℝ}
      {g : TauCeti.W1p0 mu Omega 2},
      TauCeti.PDE.UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      IsApproxGreenFunction a x₀ ρ g →
      0 < r → r ≤ R →
      ball y R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      Disjoint (ball y R) (ball x₀ ρ) →
      let K := C * ((2 * Lam / lam) ^ 2 + 1)
      ∫ x in ball y r, ‖TauCeti.W1p.gradient (g : TauCeti.W1p mu Omega 2) x‖ ^ 2 ∂mu ≤
        ((K + 1) / K) * (r / R) ^ (2 * holeFillingExponent K) *
          ∫ x in ball y R, ‖TauCeti.W1p.gradient (g : TauCeti.W1p mu Omega 2) x‖ ^ 2 ∂mu := by
  obtain ⟨C, hCpos, hdecay⟩ := caccioppoli_interior_widmanPowerDecay (ι := ι) hdim
  refine ⟨C, hCpos, ?_⟩
  intro mu _ Omega a lam Lam x₀ y ρ r R g h ha hg hr hrR hball hdisj K
  let U : Opens (EuclideanSpace ℝ ι) := ⟨ball y R, isOpen_ball⟩
  have hU : U ≤ Omega := hball
  have hharm := isApproxGreenFunction_energyFormH1_eq_zero_offDiagonal hU hdisj hg
  have hd := hdecay (mu := mu) (Omega := U) (a := a) (u := TauCeti.W1p.restrictL hU
    (g : TauCeti.W1p mu Omega 2)) (x₀ := y) (r := r) (R := R)
    (h.mono_set hball) (ha.mono_measure (Measure.restrict_mono hball le_rfl))
    hharm hr hrR subset_rfl
  have hgr_R : ∫ x in ball y R,
      ‖TauCeti.W1p.gradient (TauCeti.W1p.restrictL hU (g : TauCeti.W1p mu Omega 2)) x‖ ^ 2 ∂mu =
      ∫ x in ball y R, ‖TauCeti.W1p.gradient (g : TauCeti.W1p mu Omega 2) x‖ ^ 2 ∂mu := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.gradient_restrictL_ae hU (g : TauCeti.W1p mu Omega 2)] with x hx
    rw [hx]
  have hgr_r : ∫ x in ball y r,
      ‖TauCeti.W1p.gradient (TauCeti.W1p.restrictL hU (g : TauCeti.W1p mu Omega 2)) x‖ ^ 2 ∂mu =
      ∫ x in ball y r, ‖TauCeti.W1p.gradient (g : TauCeti.W1p mu Omega 2) x‖ ^ 2 ∂mu := by
    refine integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hrR) ?_)
    filter_upwards [TauCeti.W1p.gradient_restrictL_ae hU (g : TauCeti.W1p mu Omega 2)] with x hx
    rw [hx]
  rwa [hgr_r, hgr_R] at hd

/-- **Off-diagonal Caccioppoli `L²`-to-`H¹` estimate for approximated elliptic Green functions**
(valid in all dimensions `ι`). -/
theorem green_caccioppoli_offDiagonal_L2_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
      {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {lam Lam : ℝ} {x₀ y : EuclideanSpace ℝ ι} {ρ r R : ℝ}
      {g : TauCeti.W1p0 mu Omega 2},
      TauCeti.PDE.UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam →
      AEStronglyMeasurable a (mu.restrict Omega) →
      IsApproxGreenFunction a x₀ ρ g →
      r < R → ball y R ⊆ (Omega : Set (EuclideanSpace ℝ ι)) →
      Disjoint (ball y R) (ball x₀ ρ) →
      ∫ x in ball y r, ‖TauCeti.W1p.gradient (g : TauCeti.W1p mu Omega 2) x‖ ^ 2 ∂mu ≤
        2 * ((2 * Lam / lam) ^ 2 + 1) * (C / (R - r)) ^ 2 *
          ∫ x in ball y R, TauCeti.W1p.value (g : TauCeti.W1p mu Omega 2) x ^ 2 ∂mu := by
  obtain ⟨C, hCpos, hcacc⟩ :=
    TauCeti.PDE.exists_setIntegral_ball_norm_gradient_sq_le_divergence (ι := ι)
  refine ⟨C, hCpos, ?_⟩
  intro mu _ Omega a lam Lam x₀ y ρ r R g h ha hg hrR hball hdisj
  let U : Opens (EuclideanSpace ℝ ι) := ⟨ball y R, isOpen_ball⟩
  have hU : U ≤ Omega := hball
  have hharm := isApproxGreenFunction_energyFormH1_eq_zero_offDiagonal hU hdisj hg
  have hc := hcacc (mu := mu) (Omega := U) (a := a) (F := 0)
    (u := TauCeti.W1p.restrictL hU (g : TauCeti.W1p mu Omega 2)) (x₀ := y) (r := r) (R := R)
    (h.mono_set hball) (ha.mono_measure (Measure.restrict_mono hball le_rfl)) MemLp.zero
    (fun v => by simpa using hharm v) hrR subset_rfl
  simp only [Pi.zero_apply, norm_zero, zero_pow (by norm_num : 2 ≠ 0), integral_zero,
    mul_zero, add_zero] at hc
  have hgr_r : ∫ x in ball y r,
      ‖TauCeti.W1p.gradient (TauCeti.W1p.restrictL hU (g : TauCeti.W1p mu Omega 2)) x‖ ^ 2 ∂mu =
      ∫ x in ball y r, ‖TauCeti.W1p.gradient (g : TauCeti.W1p mu Omega 2) x‖ ^ 2 ∂mu := by
    refine integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hrR.le) ?_)
    filter_upwards [TauCeti.W1p.gradient_restrictL_ae hU (g : TauCeti.W1p mu Omega 2)] with x hx
    rw [hx]
  have hval_R : ∫ x in ball y R,
      TauCeti.W1p.value (TauCeti.W1p.restrictL hU (g : TauCeti.W1p mu Omega 2)) x ^ 2 ∂mu =
      ∫ x in ball y R, TauCeti.W1p.value (g : TauCeti.W1p mu Omega 2) x ^ 2 ∂mu := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_restrictL_ae hU (g : TauCeti.W1p mu Omega 2)] with x hx
    rw [hx]
  rwa [hgr_r, hval_R] at hc

end OffDiagonalEnergy

/-! ### 3. Affine covariance of planar Green maps, convex envelopes, and Monge–Ampère functionals -/

section AffineCovariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Real affine equivalences preserve `TauCeti.HasStrictSupportingHyperplanes`, transporting
outward strict supporting normals via the inverse adjoint `(T.linear.symm)†`. -/
theorem hasStrictSupportingHyperplanes_image_affineEquiv (T : E ≃ᵃ[ℝ] E) (Ω : Set E) :
    TauCeti.HasStrictSupportingHyperplanes (T '' Ω) ↔
      TauCeti.HasStrictSupportingHyperplanes Ω := by
  have hfwd : ∀ (S : E ≃ᵃ[ℝ] E) (U : Set E),
      TauCeti.HasStrictSupportingHyperplanes U →
        TauCeti.HasStrictSupportingHyperplanes (S '' U) := by
    intro S U hU
    have hH : IsHomeomorph S := by
      have hEq : (S : E → E) = ⇑S.toContinuousAffineEquiv.toHomeomorph := rfl
      rw [hEq]
      exact S.toContinuousAffineEquiv.toHomeomorph.isHomeomorph
    rw [TauCeti.hasStrictSupportingHyperplanes_iff] at hU ⊢
    intro x' hx'
    rw [← hH.image_frontier U] at hx'
    obtain ⟨x, hx, rfl⟩ := hx'
    obtain ⟨q, hq⟩ := hU x hx
    let L : E →ₗ[ℝ] E := S.linear.symm.toLinearMap
    refine ⟨LinearMap.adjoint L q, fun y' hy' hyx => ?_⟩
    rw [← hH.image_closure U] at hy'
    obtain ⟨y, hy, rfl⟩ := hy'
    have hne : y ≠ x := fun h => hyx (congrArg S h)
    have hsub : L (S y - S x) = y - x := by
      have h1 : S y - S x = S.linear (y - x) := by
        have hadd := S.map_vadd x (y - x)
        simp only [vadd_eq_add, sub_add_cancel] at hadd
        exact (eq_sub_of_add_eq hadd.symm).symm
      rw [h1]
      exact S.linear.symm_apply_apply (y - x)
    rw [LinearMap.adjoint_inner_left, hsub]
    exact hq y hy hne
  exact ⟨fun h => by simpa [image_image] using hfwd T.symm (T '' Ω) h, hfwd T Ω⟩

/-- **Affine covariance of `TauCeti.boundaryConvexEnvelope`.** For every real affine equivalence
`T : E ≃ᵃ[ℝ] E`, every set `Ω ⊆ E`, every boundary datum `φ : E → ℝ`, and every `x : E`,

`boundaryConvexEnvelope (T '' Ω) (φ ∘ T.symm) (T x) = boundaryConvexEnvelope Ω φ x`. -/
theorem boundaryConvexEnvelope_image_affineEquiv (T : E ≃ᵃ[ℝ] E) (Ω : Set E)
    (φ : E → ℝ) (x : E) :
    TauCeti.boundaryConvexEnvelope (T '' Ω) (φ ∘ T.symm) (T x) =
      TauCeti.boundaryConvexEnvelope Ω φ x := by
  have hH : IsHomeomorph T := by
    have hEq : (T : E → E) = ⇑T.toContinuousAffineEquiv.toHomeomorph := rfl
    rw [hEq]
    exact T.toContinuousAffineEquiv.toHomeomorph.isHomeomorph
  have hfr : frontier (T '' Ω) = T '' frontier Ω := (hH.image_frontier Ω).symm
  rw [TauCeti.boundaryConvexEnvelope_apply, TauCeti.boundaryConvexEnvelope_apply]
  congr 1
  ext v
  constructor
  · rintro ⟨p', c', hle, rfl⟩
    let L : E →ₗ[ℝ] E := T.linear.toLinearMap
    refine ⟨LinearMap.adjoint L p', c' + ⟪p', T 0⟫_ℝ, fun z hz => ?_, ?_⟩
    · have h1 := hle (T z) (hfr ▸ mem_image_of_mem T hz)
      have hTz : T z = L z + T 0 := by
        have := T.map_vadd 0 z
        simpa [L, vadd_eq_add] using this
      simp only [Function.comp_apply, AffineEquiv.symm_apply_apply] at h1
      rw [LinearMap.adjoint_inner_left]
      rw [hTz, inner_add_right] at h1
      linarith
    · have hTx : T x = L x + T 0 := by
        have := T.map_vadd 0 x
        simpa [L, vadd_eq_add] using this
      rw [LinearMap.adjoint_inner_left, hTx, inner_add_right]
      ring
  · rintro ⟨p, c, hle, rfl⟩
    let Linv : E →ₗ[ℝ] E := T.linear.symm.toLinearMap
    refine ⟨LinearMap.adjoint Linv p, c - ⟪LinearMap.adjoint Linv p, T 0⟫_ℝ, fun w hw => ?_, ?_⟩
    · rw [hfr] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      have hLz : Linv (T z - T 0) = z := by
        have hadd := T.map_vadd 0 z
        simp only [vadd_eq_add, add_zero] at hadd
        have hsub : T z - T 0 = T.linear z := (eq_sub_of_add_eq hadd.symm).symm
        rw [hsub]
        exact T.linear.symm_apply_apply z
      have hinner : ⟪LinearMap.adjoint Linv p, T z⟫_ℝ - ⟪LinearMap.adjoint Linv p, T 0⟫_ℝ =
          ⟪p, z⟫_ℝ := by
        rw [← inner_sub_right, LinearMap.adjoint_inner_left, hLz]
      have h1 := hle z hz
      simp only [Function.comp_apply, AffineEquiv.symm_apply_apply]
      linarith
    · have hLx : Linv (T x - T 0) = x := by
        have hadd := T.map_vadd 0 x
        simp only [vadd_eq_add, add_zero] at hadd
        have hsub : T x - T 0 = T.linear x := (eq_sub_of_add_eq hadd.symm).symm
        rw [hsub]
        exact T.linear.symm_apply_apply x
      have hinner : ⟪LinearMap.adjoint Linv p, T x⟫_ℝ - ⟪LinearMap.adjoint Linv p, T 0⟫_ℝ =
          ⟪p, x⟫_ℝ := by
        rw [← inner_sub_right, LinearMap.adjoint_inner_left, hLx]
      linarith

omit [FiniteDimensional ℝ E] in
/-- **Affine covariance of `TauCeti.boundaryCone`.** For every real affine equivalence
`T : E ≃ᵃ[ℝ] E`, every `Ω ⊆ E`, and all `x₀, x : E`,
`boundaryCone (T '' Ω) (T x₀) (T x) = boundaryCone Ω x₀ x`. -/
theorem boundaryCone_image_affineEquiv (T : E ≃ᵃ[ℝ] E) (Ω : Set E) (x₀ x : E) :
    TauCeti.boundaryCone (T '' Ω) (T x₀) (T x) = TauCeti.boundaryCone Ω x₀ x := by
  rw [TauCeti.boundaryCone_apply, TauCeti.boundaryCone_apply]
  congr 1
  have hsub : T x - T x₀ = T.linear (x - x₀) := by
    have hadd := T.map_vadd x₀ (x - x₀)
    simp only [vadd_eq_add, sub_add_cancel] at hadd
    exact (eq_sub_of_add_eq hadd.symm).symm
  rw [hsub]
  have hset : {v : E | T x₀ + v ∈ T '' Ω} = T.linear '' {w : E | x₀ + w ∈ Ω} := by
    ext v; constructor
    · rintro ⟨y, hy, hyEq⟩
      refine ⟨y - x₀, by simpa [add_sub_cancel] using hy, ?_⟩
      have h1 : T y - T x₀ = T.linear (y - x₀) := by
        have hadd := T.map_vadd x₀ (y - x₀)
        simp only [vadd_eq_add, sub_add_cancel] at hadd
        exact (eq_sub_of_add_eq hadd.symm).symm
      rw [← h1, hyEq, add_sub_cancel_left]
    · rintro ⟨w, hw, rfl⟩
      exact ⟨x₀ + w, hw, by simpa [vadd_eq_add, add_comm] using T.map_vadd x₀ w⟩
  rw [hset, gauge_def, gauge_def]
  congr 1; ext r
  simp only [mem_ofPred_eq]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨y, ⟨w, hw, rfl⟩, hyEq⟩
    exact ⟨w, hw, T.linear.injective (by simpa [map_smul] using hyEq)⟩
  · rintro ⟨w, hw, hwEq⟩
    dsimp only at hwEq
    exact ⟨T.linear w, ⟨w, hw, rfl⟩, by dsimp only; rw [← map_smul, hwEq]⟩

/-- Real affine equivalence on `ℂ` underlying `TauCeti.Green.affineMap A.toContinuousLinearMap c`
for an invertible real linear map `A : ℂ ≃L[ℝ] ℂ` and translation `c : ℂ`. -/
def greenAffineEquiv (A : ℂ ≃L[ℝ] ℂ) (c : ℂ) : ℂ ≃ᵃ[ℝ] ℂ :=
  A.toLinearEquiv.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ c)

lemma greenAffineEquiv_def (A : ℂ ≃L[ℝ] ℂ) (c : ℂ) :
    greenAffineEquiv A c = A.toLinearEquiv.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ c) := by
  rw [greenAffineEquiv]

@[simp, grind =]
lemma greenAffineEquiv_apply (A : ℂ ≃L[ℝ] ℂ) (c z : ℂ) :
    greenAffineEquiv A c z = TauCeti.Green.affineMap A.toContinuousLinearMap c z := by
  rw [greenAffineEquiv_def]; simp [TauCeti.Green.affineMap_apply, vadd_eq_add, add_comm]

lemma greenAffineEquiv_linear (A : ℂ ≃L[ℝ] ℂ) (c : ℂ) :
    (greenAffineEquiv A c).linear = A.toLinearEquiv := by
  rw [greenAffineEquiv_def]; ext z; rfl

/-- **Planar Green-map covariance of `boundaryConvexEnvelope`.** Pulling back boundary data along
`TauCeti.Green.affineMap A.toContinuousLinearMap c` commutes with taking the boundary convex
envelope. -/
theorem boundaryConvexEnvelope_image_greenAffineMap (A : ℂ ≃L[ℝ] ℂ) (c : ℂ)
    (Ω : Set ℂ) (φ : ℂ → ℝ) (z : ℂ) :
    TauCeti.boundaryConvexEnvelope
        (TauCeti.Green.affineMap A.toContinuousLinearMap c '' Ω)
        (φ ∘ (greenAffineEquiv A c).symm)
        (TauCeti.Green.affineMap A.toContinuousLinearMap c z) =
      TauCeti.boundaryConvexEnvelope Ω φ z := by
  have himg : TauCeti.Green.affineMap A.toContinuousLinearMap c '' Ω =
      (greenAffineEquiv A c) '' Ω := by
    ext w; simp [greenAffineEquiv_apply]
  rw [himg, ← greenAffineEquiv_apply A c z]
  exact boundaryConvexEnvelope_image_affineEquiv (greenAffineEquiv A c) Ω φ z

/-- **Joint Monge–Ampère and planar area Jacobian bridge under `TauCeti.Green.affineMap`.**
For any measurable set `s ⊆ ℂ` and `f : ℂ → EReal`, both the planar Lebesgue area
(`TauCeti.Green.volume_affineMap_image`) and the Monge–Ampère measure pullback
(`TauCeti.mongeAmpereMeasure_comp_affineEquiv_apply`) scale by the exact same factor
`ENNReal.ofReal |det A|`. -/
theorem mongeAmpereMeasure_greenAffineMap_jacobian (A : ℂ ≃L[ℝ] ℂ) (c : ℂ)
    (f : ℂ → EReal) {s : Set ℂ} (hs : MeasurableSet s) :
    TauCeti.mongeAmpereMeasure (volume : Measure ℂ)
        (f ∘ TauCeti.Green.affineMap A.toContinuousLinearMap c) s =
      ENNReal.ofReal |A.toLinearEquiv.toLinearMap.det| *
        TauCeti.mongeAmpereMeasure (volume : Measure ℂ) f
          (TauCeti.Green.affineMap A.toContinuousLinearMap c '' s) ∧
    (volume : Measure ℂ) (TauCeti.Green.affineMap A.toContinuousLinearMap c '' s) =
      ENNReal.ofReal |A.toLinearEquiv.toLinearMap.det| * (volume : Measure ℂ) s := by
  refine ⟨?_, TauCeti.Green.volume_affineMap_image A c s⟩
  have hcomp : f ∘ TauCeti.Green.affineMap A.toContinuousLinearMap c =
      f ∘ (greenAffineEquiv A c) := by
    ext z; simp [greenAffineEquiv_apply]
  have himg : TauCeti.Green.affineMap A.toContinuousLinearMap c '' s =
      (greenAffineEquiv A c) '' s := by
    ext z; simp [greenAffineEquiv_apply]
  rw [hcomp, himg, TauCeti.mongeAmpereMeasure_comp_affineEquiv_apply (volume : Measure ℂ) f
    (greenAffineEquiv A c) hs, greenAffineEquiv_linear]

/-- **Polygonal winding approximation transported along `TauCeti.Green.affineMap` into a convex
envelope domain.** Given a closed absolutely continuous curve `γ` in an open domain `U ⊆ ℂ`
with vanishing index outside `U`, `TauCeti.Green.exists_polygonal_approximation_winding`
produces closed polygonal approximants whose affine images lie eventually inside
`affineMap A c '' U` and whose convex hulls transform covariantly. -/
theorem exists_polygonal_approximation_greenAffineMap
    (A : ℂ ≃L[ℝ] ℂ) (c : ℂ) {γ : ℝ → ℂ} {a b : ℝ} {U : Set ℂ}
    (hab : a < b) (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (hU : IsOpen U) (htrace : γ '' uIcc a b ⊆ U)
    (hindex : ∀ z ∉ U, TauCeti.Contour.windingNumber γ a b z = 0) :
    ∃ γn : ℕ → ℝ → ℂ,
      (∀ n, TauCeti.IsPolygonalOnInterval (γn n) a b ∧
        AbsolutelyContinuousOnInterval
          (TauCeti.Green.affineMap A.toContinuousLinearMap c ∘ γn n) a b ∧
        convexHull ℝ ((TauCeti.Green.affineMap A.toContinuousLinearMap c ∘ γn n) '' uIcc a b) =
          TauCeti.Green.affineMap A.toContinuousLinearMap c ''
            convexHull ℝ (γn n '' uIcc a b)) ∧
      Tendsto (fun n => ∫ z : ℂ,
          |TauCeti.Green.windingWeight (γn n) a b z - TauCeti.Green.windingWeight γ a b z|)
        atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        (TauCeti.Green.affineMap A.toContinuousLinearMap c ∘ γn n) '' uIcc a b ⊆
          TauCeti.Green.affineMap A.toContinuousLinearMap c '' U := by
  obtain ⟨γn, hpoly, -, -, hwind, hev⟩ :=
    TauCeti.Green.exists_polygonal_approximation_winding hab hγ hclosed hU htrace hindex
  refine ⟨γn, fun n => ?_, hwind, ?_⟩
  · refine ⟨(hpoly n).1,
      TauCeti.Green.absolutelyContinuousOnInterval_affineMap A.toContinuousLinearMap c
        (hpoly n).2.1,
      ?_⟩
    rw [image_comp, TauCeti.Green.affineMap_image_convexHull]
  · filter_upwards [hev] with n hn
    rw [image_comp]
    exact image_mono hn.1

end AffineCovariance

/-! ### 4. Lower convex envelope, contact-set Monge–Ampère bound, and ABP bridge -/

section ConvexEnvelopeABPBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **lower convex envelope** of a function `u : E → ℝ` on a domain `Ω ⊆ E`: the pointwise
supremum of all affine functions `x ↦ ⟪p, x⟫_ℝ + c` lying below `u` everywhere on `closure Ω`. -/
def lowerConvexEnvelope (Ω : Set E) (u : E → ℝ) (x : E) : ℝ :=
  sSup {v : ℝ | ∃ (p : E) (c : ℝ), (∀ z ∈ closure Ω, ⟪p, z⟫_ℝ + c ≤ u z) ∧ v = ⟪p, x⟫_ℝ + c}

lemma lowerConvexEnvelope_def (Ω : Set E) (u : E → ℝ) :
    lowerConvexEnvelope Ω u = fun x =>
      sSup {v : ℝ | ∃ (p : E) (c : ℝ),
        (∀ z ∈ closure Ω, ⟪p, z⟫_ℝ + c ≤ u z) ∧ v = ⟪p, x⟫_ℝ + c} := by
  ext x; rw [lowerConvexEnvelope]

@[simp, grind =]
lemma lowerConvexEnvelope_apply (Ω : Set E) (u : E → ℝ) (x : E) :
    lowerConvexEnvelope Ω u x =
      sSup {v : ℝ | ∃ (p : E) (c : ℝ),
        (∀ z ∈ closure Ω, ⟪p, z⟫_ℝ + c ≤ u z) ∧ v = ⟪p, x⟫_ℝ + c} := by
  rw [lowerConvexEnvelope]

/-- The **lower contact set** of `u` on `Ω`: interior points where `u` coincides with its lower
convex envelope `lowerConvexEnvelope Ω u`. -/
def lowerContactSet (Ω : Set E) (u : E → ℝ) : Set E :=
  {x ∈ Ω | lowerConvexEnvelope Ω u x = u x}

lemma lowerContactSet_def (Ω : Set E) (u : E → ℝ) :
    lowerContactSet Ω u = {x ∈ Ω | lowerConvexEnvelope Ω u x = u x} := by
  rw [lowerContactSet]

@[simp, grind =]
lemma mem_lowerContactSet {Ω : Set E} {u : E → ℝ} {x : E} :
    x ∈ lowerContactSet Ω u ↔ x ∈ Ω ∧ lowerConvexEnvelope Ω u x = u x := by
  rw [lowerContactSet_def]; rfl

lemma lowerContactSet_subset (Ω : Set E) (u : E → ℝ) :
    lowerContactSet Ω u ⊆ Ω := fun _ hx => hx.1

section LowerEnvelopeProperties

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma bddAbove_lowerMinorants {Ω : Set E} {u : E → ℝ} {x : E} (hx : x ∈ closure Ω) :
    BddAbove {v : ℝ | ∃ (p : E) (c : ℝ),
      (∀ z ∈ closure Ω, ⟪p, z⟫_ℝ + c ≤ u z) ∧ v = ⟪p, x⟫_ℝ + c} := by
  refine ⟨u x, ?_⟩
  rintro v ⟨p, c, hle, rfl⟩
  exact hle x hx

private lemma nonempty_lowerMinorants {Ω : Set E} (hb : IsBounded Ω) (hne : Ω.Nonempty)
    {u : E → ℝ} (hu : ContinuousOn u (closure Ω)) (x : E) :
    {v : ℝ | ∃ (p : E) (c : ℝ),
      (∀ z ∈ closure Ω, ⟪p, z⟫_ℝ + c ≤ u z) ∧ v = ⟪p, x⟫_ℝ + c}.Nonempty := by
  obtain ⟨y₀, _, hy₀⟩ := hb.isCompact_closure.exists_isMinOn hne.closure hu
  exact ⟨u y₀, 0, u y₀, fun z hz => by simpa using isMinOn_iff.1 hy₀ z hz, by simp⟩

omit [FiniteDimensional ℝ E] in
lemma affine_le_lowerConvexEnvelope {Ω : Set E} {u : E → ℝ} {p : E} {c : ℝ}
    (hpc : ∀ z ∈ closure Ω, ⟪p, z⟫_ℝ + c ≤ u z) {x : E} (hx : x ∈ closure Ω) :
    ⟪p, x⟫_ℝ + c ≤ lowerConvexEnvelope Ω u x := by
  rw [lowerConvexEnvelope_apply]
  exact le_csSup (bddAbove_lowerMinorants hx) ⟨p, c, hpc, rfl⟩

lemma lowerConvexEnvelope_le {Ω : Set E} (hb : IsBounded Ω) (hne : Ω.Nonempty)
    {u : E → ℝ} (hu : ContinuousOn u (closure Ω)) {x : E} (hx : x ∈ closure Ω) :
    lowerConvexEnvelope Ω u x ≤ u x := by
  rw [lowerConvexEnvelope_apply]
  refine csSup_le (nonempty_lowerMinorants hb hne hu x) ?_
  rintro v ⟨p, c, hle, rfl⟩
  exact hle x hx

/-- `lowerConvexEnvelope Ω u` is bounded above by `TauCeti.boundaryConvexEnvelope Ω u` on
`closure Ω`, since every affine minorant on `closure Ω` restricts to `frontier Ω`. -/
theorem lowerConvexEnvelope_le_boundaryConvexEnvelope [Nontrivial E]
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty)
    {u : E → ℝ} (hu : ContinuousOn u (closure Ω)) {x : E} (hx : x ∈ closure Ω) :
    lowerConvexEnvelope Ω u x ≤ TauCeti.boundaryConvexEnvelope Ω u x := by
  rw [lowerConvexEnvelope_apply]
  refine csSup_le (nonempty_lowerMinorants hb hne hu x) ?_
  rintro v ⟨p, c, hle, rfl⟩
  exact TauCeti.affine_le_boundaryConvexEnvelope hΩo hΩc hb hne (hu.mono frontier_subset_closure)
    (fun z hz => hle z (frontier_subset_closure hz)) hx

/-- Subtracting a constant `m` shifts `lowerConvexEnvelope Ω u` by `-m`. -/
lemma lowerConvexEnvelope_sub_const {Ω : Set E} (hb : IsBounded Ω) (hne : Ω.Nonempty)
    {u : E → ℝ} (hu : ContinuousOn u (closure Ω)) (m : ℝ) {x : E} (hx : x ∈ closure Ω) :
    lowerConvexEnvelope Ω (fun y => u y - m) x = lowerConvexEnvelope Ω u x - m := by
  refine le_antisymm ?_ ?_
  · rw [lowerConvexEnvelope_apply]
    refine csSup_le (nonempty_lowerMinorants hb hne (hu.sub continuousOn_const) x) ?_
    rintro v ⟨p, c, hle, rfl⟩
    have h1 := affine_le_lowerConvexEnvelope (Ω := Ω) (u := u) (p := p) (c := c + m)
      (fun z hz => by have := hle z hz; linarith) hx
    linarith
  · rw [sub_le_iff_le_add, lowerConvexEnvelope_apply]
    refine csSup_le (nonempty_lowerMinorants hb hne hu x) ?_
    rintro v ⟨p, c, hle, rfl⟩
    have h1 := affine_le_lowerConvexEnvelope (Ω := Ω) (u := fun y => u y - m)
      (p := p) (c := c - m) (fun z hz => by have := hle z hz; linarith) hx
    linarith

/-- `lowerConvexEnvelope Ω u` is convex on `closure Ω` for any bounded convex `Ω` and continuous
`u` on `closure Ω`. -/
theorem convexOn_lowerConvexEnvelope {Ω : Set E} (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) {u : E → ℝ} (hu : ContinuousOn u (closure Ω)) :
    ConvexOn ℝ (closure Ω) (lowerConvexEnvelope Ω u) := by
  refine ⟨hΩc.closure, fun x hx y hy a b ha hb' hab => ?_⟩
  have hxy : a • x + b • y ∈ closure Ω := hΩc.closure hx hy ha hb' hab
  rw [lowerConvexEnvelope_apply]
  refine csSup_le (nonempty_lowerMinorants hb hne hu (a • x + b • y)) ?_
  rintro v ⟨p, c, hle, rfl⟩
  have hxle := affine_le_lowerConvexEnvelope hle hx
  have hyle := affine_le_lowerConvexEnvelope hle hy
  have hlin : ⟪p, a • x + b • y⟫_ℝ + c = a * (⟪p, x⟫_ℝ + c) + b * (⟪p, y⟫_ℝ + c) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linear_combination -c * hab
  rw [hlin]
  exact add_le_add (mul_le_mul_of_nonneg_left hxle ha) (mul_le_mul_of_nonneg_left hyle hb')

/-- On domains with strict supporting hyperplanes, `lowerConvexEnvelope Ω u` agrees with `u` on
`frontier Ω` and is continuous on `closure Ω`. -/
theorem lowerConvexEnvelope_eqOn_frontier_and_continuousOn
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty)
    (hstrict : TauCeti.HasStrictSupportingHyperplanes Ω)
    {u : E → ℝ} (hu : ContinuousOn u (closure Ω)) :
    EqOn (lowerConvexEnvelope Ω u) u (frontier Ω) ∧
      ContinuousOn (lowerConvexEnvelope Ω u) (closure Ω) := by
  have hbar : ∀ x₀ ∈ frontier Ω, ∀ ε > 0, ∃ (p : E) (c : ℝ),
      (∀ y ∈ closure Ω, ⟪p, y⟫_ℝ + c ≤ u y) ∧ u x₀ - ε ≤ ⟪p, x₀⟫_ℝ + c := by
    intro x₀ hx₀ ε hε
    obtain ⟨q, hq⟩ := TauCeti.hasStrictSupportingHyperplanes_iff.1 hstrict x₀ hx₀
    obtain ⟨δ, hδ, hosc⟩ := Metric.continuousOn_iff.1 hu x₀ (frontier_subset_closure hx₀) ε hε
    let F : Set E := closure Ω \ ball x₀ δ
    have hFc : IsCompact F := hb.isCompact_closure.diff isOpen_ball
    rcases F.eq_empty_or_nonempty with hFe | hFne
    · refine ⟨0, u x₀ - ε, fun y hy => ?_, by simp⟩
      have hyb : y ∈ ball x₀ δ := by
        by_contra hnb
        exact Set.notMem_empty y (hFe ▸ ⟨hy, hnb⟩)
      have hd := Real.dist_eq (u y) (u x₀) ▸ hosc y hy hyb
      simp only [inner_zero_left, zero_add]
      linarith [(abs_lt.1 hd).1]
    · obtain ⟨y₁, _, hy₁min⟩ := hFc.exists_isMinOn hFne (hu.mono sdiff_subset)
      obtain ⟨y₂, hy₂F, hy₂max⟩ := hFc.exists_isMaxOn hFne
        (show Continuous (fun y : E => ⟪q, y - x₀⟫_ℝ) by fun_prop).continuousOn
      have hy₂ne : y₂ ≠ x₀ := fun h => hy₂F.2 (h ▸ mem_ball_self hδ)
      have hpos : 0 < -⟪q, y₂ - x₀⟫_ℝ := neg_pos.2 (hq y₂ hy₂F.1 hy₂ne)
      let K : ℝ := max 0 ((u x₀ - ε - u y₁) / (-⟪q, y₂ - x₀⟫_ℝ))
      have hK0 : 0 ≤ K := le_max_left _ _
      refine ⟨K • q, u x₀ - ε - ⟪K • q, x₀⟫_ℝ, fun y hy => ?_, by linarith⟩
      have hval : ⟪K • q, y⟫_ℝ + (u x₀ - ε - ⟪K • q, x₀⟫_ℝ) =
          u x₀ - ε + K * ⟪q, y - x₀⟫_ℝ := by
        rw [real_inner_smul_left, real_inner_smul_left, inner_sub_right]; ring
      rw [hval]
      by_cases hyb : y ∈ ball x₀ δ
      · have hd := Real.dist_eq (u y) (u x₀) ▸ hosc y hy hyb
        have hqy : ⟪q, y - x₀⟫_ℝ ≤ 0 := by
          rcases eq_or_ne y x₀ with rfl | hne'
          · simp
          · exact (hq y hy hne').le
        nlinarith [(abs_lt.1 hd).1, mul_nonpos_of_nonneg_of_nonpos hK0 hqy]
      · have hyF : y ∈ F := ⟨hy, hyb⟩
        have huy : u y₁ ≤ u y := isMinOn_iff.1 hy₁min y hyF
        have hqy : ⟪q, y - x₀⟫_ℝ ≤ ⟪q, y₂ - x₀⟫_ℝ := isMaxOn_iff.1 hy₂max y hyF
        have hmul : u x₀ - ε - u y₁ ≤ K * (-⟪q, y₂ - x₀⟫_ℝ) :=
          (div_le_iff₀ hpos).1 (le_max_right _ _)
        have hKqy : K * ⟪q, y - x₀⟫_ℝ ≤ K * ⟪q, y₂ - x₀⟫_ℝ := mul_le_mul_of_nonneg_left hqy hK0
        linarith
  have hEqFr : EqOn (lowerConvexEnvelope Ω u) u (frontier Ω) := by
    intro x₀ hx₀
    refine le_antisymm (lowerConvexEnvelope_le hb hne hu (frontier_subset_closure hx₀)) ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨p, c, hle, hge⟩ := hbar x₀ hx₀ ε hε
    linarith [affine_le_lowerConvexEnvelope hle (frontier_subset_closure hx₀)]
  refine ⟨hEqFr, fun x₀ hx₀ => ?_⟩
  by_cases hx₀Ω : x₀ ∈ Ω
  · have hconv := convexOn_lowerConvexEnvelope hΩc hb hne hu
    have hcontΩ : ContinuousOn (lowerConvexEnvelope Ω u) Ω :=
      (hconv.subset subset_closure hΩc).continuousOn hΩo
    exact (hcontΩ.continuousAt (hΩo.mem_nhds hx₀Ω)).continuousWithinAt
  · have hx₀fr : x₀ ∈ frontier Ω := by
      rw [frontier, hΩo.interior_eq]; exact ⟨hx₀, hx₀Ω⟩
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨p, c, hle, hge⟩ := hbar x₀ hx₀fr (ε / 2) (half_pos hε)
    have hLcont : Continuous (fun y : E => ⟪p, y⟫_ℝ + c) := by fun_prop
    obtain ⟨δ₁, hδ₁, hLosc⟩ := Metric.continuous_iff.1 hLcont x₀ (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, huosc⟩ := Metric.continuousOn_iff.1 hu x₀ hx₀ ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hdist => ?_⟩
    have h1 := Real.dist_eq _ _ ▸ hLosc y (lt_of_lt_of_le hdist (min_le_left _ _))
    have h2 := Real.dist_eq _ _ ▸ huosc y hy (lt_of_lt_of_le hdist (min_le_right _ _))
    have hlow : ⟪p, y⟫_ℝ + c ≤ lowerConvexEnvelope Ω u y := affine_le_lowerConvexEnvelope hle hy
    have hup : lowerConvexEnvelope Ω u y ≤ u y := lowerConvexEnvelope_le hb hne hu hy
    rw [Real.dist_eq, hEqFr hx₀fr, abs_lt]
    constructor
    · linarith [(abs_lt.1 h1).1]
    · linarith [(abs_lt.1 h2).2]

/-- Every upper contact point of `-u` on `Ω` lies in `lowerContactSet Ω u`. -/
theorem upperContactSet_neg_subset_lowerContactSet
    {Ω : Set E} (hb : IsBounded Ω) (hne : Ω.Nonempty)
    {u : E → ℝ} (hu : ContinuousOn u (closure Ω)) :
    TauCeti.PDE.upperContactSet (-u) Ω ⊆ lowerContactSet Ω u := by
  intro y hy
  rw [TauCeti.PDE.mem_upperContactSet] at hy
  obtain ⟨hyΩ, p, hp⟩ := hy
  refine ⟨hyΩ, le_antisymm (lowerConvexEnvelope_le hb hne hu (subset_closure hyΩ)) ?_⟩
  have hcl : ∀ z ∈ closure Ω, ⟪-p, z⟫_ℝ + (u y + ⟪p, y⟫_ℝ) ≤ u z := by
    have hclosed : IsClosed {z ∈ closure Ω | ⟪-p, z⟫_ℝ + (u y + ⟪p, y⟫_ℝ) ≤ u z} := by
      have hcont : ContinuousOn (fun z : E => u z - (⟪-p, z⟫_ℝ + (u y + ⟪p, y⟫_ℝ))) (closure Ω) :=
        hu.sub (by fun_prop)
      have hpre := hcont.preimage_isClosed_of_isClosed isClosed_closure
        (isClosed_Ici (a := (0 : ℝ)))
      have heq : closure Ω ∩ (fun z : E => u z - (⟪-p, z⟫_ℝ + (u y + ⟪p, y⟫_ℝ))) ⁻¹' Ici 0 =
          {z ∈ closure Ω | ⟪-p, z⟫_ℝ + (u y + ⟪p, y⟫_ℝ) ≤ u z} := by
        ext z; simp [sub_nonneg]
      rwa [heq] at hpre
    have hsub : Ω ⊆ {z ∈ closure Ω | ⟪-p, z⟫_ℝ + (u y + ⟪p, y⟫_ℝ) ≤ u z} := by
      intro z hz
      refine ⟨subset_closure hz, ?_⟩
      have h1 := hp z hz
      simp only [Pi.neg_apply, inner_sub_right, inner_neg_left] at h1 ⊢
      linarith
    intro z hz
    exact (closure_minimal hsub hclosed hz).2
  have h2 := affine_le_lowerConvexEnvelope hcl (subset_closure hyΩ)
  simp only [inner_neg_left] at h2
  linarith

/-- **Exact contact-set duality.** On a bounded open convex domain `Ω`, the lower contact set of
a continuous function `u` on `closure Ω` coincides with `TauCeti.PDE.upperContactSet (-u) Ω`. -/
theorem lowerContactSet_eq_upperContactSet_neg
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty)
    {u : E → ℝ} (hu : ContinuousOn u (closure Ω)) :
    lowerContactSet Ω u = TauCeti.PDE.upperContactSet (-u) Ω := by
  refine subset_antisymm ?_ (upperContactSet_neg_subset_lowerContactSet hb hne hu)
  classical
  let f : E → EReal := fun x => if x ∈ Ω then (lowerConvexEnvelope Ω u x : EReal) else ⊤
  have hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} :=
    TauCeti.convexOn_iff_convex_epigraph_ite.1
      ((convexOn_lowerConvexEnvelope hΩc hb hne hu).subset subset_closure hΩc)
  have hf_bot : ∀ x, f x ≠ ⊥ := fun x => by by_cases hx : x ∈ Ω <;> simp [f, hx]
  have hdom : interior {x | f x ≠ ⊤} = Ω := by
    have : {x | f x ≠ ⊤} = Ω := by ext x; by_cases hx : x ∈ Ω <;> simp [f, hx]
    rw [this, hΩo.interior_eq]
  intro y ⟨hyΩ, hyEq⟩
  have hne_sub := TauCeti.nonempty_subdifferential_of_mem_interior hf_conv hf_bot
    (hdom.symm ▸ hyΩ)
  obtain ⟨p, hp⟩ := hne_sub
  rw [TauCeti.mem_subdifferential_ite_iff (innerₗ E) hyΩ] at hp
  rw [TauCeti.PDE.mem_upperContactSet]
  refine ⟨hyΩ, -p, fun x hx => ?_⟩
  have h1 := hp x hx
  have h2 := lowerConvexEnvelope_le hb hne hu (subset_closure hx)
  simp only [innerₗ_apply_apply, hyEq] at h1
  simp only [Pi.neg_apply, inner_neg_left, real_inner_comm (x - y) p] at h1 ⊢
  linarith

private lemma isOpen_diff_lowerContactSet
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty)
    {u : E → ℝ} (hu : ContinuousOn u (closure Ω)) :
    IsOpen (Ω \ lowerContactSet Ω u) := by
  have hΓcontΩ : ContinuousOn (lowerConvexEnvelope Ω u) Ω :=
    ((convexOn_lowerConvexEnvelope hΩc hb hne hu).subset subset_closure hΩc).continuousOn hΩo
  have heq : Ω \ lowerContactSet Ω u =
      Ω ∩ (fun x => u x - lowerConvexEnvelope Ω u x) ⁻¹' Ioi (0 : ℝ) := by
    ext x
    simp only [Set.mem_sdiff, mem_lowerContactSet, mem_inter_iff, mem_preimage, mem_Ioi, sub_pos,
      not_and]
    exact ⟨fun ⟨hxΩ, hne'⟩ => ⟨hxΩ, lt_of_le_of_ne
        (lowerConvexEnvelope_le hb hne hu (subset_closure hxΩ)) (hne' hxΩ)⟩,
      fun ⟨hxΩ, hlt⟩ => ⟨hxΩ, fun _ => hlt.ne⟩⟩
  rw [heq]
  exact ((hu.mono subset_closure).sub hΓcontΩ).isOpen_inter_preimage hΩo isOpen_Ioi

private lemma measurableSet_lowerContactSet [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty)
    {u : E → ℝ} (hu : ContinuousOn u (closure Ω)) :
    MeasurableSet (lowerContactSet Ω u) := by
  have heq : lowerContactSet Ω u = Ω \ (Ω \ lowerContactSet Ω u) := by
    ext x; simp only [Set.mem_sdiff, mem_lowerContactSet]; tauto
  rw [heq]
  exact hΩo.measurableSet.diff (isOpen_diff_lowerContactSet hΩo hΩc hb hne hu).measurableSet

/-- **Zero Monge–Ampère mass off the lower contact set.** Let `Ω ⊆ E` be bounded, open, and
convex, and `u` continuous on `closure Ω`. For any measure `μ ≪ volume`, the Aleksandrov
Monge–Ampère measure of `lowerConvexEnvelope Ω u` assigns measure `0` to
`Ω \ lowerContactSet Ω u`. -/
theorem mongeAmpereMeasure_lowerConvexEnvelope_diff_lowerContactSet_eq_zero
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} (hμ : μ ≪ (volume : Measure E))
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) {u : E → ℝ} (hu : ContinuousOn u (closure Ω)) :
    TauCeti.mongeAmpereMeasure μ
      (fun x => if x ∈ Ω then (lowerConvexEnvelope Ω u x : EReal) else ⊤)
      (Ω \ lowerContactSet Ω u) = 0 := by
  let Γ := lowerConvexEnvelope Ω u
  let f : E → EReal := fun x => if x ∈ Ω then (Γ x : EReal) else ⊤
  have hΓconv : ConvexOn ℝ (closure Ω) Γ := convexOn_lowerConvexEnvelope hΩc hb hne hu
  have hΓconvΩ : ConvexOn ℝ Ω Γ := hΓconv.subset subset_closure hΩc
  have hS_open : IsOpen (Ω \ lowerContactSet Ω u) := isOpen_diff_lowerContactSet hΩo hΩc hb hne hu
  have hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} :=
    TauCeti.convexOn_iff_convex_epigraph_ite.1 hΓconvΩ
  have hf_bot : ∀ x, f x ≠ ⊥ := fun x => by by_cases hx : x ∈ Ω <;> simp [f, hx]
  have hMA := TauCeti.mongeAmpereMeasure_apply μ (ν := (volume : Measure E))
    hf_conv hf_bot hμ hS_open.measurableSet
  rw [hMA]
  -- Every subgradient at `y ∈ Ω \ lowerContactSet Ω u` also lies in `∂f(y')` for some `y' ≠ y`.
  have hsub_dup : TauCeti.subgradientImage (innerₗ E) f
      ((Ω \ lowerContactSet Ω u) ∩ interior {x | f x ≠ ⊤}) ⊆
      {p : E | ∃ x₁ x₂, x₁ ≠ x₂ ∧
        p ∈ TauCeti.subdifferential (innerₗ E) f x₁ ∧
        p ∈ TauCeti.subdifferential (innerₗ E) f x₂} := by
    intro p hp
    rw [TauCeti.mem_subgradientImage_iff] at hp
    obtain ⟨y, ⟨⟨hyΩ, hyNot⟩, _⟩, hp_y⟩ := hp
    have hy_lt : Γ y < u y :=
      lt_of_le_of_ne (lowerConvexEnvelope_le hb hne hu (subset_closure hyΩ))
        (fun h => hyNot ⟨hyΩ, h⟩)
    rw [TauCeti.mem_subdifferential_ite_iff (innerₗ E) hyΩ] at hp_y
    -- The supporting affine function `L(x) = Γ y + ⟪x - y, p⟫` lies below `u` on `closure Ω`.
    have hL_le_u : ∀ z ∈ closure Ω, Γ y + ⟪z - y, p⟫_ℝ ≤ u z := by
      have hclosed : IsClosed {z ∈ closure Ω | Γ y + ⟪z - y, p⟫_ℝ ≤ u z} := by
        have hcont : ContinuousOn (fun z : E => u z - (Γ y + ⟪z - y, p⟫_ℝ)) (closure Ω) :=
          hu.sub (by fun_prop)
        have hpre := hcont.preimage_isClosed_of_isClosed isClosed_closure
          (isClosed_Ici (a := (0 : ℝ)))
        have heq : closure Ω ∩ (fun z : E => u z - (Γ y + ⟪z - y, p⟫_ℝ)) ⁻¹' Ici 0 =
            {z ∈ closure Ω | Γ y + ⟪z - y, p⟫_ℝ ≤ u z} := by
          ext z; simp [sub_nonneg]
        rwa [heq] at hpre
      have hsub : Ω ⊆ {z ∈ closure Ω | Γ y + ⟪z - y, p⟫_ℝ ≤ u z} := fun z hz =>
        ⟨subset_closure hz,
          (hp_y z hz).trans (lowerConvexEnvelope_le hb hne hu (subset_closure hz))⟩
      intro z hz
      exact (closure_minimal hsub hclosed hz).2
    -- Since `L` touches `Γ` at `y`, `inf_{closure Ω} (u - L) = 0`, attained at `z₀ ∈ closure Ω`.
    obtain ⟨z₀, hz₀, hz₀_min⟩ := hb.isCompact_closure.exists_isMinOn hne.closure
      (hu.sub (show Continuous (fun z : E => Γ y + ⟪z - y, p⟫_ℝ) by fun_prop).continuousOn)
    have hε0 : u z₀ - (Γ y + ⟪z₀ - y, p⟫_ℝ) = 0 := by
      refine le_antisymm ?_ (sub_nonneg.2 (hL_le_u z₀ hz₀))
      by_contra hpos
      push Not at hpos
      set ε : ℝ := u z₀ - (Γ y + ⟪z₀ - y, p⟫_ℝ)
      have hmin_all : ∀ z ∈ closure Ω, ⟪p, z⟫_ℝ + (Γ y - ⟪p, y⟫_ℝ + ε) ≤ u z := by
        intro z hz
        have h1 : ε ≤ u z - (Γ y + ⟪z - y, p⟫_ℝ) := isMinOn_iff.1 hz₀_min z hz
        rw [real_inner_comm p (z - y), inner_sub_right] at h1
        linarith
      have hge := affine_le_lowerConvexEnvelope hmin_all (subset_closure hyΩ)
      linarith
    have hz₀_ne : z₀ ≠ y := by
      rintro rfl
      simp only [sub_self, inner_zero_left, add_zero] at hε0
      linarith
    -- Midpoint `y' = (1/2) • y + (1/2) • z₀` lies in `Ω`, differs from `y`, and has `p ∈ ∂f(y')`.
    set y' : E := (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z₀
    have hy'_Ω : y' ∈ Ω := by
      have hy_int : y ∈ interior Ω := by rwa [hΩo.interior_eq]
      have hmem := hΩc.combo_interior_closure_mem_interior hy_int hz₀
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rwa [hΩo.interior_eq] at hmem
    have hy'_ne : y ≠ y' := by
      intro heq
      have : (1 / 2 : ℝ) • (z₀ - y) = 0 := by
        have h1 : y' - y = (1 / 2 : ℝ) • (z₀ - y) := by
          simp only [y', smul_sub]; module
        rw [← heq, sub_self] at h1
        exact h1.symm
      rcases smul_eq_zero.1 this with hhalf | hzy
      · norm_num at hhalf
      · exact hz₀_ne (sub_eq_zero.1 hzy)
    have hΓy'_eq : Γ y' = Γ y + ⟪y' - y, p⟫_ℝ := by
      refine le_antisymm ?_ ?_
      · have hconv_mid := hΓconv.2 (subset_closure hyΩ) hz₀
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        have hΓz₀ : Γ z₀ ≤ u z₀ := lowerConvexEnvelope_le hb hne hu hz₀
        have hmid_diff : y' - y = (1 / 2 : ℝ) • (z₀ - y) := by
          simp only [y', smul_sub]; module
        simp only [smul_eq_mul] at hconv_mid
        rw [hmid_diff, real_inner_smul_left]
        linarith
      · exact hp_y y' hy'_Ω
    refine ⟨y, y', hy'_ne, (TauCeti.mem_subdifferential_ite_iff (innerₗ E) hyΩ).2 hp_y,
      (TauCeti.mem_subdifferential_ite_iff (innerₗ E) hy'_Ω).2 fun x hx => ?_⟩
    have hsplit : ⟪x - y, p⟫_ℝ = ⟪x - y', p⟫_ℝ + ⟪y' - y, p⟫_ℝ := by
      rw [← inner_add_left]; congr 1; abel
    have hpx := hp_y x hx
    simp only [innerₗ_apply_apply] at hpx ⊢
    linarith
  have hzero : μ {p : E | ∃ x₁ x₂, x₁ ≠ x₂ ∧
      p ∈ TauCeti.subdifferential (innerₗ E) f x₁ ∧
      p ∈ TauCeti.subdifferential (innerₗ E) f x₂} = 0 :=
    hμ (TauCeti.measure_setOf_exists_ne_mem_subdifferential_eq_zero (μ := (volume : Measure E)) f)
  exact measure_mono_null hsub_dup hzero

private lemma abs_det_hessianOperator_neg {Ω : Set E} (hΩo : IsOpen Ω)
    {u : E → ℝ} (hu2 : ContDiffOn ℝ 2 u Ω) {y : E} (hy : y ∈ Ω) :
    |(TauCeti.hessianOperator (-u) y).det| = |(TauCeti.hessianOperator u y).det| := by
  have h1 : fderiv ℝ (-u) =ᶠ[𝓝 y] -(fderiv ℝ u) := by
    filter_upwards [hΩo.mem_nhds hy] with z hz
    exact ((hu2.differentiableOn (by norm_num)).differentiableAt
      (hΩo.mem_nhds hz)).hasFDerivAt.neg.fderiv
  have h2 : fderiv ℝ (fderiv ℝ (-u)) y = -(fderiv ℝ (fderiv ℝ u) y) := by
    rw [h1.fderiv_eq, fderiv_neg]
  have hneg_op : TauCeti.hessianOperator (-u) y = -TauCeti.hessianOperator u y := by
    ext w
    apply (InnerProductSpace.toDual ℝ E).injective
    have hL : (InnerProductSpace.toDual ℝ E) (TauCeti.hessianOperator (-u) y w) =
        fderiv ℝ (fderiv ℝ (-u)) y w :=
      congrArg (fun T => T w) (TauCeti.toDual_hessianOperator (-u) y)
    have hR : (InnerProductSpace.toDual ℝ E) (TauCeti.hessianOperator u y w) =
        fderiv ℝ (fderiv ℝ u) y w :=
      congrArg (fun T => T w) (TauCeti.toDual_hessianOperator u y)
    rw [hL, h2, _root_.neg_apply, _root_.neg_apply, map_neg, hR]
  have hdet_eq : (TauCeti.hessianOperator (-u) y).det =
      ((-1 : ℝ) • (TauCeti.hessianOperator u y : E →ₗ[ℝ] E)).det := by
    rw [hneg_op, neg_one_smul]
    rfl
  rw [hdet_eq, LinearMap.det_smul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- **Convex-envelope contact-set Monge–Ampère bound.** Let `Ω ⊆ E` be bounded, open, and convex,
`u` continuous on `closure Ω` and `C²` on `Ω`, and `μ` an additive Haar measure on `E`. Then:
1. The Aleksandrov Monge–Ampère measure of `lowerConvexEnvelope Ω u` on `Ω` concentrates
   entirely on `lowerContactSet Ω u`.
2. It is bounded above by the Hessian determinant integral of `u` over `lowerContactSet Ω u`:
   `MA_{lowerConvexEnvelope Ω u}(Ω) ≤`
   `∫⁻ y in lowerContactSet Ω u, ofReal |(hessianOperator u y).det|`. -/
theorem convexEnvelope_contactSet_mongeAmpere_le
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) {u : E → ℝ} (hu : ContinuousOn u (closure Ω)) (hu2 : ContDiffOn ℝ 2 u Ω) :
    TauCeti.mongeAmpereMeasure μ
        (fun x => if x ∈ Ω then (lowerConvexEnvelope Ω u x : EReal) else ⊤) Ω =
      TauCeti.mongeAmpereMeasure μ
        (fun x => if x ∈ Ω then (lowerConvexEnvelope Ω u x : EReal) else ⊤)
        (lowerContactSet Ω u) ∧
    TauCeti.mongeAmpereMeasure μ
        (fun x => if x ∈ Ω then (lowerConvexEnvelope Ω u x : EReal) else ⊤) Ω ≤
      ∫⁻ y in lowerContactSet Ω u, ENNReal.ofReal |(TauCeti.hessianOperator u y).det| ∂μ := by
  let Γ := lowerConvexEnvelope Ω u
  let f : E → EReal := fun x => if x ∈ Ω then (Γ x : EReal) else ⊤
  have hΓconvΩ : ConvexOn ℝ Ω Γ :=
    (convexOn_lowerConvexEnvelope hΩc hb hne hu).subset subset_closure hΩc
  have hC_meas : MeasurableSet (lowerContactSet Ω u) :=
    measurableSet_lowerContactSet hΩo hΩc hb hne hu
  have hμ_ac : μ ≪ (volume : Measure E) := by
    rw [Measure.isAddLeftInvariant_eq_smul μ (volume : Measure E)]
    exact Measure.AbsolutelyContinuous.rfl.smul_left _
  have hdiff0 := mongeAmpereMeasure_lowerConvexEnvelope_diff_lowerContactSet_eq_zero
    hμ_ac hΩo hΩc hb hne hu
  have hconc : TauCeti.mongeAmpereMeasure μ f Ω =
      TauCeti.mongeAmpereMeasure μ f (lowerContactSet Ω u) := by
    have hunion : lowerContactSet Ω u ∪ (Ω \ lowerContactSet Ω u) = Ω :=
      Set.union_sdiff_cancel (lowerContactSet_subset Ω u)
    calc TauCeti.mongeAmpereMeasure μ f Ω
        = TauCeti.mongeAmpereMeasure μ f (lowerContactSet Ω u ∪ (Ω \ lowerContactSet Ω u)) := by
          rw [hunion]
      _ = TauCeti.mongeAmpereMeasure μ f (lowerContactSet Ω u) +
            TauCeti.mongeAmpereMeasure μ f (Ω \ lowerContactSet Ω u) :=
          measure_union disjoint_sdiff_self_right (hΩo.measurableSet.diff hC_meas)
      _ = TauCeti.mongeAmpereMeasure μ f (lowerContactSet Ω u) := by
          rw [hdiff0, add_zero]
  refine ⟨hconc, ?_⟩
  have hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} :=
    TauCeti.convexOn_iff_convex_epigraph_ite.1 hΓconvΩ
  have hf_bot : ∀ x, f x ≠ ⊥ := fun x => by by_cases hx : x ∈ Ω <;> simp [f, hx]
  rw [hconc, TauCeti.mongeAmpereMeasure_apply μ (ν := μ) hf_conv hf_bot
    AbsolutelyContinuous.rfl hC_meas]
  have hsub_img : TauCeti.subgradientImage (innerₗ E) f
      (lowerContactSet Ω u ∩ interior {x | f x ≠ ⊤}) ⊆
      (fun v : E => -v) '' (_root_.gradient (-u) '' TauCeti.PDE.upperContactSet (-u) Ω) := by
    intro p hp
    rw [TauCeti.mem_subgradientImage_iff] at hp
    obtain ⟨y, ⟨⟨hyΩ, hyEq⟩, _⟩, hpy⟩ := hp
    rw [TauCeti.mem_subdifferential_ite_iff (innerₗ E) hyΩ] at hpy
    have hupper : y ∈ TauCeti.PDE.upperContactSet (-u) Ω := by
      rw [TauCeti.PDE.mem_upperContactSet]
      refine ⟨hyΩ, -p, fun x hx => ?_⟩
      have h1 := hpy x hx
      have h2 := lowerConvexEnvelope_le hb hne hu (subset_closure hx)
      simp only [innerₗ_apply_apply] at h1
      change lowerConvexEnvelope Ω u y + ⟪x - y, p⟫_ℝ ≤ lowerConvexEnvelope Ω u x at h1
      rw [hyEq] at h1
      simp only [Pi.neg_apply, inner_neg_left, real_inner_comm (x - y) p] at h1 ⊢
      linarith
    have hdiff_neg : DifferentiableOn ℝ (-u) Ω := (hu2.neg.differentiableOn (by norm_num))
    have hgrad_eq : _root_.gradient (-u) y = -p := by
      have hloc : IsLocalMax (fun x => (-u) x - ⟪-p, x⟫_ℝ) y := by
        filter_upwards [hΩo.mem_nhds hyΩ] with x hx
        have h1 := hpy x hx
        have h2 := lowerConvexEnvelope_le hb hne hu (subset_closure hx)
        simp only [innerₗ_apply_apply] at h1
        change lowerConvexEnvelope Ω u y + ⟪x - y, p⟫_ℝ ≤ lowerConvexEnvelope Ω u x at h1
        rw [hyEq, inner_sub_left, real_inner_comm p x, real_inner_comm p y] at h1
        simp only [Pi.neg_apply, inner_neg_left]
        linarith
      have hd1 : HasFDerivAt (-u) (fderiv ℝ (-u) y) y :=
        (hdiff_neg.differentiableAt (hΩo.mem_nhds hyΩ)).hasFDerivAt
      have hd2 : HasFDerivAt (fun x : E => ⟪-p, x⟫_ℝ) (innerSL ℝ (-p)) y :=
        (innerSL ℝ (-p)).hasFDerivAt
      have hfd0 : fderiv ℝ (-u) y - innerSL ℝ (-p) = 0 := by
        rw [← (hd1.sub hd2).fderiv]
        exact hloc.fderiv_eq_zero
      have hfd_eq : fderiv ℝ (-u) y = innerSL ℝ (-p) := sub_eq_zero.1 hfd0
      rw [_root_.gradient, hfd_eq]
      exact (InnerProductSpace.toDual ℝ E).symm_apply_apply (-p)
    exact ⟨-p, ⟨y, hupper, hgrad_eq⟩, neg_neg p⟩
  calc μ (TauCeti.subgradientImage (innerₗ E) f (lowerContactSet Ω u ∩ interior {x | f x ≠ ⊤}))
      ≤ μ ((fun v : E => -v) '' (_root_.gradient (-u) '' TauCeti.PDE.upperContactSet (-u) Ω)) :=
        measure_mono hsub_img
    _ = μ (_root_.gradient (-u) '' TauCeti.PDE.upperContactSet (-u) Ω) := by
        have hpre : (fun v : E => -v) ''
              (_root_.gradient (-u) '' TauCeti.PDE.upperContactSet (-u) Ω) =
            (MeasurableEquiv.neg E) ⁻¹'
              (_root_.gradient (-u) '' TauCeti.PDE.upperContactSet (-u) Ω) := by
          ext v; simp [MeasurableEquiv.neg]
        rw [hpre, ← MeasurableEquiv.map_apply (MeasurableEquiv.neg E)]
        have hmap : Measure.map (MeasurableEquiv.neg E) μ = μ := Measure.map_neg_eq_self μ
        rw [hmap]
    _ ≤ ∫⁻ y in TauCeti.PDE.upperContactSet (-u) Ω,
          ENNReal.ofReal |(TauCeti.hessianOperator (-u) y).det| ∂μ :=
        TauCeti.PDE.addHaar_image_gradient_le_lintegral_abs_det_hessianOperator μ hΩo hu2.neg
          (TauCeti.PDE.measurableSet_upperContactSet hΩo (hu2.neg.of_le (by norm_num)))
          TauCeti.PDE.upperContactSet_subset
    _ = ∫⁻ y in TauCeti.PDE.upperContactSet (-u) Ω,
          ENNReal.ofReal |(TauCeti.hessianOperator u y).det| ∂μ := by
        refine setLIntegral_congr_fun
          (TauCeti.PDE.measurableSet_upperContactSet hΩo (hu2.neg.of_le (by norm_num)))
          fun y hy => by
            rw [abs_det_hessianOperator_neg hΩo hu2 (TauCeti.PDE.upperContactSet_subset hy)]
    _ ≤ ∫⁻ y in lowerContactSet Ω u,
          ENNReal.ofReal |(TauCeti.hessianOperator u y).det| ∂μ :=
        lintegral_mono_set (upperContactSet_neg_subset_lowerContactSet hb hne hu)

/-- **Comparison barrier bridge to `TauCeti.alexandrovDirichletSol`.** On a bounded open convex
domain `Ω` with strict supporting hyperplanes, if a finite measure `ν` dominates the Monge–Ampère
measure of `lowerConvexEnvelope Ω u` and `φ ≤ u` on `frontier Ω`, then the Alexandrov Dirichlet
solution `alexandrovDirichletSol Ω ν φ` lies everywhere below `lowerConvexEnvelope Ω u ≤ u`. -/
theorem alexandrovDirichletSol_le_lowerConvexEnvelope
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) (hstrict : TauCeti.HasStrictSupportingHyperplanes Ω)
    {ν : Measure E} (hνfin : ν Ω < ⊤)
    {φ u : E → ℝ} (hφ : ContinuousOn φ (frontier Ω)) (hu : ContinuousOn u (closure Ω))
    (hfr : ∀ z ∈ frontier Ω, φ z ≤ u z)
    (hMA : TauCeti.mongeAmpereMeasure (volume : Measure E)
        (fun x => if x ∈ Ω then (lowerConvexEnvelope Ω u x : EReal) else ⊤) ≤ ν.restrict Ω) :
    ∀ x ∈ closure Ω,
      TauCeti.alexandrovDirichletSol Ω ν φ x ≤ lowerConvexEnvelope Ω u x ∧
        lowerConvexEnvelope Ω u x ≤ u x := by
  have hsol := TauCeti.alexandrovDirichletSol_spec hΩo hΩc hb hne hstrict hνfin hφ
  obtain ⟨hconv_sol, hcont_sol, hfr_sol, hMA_sol⟩ :=
    TauCeti.isAlexandrovDirichletSolution_iff.1 hsol
  obtain ⟨hEqFr, hcont_env⟩ :=
    lowerConvexEnvelope_eqOn_frontier_and_continuousOn hΩo hΩc hb hne hstrict hu
  have hconv_env := convexOn_lowerConvexEnvelope hΩc hb hne hu
  intro x hx
  refine ⟨?_, lowerConvexEnvelope_le hb hne hu hx⟩
  by_cases hxΩ : x ∈ Ω
  · exact TauCeti.le_of_mongeAmpereMeasure_le_of_le_frontier (μ := volume) hΩo hb
      (hconv_env.subset subset_closure hΩc) (hconv_sol.subset subset_closure hΩc)
      hcont_env hcont_sol (by rwa [hMA_sol])
      (fun z hz => by rw [hfr_sol hz, hEqFr hz]; exact hfr z hz) hxΩ
  · have hxfr : x ∈ frontier Ω := by rw [frontier, hΩo.interior_eq]; exact ⟨hx, hxΩ⟩
    rw [hfr_sol hxfr, hEqFr hxfr]
    exact hfr x hxfr

/-- **Alexandrov–Bakelman–Pucci maximum bound via the convex-envelope bridge.** Let `Ω ⊆ ℝⁿ`
(`n ≥ 1`) be bounded, open, convex, and satisfy `HasStrictSupportingHyperplanes Ω`. Let
`u : ℝⁿ → ℝ` be continuous on `closure Ω` and `C²` on `Ω` with `m ≤ u` on `frontier Ω`.
Suppose that on `lowerContactSet Ω u`, `a y` is positive definite and
`∑ᵢⱼ aⁱʲ(y) ∂ᵢ∂ⱼ u(y) ≤ f(y)`, with `f⁺ / (det a)^{1/n} ∈ Lⁿ(lowerContactSet Ω u)`.
Then at every `x ∈ Ω`:
1. The lower convex envelope satisfies the boundary-decay Alexandrov bound
   `ofReal (m - lowerConvexEnvelope Ω u x) ^ n * |B(0, 1)| ≤ 2^{n+1} *`
   `ofReal (diam Ω^{n-1} * infDist x Ωᶜ) * ∫⁻_{lowerContactSet Ω u} ofReal ((f⁺ / n)ⁿ / det a)`.
2. The function `u` satisfies the quantitative `Lⁿ` ABP lower bound
   `m - u x ≤ diam Ω / (n ωₙ^{1/n}) * ‖f⁺ / (det a)^{1/n}‖_{Lⁿ(lowerContactSet Ω u)}`. -/
theorem abp_maximumBound_via_convexEnvelope_bridge
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {Ω : Set (EuclideanSpace ℝ ι)}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hstrict : TauCeti.HasStrictSupportingHyperplanes Ω)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u f : EuclideanSpace ℝ ι → ℝ} {m : ℝ}
    (hcont : ContinuousOn u (closure Ω)) (hu2 : ContDiffOn ℝ 2 u Ω)
    (hm : ∀ z ∈ frontier Ω, m ≤ u z)
    (ha : ∀ y ∈ lowerContactSet Ω u, (a y).PosDef)
    (hf : ∀ y ∈ lowerContactSet Ω u,
      ∑ i, ∑ j, a y i j *
        fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ f y)
    (hg : MemLp (fun y => (f y)⁺ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
      (volume.restrict (lowerContactSet Ω u)))
    {x : EuclideanSpace ℝ ι} (hx : x ∈ Ω) :
    (ENNReal.ofReal (m - lowerConvexEnvelope Ω u x) ^ Fintype.card ι *
        (volume : Measure (EuclideanSpace ℝ ι)) (ball 0 1) ≤
      2 ^ (Fintype.card ι + 1) *
        ENNReal.ofReal (diam Ω ^ (Fintype.card ι - 1) * infDist x Ωᶜ) *
        ∫⁻ y in lowerContactSet Ω u,
          ENNReal.ofReal (((f y)⁺ / Fintype.card ι) ^ Fintype.card ι / (a y).det)) ∧
    (m - u x ≤
      diam Ω /
        (Fintype.card ι *
          ((volume : Measure (EuclideanSpace ℝ ι)) (ball 0 1)).toReal ^
            (Fintype.card ι : ℝ)⁻¹) *
        (eLpNorm (fun y => (f y)⁺ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
          (volume.restrict (lowerContactSet Ω u))).toReal) := by
  classical
  have hne : Ω.Nonempty := ⟨x, hx⟩
  have hsub_contact := upperContactSet_neg_subset_lowerContactSet hb hne hcont
  have ha_up : ∀ y ∈ TauCeti.PDE.upperContactSet (-u) Ω, (a y).PosDef := fun y hy =>
    ha y (hsub_contact hy)
  have hf_up : ∀ y ∈ TauCeti.PDE.upperContactSet (-u) Ω,
      -f y ≤ ∑ i, ∑ j, a y i j *
        fderiv ℝ (fderiv ℝ (-u)) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro y hy
    have hyΩ : y ∈ Ω := TauCeti.PDE.upperContactSet_subset hy
    have h1 : fderiv ℝ (-u) =ᶠ[𝓝 y] -(fderiv ℝ u) := by
      filter_upwards [hΩo.mem_nhds hyΩ] with z hz
      exact ((hu2.differentiableOn (by norm_num)).differentiableAt
        (hΩo.mem_nhds hz)).hasFDerivAt.neg.fderiv
    have h2 : fderiv ℝ (fderiv ℝ (-u)) y = -(fderiv ℝ (fderiv ℝ u) y) := by
      rw [h1.fderiv_eq, fderiv_neg]
    have hsum : ∑ i, ∑ j, a y i j *
          fderiv ℝ (fderiv ℝ (-u)) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        -(∑ i, ∑ j, a y i j *
          fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
      simp [h2, Finset.sum_neg_distrib]
    rw [hsum]
    linarith [hf y (hsub_contact hy)]
  have hneg_pos : ∀ y, (-f y)⁻ = (f y)⁺ := fun y => negPart_neg (f y)
  have hpart1 :
      ENNReal.ofReal (m - lowerConvexEnvelope Ω u x) ^ Fintype.card ι *
          (volume : Measure (EuclideanSpace ℝ ι)) (ball 0 1) ≤
        2 ^ (Fintype.card ι + 1) *
          ENNReal.ofReal (diam Ω ^ (Fintype.card ι - 1) * infDist x Ωᶜ) *
          ∫⁻ y in lowerContactSet Ω u,
            ENNReal.ofReal (((f y)⁺ / Fintype.card ι) ^ Fintype.card ι / (a y).det) := by
    set v : EuclideanSpace ℝ ι → ℝ := fun y => lowerConvexEnvelope Ω u y - m
    obtain ⟨hEqFr, hcont_env⟩ :=
      lowerConvexEnvelope_eqOn_frontier_and_continuousOn hΩo hΩc hb hne hstrict hcont
    have hv_conv : ConvexOn ℝ Ω v :=
      ((convexOn_lowerConvexEnvelope hΩc hb hne hcont).subset subset_closure hΩc).sub
        (concaveOn_const m hΩc)
    have hv_cont : ContinuousOn v (closure Ω) := hcont_env.sub continuousOn_const
    have hv_fr : ∀ z ∈ frontier Ω, 0 ≤ v z := fun z hz => by
      simp only [v, hEqFr hz, sub_nonneg]; exact hm z hz
    have hAlex := TauCeti.ofReal_neg_pow_mul_addHaar_ball_le_mul_mongeAmpereMeasure
      (volume : Measure (EuclideanSpace ℝ ι)) hΩo hb hv_conv hv_cont hv_fr hx
    rw [finrank_euclideanSpace] at hAlex
    have hneg_v : -v x = m - lowerConvexEnvelope Ω u x := by simp [v]
    rw [hneg_v] at hAlex
    have hMA_v :
        TauCeti.mongeAmpereMeasure (volume : Measure (EuclideanSpace ℝ ι))
            (fun y => if y ∈ Ω then (v y : EReal) else ⊤) =
          TauCeti.mongeAmpereMeasure (volume : Measure (EuclideanSpace ℝ ι))
            (fun y => if y ∈ Ω then (lowerConvexEnvelope Ω u y : EReal) else ⊤) := by
      have h1 := TauCeti.mongeAmpereMeasure_ite_add_linearMap
        (μ := (volume : Measure (EuclideanSpace ℝ ι))) (U := Ω)
        (lowerConvexEnvelope Ω u) (0 : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ) (-m)
      simpa [v, sub_eq_add_neg] using h1
    rw [hMA_v] at hAlex
    have hMA_le :
        TauCeti.mongeAmpereMeasure (volume : Measure (EuclideanSpace ℝ ι))
            (fun y => if y ∈ Ω then (lowerConvexEnvelope Ω u y : EReal) else ⊤) Ω ≤
          ∫⁻ y in lowerContactSet Ω u,
            ENNReal.ofReal (((f y)⁺ / Fintype.card ι) ^ Fintype.card ι / (a y).det) := by
      have h1 := (convexEnvelope_contactSet_mongeAmpere_le (volume : Measure _)
        hΩo hΩc hb hne hcont hu2).2
      refine h1.trans (setLIntegral_mono' (measurableSet_lowerContactSet hΩo hΩc hb hne hcont)
        fun y hy => ?_)
      · have hy_up : y ∈ TauCeti.PDE.upperContactSet (-u) Ω :=
          (lowerContactSet_eq_upperContactSet_neg hΩo hΩc hb hne hcont) ▸ hy
        have hdet_pos : 0 < (a y).det := (ha y hy).det_pos
        have hdet_eq := abs_det_hessianOperator_neg hΩo hu2 hy.1
        have hstep := TauCeti.PDE.abs_det_hessianOperator_mul_det_le_of_mem_upperContactSet
          hΩo hu2.neg hy_up (ha y hy).posSemidef
        have hnonpos : ∑ i, ∑ j, a y i j *
            fderiv ℝ (fderiv ℝ (-u)) y (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) ≤ 0 :=
          TauCeti.PDE.sum_mul_fderiv_fderiv_nonpos_of_mem_upperContactSet hΩo hu2.neg hy_up
            fun ξ => by
              by_cases hξ : ξ.ofLp = 0
              · simp [hξ]
              · exact ((ha y hy).toQuadraticForm' ξ.ofLp hξ).le
        have hneg_nn : 0 ≤ -(∑ i, ∑ j, a y i j *
            fderiv ℝ (fderiv ℝ (-u)) y (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) := neg_nonneg.2 hnonpos
        have hneg_le : -(∑ i, ∑ j, a y i j *
            fderiv ℝ (fderiv ℝ (-u)) y (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) ≤ (f y)⁺ :=
          (by linarith [hf_up y hy_up] : _ ≤ f y).trans (le_sup_left : f y ≤ (f y)⁺)
        have hpow : ((-(∑ i, ∑ j, a y i j *
              fderiv ℝ (fderiv ℝ (-u)) y (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1))) / Fintype.card ι) ^ Fintype.card ι ≤
            ((f y)⁺ / Fintype.card ι) ^ Fintype.card ι :=
          pow_le_pow_left₀ (div_nonneg hneg_nn (Nat.cast_nonneg _))
            (div_le_div_of_nonneg_right hneg_le (Nat.cast_nonneg _)) _
        have hdiv : |(TauCeti.hessianOperator u y).det| ≤
            ((f y)⁺ / Fintype.card ι) ^ Fintype.card ι / (a y).det := by
          rw [le_div_iff₀ hdet_pos, ← hdet_eq]
          exact hstep.trans hpow
        exact ENNReal.ofReal_le_ofReal hdiv
    exact hAlex.trans (mul_le_mul_of_nonneg_left hMA_le bot_le)
  have hpart2 :
      m - u x ≤
        diam Ω /
          (Fintype.card ι *
            ((volume : Measure (EuclideanSpace ℝ ι)) (ball 0 1)).toReal ^
              (Fintype.card ι : ℝ)⁻¹) *
          (eLpNorm (fun y => (f y)⁺ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
            (volume.restrict (lowerContactSet Ω u))).toReal := by
    have hg_up : MemLp (fun y => (-f y)⁻ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
        (volume.restrict (TauCeti.PDE.upperContactSet (-u) Ω)) := by
      simp_rw [hneg_pos]
      exact hg.mono_measure (Measure.restrict_mono hsub_contact le_rfl)
    have habp := TauCeti.PDE.le_add_mul_eLpNorm_negPart_div_det_rpow hb hΩo hcont.neg hu2.neg
      ha_up hf_up hg_up (m := -m) (fun z hz => by simp; linarith [hm z hz]) hx
    simp only [Pi.neg_apply, hneg_pos] at habp
    have hnorm_mono :
        (eLpNorm (fun y => (f y)⁺ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
          (volume.restrict (TauCeti.PDE.upperContactSet (-u) Ω))).toReal ≤
        (eLpNorm (fun y => (f y)⁺ / (a y).det ^ (Fintype.card ι : ℝ)⁻¹) (Fintype.card ι)
          (volume.restrict (lowerContactSet Ω u))).toReal :=
      ENNReal.toReal_mono hg.eLpNorm_lt_top.ne
        (eLpNorm_mono_measure _ (Measure.restrict_mono hsub_contact le_rfl))
    have hconst_nn : 0 ≤ diam Ω /
        (Fintype.card ι *
          ((volume : Measure (EuclideanSpace ℝ ι)) (ball 0 1)).toReal ^
            (Fintype.card ι : ℝ)⁻¹) := by
      have hω : 0 < ((volume : Measure (EuclideanSpace ℝ ι)) (ball 0 1)).toReal :=
        ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
      exact div_nonneg diam_nonneg (by positivity)
    linarith [mul_le_mul_of_nonneg_left hnorm_mono hconst_nn]
  exact ⟨hpart1, hpart2⟩

end LowerEnvelopeProperties

end ConvexEnvelopeABPBridge

/-! ### 5. Non-vacuity witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for `IsApproxGreenFunction` on the unit ball in `ℝ²` with
identity coefficients `a ≡ I` and averaging ball `B(0, 1/2)`. -/
theorem witness_exists_isApproxGreenFunction_unitBall_fin2 :
    let Omega : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    let a : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 1
    ∃ g : TauCeti.W1p0 (volume : Measure (EuclideanSpace ℝ (Fin 2))) Omega 2,
      IsApproxGreenFunction a 0 (1 / 2) g ∧
      ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict (Omega : Set _),
        0 ≤ TauCeti.W1p.value (g : TauCeti.W1p volume Omega 2) x := by
  let Omega : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
  let a : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 1
  have hUE : TauCeti.PDE.UniformlyEllipticOn (Omega : Set _) a 1 1 :=
    TauCeti.PDE.uniformlyEllipticOn_const_one_one _
  obtain ⟨g, hg, -⟩ := existsUnique_isApproxGreenFunction_of_subset_ball
    (n := 1) (Omega := Omega) (z := 0) (R := 1) hUE aestronglyMeasurable_const subset_rfl 0 (1 / 2)
  obtain ⟨hcoeff, hcoerc⟩ := TauCeti.PDE.exists_isCoercive_laplacian_of_isBounded
    (n := 1) (Omega := Omega) isBounded_ball
  obtain ⟨C, hC, hlower⟩ := hcoerc
  refine ⟨g, hg, isApproxGreenFunction_nonneg_ae hg hC fun w => ?_⟩
  have hw := hlower w
  rw [TauCeti.PDE.energyFormH1L0_apply] at hw
  rwa [sq, ← mul_assoc]

/-- Concrete non-vacuity witness for `lowerConvexEnvelope`, `lowerContactSet`, and
`greenAffineEquiv`: on the unit ball `B(0, 1) ⊆ ℝ²`, the strictly convex function
`u(x) = ‖x‖² - 1` equals its own lower convex envelope at the origin, so `0 ∈ lowerContactSet`. -/
theorem witness_lowerConvexEnvelope_and_greenAffineEquiv :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => ‖x‖ ^ 2 - 1
    lowerConvexEnvelope Ω u 0 = -1 ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ lowerContactSet Ω u ∧
    greenAffineEquiv (ContinuousLinearEquiv.refl ℝ ℂ) (1 : ℂ) (2 : ℂ) = 3 := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => ‖x‖ ^ 2 - 1
  have hu : ContinuousOn u (closure Ω) := (by fun_prop : Continuous u).continuousOn
  have hle : lowerConvexEnvelope Ω u 0 ≤ -1 := by
    have := lowerConvexEnvelope_le isBounded_ball ⟨0, mem_ball_self one_pos⟩ hu
      (subset_closure (mem_ball_self one_pos))
    simpa [u] using this
  have hge : -1 ≤ lowerConvexEnvelope Ω u 0 := by
    have := affine_le_lowerConvexEnvelope (Ω := Ω) (u := u) (p := 0) (c := -1)
      (fun z _ => by simp [u]) (subset_closure (mem_ball_self one_pos))
    simpa using this
  have heq : lowerConvexEnvelope Ω u 0 = -1 := le_antisymm hle hge
  refine ⟨heq, ⟨mem_ball_self one_pos, by simpa [u] using heq⟩, ?_⟩
  rw [greenAffineEquiv_apply, TauCeti.Green.affineMap_apply]
  norm_num

end Witnesses

end Analysis.EllipticGreenInterop
