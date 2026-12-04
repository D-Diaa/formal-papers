/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.CaratheodoryWeakHarnack
public import PaperLib.Analysis.EllipticPDE.DivergenceHolder
public import PaperLib.Analysis.NonlinearParabolicRegularity.ParabolicHarnack
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.WeakSolution
public import PaperLib.Analysis.PDE.Nonlocal
public import TauCeti.Analysis.Holder.Normed
public import TauCeti.Analysis.PDE.HeatKernel.Basic
public import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import PaperLib.Analysis.NonlinearPotentialPDE.PHarmonicGradient
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.MeasureTheory.Function.Campanato
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# De Giorgi--Nash--Moser Regularity, Harnack Principles, Maximum Principles, and Nonlocal PDE

Under standard Lean axioms, this module unifies and extends the elliptic, parabolic, quasilinear,
and fractional regularity hierarchy:

1. **De Giorgi--Nash--Moser Banach Hölder realization**: `holderSpaceOnSet` lifts bounded
   `HolderOnWith` maps on arbitrary metric subsets into `TauCeti.HolderSpace`, and
   `exists_dgnm_holderSpace_closedBall` upgrades interior De Giorgi $C^{0,\alpha}$ and $L^\infty$
   bounds for `PaperLib.PDE.IsLocallyWeakSolution` to quantitative Banach `HolderSpace` elements on
   concentric closed balls.
2. **Compact-subset Moser elliptic Harnack & sharp parabolic heat Harnack**:
   `exists_moser_harnack_isCompact_of_isPreconnected` proves the uniform Moser Harnack inequality
   across arbitrary compact subsets of preconnected open domains via Harnack-chain connectedness,
   while `heatKernel_parabolic_harnack`, `heatConvolution_parabolic_harnack`, and
   `not_exists_equalTime_heat_harnack` establish the sharp forward-time parabolic Harnack
   inequality for heat evolutions and prove strict necessity of the positive time lag.
3. **Rough-coefficient strong maximum principles & Hopf boundary lemma**:
   `preciseRepresentative_eq_const_of_isMaxOn`, `preciseRepresentative_eq_const_of_isMinOn`,
   `HasInteriorBallAt`, `outwardBallNormal`, and `hopf_normal_deriv_pos_of_hasInteriorBallAt`
   establish De Giorgi--Moser interior strong maximum/minimum principles without $C^2$ smoothness
   and Hopf's boundary normal-derivative lemma under the interior-ball condition.
4. **Quasilinear Carathéodory $p$-elliptic & $p$-Laplacian $C^{1,\alpha}$ regularity**:
   `IsCaratheodoryPEllipticSol` unifies divergence sub/supersolutions, paired with the
   DiBenedetto--Uraltseva--Tolksdorf interior $C^{1,\alpha}$ theorem
   `diBenedetto_pLaplacian_interior_c1alpha`, its `HolderSpace` gradient corollary
   `exists_holderSpace_gradient_of_isWeakPHarmonic`, and affine base-case verification.
5. **Fractional Laplacian `(-Δ)^s` singular integral & nonlocal maximum principle**:
   `fractionalSecondDiff`, `fractionalRieszKernel`, and `fractionalLaplacianPV` formalize the
   principal-value hypersingular operator on finite-dimensional normed spaces, proving global
   integrability for quadratically regular bounded profiles, the nonlocal weak and strong maximum
   principles, and `exists_localMax_fractionalLaplacianPV_neg` refuting purely local maximum
   principles without exterior control.

## Main declarations

* `PaperLib.PDE.holderSpaceOnSet`, `PaperLib.PDE.exists_dgnm_holderSpace_closedBall`
* `PaperLib.PDE.exists_moser_harnack_isCompact_of_isPreconnected`
* `PaperLib.PDE.heatKernel_parabolic_harnack`, `PaperLib.PDE.heatConvolution_parabolic_harnack`,
  `PaperLib.PDE.not_exists_equalTime_heat_harnack`
* `PaperLib.PDE.preciseRepresentative_eq_const_of_isMaxOn`,
  `PaperLib.PDE.preciseRepresentative_eq_const_of_isMinOn`,
  `PaperLib.PDE.HasInteriorBallAt`, `PaperLib.PDE.outwardBallNormal`,
  `PaperLib.PDE.hopf_normal_deriv_pos_of_hasInteriorBallAt`
* `PaperLib.PDE.IsCaratheodoryPEllipticSol`,
  `PaperLib.PDE.diBenedetto_pLaplacian_interior_c1alpha`,
  `PaperLib.PDE.exists_holderSpace_gradient_of_isWeakPHarmonic`,
  `PaperLib.PDE.isWeakPHarmonic_inner_add_const`
* `PaperLib.PDE.fractionalSecondDiff`, `PaperLib.PDE.fractionalRieszKernel`,
  `PaperLib.PDE.fractionalLaplacianPV`,
  `PaperLib.PDE.integrable_fractionalLaplacianPV_of_quad_bound`,
  `PaperLib.PDE.fractionalLaplacianPV_nonneg_of_isMax`,
  `PaperLib.PDE.eq_const_of_isMax_of_fractionalLaplacianPV_nonpos`,
  `PaperLib.PDE.exists_localMax_fractionalLaplacianPV_neg`

## References

* J. Moser, *On Harnack's theorem for elliptic differential equations*, Comm. Pure Appl. Math. 14
  (1961), 577--591; *A Harnack inequality for parabolic differential equations*, Comm. Pure Appl.
  Math. 17 (1964), 101--134.
* E. DiBenedetto, *$C^{1+\alpha}$ local regularity of weak solutions of degenerate elliptic
  equations*, Nonlinear Anal. 7 (1983), no. 8, 827--850.
* P. Tolksdorf, *Regularity for a more general class of quasilinear elliptic equations*, J.
  Differential Equations 51 (1984), no. 1, 126--150.
-/

public section

noncomputable section

open Bornology Filter Function InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Convolution ENNReal Gradient InnerProductSpace NNReal Real Topology

namespace PaperLib.PDE

open EllipticPDE TauCeti TauCeti.MeasureTheory TauCeti.PDE

/-! ### 1. Banach `HolderSpace` Restriction and De Giorgi--Nash--Moser Interior Regularity -/

section DGNMHolder

universe u v

/-- Canonical restriction of a bounded `α`-Hölder map `f : X → Y` on `s : Set X` to the Banach
space `TauCeti.HolderSpace α s Y`. -/
def holderSpaceOnSet {α : ℝ≥0} {X : Type u} {Y : Type v} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (s : Set X) (f : X → Y) (M : ℝ) (K : ℝ≥0)
    (hcont : ContinuousOn f s) (hbdd : ∀ x ∈ s, ‖f x‖ ≤ M) (hhol : HolderOnWith K α f s) :
    HolderSpace α s Y :=
  HolderSpace.ofBoundedContinuousFunction
    (BoundedContinuousFunction.mkOfBound
      ⟨s.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hcont⟩
      (2 * max M 0) (fun x y ↦ by
        calc dist (s.domRestrict f x) (s.domRestrict f y)
            ≤ ‖f x.1‖ + ‖f y.1‖ := dist_le_norm_add_norm (f x.1) (f y.1)
          _ ≤ M + M := add_le_add (hbdd x.1 x.2) (hbdd y.1 y.2)
          _ ≤ max M 0 + max M 0 := add_le_add (le_max_left M 0) (le_max_left M 0)
          _ = 2 * max M 0 := (two_mul _).symm))
    (HolderWith.memHolder (C := K) fun x y ↦ hhol x.1 x.2 y.1 y.2)

/-- Pointwise evaluation of `holderSpaceOnSet`. -/
@[simp, grind =]
theorem holderSpaceOnSet_apply {α : ℝ≥0} {X : Type u} {Y : Type v} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (s : Set X) (f : X → Y) (M : ℝ) (K : ℝ≥0)
    (hcont : ContinuousOn f s) (hbdd : ∀ x ∈ s, ‖f x‖ ≤ M) (hhol : HolderOnWith K α f s)
    (x : s) :
    holderSpaceOnSet s f M K hcont hbdd hhol x = f x.1 := by
  rw [holderSpaceOnSet, HolderSpace.ofBoundedContinuousFunction_apply]
  rfl

/-- Quantitative `HolderSpace` norm bound `‖holderSpaceOnSet ...‖ ≤ M + K`. -/
theorem norm_holderSpaceOnSet_le {α : ℝ≥0} {X : Type u} {Y : Type v} [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {s : Set X} {f : X → Y} {M : ℝ} {K : ℝ≥0}
    (hM0 : 0 ≤ M) (hcont : ContinuousOn f s) (hbdd : ∀ x ∈ s, ‖f x‖ ≤ M)
    (hhol : HolderOnWith K α f s) :
    ‖holderSpaceOnSet s f M K hcont hbdd hhol‖ ≤ M + K :=
  HolderSpace.norm_le_of_norm_le_of_holderWith hM0 (fun x : s ↦ by
      rw [holderSpaceOnSet_apply]; exact hbdd x.1 x.2)
    (fun x y : s ↦ by
      rw [edist_dist, holderSpaceOnSet_apply, holderSpaceOnSet_apply, ← edist_dist]
      exact hhol x.1 x.2 y.1 y.2)

/-- **Interior De Giorgi--Nash--Moser Banach `HolderSpace` regularity.** For any finite-dimensional
index `ι` (`[Nonempty ι]`), Haar measure `mu`, and ellipticity bounds `(lam, Lam)`, there exist
universal `α ∈ (0, 1]` and `C_sup, C_hol > 0` such that for every locally $H^1$ weak divergence
solution `u` of `-div(a ∇u) = 0` on `Ω` and concentric balls
`closedBall x₀ r ⊂ closedBall x₀ R ⊆ Ω` (`0 < r < R`), the precise representative of `u` restricts
to an element `U ∈ HolderSpace α (closedBall x₀ r) ℝ` satisfying quantitative $L^\infty$ and Banach
Hölder norm estimates in terms of `‖u‖_{L²(B_R(x₀))}`. -/
theorem exists_dgnm_holderSpace_closedBall {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure] (lam Lam : ℝ) :
    ∃ (α : ℝ≥0) (C_sup C_hol : ℝ), 0 < α ∧ α ≤ 1 ∧ 0 < C_sup ∧ 0 < C_hol ∧
      ∀ {Ω : Set (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {u : EuclideanSpace ℝ ι → ℝ} {x₀ : EuclideanSpace ℝ ι} {r R : ℝ},
        UniformlyEllipticOn Ω a lam Lam →
        AEStronglyMeasurable a (mu.restrict (ball x₀ R)) →
        IsLocallyWeakSolution mu Ω a u →
        0 < r → r < R → closedBall x₀ R ⊆ Ω →
        ∃ U : HolderSpace α (closedBall x₀ r) ℝ,
          (∀ p : closedBall x₀ r, U p = preciseRepresentative mu u p.1) ∧
          (∀ x ∈ closedBall x₀ r,
            |preciseRepresentative mu u x| ≤
              C_sup * (R - r) ^ (-(Fintype.card ι : ℝ) / 2) *
                √(∫ y in ball x₀ R, u y ^ 2 ∂mu)) ∧
          ‖U‖ ≤ (C_sup * (R - r) ^ (-(Fintype.card ι : ℝ) / 2) +
              C_hol * (R - r) ^ (-(α : ℝ) - (Fintype.card ι : ℝ) / 2)) *
                √(∫ y in ball x₀ R, u y ^ 2 ∂mu) := by
  obtain ⟨α, C₀, hα, hα1, hC₀, hhol_ball⟩ :=
    IsLocallyWeakSolution.exists_holderOnWith_preciseRepresentative_closedBall
      (ι := ι) (mu := mu) (lam := lam) (Lam := Lam)
  obtain ⟨D₀, hD₀, hsup_ball⟩ :=
    IsLocallyWeakSolution.exists_abs_preciseRepresentative_le_ball
      (ι := ι) (mu := mu) (lam := lam) (Lam := Lam)
  set C_sup : ℝ := D₀ * (2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2)
  refine ⟨α, C_sup, C₀, hα, hα1, by positivity, hC₀, ?_⟩
  intro Ω a u x₀ r R ha_ell ha_meas hu hr hrR hball
  have hRr : 0 < R - r := sub_pos.mpr hrR
  have hL2_nn : 0 ≤ √(∫ y in ball x₀ R, u y ^ 2 ∂mu) := Real.sqrt_nonneg _
  have hsup_cl : ∀ x ∈ closedBall x₀ r,
      |preciseRepresentative mu u x| ≤
        C_sup * (R - r) ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ y in ball x₀ R, u y ^ 2 ∂mu) := by
    intro x hx
    have hsub_ρ : ball x (R - r) ⊆ ball x₀ R := by
      intro z hz
      rw [mem_ball] at hz ⊢
      rw [mem_closedBall] at hx
      linarith [dist_triangle z x x₀]
    have hclosed_ρ : closedBall x (R - r) ⊆ closedBall x₀ R := by
      intro z hz
      rw [mem_closedBall] at hz hx ⊢
      linarith [dist_triangle z x x₀]
    have hx_in : x ∈ ball x ((R - r) / 2) := mem_ball_self (half_pos hRr)
    have hpt := hsup_ball ha_ell (ha_meas.mono_measure (Measure.restrict_mono hsub_ρ le_rfl))
      hu hRr (hclosed_ρ.trans hball) x hx_in
    obtain ⟨w, hw, -⟩ := (isLocallyWeakSolution_iff.mp hu) x₀ R (hr.trans hrR) hball
    have hw_sq : IntegrableOn (fun y ↦ W1p.value w y ^ 2) (ball x₀ R) mu := by
      simpa [IntegrableOn] using (Lp.memLp (W1p.value w)).integrable_sq
    have hintR : IntegrableOn (fun y ↦ u y ^ 2) (ball x₀ R) mu :=
      hw_sq.congr_fun_ae (hw.mono fun _ hy ↦ congrArg (· ^ 2) hy)
    have hint_le : ∫ y in ball x (R - r), u y ^ 2 ∂mu ≤ ∫ y in ball x₀ R, u y ^ 2 ∂mu :=
      setIntegral_mono_set hintR (Eventually.of_forall fun y ↦ sq_nonneg (u y))
        (Eventually.of_forall hsub_ρ)
    calc |preciseRepresentative mu u x|
        ≤ D₀ * (R - r) ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ y in ball x (R - r), u y ^ 2 ∂mu) := hpt
      _ ≤ D₀ * (R - r) ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ y in ball x₀ R, u y ^ 2 ∂mu) := by
          gcongr
      _ ≤ C_sup * (R - r) ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ y in ball x₀ R, u y ^ 2 ∂mu) := by
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2) :=
            Real.one_le_rpow one_le_two (by positivity)
          have h2 : D₀ ≤ C_sup := le_mul_of_one_le_right hD₀.le h1
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hRr.le _)) hL2_nn
  have hhol := hhol_ball ha_ell ha_meas hu hr hrR hball
  have hcont : ContinuousOn (preciseRepresentative mu u) (closedBall x₀ r) :=
    hhol.continuousOn hα
  set M_bd : ℝ := C_sup * (R - r) ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ y in ball x₀ R, u y ^ 2 ∂mu)
  set K_raw : ℝ := C₀ * (R - r) ^ (-(α : ℝ)) *
    ((R - r) ^ (-(Fintype.card ι : ℝ) / 2) * √(∫ y in ball x₀ R, u y ^ 2 ∂mu))
  have hM_nn : 0 ≤ M_bd := by positivity
  have hK_nn : 0 ≤ K_raw := by positivity
  let U : HolderSpace α (closedBall x₀ r) ℝ :=
    holderSpaceOnSet (closedBall x₀ r) (preciseRepresentative mu u) M_bd K_raw.toNNReal hcont
      (fun x hx ↦ by simpa [Real.norm_eq_abs] using hsup_cl x hx) hhol
  refine ⟨U, fun p ↦ holderSpaceOnSet_apply _ _ _ _ _ _ _ p, hsup_cl, ?_⟩
  have hnorm := norm_holderSpaceOnSet_le hM_nn hcont
    (fun x hx ↦ by simpa [Real.norm_eq_abs] using hsup_cl x hx) hhol
  have hK_eq : (K_raw.toNNReal : ℝ) =
      C₀ * (R - r) ^ (-(α : ℝ) - (Fintype.card ι : ℝ) / 2) * √(∫ y in ball x₀ R, u y ^ 2 ∂mu) := by
    rw [Real.coe_toNNReal K_raw hK_nn]
    have hexp : -(α : ℝ) - (Fintype.card ι : ℝ) / 2 =
        -(α : ℝ) + (-(Fintype.card ι : ℝ) / 2) := by ring
    have hrpow : (R - r) ^ (-(α : ℝ) - (Fintype.card ι : ℝ) / 2) =
        (R - r) ^ (-(α : ℝ)) * (R - r) ^ (-(Fintype.card ι : ℝ) / 2) := by
      rw [hexp, Real.rpow_add hRr]
    rw [hrpow]
    dsimp only [K_raw]
    ring
  calc ‖U‖ ≤ M_bd + (K_raw.toNNReal : ℝ) := hnorm
    _ = (C_sup * (R - r) ^ (-(Fintype.card ι : ℝ) / 2) +
          C₀ * (R - r) ^ (-(α : ℝ) - (Fintype.card ι : ℝ) / 2)) *
            √(∫ y in ball x₀ R, u y ^ 2 ∂mu) := by
        rw [hK_eq]
        dsimp only [M_bd]
        ring

end DGNMHolder

/-! ### 2. Compact-Subset Moser Elliptic Harnack and Sharp Parabolic Heat Harnack -/

section HarnackPrinciples

/-- Auxiliary symmetric Harnack-chain relation on an open set `Ω`: two points `x, y ∈ Ω` are linked
at depth `m` if `ũ(x) ≤ C_H^m ũ(y)` and `ũ(y) ≤ C_H^m ũ(x)` uniformly across all uniformly
elliptic matrices `a` with constants `(lam, Lam)` and all nonnegative weak solutions `u` on `Ω`. -/
private def HarnackChainLinked {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (Ω : Set (EuclideanSpace ℝ ι)) (lam Lam : ℝ) (x y : EuclideanSpace ℝ ι) : Prop :=
  ∃ m : ℕ, ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : EuclideanSpace ℝ ι → ℝ},
    UniformlyEllipticOn Ω a lam Lam →
    (∀ z R, 0 < R → ball z R ⊆ Ω → AEStronglyMeasurable a (mu.restrict (ball z R))) →
    IsLocallyWeakSolution mu Ω a u →
    (∀ᵐ z ∂mu.restrict Ω, 0 ≤ u z) →
    preciseRepresentative mu u x ≤
        moserHarnackConstant ι mu lam Lam ^ m * preciseRepresentative mu u y ∧
      preciseRepresentative mu u y ≤
        moserHarnackConstant ι mu lam Lam ^ m * preciseRepresentative mu u x

private lemma harnackChainLinked_refl {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (Ω : Set (EuclideanSpace ℝ ι)) (lam Lam : ℝ) (x : EuclideanSpace ℝ ι) :
    HarnackChainLinked mu Ω lam Lam x x :=
  ⟨0, fun _ _ _ _ ↦ by simp⟩

private lemma harnackChainLinked_trans {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Ω : Set (EuclideanSpace ℝ ι)} {lam Lam : ℝ} {x y z : EuclideanSpace ℝ ι}
    (hxy : HarnackChainLinked mu Ω lam Lam x y)
    (hyz : HarnackChainLinked mu Ω lam Lam y z) :
    HarnackChainLinked mu Ω lam Lam x z := by
  obtain ⟨m₁, hm₁⟩ := hxy
  obtain ⟨m₂, hm₂⟩ := hyz
  refine ⟨m₁ + m₂, fun {a u} ha hmeas hu hu0 ↦ ?_⟩
  have hC : 0 ≤ moserHarnackConstant ι mu lam Lam :=
    zero_le_one.trans (one_le_moserHarnackConstant ι mu lam Lam)
  obtain ⟨h1, h2⟩ := hm₁ ha hmeas hu hu0
  obtain ⟨h3, h4⟩ := hm₂ ha hmeas hu hu0
  constructor
  · calc preciseRepresentative mu u x
        ≤ moserHarnackConstant ι mu lam Lam ^ m₁ * preciseRepresentative mu u y := h1
      _ ≤ moserHarnackConstant ι mu lam Lam ^ m₁ *
            (moserHarnackConstant ι mu lam Lam ^ m₂ * preciseRepresentative mu u z) :=
          mul_le_mul_of_nonneg_left h3 (pow_nonneg hC m₁)
      _ = moserHarnackConstant ι mu lam Lam ^ (m₁ + m₂) * preciseRepresentative mu u z := by
          rw [pow_add, mul_assoc]
  · calc preciseRepresentative mu u z
        ≤ moserHarnackConstant ι mu lam Lam ^ m₂ * preciseRepresentative mu u y := h4
      _ ≤ moserHarnackConstant ι mu lam Lam ^ m₂ *
            (moserHarnackConstant ι mu lam Lam ^ m₁ * preciseRepresentative mu u x) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hC m₂)
      _ = moserHarnackConstant ι mu lam Lam ^ (m₁ + m₂) * preciseRepresentative mu u x := by
          rw [pow_add]; ring

private lemma harnackChainLinked_ball {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) (lam Lam : ℝ)
    {c : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 < r)
    (hball : ball c (2 * r) ⊆ Ω)
    {x y : EuclideanSpace ℝ ι} (hx : x ∈ ball c r) (hy : y ∈ ball c r) :
    HarnackChainLinked mu Ω lam Lam x y := by
  refine ⟨1, fun {a u} ha hmeas hu hu0 ↦ ?_⟩
  have hpt := preciseRepresentative_le_moserHarnackConstant_mul hΩ ha
    (fun z R hR hsub ↦ hmeas z R hR (ball_subset_closedBall.trans hsub)) hu hr hball
    (ae_restrict_of_ae_restrict_of_subset hball hu0)
  rw [pow_one]
  exact ⟨(hpt y hy x hx).2, (hpt x hx y hy).2⟩

/-- **Uniform Moser Elliptic Harnack Inequality on Compact Subsets of Preconnected Open Domains.**
In finite dimension `n ≥ 1`, for every preconnected open set `Ω ⊆ ℝ^n`, compact subset `K ⊆ Ω`,
and ellipticity constants `(lam, Lam)`, there exists `C_K ≥ 1` (depending only on `ι, mu, Ω, K,
lam, Lam`, independent of the measurable matrix `a` and solution `u`) such that every nonnegative
locally $H^1$ weak divergence solution `u` of `-div(a ∇u) = 0` on `Ω` satisfies
`ũ(x) ≤ C_K ũ(y)` for all `x, y ∈ K`. -/
theorem exists_moser_harnack_isCompact_of_isPreconnected {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (lam Lam : ℝ) :
    ∃ C_K : ℝ, 1 ≤ C_K ∧
      ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : EuclideanSpace ℝ ι → ℝ},
        UniformlyEllipticOn Ω a lam Lam →
        (∀ z R, 0 < R → ball z R ⊆ Ω → AEStronglyMeasurable a (mu.restrict (ball z R))) →
        IsLocallyWeakSolution mu Ω a u →
        (∀ᵐ z ∂mu.restrict Ω, 0 ≤ u z) →
        ∀ x ∈ K, ∀ y ∈ K,
          preciseRepresentative mu u x ≤ C_K * preciseRepresentative mu u y := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀K⟩
  · exact ⟨1, le_rfl, fun _ _ _ _ _ hx ↦ False.elim (notMem_empty _ hx)⟩
  have hy₀Ω : y₀ ∈ Ω := hKΩ hy₀K
  set S : Set (EuclideanSpace ℝ ι) := {x ∈ Ω | HarnackChainLinked mu Ω lam Lam x y₀}
  have hS_open : IsOpen S := by
    refine Metric.isOpen_iff.mpr fun x ⟨hxΩ, hxS⟩ ↦ ?_
    obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.mp hΩ x hxΩ
    set r : ℝ := R / 2
    have hr : 0 < r := half_pos hR
    have hball : ball x (2 * r) ⊆ Ω := by
      simpa only [r, mul_div_cancel₀ R (two_ne_zero : (2 : ℝ) ≠ 0)] using hRΩ
    refine ⟨r, hr, fun z hz ↦ ⟨((ball_subset_ball (by linarith)).trans hball) hz, ?_⟩⟩
    exact harnackChainLinked_trans
      (harnackChainLinked_ball hΩ lam Lam hr hball hz (mem_ball_self hr)) hxS
  have hSc_open : IsOpen (Ω \ S) := by
    refine Metric.isOpen_iff.mpr fun x ⟨hxΩ, hxnotS⟩ ↦ ?_
    obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.mp hΩ x hxΩ
    set r : ℝ := R / 2
    have hr : 0 < r := half_pos hR
    have hball : ball x (2 * r) ⊆ Ω := by
      simpa only [r, mul_div_cancel₀ R (two_ne_zero : (2 : ℝ) ≠ 0)] using hRΩ
    refine ⟨r, hr, fun z hz ↦ ⟨((ball_subset_ball (by linarith)).trans hball) hz,
      fun hzS ↦ hxnotS ?_⟩⟩
    exact ⟨hxΩ, harnackChainLinked_trans
      (harnackChainLinked_ball hΩ lam Lam hr hball (mem_ball_self hr) hz) hzS.2⟩
  have hΩ_sub_S : Ω ⊆ S := by
    by_contra hnot
    obtain ⟨w, hwΩ, hwnotS⟩ := Set.not_subset.mp hnot
    have hdisj : ¬ (Ω ∩ (S ∩ (Ω \ S))).Nonempty := by
      rintro ⟨p, _, hpS, _, hnotp⟩; exact hnotp hpS
    exact hdisj (hconn S (Ω \ S) hS_open hSc_open
      (fun z hz ↦ by
        by_cases h : z ∈ S
        · exact Or.inl h
        · exact Or.inr ⟨hz, h⟩)
      ⟨y₀, hy₀Ω, hy₀Ω, harnackChainLinked_refl mu Ω lam Lam y₀⟩ ⟨w, hwΩ, hwΩ, hwnotS⟩)
  have hrad : ∀ z ∈ K, ∃ r > 0, ball z (2 * r) ⊆ Ω := fun z hz ↦ by
    obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.mp hΩ z (hKΩ hz)
    refine ⟨R / 2, half_pos hR, ?_⟩
    simpa only [mul_div_cancel₀ R (two_ne_zero : (2 : ℝ) ≠ 0)] using hRΩ
  choose rfn hrfn_pos hrfn_sub using fun z (hz : z ∈ K) ↦ hrad z hz
  let rad : EuclideanSpace ℝ ι → ℝ := fun z ↦ if hz : z ∈ K then rfn z hz else 1
  have hrad_pos : ∀ z ∈ K, 0 < rad z := fun z hz ↦ by
    dsimp only [rad]; simp only [hz, ↓reduceDIte]; exact hrfn_pos z hz
  have hrad_sub : ∀ z ∈ K, ball z (2 * rad z) ⊆ Ω := fun z hz ↦ by
    dsimp only [rad]; simp only [hz, ↓reduceDIte]; exact hrfn_sub z hz
  obtain ⟨centers, hcK, hc_fin, hcov⟩ := hK.elim_finite_subcover_image
    (fun z _ ↦ isOpen_ball (x := z) (ε := rad z))
    (fun z hz ↦ mem_biUnion hz (mem_ball_self (hrad_pos z hz)))
  let cf : Finset (EuclideanSpace ℝ ι) := hc_fin.toFinset
  let mfn : EuclideanSpace ℝ ι → ℕ := fun z ↦
    if hz : z ∈ Ω then (hΩ_sub_S hz).2.choose else 0
  let M : ℕ := cf.sup mfn + 1
  let C_H : ℝ := moserHarnackConstant ι mu lam Lam
  have hCH_one : 1 ≤ C_H := one_le_moserHarnackConstant ι mu lam Lam
  refine ⟨C_H ^ (2 * M), one_le_pow₀ hCH_one, ?_⟩
  intro a u ha hmeas hu hu0 x hxK y hyK
  have hmeas' : ∀ z R, 0 < R → closedBall z R ⊆ Ω →
      AEStronglyMeasurable a (mu.restrict (ball z R)) :=
    fun z R hR hsub ↦ hmeas z R hR (ball_subset_closedBall.trans hsub)
  have hpr_nn : ∀ z ∈ Ω, 0 ≤ preciseRepresentative mu u z := by
    intro z hz
    obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.mp hΩ z hz
    set r := R / 2
    have hr : 0 < r := half_pos hR
    have hb : ball z (2 * r) ⊆ Ω := by
      simpa only [r, mul_div_cancel₀ R (two_ne_zero : (2 : ℝ) ≠ 0)] using hRΩ
    exact (preciseRepresentative_le_moserHarnackConstant_mul hΩ ha hmeas' hu hr hb
      (ae_restrict_of_ae_restrict_of_subset hb hu0) z (mem_ball_self hr) z (mem_ball_self hr)).1
  have hlink_M : ∀ z ∈ K,
      preciseRepresentative mu u z ≤ C_H ^ M * preciseRepresentative mu u y₀ ∧
        preciseRepresentative mu u y₀ ≤ C_H ^ M * preciseRepresentative mu u z := by
    intro z hzK
    obtain ⟨c, hc_mem, hzc⟩ := mem_iUnion₂.mp (hcov hzK)
    have hcΩ : c ∈ Ω := hKΩ (hcK hc_mem)
    have hm_c_eq : mfn c = (hΩ_sub_S hcΩ).2.choose := by
      dsimp only [mfn]; simp only [hcΩ, ↓reduceDIte]
    have hcy₀ := (hΩ_sub_S hcΩ).2.choose_spec ha hmeas hu hu0
    rw [← hm_c_eq] at hcy₀
    have hm_le : mfn c + 1 ≤ M :=
      Nat.add_le_add_right (Finset.le_sup (hc_fin.mem_toFinset.mpr hc_mem)) 1
    have hpow_le : C_H ^ (mfn c + 1) ≤ C_H ^ M := pow_le_pow_right₀ hCH_one hm_le
    obtain ⟨h1, h2⟩ := hcy₀
    have hball_pt := preciseRepresentative_le_moserHarnackConstant_mul hΩ ha hmeas' hu
      (hrad_pos c (hcK hc_mem)) (hrad_sub c (hcK hc_mem))
      (ae_restrict_of_ae_restrict_of_subset (hrad_sub c (hcK hc_mem)) hu0)
    have hzc1 := (hball_pt c (mem_ball_self (hrad_pos c (hcK hc_mem))) z hzc).2
    have hcz1 := (hball_pt z hzc c (mem_ball_self (hrad_pos c (hcK hc_mem)))).2
    constructor
    · calc preciseRepresentative mu u z
          ≤ C_H * preciseRepresentative mu u c := hzc1
        _ ≤ C_H * (C_H ^ mfn c * preciseRepresentative mu u y₀) :=
            mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hCH_one)
        _ = C_H ^ (mfn c + 1) * preciseRepresentative mu u y₀ := by rw [pow_succ']; ring
        _ ≤ C_H ^ M * preciseRepresentative mu u y₀ :=
            mul_le_mul_of_nonneg_right hpow_le (hpr_nn y₀ hy₀Ω)
    · calc preciseRepresentative mu u y₀
          ≤ C_H ^ mfn c * preciseRepresentative mu u c := h2
        _ ≤ C_H ^ mfn c * (C_H * preciseRepresentative mu u z) :=
            mul_le_mul_of_nonneg_left hcz1 (pow_nonneg (zero_le_one.trans hCH_one) _)
        _ = C_H ^ (mfn c + 1) * preciseRepresentative mu u z := by rw [pow_succ]; ring
        _ ≤ C_H ^ M * preciseRepresentative mu u z :=
            mul_le_mul_of_nonneg_right hpow_le (hpr_nn z (hKΩ hzK))
  calc preciseRepresentative mu u x
      ≤ C_H ^ M * preciseRepresentative mu u y₀ := (hlink_M x hxK).1
    _ ≤ C_H ^ M * (C_H ^ M * preciseRepresentative mu u y) :=
        mul_le_mul_of_nonneg_left (hlink_M y hyK).2 (pow_nonneg (zero_le_one.trans hCH_one) M)
    _ = C_H ^ (2 * M) * preciseRepresentative mu u y := by
        rw [← mul_assoc, ← pow_add, ← two_mul]

/-- **Sharp Moser--Hadamard--Pini Parabolic Harnack Inequality for the Euclidean Heat Kernel.**
On any real inner product space `E`, for every strict forward time step `0 < t₁ < t₂` and arbitrary
spatial points `x, y, z : E`, `heatKernel t₁ (x - z)` is bounded above by
`(t₂ / t₁)^(d / 2) * exp(‖x - y‖² / (4 (t₂ - t₁))) * heatKernel t₂ (y - z)`. -/
theorem heatKernel_parabolic_harnack {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (x y z : E) :
    heatKernel t₁ (x - z) ≤
      (t₂ / t₁) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (‖x - y‖ ^ 2 / (4 * (t₂ - t₁))) * heatKernel t₂ (y - z) := by
  have ht₂ : 0 < t₂ := ht₁.trans ht₁₂
  have hdt : 0 < t₂ - t₁ := sub_pos.mpr ht₁₂
  rw [heatKernel_apply, heatKernel_apply]
  set u : E := x - z
  set v : E := y - z
  have huv : x - y = u - v := by simp [u, v]
  have hquad : 0 ≤ t₁ * t₂ * ‖x - y‖ ^ 2 - t₁ * (t₂ - t₁) * ‖v‖ ^ 2 +
      t₂ * (t₂ - t₁) * ‖u‖ ^ 2 := by
    have hsq : 0 ≤ ‖t₂ • u - t₁ • v‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ht₂.le,
      Real.norm_of_nonneg ht₁.le, real_inner_smul_left, real_inner_smul_right] at hsq
    rw [huv, norm_sub_sq_real]
    nlinarith
  have hexp_arg : -‖u‖ ^ 2 / (4 * t₁) ≤ ‖x - y‖ ^ 2 / (4 * (t₂ - t₁)) + (-‖v‖ ^ 2 / (4 * t₂)) := by
    have hpos_den : 0 < 4 * t₁ * t₂ * (t₂ - t₁) := by positivity
    rw [← sub_nonneg]
    have hid : ‖x - y‖ ^ 2 / (4 * (t₂ - t₁)) + (-‖v‖ ^ 2 / (4 * t₂)) - (-‖u‖ ^ 2 / (4 * t₁)) =
        (t₁ * t₂ * ‖x - y‖ ^ 2 - t₁ * (t₂ - t₁) * ‖v‖ ^ 2 + t₂ * (t₂ - t₁) * ‖u‖ ^ 2) /
          (4 * t₁ * t₂ * (t₂ - t₁)) := by
      field_simp [ht₁.ne', ht₂.ne', hdt.ne']
      ring
    rw [hid]
    exact div_nonneg hquad hpos_den.le
  have hpref : (4 * π * t₁) ^ (-(Module.finrank ℝ E : ℝ) / 2) =
      (t₂ / t₁) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        (4 * π * t₂) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    have h4pi : 0 < 4 * π := by positivity
    have h4pt2 : 0 ≤ 4 * π * t₂ := by positivity
    have ht12_nn : 0 ≤ t₁ / t₂ := (div_pos ht₁ ht₂).le
    have hratio : 4 * π * t₁ = (4 * π * t₂) * (t₁ / t₂) := by field_simp [ht₂.ne']
    rw [hratio, Real.mul_rpow h4pt2 ht12_nn]
    have hinv : (t₁ / t₂) ^ (-(Module.finrank ℝ E : ℝ) / 2) =
        (t₂ / t₁) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
      rw [neg_div, Real.rpow_neg ht12_nn, ← Real.inv_rpow ht12_nn, inv_div]
    rw [hinv, mul_comm]
  rw [hpref]
  calc (t₂ / t₁) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          (4 * π * t₂) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / (4 * t₁))
      ≤ (t₂ / t₁) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          (4 * π * t₂) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (‖x - y‖ ^ 2 / (4 * (t₂ - t₁)) + (-‖v‖ ^ 2 / (4 * t₂))) := by
        gcongr
    _ = (t₂ / t₁) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (‖x - y‖ ^ 2 / (4 * (t₂ - t₁))) *
            ((4 * π * t₂) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / (4 * t₂))) := by
        rw [Real.exp_add]; ring

/-- **Parabolic Harnack Inequality for Nonnegative Heat Evolutions.** For any nonnegative profile
`u₀ : E → ℝ` (`0 ≤ᵐ[μ] u₀`) such that `z ↦ heatKernel t₂ (y - z) * u₀ z` is `μ`-integrable and any
strict forward time lag `0 < t₁ < t₂`, the heat evolution `U(t, x) = ∫ heatKernel t (x - z) u₀(z)`
satisfies Moser's forward-time Harnack inequality across arbitrary `x, y : E`. -/
theorem heatConvolution_parabolic_harnack {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    {u₀ : E → ℝ} (hu₀_meas : AEStronglyMeasurable u₀ μ) (hu₀_nn : ∀ᵐ z ∂μ, 0 ≤ u₀ z)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ < t₂) (x y : E)
    (hint₂ : Integrable (fun z ↦ heatKernel t₂ (y - z) * u₀ z) μ) :
    ∫ z, heatKernel t₁ (x - z) * u₀ z ∂μ ≤
      (t₂ / t₁) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (‖x - y‖ ^ 2 / (4 * (t₂ - t₁))) *
          ∫ z, heatKernel t₂ (y - z) * u₀ z ∂μ := by
  set K : ℝ := (t₂ / t₁) ^ ((Module.finrank ℝ E : ℝ) / 2) *
    Real.exp (‖x - y‖ ^ 2 / (4 * (t₂ - t₁)))
  have hpt : ∀ᵐ z ∂μ, heatKernel t₁ (x - z) * u₀ z ≤ K * (heatKernel t₂ (y - z) * u₀ z) := by
    filter_upwards [hu₀_nn] with z hz
    calc heatKernel t₁ (x - z) * u₀ z
        ≤ (K * heatKernel t₂ (y - z)) * u₀ z :=
          mul_le_mul_of_nonneg_right (heatKernel_parabolic_harnack ht₁ ht₁₂ x y z) hz
      _ = K * (heatKernel t₂ (y - z) * u₀ z) := by ring
  have hint₁ : Integrable (fun z ↦ heatKernel t₁ (x - z) * u₀ z) μ := by
    have hmeas₁ : AEStronglyMeasurable (fun z ↦ heatKernel t₁ (x - z) * u₀ z) μ :=
      ((contDiff_heatKernel t₁ (k := 1)).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hu₀_meas
    refine (hint₂.const_mul K).mono' hmeas₁ ?_
    filter_upwards [hu₀_nn, hpt] with z hz hle
    have hnn₁ : 0 ≤ heatKernel t₁ (x - z) * u₀ z :=
      mul_nonneg (heatKernel_pos ht₁ (x - z)).le hz
    rw [Real.norm_of_nonneg hnn₁]
    exact hle
  calc ∫ z, heatKernel t₁ (x - z) * u₀ z ∂μ
      ≤ ∫ z, K * (heatKernel t₂ (y - z) * u₀ z) ∂μ := integral_mono_ae hint₁ (hint₂.const_mul K) hpt
    _ = K * ∫ z, heatKernel t₂ (y - z) * u₀ z ∂μ := integral_const_mul K _

/-- **Parabolic Time-Lag Sharpness.** At equal time `t`, no finite constant `C` can bound
`u(t, 1) ≤ C u(t, 0)` across all positive classical solutions `u(s, z) = exp(k² s + k z)` of the
1D heat equation `∂_s u = ∂²_z u`. -/
theorem not_exists_equalTime_heat_harnack (t : ℝ) :
    ¬ ∃ C : ℝ, ∀ u : ℝ → ℝ → ℝ,
      (∀ s z, 0 < u s z) →
      (∀ s z, HasDerivAt (fun τ ↦ u τ z) (deriv (deriv (u s)) z) s) →
      u t 1 ≤ C * u t 0 := by
  rintro ⟨C, hC⟩
  set k : ℝ := max C 0 + 1
  let u : ℝ → ℝ → ℝ := fun s z ↦ Real.exp (k ^ 2 * s + k * z)
  have hu_pos : ∀ s z, 0 < u s z := fun s z ↦ Real.exp_pos _
  have hu_pde : ∀ s z, HasDerivAt (fun τ ↦ u τ z) (deriv (deriv (u s)) z) s := by
    intro s z
    have hd1 : ∀ w, HasDerivAt (u s) (Real.exp (k ^ 2 * s + k * w) * k) w := fun w ↦ by
      have hlin : HasDerivAt (fun w : ℝ ↦ k ^ 2 * s + k * w) k w := by
        simpa using ((hasDerivAt_id w).const_mul k).const_add (k ^ 2 * s)
      exact hlin.exp
    have hderiv1 : deriv (u s) = fun w ↦ Real.exp (k ^ 2 * s + k * w) * k :=
      funext fun w ↦ (hd1 w).deriv
    have hd2 : HasDerivAt (deriv (u s)) (Real.exp (k ^ 2 * s + k * z) * k ^ 2) z := by
      rw [hderiv1]
      have hlin : HasDerivAt (fun w : ℝ ↦ k ^ 2 * s + k * w) k z := by
        simpa using ((hasDerivAt_id z).const_mul k).const_add (k ^ 2 * s)
      have hexp := hlin.exp.mul_const k
      convert hexp using 1
      ring
    rw [hd2.deriv]
    have ht_lin : HasDerivAt (fun τ : ℝ ↦ k ^ 2 * τ + k * z) (k ^ 2) s := by
      simpa using ((hasDerivAt_id s).const_mul (k ^ 2)).add_const (k * z)
    exact ht_lin.exp
  have hbound := hC u hu_pos hu_pde
  have hrel : u t 1 = Real.exp k * u t 0 := by
    dsimp only [u]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hrel] at hbound
  have hexp_lt : C < Real.exp k := by
    calc C ≤ max C 0 := le_max_left C 0
      _ < k := lt_add_one _
      _ < k + 1 := lt_add_one k
      _ ≤ Real.exp k := Real.add_one_le_exp k
  have hut0 : 0 < u t 0 := hu_pos t 0
  nlinarith

end HarnackPrinciples

/-! ### 3. Rough-Coefficient Strong Maximum Principle and Hopf Boundary Lemma -/

section MaximumAndHopf

/-- **De Giorgi--Moser Rough-Coefficient Strong Maximum Principle.** On a preconnected open domain
`Ω ⊆ ℝ^n` (`n ≥ 1`), if the precise representative `ũ` of a locally $H^1$ weak divergence solution
`u` of `-div(a ∇u) = 0` attains its supremum over `Ω` at an interior point `x₀ ∈ Ω`, then `ũ` is
identically constant on `Ω` and `u =ᵐ[mu.restrict Ω] const`. -/
theorem preciseRepresentative_eq_const_of_isMaxOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : EuclideanSpace ℝ ι → ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn Ω a lam Lam)
    (hmeas : ∀ z R, 0 < R → ball z R ⊆ Ω → AEStronglyMeasurable a (mu.restrict (ball z R)))
    (hu : IsLocallyWeakSolution mu Ω a u) {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ Ω)
    (hmax : IsMaxOn (preciseRepresentative mu u) Ω x₀) :
    (∀ x ∈ Ω, preciseRepresentative mu u x = preciseRepresentative mu u x₀) ∧
      u =ᵐ[mu.restrict Ω] fun _ ↦ preciseRepresentative mu u x₀ := by
  set M : ℝ := preciseRepresentative mu u x₀
  have hw_sol : IsLocallyWeakSolution mu Ω a (fun z ↦ M - u z) := hu.const_sub M
  have hu_ae : u =ᵐ[mu.restrict Ω] preciseRepresentative mu u := hu.ae_eq_preciseRepresentative hΩ
  have hw_ae_nn : ∀ᵐ z ∂mu.restrict Ω, 0 ≤ M - u z := by
    filter_upwards [hu_ae, self_mem_ae_restrict hΩ.measurableSet] with z hzu hzΩ
    rw [hzu, sub_nonneg]
    exact hmax hzΩ
  have hmeas' : ∀ z R, 0 < R → closedBall z R ⊆ Ω →
      AEStronglyMeasurable a (mu.restrict (ball z R)) :=
    fun z R hR hsub ↦ hmeas z R hR (ball_subset_closedBall.trans hsub)
  have hw_pr_eq : EqOn (preciseRepresentative mu (fun z ↦ M - u z))
      (fun z ↦ M - preciseRepresentative mu u z) Ω := by
    have h1 := hw_sol.ae_eq_preciseRepresentative hΩ
    have h2 : (fun z ↦ M - u z) =ᵐ[mu.restrict Ω] fun z ↦ M - preciseRepresentative mu u z :=
      hu_ae.mono fun z hz ↦ congrArg (M - ·) hz
    have hae_eq : preciseRepresentative mu (fun z ↦ M - u z) =ᵐ[mu.restrict Ω]
        fun z ↦ M - preciseRepresentative mu u z := h1.symm.trans h2
    have hc1 := hw_sol.continuousOn_preciseRepresentative hΩ ha hmeas'
    have hc2 : ContinuousOn (fun z ↦ M - preciseRepresentative mu u z) Ω :=
      continuousOn_const.sub (hu.continuousOn_preciseRepresentative hΩ ha hmeas')
    intro z hz
    by_contra hne
    have hpos : 0 < |preciseRepresentative mu (fun w ↦ M - u w) z -
        (M - preciseRepresentative mu u z)| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hcont_at : ContinuousAt
        (fun w ↦ |preciseRepresentative mu (fun q ↦ M - u q) w -
          (M - preciseRepresentative mu u w)|) z :=
      ((hc1.sub hc2).abs).continuousAt (hΩ.mem_nhds hz)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp <| inter_mem (hΩ.mem_nhds hz)
      (hcont_at.preimage_mem_nhds (Ioi_mem_nhds hpos))
    have : NeBot (ae (mu.restrict (ball z δ))) :=
      ae_restrict_neBot.mpr (isOpen_ball.measure_ne_zero mu ⟨z, mem_ball_self hδ⟩)
    obtain ⟨w, hfw, hwδ⟩ :=
      ((ae_restrict_of_ae_restrict_of_subset (fun w hw ↦ (hball hw).1) hae_eq).and
        (self_mem_ae_restrict measurableSet_ball)).exists
    have hlt : 0 < |preciseRepresentative mu (fun q ↦ M - u q) w -
        (M - preciseRepresentative mu u w)| := (hball hwδ).2
    dsimp only at hfw
    rw [hfw, sub_self, abs_zero] at hlt
    exact lt_irrefl 0 hlt
  rcases hw_sol.eq_zero_or_pos_preciseRepresentative hΩ hconn ha hmeas' hw_ae_nn with
    ⟨hzero, _⟩ | hpos_all
  · refine ⟨fun x hx ↦ ?_, ?_⟩
    · have hx0 := hzero x hx
      rw [hw_pr_eq hx] at hx0
      linarith
    · filter_upwards [hu_ae, self_mem_ae_restrict hΩ.measurableSet] with x hxu hxΩ
      have hx0 := hzero x hxΩ
      rw [hw_pr_eq hxΩ] at hx0
      linarith
  · exfalso
    have hx₀_pos := hpos_all x₀ hx₀
    rw [hw_pr_eq hx₀] at hx₀_pos
    simp [M] at hx₀_pos

/-- **De Giorgi--Moser Rough-Coefficient Strong Minimum Principle.** Dual of
`preciseRepresentative_eq_const_of_isMaxOn` for interior minima on preconnected open sets. -/
theorem preciseRepresentative_eq_const_of_isMinOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : EuclideanSpace ℝ ι → ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn Ω a lam Lam)
    (hmeas : ∀ z R, 0 < R → ball z R ⊆ Ω → AEStronglyMeasurable a (mu.restrict (ball z R)))
    (hu : IsLocallyWeakSolution mu Ω a u) {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ Ω)
    (hmin : IsMinOn (preciseRepresentative mu u) Ω x₀) :
    (∀ x ∈ Ω, preciseRepresentative mu u x = preciseRepresentative mu u x₀) ∧
      u =ᵐ[mu.restrict Ω] fun _ ↦ preciseRepresentative mu u x₀ := by
  set uneg : EuclideanSpace ℝ ι → ℝ := fun z ↦ -u z
  have huneg_sol : IsLocallyWeakSolution mu Ω a uneg := hu.neg
  have hmeas' : ∀ z R, 0 < R → closedBall z R ⊆ Ω →
      AEStronglyMeasurable a (mu.restrict (ball z R)) :=
    fun z R hR hsub ↦ hmeas z R hR (ball_subset_closedBall.trans hsub)
  have hneg_pr : EqOn (preciseRepresentative mu uneg)
      (fun z ↦ -preciseRepresentative mu u z) Ω := by
    have hu_ae := hu.ae_eq_preciseRepresentative hΩ
    have hn_ae := huneg_sol.ae_eq_preciseRepresentative hΩ
    have hae_eq : preciseRepresentative mu uneg =ᵐ[mu.restrict Ω]
        fun z ↦ -preciseRepresentative mu u z :=
      hn_ae.symm.trans (hu_ae.mono fun z hz ↦ congrArg Neg.neg hz)
    have hc1 := huneg_sol.continuousOn_preciseRepresentative hΩ ha hmeas'
    have hc2 := (hu.continuousOn_preciseRepresentative hΩ ha hmeas').neg
    intro z hz
    by_contra hne
    have hpos : 0 < |preciseRepresentative mu uneg z - (-preciseRepresentative mu u z)| :=
      abs_pos.mpr (sub_ne_zero.mpr hne)
    have hcont_at : ContinuousAt
        (fun w ↦ |preciseRepresentative mu uneg w - (-preciseRepresentative mu u w)|) z :=
      ((hc1.sub hc2).abs).continuousAt (hΩ.mem_nhds hz)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp <| inter_mem (hΩ.mem_nhds hz)
      (hcont_at.preimage_mem_nhds (Ioi_mem_nhds hpos))
    have : NeBot (ae (mu.restrict (ball z δ))) :=
      ae_restrict_neBot.mpr (isOpen_ball.measure_ne_zero mu ⟨z, mem_ball_self hδ⟩)
    obtain ⟨w, hfw, hwδ⟩ :=
      ((ae_restrict_of_ae_restrict_of_subset (fun w hw ↦ (hball hw).1) hae_eq).and
        (self_mem_ae_restrict measurableSet_ball)).exists
    have hlt : 0 < |preciseRepresentative mu uneg w - (-preciseRepresentative mu u w)| :=
      (hball hwδ).2
    dsimp only at hfw
    rw [hfw, sub_self, abs_zero] at hlt
    exact lt_irrefl 0 hlt
  have hmax_neg : IsMaxOn (preciseRepresentative mu uneg) Ω x₀ := by
    intro x hx
    change preciseRepresentative mu uneg x ≤ preciseRepresentative mu uneg x₀
    rw [hneg_pr hx, hneg_pr hx₀]
    exact neg_le_neg (hmin hx)
  obtain ⟨hpt, hae⟩ :=
    preciseRepresentative_eq_const_of_isMaxOn hΩ hconn ha hmeas huneg_sol hx₀ hmax_neg
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · have h1 := hpt x hx
    rw [hneg_pr hx, hneg_pr hx₀] at h1
    exact neg_injective h1
  · filter_upwards [hae] with x hx
    dsimp only [uneg] at hx
    rw [hneg_pr hx₀] at hx
    exact neg_injective hx

/-- **Interior-ball condition** at a boundary point `x₀ ∈ ∂Ω`: `ball y R ⊆ Ω` with `R > 0` and
`x₀ ∈ sphere y R`. -/
def HasInteriorBallAt {E : Type*} [PseudoMetricSpace E] (Ω : Set E) (x₀ y : E) (R : ℝ) : Prop :=
  0 < R ∧ x₀ ∈ frontier Ω ∧ ball y R ⊆ Ω ∧ x₀ ∈ sphere y R

theorem hasInteriorBallAt_def {E : Type*} [PseudoMetricSpace E] (Ω : Set E) (x₀ y : E) (R : ℝ) :
    HasInteriorBallAt Ω x₀ y R = (0 < R ∧ x₀ ∈ frontier Ω ∧ ball y R ⊆ Ω ∧ x₀ ∈ sphere y R) := by
  rw [HasInteriorBallAt]

@[grind =]
theorem hasInteriorBallAt_iff {E : Type*} [PseudoMetricSpace E] {Ω : Set E} {x₀ y : E} {R : ℝ} :
    HasInteriorBallAt Ω x₀ y R ↔ 0 < R ∧ x₀ ∈ frontier Ω ∧ ball y R ⊆ Ω ∧ x₀ ∈ sphere y R := by
  rw [hasInteriorBallAt_def]

/-- Unit outward normal vector `R⁻¹ • (x₀ - y)` of an interior touching ball `ball y R` at `x₀`. -/
def outwardBallNormal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x₀ y : E) (R : ℝ) :
    E :=
  R⁻¹ • (x₀ - y)

theorem outwardBallNormal_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x₀ y : E)
    (R : ℝ) :
    outwardBallNormal x₀ y R = R⁻¹ • (x₀ - y) := by
  rw [outwardBallNormal]

/-- `outwardBallNormal` has unit norm whenever `R > 0` and `x₀ ∈ sphere y R`. -/
theorem norm_outwardBallNormal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ y : E}
    {R : ℝ} (hR : 0 < R) (hx₀ : x₀ ∈ sphere y R) :
    ‖outwardBallNormal x₀ y R‖ = 1 := by
  rw [outwardBallNormal, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR,
    ← dist_eq_norm, mem_sphere.mp hx₀, inv_mul_cancel₀ hR.ne']

/-- Every boundary point of a normed ball `ball c R` (`R > 0`) satisfies `HasInteriorBallAt` with
the ball itself as its interior touching ball. -/
theorem hasInteriorBallAt_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) {R : ℝ} (hR : 0 < R) {x₀ : E} (hx₀ : x₀ ∈ sphere c R) :
    HasInteriorBallAt (ball c R) x₀ c R :=
  ⟨hR, by rwa [frontier_ball c hR.ne'], subset_rfl, hx₀⟩

/-- **Hopf Boundary Normal-Derivative Lemma on Interior-Ball Domains.** If `Ω ⊆ ℝ^n` satisfies
`HasInteriorBallAt Ω x₀ y R` and `u` is a $C^2(\Omega)$ subsolution of `L u - c u ≥ 0` attaining a
strict interior maximum at `x₀` (`∀ x ∈ Ω, u x < u x₀`), then its inward/outward normal derivative
along `outwardBallNormal x₀ y R` at `x₀` is strictly positive (`0 < d`). -/
theorem hopf_normal_deriv_pos_of_hasInteriorBallAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Set (EuclideanSpace ℝ ι)} {x₀ y : EuclideanSpace ℝ ι} {R lam Λ β γ : ℝ}
    (hball : HasInteriorBallAt Ω x₀ y R) (hlam : 0 < lam)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c u : EuclideanSpace ℝ ι → ℝ}
    (ha : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ ι, lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (htr : ∀ x ∈ Ω, (a x).trace ≤ Λ) (hb : ∀ x ∈ Ω, ‖b x‖ ≤ β) (hcγ : ∀ x ∈ Ω, c x ≤ γ)
    (hcd : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) (hcont : ContinuousWithinAt u Ω x₀)
    (hsub : ∀ x ∈ Ω, c x * u x ≤
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ u x (b x))
    (hlt : ∀ x ∈ Ω, u x < u x₀)
    (hsign : (∀ x ∈ Ω, c x = 0) ∨ ((∀ x ∈ Ω, 0 ≤ c x) ∧ 0 ≤ u x₀) ∨ u x₀ = 0)
    {d : ℝ}
    (hd : HasDerivWithinAt (fun t : ℝ ↦ u (x₀ + t • outwardBallNormal x₀ y R)) d (Iic 0) 0) :
    0 < d := by
  obtain ⟨hR, -, hsubΩ, hsph⟩ := hasInteriorBallAt_iff.mp hball
  have hsignB : (∀ x ∈ ball y R, c x = 0) ∨ ((∀ x ∈ ball y R, 0 ≤ c x) ∧ 0 ≤ u x₀) ∨ u x₀ = 0 := by
    rcases hsign with h1 | ⟨h2, h2'⟩ | h3
    · exact Or.inl fun x hx ↦ h1 x (hsubΩ hx)
    · exact Or.inr (Or.inl ⟨fun x hx ↦ h2 x (hsubΩ hx), h2'⟩)
    · exact Or.inr (Or.inr h3)
  rw [outwardBallNormal_def] at hd
  exact pos_of_hasDerivWithinAt_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv hR hsph hlam
    (fun x hx ↦ ha x (hsubΩ hx)) (fun x hx ↦ htr x (hsubΩ hx)) (fun x hx ↦ hb x (hsubΩ hx))
    (fun x hx ↦ hcγ x (hsubΩ hx)) (fun x hx ↦ hcd x (hsubΩ hx))
    (hcont.mono hsubΩ) (fun x hx ↦ hsub x (hsubΩ hx)) (fun x hx ↦ hlt x (hsubΩ hx)) hsignB hd

end MaximumAndHopf

/-! ### 4. Quasilinear Carathéodory $p$-Elliptic and $p$-Laplacian $C^{1,\alpha}$ Regularity -/

section QuasilinearPLaplacian

/-- A locally $W^{1,p}$ function `u` with weak gradient `grad_u` is a **local weak solution** of
the Carathéodory $p$-elliptic equation `-div A(x, ∇u) = f` on `Ω` if it is simultaneously a
divergence subsolution and supersolution. -/
def IsCaratheodoryPEllipticSol {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (A : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (grad_u : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  IsCaratheodoryDivSubsol Ω A p u grad_u f ∧ IsCaratheodoryEllipticSupersol Ω A p u grad_u f

theorem isCaratheodoryPEllipticSol_def {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (A : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (grad_u : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsCaratheodoryPEllipticSol Ω A p u grad_u f =
      (IsCaratheodoryDivSubsol Ω A p u grad_u f ∧
        IsCaratheodoryEllipticSupersol Ω A p u grad_u f) := by
  rw [IsCaratheodoryPEllipticSol]

@[simp, grind =]
theorem isCaratheodoryPEllipticSol_iff {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {A : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p : ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {grad_u : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} :
    IsCaratheodoryPEllipticSol Ω A p u grad_u f ↔
      IsCaratheodoryDivSubsol Ω A p u grad_u f ∧
        IsCaratheodoryEllipticSupersol Ω A p u grad_u f := by
  rw [isCaratheodoryPEllipticSol_def]

theorem IsCaratheodoryPEllipticSol.mono {N : ℕ} {Ω Ω' : Opens (EuclideanSpace ℝ (Fin N))}
    {A : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p : ℝ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {grad_u : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (h : IsCaratheodoryPEllipticSol Ω A p u grad_u f) (hΩ : Ω' ≤ Ω) :
    IsCaratheodoryPEllipticSol Ω' A p u grad_u f :=
  ⟨(isCaratheodoryPEllipticSol_iff.mp h).1.mono hΩ,
    (isCaratheodoryPEllipticSol_iff.mp h).2.mono hΩ⟩

/-- The zero profile solves `-div A(x, ∇0) = 0` for every Carathéodory $p$-elliptic operator `A`. -/
theorem isCaratheodoryPEllipticSol_zero {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    {A : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p C₁ C₂ : ℝ} (hA : IsCaratheodoryPElliptic (Ω : Set (EuclideanSpace ℝ (Fin N))) A p C₁ C₂) :
    IsCaratheodoryPEllipticSol Ω A p 0 0 0 := by
  have hp1 : 1 ≤ p := (isCaratheodoryPElliptic_iff.mp hA).1.le
  have hloc : IsLocW1pOn p Ω 0 0 := by
    have hcd : ContDiffOn ℝ 1 (0 : EuclideanSpace ℝ (Fin N) → ℝ) Ω := contDiffOn_const
    have h0 := IsLocW1pOn.of_contDiffOn hp1 hcd
    exact h0.congr_ae Filter.EventuallyEq.rfl (Eventually.of_forall fun x ↦ by simp [gradient])
  have hae0 : ∀ g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N), (fun x ↦
      ⟪A x ((0 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) x), g x⟫_ℝ)
        =ᵐ[volume.restrict Ω] 0 :=
    fun g ↦ hA.ae_zero.mono fun x hx ↦ by simp [hx]
  rw [isCaratheodoryPEllipticSol_iff]
  refine ⟨isCaratheodoryDivSubsol_iff.mpr ⟨hloc, locallyIntegrableOn_const 0, fun φ _ ↦
      ⟨(integrable_zero _ _ _).congr (hae0 _).symm, by simp,
        by rw [integral_eq_zero_of_ae (hae0 _)]; simp⟩⟩,
    isCaratheodoryEllipticSupersol_iff.mpr ⟨hloc, locallyIntegrableOn_const 0, fun φ _ ↦
      ⟨(integrable_zero _ _ _).congr (hae0 _).symm, by simp,
        by rw [integral_eq_zero_of_ae (hae0 _)]; simp⟩⟩⟩

private lemma setAverage_norm_le_of_rpow_le {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] {p K : ℝ} (hp : 1 < p) {s : Set α} (hs_pos : 0 < μ.real s)
    (hs_fin : μ s ≠ ⊤) {g : α → F} (hg : MemLp g (ENNReal.ofReal p) (μ.restrict s))
    (hK : ⨍ x in s, ‖g x‖ ^ p ∂μ ≤ K) : ⨍ x in s, ‖g x‖ ∂μ ≤ K ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hconj : Real.HolderConjugate (p / (p - 1)) p := Real.holderConjugate_iff.mpr
    ⟨by rw [one_lt_div hp1]; linarith, by field_simp [hp0.ne', hp1.ne']; ring⟩
  have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hs_fin.lt_top⟩
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hconj (Eventually.of_forall fun _ ↦ zero_le_one)
    (Eventually.of_forall fun x ↦ norm_nonneg (g x)) (memLp_const (1 : ℝ)) hg.norm
  simp only [one_mul, Real.one_rpow, setIntegral_const, smul_eq_mul, mul_one] at hhold
  rw [setAverage_eq, smul_eq_mul] at hK ⊢
  set vs := μ.real s
  have havg_eq : vs ^ (1 / (p / (p - 1))) / vs = vs⁻¹ ^ (1 / p) := by
    rw [show 1 / (p / (p - 1)) = 1 - 1 / p by field_simp [hp0.ne', hp1.ne'],
      Real.rpow_sub hs_pos, Real.rpow_one, div_div, mul_comm, ← div_div, div_self hs_pos.ne',
      Real.inv_rpow hs_pos.le, one_div]
  have hint_nn : 0 ≤ ∫ x in s, ‖g x‖ ^ p ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hlhs : vs⁻¹ * ∫ x in s, ‖g x‖ ∂μ ≤ (vs⁻¹ * ∫ x in s, ‖g x‖ ^ p ∂μ) ^ (1 / p) := by
    rw [Real.mul_rpow (inv_nonneg.mpr hs_pos.le) hint_nn, ← havg_eq, div_mul_eq_mul_div,
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hhold (inv_nonneg.mpr hs_pos.le)
  exact hlhs.trans (Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hs_pos.le) hint_nn) hK
    (by positivity))

private lemma exists_pHarmonic_preciseRepresentative_bounds (n : ℕ) {p : ℝ} (hp1 : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ (α : ℝ≥0) (C_sup C_hol : ℝ), α ∈ Ioc 0 1 ∧ 0 < C_sup ∧
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {u : W1p volume Ω (ENNReal.ofReal p)}
        {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R ρ : ℝ}
        {S : Set (EuclideanSpace ℝ (Fin (n + 1)))},
        IsWeakPHarmonic u → 0 < ρ → ball x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
        (∀ z ∈ S, ball z ρ ⊆ ball x₀ R) →
        (∀ z ∈ S, ‖preciseRepresentative volume (W1p.gradient u : _ → _) z‖ ≤
          C_sup * ρ ^ (-((n + 1 : ℕ) : ℝ) / p) *
            (∫ y in ball x₀ R, ‖W1p.gradient u y‖ ^ p ∂volume) ^ (1 / p)) ∧
        HolderOnWith (C_hol * ρ ^ (-(α : ℝ) - ((n + 1 : ℕ) : ℝ) / p) *
          (∫ y in ball x₀ R, ‖W1p.gradient u y‖ ^ p ∂volume) ^ (1 / p)).toNNReal α
          (preciseRepresentative volume (W1p.gradient u : _ → _)) S := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  obtain ⟨C₁, hC₁, hE1⟩ := exists_pHarmonic_grad_rpow_le_setAverage (n := n) hp1
  obtain ⟨α₀, C₂, hα₀0, hα₀1, hC₂, hE2⟩ := exists_pHarmonic_grad_excess_rpow_le (n := n) hp1
  set v₀ := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).real (ball 0 1)
  have hv₀ : 0 < v₀ := measureReal_ball_pos volume 0 one_pos
  set d : ℝ := ((n + 1 : ℕ) : ℝ)
  set α : ℝ≥0 := (α₀ / p).toNNReal
  have hα_coe : (α : ℝ) = α₀ / p := Real.coe_toNNReal _ (div_pos hα₀0 hp0).le
  have hα_pos : (0 : ℝ≥0) < α := Real.toNNReal_pos.mpr (div_pos hα₀0 hp0)
  have hα_le1 : α ≤ 1 := Real.toNNReal_le_one.mpr ((div_lt_one hp0).mpr (hα₀1.trans hp1)).le
  set C_sup := (C₁ / v₀) ^ (1 / p)
  set C_hol := 2 * (2 : ℝ) ^ (α : ℝ) *
    ((2 : ℝ) ^ (n + 1) / (1 - (2 : ℝ) ^ (-(α : ℝ))) * (C₂ / v₀) ^ (1 / p) +
      (2 : ℝ) ^ (α : ℝ) * ((2 : ℝ) ^ d / v₀) ^ (1 / p))
  refine ⟨α, C_sup, C_hol, ⟨hα_pos, hα_le1⟩, by positivity, ?_⟩
  intro Ω u x₀ R ρ S hu hρ hball hS
  set J : ℝ := ∫ y in ball x₀ R, ‖W1p.gradient u y‖ ^ p ∂volume
  set I : ℝ := J ^ (1 / p)
  have hJ_nn : 0 ≤ J := integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hint_R : IntegrableOn (fun y ↦ ‖W1p.gradient u y‖ ^ p) (ball x₀ R) volume := by
    refine Integrable.mono_measure ?_ (Measure.restrict_mono_set volume hball)
    simpa only [ENNReal.toReal_ofReal hp0.le] using (Lp.memLp (W1p.gradient u)
      |>.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top)
  have havg_ball : ∀ {z : EuclideanSpace ℝ (Fin (n + 1))} {s : ℝ},
      0 < s → ball z s ⊆ ball x₀ R →
      ⨍ y in ball z s, ‖W1p.gradient u y‖ ^ p ≤ s ^ (-d) / v₀ * J := fun {z s} hs hsub ↦ by
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).real (ball z s) =
        s ^ d * v₀ := by
      rw [Measure.addHaar_real_ball_of_pos volume z hs, finrank_euclideanSpace_fin,
        ← Real.rpow_natCast s (n + 1)]
    rw [setAverage_eq, smul_eq_mul, hvol, mul_inv, Real.rpow_neg hs.le, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_R
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (Eventually.of_forall hsub)) (by positivity)
  have hmem_ball : ∀ {z : EuclideanSpace ℝ (Fin (n + 1))} {s : ℝ}, ball z s ⊆ ball x₀ R →
      MemLp (W1p.gradient u) (ENNReal.ofReal p) (volume.restrict (ball z s)) := fun hsub ↦
    (Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono_set volume (hsub.trans hball))
  set M := (C₂ / v₀) ^ (1 / p) * ρ ^ (-(α : ℝ) - d / p) * I
  set B := ((2 : ℝ) ^ d / v₀) ^ (1 / p) * ρ ^ (-d / p) * I
  have hosc : ∀ z ∈ S, ∀ t, 0 < t → t ≤ ρ / 2 →
      ⨍ y in closedBall z t, ‖W1p.gradient u y - ⨍ w in closedBall z t, W1p.gradient u w‖ ≤
        M * t ^ (α : ℝ) := fun z hz t ht htρ2 ↦ by
    have htρ : t ≤ ρ := htρ2.trans (half_le_self hρ.le)
    have hsub_t : ball z t ⊆ ball x₀ R := (ball_subset_ball htρ).trans (hS z hz)
    rw [Measure.restrict_closedBall_eq_restrict_ball_of_ne_zero volume z ht.ne']
    have : IsFiniteMeasure (volume.restrict (ball z t)) := ⟨by simpa using measure_ball_lt_top⟩
    have h2 : ⨍ y in ball z t, ‖W1p.gradient u y - ⨍ w in ball z t, W1p.gradient u w‖ ^ p ≤
        (C₂ / v₀) * ρ ^ (-α₀ - d) * J * t ^ α₀ :=
      (hE2 hu hρ ((hS z hz).trans hball) ht htρ).trans <|
        (mul_le_mul_of_nonneg_left (havg_ball hρ (hS z hz)) (by positivity)).trans_eq <| by
          rw [Real.div_rpow ht.le hρ.le, div_eq_mul_inv (t ^ α₀), ← Real.rpow_neg hρ.le]
          have hrp : ρ ^ (-α₀) * ρ ^ (-d) = ρ ^ (-α₀ - d) := (Real.rpow_add hρ _ _).symm
          calc C₂ * (t ^ α₀ * ρ ^ (-α₀)) * (ρ ^ (-d) / v₀ * J)
              = (C₂ / v₀) * (ρ ^ (-α₀) * ρ ^ (-d)) * J * t ^ α₀ := by ring
            _ = (C₂ / v₀) * ρ ^ (-α₀ - d) * J * t ^ α₀ := by rw [hrp]
    refine (setAverage_norm_le_of_rpow_le hp1 (measureReal_ball_pos volume z ht)
      measure_ball_lt_top.ne ((hmem_ball hsub_t).sub (memLp_const _)) h2).trans_eq ?_
    dsimp only [M, I]
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg ht.le _),
      Real.mul_rpow (by positivity) hJ_nn, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hρ.le, ← Real.rpow_mul ht.le, hα_coe,
      show (-α₀ - d) * (1 / p) = -(α₀ / p) - d / p by ring, show α₀ * (1 / p) = α₀ / p by ring]
  have havg_bd : ∀ z ∈ S, ‖⨍ y in closedBall z (ρ / 2), W1p.gradient u y‖ ≤ B := fun z hz ↦ by
    rw [Measure.restrict_closedBall_eq_restrict_ball_of_ne_zero volume z (half_pos hρ).ne']
    have hsub2 : ball z (ρ / 2) ⊆ ball x₀ R :=
      (ball_subset_ball (half_le_self hρ.le)).trans (hS z hz)
    have hvp := measureReal_ball_pos volume z (half_pos hρ)
    have h1 : ‖⨍ y in ball z (ρ / 2), W1p.gradient u y‖ ≤
        ⨍ y in ball z (ρ / 2), ‖W1p.gradient u y‖ := by
      rw [setAverage_eq, setAverage_eq, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hvp.le), smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hvp.le)
    have h3 : ⨍ y in ball z (ρ / 2), ‖W1p.gradient u y‖ ^ p ≤ (2 : ℝ) ^ d / v₀ * ρ ^ (-d) * J := by
      refine (havg_ball (half_pos hρ) hsub2).trans_eq ?_
      have hr2 : (ρ / 2) ^ (-d) = (2 : ℝ) ^ d * ρ ^ (-d) := by
        rw [Real.div_rpow hρ.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
          neg_neg, mul_comm]
      rw [hr2]; ring
    refine (h1.trans (setAverage_norm_le_of_rpow_le hp1 hvp measure_ball_lt_top.ne
      (hmem_ball hsub2) h3)).trans_eq ?_
    dsimp only [B, I]
    rw [Real.mul_rpow (by positivity) hJ_nn, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hρ.le, show -d * (1 / p) = -d / p by ring]
  have hint_cl : ∀ z ∈ S,
      IntegrableOn (W1p.gradient u : _ → _) (closedBall z (ρ / 2)) volume := fun z hz ↦ by
    rw [IntegrableOn, Measure.restrict_closedBall_eq_restrict_ball_of_ne_zero volume z
      (half_pos hρ).ne']
    have : IsFiniteMeasure (volume.restrict (ball z (ρ / 2))) :=
      ⟨by simpa using measure_ball_lt_top⟩
    exact (hmem_ball ((ball_subset_ball (half_le_self hρ.le)).trans (hS z hz))).integrable
      (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hp1.le)
  refine ⟨fun z hz ↦ norm_preciseRepresentative_le (half_pos hρ) ?_
    (tendsto_setAverage_closedBall_preciseRepresentative_of_setAverage_norm_sub_le
      (hα_pos : (0 : ℝ) < α) (half_pos hρ) (hosc z hz)), ?_⟩
  · filter_upwards [hE1 hu hρ ((hS z hz).trans hball)] with y hy
    have hy' : ‖W1p.gradient u y‖ ^ p ≤ (C₁ / v₀) * ρ ^ (-d) * J :=
      hy.trans ((mul_le_mul_of_nonneg_left (havg_ball hρ (hS z hz)) hC₁.le).trans_eq (by ring))
    have hpow : (‖W1p.gradient u y‖ ^ p) ^ (1 / p) ≤ ((C₁ / v₀) * ρ ^ (-d) * J) ^ (1 / p) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hy' (one_div_nonneg.mpr hp0.le)
    dsimp only [C_sup]
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) hJ_nn, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hρ.le, show -d * (1 / p) = -d / p by ring] at hpow
  · have hhold := holderOnWith_preciseRepresentative_of_setAverage_norm_sub_le
      hα_pos (half_pos hρ) hint_cl hosc havg_bd
    have hK_eq : 2 * (2 : ℝ) ^ (α : ℝ) *
        ((2 : ℝ) ^ finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) /
          (1 - (2 : ℝ) ^ (-(α : ℝ))) * M + B * (ρ / 2) ^ (-(α : ℝ))) =
        C_hol * ρ ^ (-(α : ℝ) - d / p) * I := by
      rw [finrank_euclideanSpace_fin]
      have h1 : (ρ / 2) ^ (-(α : ℝ)) = ρ ^ (-(α : ℝ)) * (2 : ℝ) ^ (α : ℝ) := by
        rw [Real.div_rpow hρ.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two, neg_neg]
      have h2 : ρ ^ (-d / p) * ρ ^ (-(α : ℝ)) = ρ ^ (-(α : ℝ) - d / p) := by
        rw [← Real.rpow_add hρ]; congr 1; ring
      dsimp only [M, B, C_hol]
      rw [h1, show ((2 : ℝ) ^ d / v₀) ^ (1 / p) * ρ ^ (-d / p) * I *
          (ρ ^ (-(α : ℝ)) * (2 : ℝ) ^ (α : ℝ)) =
        ((2 : ℝ) ^ d / v₀) ^ (1 / p) * I * (ρ ^ (-d / p) * ρ ^ (-(α : ℝ))) *
          (2 : ℝ) ^ (α : ℝ) by ring, h2]
      ring
    exact hK_eq ▸ hhold

/-- **DiBenedetto--Uraltseva--Tolksdorf Interior $C^{1,\alpha}$ Regularity for the $p$-Laplacian.**
For every dimension `N ≥ 1` and exponent `1 < p < ∞`, there exist universal constants
`α ∈ (0, 1]` and `C > 0` depending only on `N` and `p` such that every weak $p$-harmonic function
`u : W1p volume Ω (ENNReal.ofReal p)` (`IsWeakPHarmonic u`) on an open set `Ω ⊆ ℝ^N` admits on
every concentric ball `closedBall x₀ r ⊂ ball x₀ R ⊆ Ω` (`0 < r < R`) a $C^1(B_R(x_0))$
representative `u_rep` whose gradient `∇ u_rep` is `α`-Hölder continuous and bounded on
`closedBall x₀ r` in terms of `(∫_{B_R} ‖∇ u‖^p)^{1/p}`.

Reference: E. DiBenedetto, *$C^{1+\alpha}$ local regularity of weak solutions of degenerate
elliptic equations*, Nonlinear Anal. 7 (1983), no. 8, 827--850, Theorem 2; P. Tolksdorf,
*Regularity for a more general class of quasilinear elliptic equations*, J. Differential Equations
51 (1984), no. 1, 126--150, Theorem 1. -/
theorem diBenedetto_pLaplacian_interior_c1alpha {N : ℕ} [NeZero N] {p : ℝ} (hp1 : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ (α : ℝ≥0) (C : ℝ), α ∈ Ioc 0 1 ∧ 0 < C ∧
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : W1p volume Ω (ENNReal.ofReal p)}
        {x₀ : EuclideanSpace ℝ (Fin N)} {r R : ℝ},
        IsWeakPHarmonic u → 0 < r → r < R →
        ball x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) →
        ∃ u_rep : EuclideanSpace ℝ (Fin N) → ℝ,
          (W1p.value u : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict (ball x₀ R)] u_rep ∧
          ContDiffOn ℝ 1 u_rep (ball x₀ R) ∧
          (∀ x ∈ closedBall x₀ r,
            ‖∇ u_rep x‖ ≤ C * (R - r) ^ (-(N : ℝ) / p) *
              (∫ y in ball x₀ R, ‖W1p.gradient u y‖ ^ p ∂volume) ^ (1 / p)) ∧
          HolderOnWith
            (C * (R - r) ^ (-(α : ℝ) - (N : ℝ) / p) *
              (∫ y in ball x₀ R, ‖W1p.gradient u y‖ ^ p ∂volume) ^ (1 / p)).toNNReal
            α (∇ u_rep) (closedBall x₀ r) := by
  rcases N with _ | n
  · exact False.elim (NeZero.ne 0 rfl)
  obtain ⟨α, C_sup, C_hol, hα, hCsup, hbounds⟩ :=
    exists_pHarmonic_preciseRepresentative_bounds n hp1
  refine ⟨α, max C_sup C_hol, hα, hCsup.trans_le (le_max_left _ _), ?_⟩
  intro Ω u x₀ r R hu _hr hrR hball
  set G_rep := preciseRepresentative volume (W1p.gradient u : _ → _)
  have hI_nn : 0 ≤ (∫ y in ball x₀ R, ‖W1p.gradient u y‖ ^ p ∂volume) ^ (1 / p) :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _
  have hG_cont : ContinuousOn G_rep (ball x₀ R) := fun w hw ↦ by
    have hρw : 0 < (R - dist w x₀) / 2 := half_pos (sub_pos.mpr (mem_ball.mp hw))
    refine (((hbounds (S := ball w ((R - dist w x₀) / 2)) hu hρw hball
      fun z hz y hy ↦ ?_).2.continuousOn hα.1).continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self hρw))).continuousWithinAt
    rw [mem_ball] at hw hz hy ⊢; linarith [dist_triangle y z x₀, dist_triangle z w x₀]
  have hgrad_ae : (W1p.gradient u : _ → _) =ᵐ[volume.restrict (ball x₀ R)] G_rep :=
    ae_restrict_of_ae_restrict_of_subset hball
      (ae_eq_restrict_preciseRepresentative Ω.isOpen (W1p.locallyIntegrableOn_gradient u))
  let B_open : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ R, isOpen_ball⟩
  have hweak : HasWeakFDerivOn volume B_open (W1p.value u) (fun x ↦ innerSL ℝ (G_rep x)) :=
    ((W1p.hasWeakFDerivOn u).mono (SetLike.coe_subset_coe.mp hball)).congr_ae_deriv
      (hgrad_ae.fun_comp (innerSL ℝ))
  obtain ⟨u_rep, hu_c1, hu_ae, hu_fderiv⟩ :=
    hweak.exists_contDiffOn_one_ae_eq ((innerSL ℝ).continuous.comp_continuousOn hG_cont)
  have hgrad_eq : ∀ x ∈ ball x₀ R, ∇ u_rep x = G_rep x := fun x hx ↦
    (hasGradientAt_iff_hasFDerivAt.mpr (hu_fderiv x hx)).gradient
  have hRr : 0 < R - r := sub_pos.mpr hrR
  obtain ⟨hsup0, hhol0⟩ := hbounds (S := closedBall x₀ r) hu hRr hball fun z hz y hy ↦ by
    rw [mem_closedBall] at hz; rw [mem_ball] at hy ⊢; linarith [dist_triangle y z x₀]
  refine ⟨u_rep, hu_ae, hu_c1, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [hgrad_eq x (closedBall_subset_ball hrR hx)]
    exact (hsup0 x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hRr.le _)) hI_nn)
  · rw [hgrad_eq x (closedBall_subset_ball hrR hx), hgrad_eq y (closedBall_subset_ball hrR hy)]
    exact (hhol0 x hx y hy).trans (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr
      (Real.toNNReal_mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (Real.rpow_nonneg hRr.le _)) hI_nn))) zero_le)

/-- **Banach `HolderSpace` Gradient Corollary for Weak $p$-Harmonic Functions.** By
`diBenedetto_pLaplacian_interior_c1alpha` and `holderSpaceOnSet`, the gradient `∇ u_rep` of a weak
$p$-harmonic function restricts on every concentric ball `closedBall x₀ r ⊂ ball x₀ R ⊆ Ω` to a
genuine element of `TauCeti.HolderSpace α (closedBall x₀ r) (EuclideanSpace ℝ (Fin N))`. -/
theorem exists_holderSpace_gradient_of_isWeakPHarmonic {N : ℕ} [NeZero N] {p : ℝ} (hp1 : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ α : ℝ≥0, α ∈ Ioc 0 1 ∧
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin N))} {u : W1p volume Ω (ENNReal.ofReal p)}
        {x₀ : EuclideanSpace ℝ (Fin N)} {r R : ℝ},
        IsWeakPHarmonic u → 0 < r → r < R →
        ball x₀ R ⊆ (Ω : Set (EuclideanSpace ℝ (Fin N))) →
        ∃ (u_rep : EuclideanSpace ℝ (Fin N) → ℝ)
          (G : HolderSpace α (closedBall x₀ r) (EuclideanSpace ℝ (Fin N))),
          (W1p.value u : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict (ball x₀ R)] u_rep ∧
          ContDiffOn ℝ 1 u_rep (ball x₀ R) ∧
          (∀ z : closedBall x₀ r, G z = ∇ u_rep z.1) := by
  obtain ⟨α, C, hα, _, hreg⟩ := diBenedetto_pLaplacian_interior_c1alpha (N := N) hp1
  refine ⟨α, hα, ?_⟩
  intro Ω u x₀ r R hu hr hrR hball
  obtain ⟨u_rep, hae, hcd, hsup, hhol⟩ := hreg hu hr hrR hball
  let G := holderSpaceOnSet (closedBall x₀ r) (∇ u_rep)
    (C * (R - r) ^ (-(N : ℝ) / p) *
      (∫ y in ball x₀ R, ‖W1p.gradient u y‖ ^ p ∂volume) ^ (1 / p))
    _ (hhol.continuousOn hα.1) hsup hhol
  exact ⟨u_rep, G, hae, hcd, fun z ↦ holderSpaceOnSet_apply _ _ _ _ _ _ _ z⟩

/-- **Unconditional Affine Base Case for Weak $p$-Harmonicity.** On any bounded open set
`Ω ⊆ ℝ^N` and any `1 < p < ∞`, every affine profile `x ↦ ⟪v, x⟫ + c` lifts to a weak $p$-harmonic
Sobolev function with constant gradient `v` (hence `0`-Hölder seminorm for every `α`), verifying
the smooth base case of `diBenedetto_pLaplacian_interior_c1alpha` under standard Lean axioms. -/
theorem isWeakPHarmonic_inner_add_const {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N)))) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ (⊤ : ℝ≥0∞)) (v : EuclideanSpace ℝ (Fin N)) (c : ℝ) :
    ∃ u : W1p volume Ω p,
      (∀ᵐ x ∂volume.restrict Ω, W1p.value u x = ⟪v, x⟫_ℝ + c) ∧
      (∀ᵐ x ∂volume.restrict Ω, W1p.gradient u x = v) ∧
      IsWeakPHarmonic u := by
  have : Fact (volume (Ω : Set (EuclideanSpace ℝ (Fin N))) < (⊤ : ℝ≥0∞)) :=
    ⟨hΩ_bdd.measure_lt_top⟩
  set f : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ ⟪v, x⟫_ℝ + c
  have hf_cd : ContDiff ℝ 1 f := (innerSL ℝ v).contDiff.add contDiff_const
  have hf_fderiv : ∀ x, HasFDerivAt f (innerSL ℝ v) x := fun x ↦ by
    simpa [f] using ((innerSL ℝ v).hasFDerivAt (x := x)).add_const c
  have hf_grad : ∀ x, ∇ f x = v := fun x ↦ ext_inner_right ℝ fun w ↦ by
    rw [gradient, InnerProductSpace.toDual_symm_apply, (hf_fderiv x).fderiv]; simp
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_ball 0
  have hf_mem : MemLp f p (volume.restrict Ω) := by
    refine MemLp.of_bound hf_cd.continuous.aestronglyMeasurable (‖v‖ * |R| + |c|) ?_
    filter_upwards [self_mem_ae_restrict Ω.isOpen.measurableSet] with x hx
    have hxR : ‖x‖ < R := by simpa using hR hx
    calc ‖f x‖ = |⟪v, x⟫_ℝ + c| := Real.norm_eq_abs _
      _ ≤ |⟪v, x⟫_ℝ| + |c| := abs_add_le _ _
      _ ≤ ‖v‖ * ‖x‖ + |c| := by gcongr; exact abs_real_inner_le_norm v x
      _ ≤ ‖v‖ * |R| + |c| := by gcongr; exact hxR.le.trans (le_abs_self R)
  have hg_mem : MemLp (fun _ : EuclideanSpace ℝ (Fin N) ↦ v) p (volume.restrict Ω) := memLp_const v
  let fLp := hf_mem.toLp f
  let gLp := hg_mem.toLp (fun _ ↦ v)
  have hf_weak : HasWeakFDerivOn volume Ω fLp (fun x ↦ innerSL ℝ (gLp x)) :=
    ((hasWeakFDerivOn_gradient_of_contDiffOn (μ := volume)
      (hf_cd.contDiffOn (s := (Ω : Set (EuclideanSpace ℝ (Fin N)))))).congr_ae
        (MemLp.coeFn_toLp hf_mem).symm).congr_ae_deriv
          ((MemLp.coeFn_toLp hg_mem).symm.mono fun x hx ↦ by
            dsimp only at hx ⊢; rw [hf_grad x, ← hx])
  let u : W1p volume Ω p := W1p.mk fLp gLp hf_weak
  have hu_val : ∀ᵐ x ∂volume.restrict Ω, W1p.value u x = ⟪v, x⟫_ℝ + c :=
    W1p.value_mk fLp gLp hf_weak ▸ MemLp.coeFn_toLp hf_mem
  have hu_grad : ∀ᵐ x ∂volume.restrict Ω, W1p.gradient u x = v :=
    W1p.gradient_mk fLp gLp hf_weak ▸ MemLp.coeFn_toLp hg_mem
  refine ⟨u, hu_val, hu_grad, isWeakPHarmonic_iff.mpr fun φ ↦ ?_⟩
  set Kset : Set (W1p volume Ω p) := {z | pLaplacePairing u z = 0}
  have hK_closed : IsClosed Kset := by
    have heq : Kset = {z | pLaplacePairingL hp1 hp_top u z = 0} := by
      ext z; simp [Kset, pLaplacePairingL_apply]
    exact heq ▸ isClosed_eq (pLaplacePairingL hp1 hp_top u).continuous continuous_const
  refine w1p0Submodule_subset_of_isClosed hK_closed (fun phi ↦ ?_) φ.2
  change pLaplacePairing u (W1p.ofTestFunctionₗ volume Ω p phi) = 0
  rw [pLaplacePairing_def]
  set wvec : EuclideanSpace ℝ (Fin N) := pLaplaceVec p.toReal v
  have hphi_grad : W1p.gradient (W1p.ofTestFunctionₗ volume Ω p phi) =ᵐ[volume.restrict Ω]
      _root_.gradient (phi : EuclideanSpace ℝ (Fin N) → ℝ) := by
    rw [W1p.gradient_ofTestFunctionₗ]; exact gradientTestFunctionLp_apply_ae p phi
  have hintegrand : (fun x ↦ ⟪pLaplaceVec p.toReal (W1p.gradient u x),
      W1p.gradient (W1p.ofTestFunctionₗ volume Ω p phi) x⟫_ℝ) =ᵐ[volume.restrict Ω]
      fun x ↦ lineDeriv ℝ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x wvec • (1 : ℝ) := by
    filter_upwards [hu_grad, hphi_grad] with x hux hpx
    rw [hux, hpx, smul_eq_mul, mul_one, real_inner_comm,
      (phi.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
      gradient, InnerProductSpace.toDual_symm_apply]
  rw [integral_congr_ae hintegrand, setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
    (hasWeakLineDerivOn_const (μ := volume) (Ω := Ω) (v := wvec)
      (1 : ℝ)).integral_lineDeriv_smul_eq_neg_integral_smul phi]
  simp

end QuasilinearPLaplacian

/-! ### 5. Fractional Laplacian `(-Δ)^s` Singular Integral and Nonlocal Maximum Principle -/

section FractionalLaplacian

/-- Symmetric second-order difference `2 u(x) - u(x + z) - u(x - z)` eliminating linear terms in
the singular-integral representation of `(-Δ)^s u(x)`. -/
def fractionalSecondDiff {E : Type*} [AddGroup E] (u : E → ℝ) (x z : E) : ℝ :=
  2 * u x - u (x + z) - u (x - z)

theorem fractionalSecondDiff_def {E : Type*} [AddGroup E] (u : E → ℝ) (x z : E) :
    fractionalSecondDiff u x z = 2 * u x - u (x + z) - u (x - z) := by
  rw [fractionalSecondDiff]

@[simp, grind =]
theorem fractionalSecondDiff_zero_right {E : Type*} [AddGroup E] (u : E → ℝ) (x : E) :
    fractionalSecondDiff u x 0 = 0 := by
  rw [fractionalSecondDiff_def]; simp; ring

@[simp]
theorem fractionalSecondDiff_neg_right {E : Type*} [AddGroup E] (u : E → ℝ) (x z : E) :
    fractionalSecondDiff u x (-z) = fractionalSecondDiff u x z := by
  rw [fractionalSecondDiff_def, fractionalSecondDiff_def, sub_neg_eq_add, sub_eq_add_neg (x)]
  ring

@[simp]
theorem fractionalSecondDiff_const {E : Type*} [AddGroup E] (c : ℝ) (x z : E) :
    fractionalSecondDiff (fun _ : E ↦ c) x z = 0 := by
  rw [fractionalSecondDiff_def]; ring

@[simp]
theorem fractionalSecondDiff_affine {E : Type*} [AddCommGroup E] (L : E →+ ℝ) (c : ℝ) (x z : E) :
    fractionalSecondDiff (fun y ↦ L y + c) x z = 0 := by
  rw [fractionalSecondDiff_def]; simp only [map_add, map_sub]; ring

theorem fractionalSecondDiff_nonneg_of_forall_le {E : Type*} [AddGroup E] {u : E → ℝ} {x : E}
    (hmax : ∀ y, u y ≤ u x) (z : E) :
    0 ≤ fractionalSecondDiff u x z := by
  rw [fractionalSecondDiff_def]; linarith [hmax (x + z), hmax (x - z)]

/-- Hypersingular Riesz kernel `‖z‖^(-(d + 2 s))` on a finite-dimensional real normed space `E` of
dimension `d = Module.finrank ℝ E`. -/
def fractionalRieszKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : ℝ) (z : E) :
    ℝ :=
  ‖z‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s))

theorem fractionalRieszKernel_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : ℝ)
    (z : E) :
    fractionalRieszKernel s z = ‖z‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) := by
  rw [fractionalRieszKernel]

@[simp]
theorem fractionalRieszKernel_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : ℝ)
    (z : E) :
    fractionalRieszKernel s (-z) = fractionalRieszKernel s z := by
  rw [fractionalRieszKernel_def, fractionalRieszKernel_def, norm_neg]

theorem fractionalRieszKernel_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : ℝ)
    (z : E) :
    0 ≤ fractionalRieszKernel s z :=
  Real.rpow_nonneg (norm_nonneg z) _

theorem fractionalRieszKernel_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : ℝ)
    {z : E} (hz : z ≠ 0) :
    0 < fractionalRieszKernel s z :=
  Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _

/-- Symmetric singular-integral fractional Laplacian
`(1 / 2) ∫ (2 u(x) - u(x + z) - u(x - z)) ‖z‖^(-(d + 2 s))` with respect to a measure `μ` on `E`. -/
def fractionalLaplacianPV {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (μ : Measure E) (s : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  (1 / 2 : ℝ) * ∫ z, fractionalSecondDiff u x z * fractionalRieszKernel s z ∂μ

theorem fractionalLaplacianPV_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (s : ℝ) (u : E → ℝ) (x : E) :
    fractionalLaplacianPV μ s u x =
      (1 / 2 : ℝ) * ∫ z, fractionalSecondDiff u x z * fractionalRieszKernel s z ∂μ := by
  rw [fractionalLaplacianPV]

@[simp]
theorem fractionalLaplacianPV_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (s c : ℝ) (x : E) :
    fractionalLaplacianPV μ s (fun _ : E ↦ c) x = 0 := by
  rw [fractionalLaplacianPV_def]; simp

@[simp]
theorem fractionalLaplacianPV_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (s : ℝ) (L : E →L[ℝ] ℝ) (c : ℝ) (x : E) :
    fractionalLaplacianPV μ s (fun y ↦ L y + c) x = 0 := by
  have h0 : ∀ z, fractionalSecondDiff (fun y ↦ L y + c) x z = 0 :=
    fractionalSecondDiff_affine L.toAddMonoidHom c x
  rw [fractionalLaplacianPV_def]; simp [h0]

/-- **Absolute Integrability of the Fractional Laplacian Integrand** for `s ∈ (0, 1)` whenever `u`
is globally bounded and satisfies a local quadratic second-difference bound near `x` (in particular,
for every bounded $C^{1,1}$ or $C^2$ function). -/
theorem integrable_fractionalLaplacianPV_of_quad_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {u : E → ℝ} (hu_meas : AEStronglyMeasurable u μ) {M C R : ℝ} (hR : 0 < R)
    (hbdd : ∀ y, |u y| ≤ M) (x : E)
    (hquad : ∀ z ∈ closedBall (0 : E) R, |fractionalSecondDiff u x z| ≤ C * ‖z‖ ^ 2) :
    Integrable (fun z ↦ fractionalSecondDiff u x z * fractionalRieszKernel s z) μ := by
  have hmeas_diff : AEStronglyMeasurable (fun z ↦ fractionalSecondDiff u x z) μ := by
    have h1 : AEStronglyMeasurable (fun z ↦ u (x + z)) μ := by
      have hq := hu_meas.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_add_smul (μ := μ) x one_ne_zero)
      simpa [Function.comp_def] using hq
    have h2 : AEStronglyMeasurable (fun z ↦ u (x - z)) μ := by
      have hneg := hu_meas.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_add_smul (μ := μ) x (neg_ne_zero.mpr one_ne_zero))
      simpa [Function.comp_def, sub_eq_add_neg] using hneg
    have heq : (fun z ↦ fractionalSecondDiff u x z) =
        fun z ↦ 2 * u x - u (x + z) - u (x - z) := funext (fractionalSecondDiff_def u x)
    rw [heq]
    exact (aestronglyMeasurable_const.sub h1).sub h2
  have hmeas_ker : Measurable (fractionalRieszKernel (E := E) s) :=
    continuous_norm.measurable.pow_const _
  have hmeas_tot : AEStronglyMeasurable
      (fun z ↦ fractionalSecondDiff u x z * fractionalRieszKernel s z) μ :=
    hmeas_diff.mul hmeas_ker.aestronglyMeasurable
  rw [← integrableOn_univ, ← Set.union_compl_self (closedBall (0 : E) R)]
  refine IntegrableOn.union ?_ ?_
  · have hexp_in : -(Module.finrank ℝ E : ℝ) < 2 - (Module.finrank ℝ E : ℝ) - 2 * s := by linarith
    have hint_ball : IntegrableOn
        (fun z : E ↦ (max C 0) * ‖z‖ ^ (2 - (Module.finrank ℝ E : ℝ) - 2 * s))
        (closedBall (0 : E) R) μ :=
      ((TauCeti.integrableOn_norm_rpow_ball hexp_in (R := R + 1) (mu := μ)).mono_set
        (closedBall_subset_ball (lt_add_one R))).const_mul (max C 0)
    refine hint_ball.mono' hmeas_tot.restrict ?_
    filter_upwards [self_mem_ae_restrict measurableSet_closedBall] with z hz
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fractionalRieszKernel_nonneg s z)]
    by_cases hz0 : z = 0
    · subst hz0
      rw [fractionalSecondDiff_zero_right, abs_zero, zero_mul]
      exact mul_nonneg (le_max_right C 0) (Real.rpow_nonneg (norm_nonneg _) _)
    · calc |fractionalSecondDiff u x z| * fractionalRieszKernel s z
          ≤ (C * ‖z‖ ^ 2) * ‖z‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) :=
            mul_le_mul_of_nonneg_right (hquad z hz) (fractionalRieszKernel_nonneg s z)
        _ ≤ (max C 0 * ‖z‖ ^ 2) * ‖z‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg ‖z‖))
              (fractionalRieszKernel_nonneg s z)
        _ = max C 0 * ‖z‖ ^ (2 - (Module.finrank ℝ E : ℝ) - 2 * s) := by
            rw [mul_assoc, ← Real.rpow_natCast ‖z‖ 2,
              ← Real.rpow_add (norm_pos_iff.mpr hz0)]
            congr 2; push_cast; ring
  · have hexp_out : -((Module.finrank ℝ E : ℝ) + 2 * s) < -(Module.finrank ℝ E : ℝ) := by linarith
    have hint_compl : IntegrableOn
        (fun z : E ↦ (4 * M) * ‖z‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s)))
        (closedBall (0 : E) R)ᶜ μ :=
      ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := μ) hR).mpr hexp_out).const_mul
        (4 * M)
    refine hint_compl.mono' hmeas_tot.restrict ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fractionalRieszKernel_nonneg s z)]
    have hdiff_le : |fractionalSecondDiff u x z| ≤ 4 * M := by
      rw [fractionalSecondDiff_def]
      have h1 := hbdd x
      have h2 := hbdd (x + z)
      have h3 := hbdd (x - z)
      rw [abs_le] at h1 h2 h3 ⊢
      constructor <;> linarith
    exact mul_le_mul_of_nonneg_right hdiff_le (fractionalRieszKernel_nonneg s z)

/-- **Global Nonlocal Weak Maximum Principle.** At any global maximum `x₀` (`∀ y, u y ≤ u x₀`),
`0 ≤ fractionalLaplacianPV μ s u x₀`. -/
theorem fractionalLaplacianPV_nonneg_of_isMax {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} {s : ℝ} {u : E → ℝ} {x₀ : E}
    (hmax : ∀ y, u y ≤ u x₀) :
    0 ≤ fractionalLaplacianPV μ s u x₀ := by
  rw [fractionalLaplacianPV_def]
  exact mul_nonneg (by norm_num) (integral_nonneg fun z ↦
    mul_nonneg (fractionalSecondDiff_nonneg_of_forall_le hmax z) (fractionalRieszKernel_nonneg s z))

/-- **Global Nonlocal Strong Maximum Principle.** On a normed space `E` with Haar measure `μ`, if a
continuous function `u` attains its global maximum at `x₀`, has an integrable singular-integral
integrand at `x₀`, and satisfies `fractionalLaplacianPV μ s u x₀ ≤ 0`, then `u` is identically equal
to `u x₀` everywhere on `E`. -/
theorem eq_const_of_isMax_of_fractionalLaplacianPV_nonpos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {s : ℝ} {u : E → ℝ} {x₀ : E} (hu_cont : Continuous u)
    (hmax : ∀ y, u y ≤ u x₀)
    (hint : Integrable (fun z ↦ fractionalSecondDiff u x₀ z * fractionalRieszKernel s z) μ)
    (hop : fractionalLaplacianPV μ s u x₀ ≤ 0) :
    ∀ y, u y = u x₀ := by
  have h0 : ∫ z, fractionalSecondDiff u x₀ z * fractionalRieszKernel s z ∂μ = 0 := by
    have hge := fractionalLaplacianPV_nonneg_of_isMax (μ := μ) (s := s) hmax
    rw [fractionalLaplacianPV_def] at hge hop
    linarith
  have hnn : ∀ z, 0 ≤ fractionalSecondDiff u x₀ z * fractionalRieszKernel s z := fun z ↦
    mul_nonneg (fractionalSecondDiff_nonneg_of_forall_le hmax z) (fractionalRieszKernel_nonneg s z)
  have hae0 : (fun z ↦ fractionalSecondDiff u x₀ z * fractionalRieszKernel s z) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg hnn hint).mp h0
  intro y
  set z₀ : E := y - x₀
  by_contra hne
  have hlt : u y < u x₀ := lt_of_le_of_ne (hmax y) hne
  have hdiff_pos : 0 < fractionalSecondDiff u x₀ z₀ := by
    rw [fractionalSecondDiff_def, show x₀ + z₀ = y by simp [z₀]]; linarith [hmax (x₀ - z₀)]
  have hz₀_ne : z₀ ≠ 0 := by
    intro h0z; rw [h0z, fractionalSecondDiff_zero_right] at hdiff_pos; exact lt_irrefl 0 hdiff_pos
  have hprod_pos : 0 < fractionalSecondDiff u x₀ z₀ * fractionalRieszKernel s z₀ :=
    mul_pos hdiff_pos (fractionalRieszKernel_pos s hz₀_ne)
  have hcont_prod : ContinuousAt
      (fun z ↦ fractionalSecondDiff u x₀ z * fractionalRieszKernel s z) z₀ := by
    have hc_diff : Continuous (fractionalSecondDiff u x₀) :=
      (funext (fractionalSecondDiff_def u x₀)).symm ▸
        ((continuous_const.sub (hu_cont.comp (continuous_const.add continuous_id))).sub
          (hu_cont.comp (continuous_const.sub continuous_id)))
    exact hc_diff.continuousAt.mul
      (continuous_norm.continuousAt.rpow continuousAt_const (Or.inl (norm_ne_zero_iff.mpr hz₀_ne)))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont_prod.preimage_mem_nhds (Ioi_mem_nhds hprod_pos))
  have : NeBot (ae (μ.restrict (ball z₀ δ))) :=
    ae_restrict_neBot.mpr (isOpen_ball.measure_ne_zero μ ⟨z₀, mem_ball_self hδ⟩)
  obtain ⟨w, hfw, hwδ⟩ :=
    ((ae_restrict_of_ae (s := ball z₀ δ) hae0).and
      (self_mem_ae_restrict measurableSet_ball)).exists
  have hw_pos : 0 < fractionalSecondDiff u x₀ w * fractionalRieszKernel s w := hball hwδ
  change fractionalSecondDiff u x₀ w * fractionalRieszKernel s w = 0 at hfw
  linarith

/-- **Failure of Purely Local Maximum Principle for `(-Δ)^s`.** For every nontrivial
finite-dimensional real inner product space `E` and fractional order `0 < s < 1`, the continuous
bounded profile `u(y) = min(max(‖y‖ - 1, 0), 1)` vanishes identically on `closedBall 0 1` (hence
attains a local maximum `0` at `0`), has an integrable fractional Laplacian integrand at `0`, yet
satisfies `fractionalLaplacianPV μ s u 0 < 0`. -/
theorem exists_localMax_fractionalLaplacianPV_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ u : E → ℝ, Continuous u ∧ (∀ y, |u y| ≤ 1) ∧ (∀ y ∈ closedBall (0 : E) 1, u y = 0) ∧
      Integrable (fun z ↦ fractionalSecondDiff u 0 z * fractionalRieszKernel s z) μ ∧
      fractionalLaplacianPV μ s u 0 < 0 := by
  let u : E → ℝ := fun y ↦ min (max (‖y‖ - 1) 0) 1
  have hu_cont : Continuous u :=
    ((continuous_norm.sub continuous_const).max continuous_const).min continuous_const
  have hu_nn : ∀ y, 0 ≤ u y := fun y ↦ le_min (le_max_right _ _) zero_le_one
  have hu_abs : ∀ y, |u y| ≤ 1 :=
    fun y ↦ abs_le.mpr ⟨by linarith [hu_nn y], min_le_right _ _⟩
  have hu_ball : ∀ y ∈ closedBall (0 : E) 1, u y = 0 := fun y hy ↦ by
    simp [u, max_eq_right (by linarith [mem_closedBall_zero_iff.mp hy] : ‖y‖ - 1 ≤ 0)]
  have h00 : u 0 = 0 := hu_ball 0 (mem_closedBall_self zero_le_one)
  have hdiff0 : ∀ z ∈ closedBall (0 : E) 1, |fractionalSecondDiff u 0 z| ≤ 0 * ‖z‖ ^ 2 :=
    fun z hz ↦ by
      rw [fractionalSecondDiff_def]
      simp [h00, hu_ball z hz, hu_ball (-z) (by simpa using hz)]
  have hint := integrable_fractionalLaplacianPV_of_quad_bound μ hs0 hs1 hu_cont.aestronglyMeasurable
    zero_lt_one hu_abs 0 hdiff0
  refine ⟨u, hu_cont, hu_abs, hu_ball, hint, ?_⟩
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  set p₀ : E := (3 / ‖e‖) • e
  have hp₀_norm : ‖p₀‖ = 3 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) (norm_pos_iff.mpr he)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr he)]
  have hu_p₀ : u p₀ = 1 := by dsimp only [u]; rw [hp₀_norm]; norm_num
  have hdiff_eq : ∀ z, fractionalSecondDiff u 0 z = -2 * u z := fun z ↦ by
    rw [fractionalSecondDiff_def, h00, zero_add, zero_sub, (by simp [u] : u (-z) = u z)]; ring
  have hnonpos : ∀ z, fractionalSecondDiff u 0 z * fractionalRieszKernel s z ≤ 0 := fun z ↦ by
    rw [hdiff_eq z]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hu_nn z]) (fractionalRieszKernel_nonneg s z)
  rw [fractionalLaplacianPV_def]
  suffices hneg_int : ∫ z, fractionalSecondDiff u 0 z * fractionalRieszKernel s z ∂μ < 0 by linarith
  by_contra! hge0
  have heq0 : ∫ z, fractionalSecondDiff u 0 z * fractionalRieszKernel s z ∂μ = 0 :=
    le_antisymm (integral_nonpos hnonpos) hge0
  have hae0 : (fun z ↦ -(fractionalSecondDiff u 0 z * fractionalRieszKernel s z)) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun z ↦ neg_nonneg.mpr (hnonpos z)) hint.neg).mp
      (by simp [integral_neg, heq0])
  have hp₀_ne : p₀ ≠ 0 := by intro h; rw [h, norm_zero] at hp₀_norm; norm_num at hp₀_norm
  have hval_neg : fractionalSecondDiff u 0 p₀ * fractionalRieszKernel s p₀ < 0 := by
    rw [hdiff_eq p₀, hu_p₀]
    exact mul_neg_of_neg_of_pos (by norm_num) (fractionalRieszKernel_pos s hp₀_ne)
  have hcont_at : ContinuousAt
      (fun z ↦ fractionalSecondDiff u 0 z * fractionalRieszKernel s z) p₀ :=
    ((by simp_rw [hdiff_eq]; exact continuous_const.mul hu_cont :
      Continuous fun z ↦ fractionalSecondDiff u 0 z).continuousAt).mul
      (continuous_norm.continuousAt.rpow continuousAt_const (Or.inl (norm_ne_zero_iff.mpr hp₀_ne)))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont_at.preimage_mem_nhds (Iio_mem_nhds hval_neg))
  have : NeBot (ae (μ.restrict (ball p₀ δ))) :=
    ae_restrict_neBot.mpr (isOpen_ball.measure_ne_zero μ ⟨p₀, mem_ball_self hδ⟩)
  obtain ⟨w, hfw, hwδ⟩ :=
    ((ae_restrict_of_ae (s := ball p₀ δ) hae0).and
      (self_mem_ae_restrict measurableSet_ball)).exists
  have hw_lt : fractionalSecondDiff u 0 w * fractionalRieszKernel s w < 0 := hball hwδ
  change -(fractionalSecondDiff u 0 w * fractionalRieszKernel s w) = 0 at hfw
  linarith

end FractionalLaplacian

end PaperLib.PDE
