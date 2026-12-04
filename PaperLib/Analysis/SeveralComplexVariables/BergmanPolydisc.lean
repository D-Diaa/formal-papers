/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
public import PaperLib.Geometry.BoundedSymmetricDomain.BergmanKernel
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Pi.Interval
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import TauCeti.Analysis.Complex.PowerSeries.Polydisc

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Multivariate Bergman Spaces and Monomial Orthogonality on Polydiscs

This module develops multivariate holomorphic preliminaries on polydiscs, canonical holomorphic
representatives and point-evaluation estimates for the multivariate Bergman space
`Complex.polydiscBergmanSpace` (defined via `Complex.bergmanSpace` on `EuclideanSpace ℂ (Fin n)`),
completeness on open domains in $\mathbb{C}^n$, and monomial orthogonality, Parseval's identity,
and box partial sum $L^2(\mathbb{D}^n)$ convergence on unit polydiscs under standard Lean axioms.

## Main declarations

* `Complex.polydiscCauchyCoeff`, `Complex.torusIntegral_cauchy_eq`,
  `Complex.norm_polydiscCauchyCoeff_le`, `Complex.summable_norm_polydiscCauchyCoeff_mul_pow`,
  `Complex.tendstoUniformlyOn_boxPartialSum`,
  `Complex.differentiableOn_pi_of_tendstoLocallyUniformlyOn`,
  `Complex.differentiableOn_comp_pi`: multivariate Cauchy coefficients, Cauchy integral formula,
  Cauchy estimates, box partial sum uniform convergence, locally uniform holomorphic limits, and
  coordinatewise holomorphic composition.
* `Complex.polydiscBergmanSpace`, `Complex.PolydiscBergman.representative`,
  `Complex.PolydiscBergman.of`, `Complex.PolydiscBergman.ext`,
  `Complex.PolydiscBergman.norm_le_of_bound`,
  `Complex.PolydiscBergman.memLp_of_le_mul_representative`,
  `Complex.PolydiscBergman.norm_le_mul_of_representative_le`,
  `Complex.integral_disc_eq_of_differentiableOn`,
  `Complex.integral_polydisc_eq_of_differentiableOn`,
  `Complex.norm_eval_le_of_closedBall_subset_bergmanSpace`,
  `Complex.exists_norm_eval_le_of_isCompact_bergmanSpace`,
  `Complex.isClosed_bergmanSpace`, `Complex.completeSpace_bergmanSpace`: canonical holomorphic
  representatives, solid-disc and polydisc mean-value formulas, Bergman point-evaluation bounds,
  and Hilbert space completeness of `Complex.polydiscBergmanSpace U`.
* `Complex.integral_disc_zpow_mul_conj`, `Complex.integral_polydisc_monomial_mul_conj`,
  `Complex.PolydiscBergman.polydiscMonomial`, `Complex.PolydiscBergman.polydiscOrthonormalBasis`,
  `Complex.tsum_cauchyCoeff_bergmanSpace_polydisc`,
  `Complex.PolydiscBergman.denseRange_mvPolynomial`: $L^2$-orthogonality of monomials on
  polydiscs, orthonormal monomial Hilbert basis, Parseval identity, box partial sum
  $L^2(\mathbb{D}^n)$ convergence, and polynomial density.
-/

public section

open Complex Filter Function MeasureTheory Metric Real Set Topology
open scoped ENNReal InnerProductSpace

namespace Complex

/-! ### Multivariable Holomorphic Preliminaries -/

section HolomorphicPreliminaries

/-- Multivariate Cauchy integral coefficient of `f : (Fin n → ℂ) → ℂ` at center `a` and
common radius `ρ` for multi-index `α : Fin n → ℕ`. -/
@[expose] noncomputable def polydiscCauchyCoeff {n : ℕ} (f : (Fin n → ℂ) → ℂ) (a : Fin n → ℂ)
    (ρ : ℝ) (α : Fin n → ℕ) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ n •
    ∯ z in T(a, fun _ ↦ ρ), (∏ j, (z j - a j) ^ (α j + 1))⁻¹ • f z

/-- Definitional unfolding of `Complex.polydiscCauchyCoeff`. -/
theorem polydiscCauchyCoeff_def {n : ℕ} (f : (Fin n → ℂ) → ℂ) (a : Fin n → ℂ)
    (ρ : ℝ) (α : Fin n → ℕ) :
    polydiscCauchyCoeff f a ρ α =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ ^ n •
        ∯ z in T(a, fun _ ↦ ρ), (∏ j, (z j - a j) ^ (α j + 1))⁻¹ • f z := rfl

/-- The polydisc Cauchy coefficient of the zero function vanishes. -/
@[simp]
theorem polydiscCauchyCoeff_zero_fun {n : ℕ} (a : Fin n → ℂ) (ρ : ℝ) (α : Fin n → ℕ) :
    polydiscCauchyCoeff (0 : (Fin n → ℂ) → ℂ) a ρ α = 0 := by
  rw [polydiscCauchyCoeff_def]
  dsimp only [torusIntegral]
  simp

/-- Iterated Cauchy integral formula on `Metric.closedBall a ρ` for `0 < ρ`. -/
theorem torusIntegral_cauchy_eq {n : ℕ} {f : (Fin n → ℂ) → ℂ} {a w : Fin n → ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hf : DifferentiableOn ℂ f (Metric.closedBall a ρ))
    (hw : w ∈ Metric.ball a ρ) :
    (∯ z in T(a, fun _ ↦ ρ), (∏ j, (z j - w j))⁻¹ • f z) =
      (2 * Real.pi * Complex.I) ^ n • f w := by
  rw [ball_pi a hρ] at hw
  exact (hf.mono (closedBall_pi a hρ.le).ge).torusIntegral_prod_sub_inv_smul hw

/-- Cauchy's coefficient estimate on `Metric.closedBall a ρ` (`0 < ρ`). -/
theorem norm_polydiscCauchyCoeff_le {n : ℕ} {f : (Fin n → ℂ) → ℂ} {a : Fin n → ℂ}
    {ρ M : ℝ} (hρ : 0 < ρ) (hf : ∀ z ∈ Metric.closedBall a ρ, ‖f z‖ ≤ M)
    (α : Fin n → ℕ) :
    ‖polydiscCauchyCoeff f a ρ α‖ ≤ M * ρ ^ (-(∑ j : Fin n, (α j : ℤ))) := by
  rw [polydiscCauchyCoeff_def]
  have htor : ∀ z ∈ univ.pi (fun j : Fin n ↦ sphere (a j) ρ), ‖f z‖ ≤ M := fun z hz ↦
    hf z ((closedBall_pi a hρ.le).symm ▸ fun j _ ↦ sphere_subset_closedBall (hz j trivial))
  refine (TauCeti.norm_torusIntegral_cauchyCoeff_le (fun _ ↦ hρ) htor α).trans_eq ?_
  congr 1
  have hprod_zpow : ∀ s : Finset (Fin n),
      (∏ j ∈ s, ρ⁻¹ ^ α j) = ρ ^ (-(∑ j ∈ s, (α j : ℤ))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, neg_add, zpow_add₀ hρ.ne']
      congr 1
      rw [zpow_neg, zpow_natCast, inv_pow]
  exact hprod_zpow Finset.univ

/-- Absolute summability of the multivariate Cauchy series on the open polydisc
`Metric.ball a ρ`. -/
theorem summable_norm_polydiscCauchyCoeff_mul_pow {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {a z : Fin n → ℂ} {ρ : ℝ} (hf : ContinuousOn f (Metric.closedBall a ρ))
    (hz : z ∈ Metric.ball a ρ) :
    Summable (fun α : Fin n → ℕ ↦
      ‖polydiscCauchyCoeff f a ρ α * ∏ j, (z j - a j) ^ α j‖) := by
  have hρ : 0 < ρ := pos_of_mem_ball hz
  obtain ⟨M, hM⟩ := (isCompact_closedBall a ρ).exists_bound_of_continuousOn hf
  let q : Fin n → ℝ := fun j ↦ ‖z j - a j‖ / ρ
  have hq : Summable (fun α : Fin n → ℕ ↦ M * ∏ j, q j ^ α j) := by
    refine (TauCeti.hasSum_prod_geometric_of_norm_lt_one fun j ↦ ?_).summable.mul_left M
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hρ.le), div_lt_one hρ]
    simpa only [Complex.dist_eq] using (dist_le_pi_dist z a j).trans_lt (mem_ball.mp hz)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun α ↦ ?_) hq
  simp_rw [norm_mul, norm_prod, norm_pow]
  have htor : ∀ w ∈ univ.pi (fun j : Fin n ↦ sphere (a j) ρ), ‖f w‖ ≤ M := fun w hw ↦
    hM w ((closedBall_pi a hρ.le).symm ▸ fun j _ ↦ sphere_subset_closedBall (hw j trivial))
  have hc := TauCeti.norm_torusIntegral_cauchyCoeff_le (f := f) (c := a) (R := fun _ ↦ ρ)
    (fun _ ↦ hρ) htor α
  rw [← polydiscCauchyCoeff_def] at hc
  calc
    ‖polydiscCauchyCoeff f a ρ α‖ * ∏ j, ‖z j - a j‖ ^ α j
        ≤ (M * ∏ j, ρ⁻¹ ^ α j) * ∏ j, ‖z j - a j‖ ^ α j :=
          mul_le_mul_of_nonneg_right hc (Finset.prod_nonneg fun j _ ↦ pow_nonneg (norm_nonneg _) _)
    _ = M * ∏ j, q j ^ α j := by
          rw [mul_assoc, ← Finset.prod_mul_distrib]
          congr 1
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← mul_pow, inv_mul_eq_div]

private lemma tendsto_finsetIic_const_atTop (n : ℕ) :
    Tendsto (fun N : ℕ ↦ Finset.Iic (fun _ : Fin n ↦ N)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro A
  refine ⟨A.sup (fun β : Fin n → ℕ ↦ Finset.univ.sup β), fun N hN β hβ ↦ ?_⟩
  rw [Finset.mem_Iic]
  intro j
  exact (Finset.le_sup (f := β) (Finset.mem_univ j)).trans
    ((Finset.le_sup (f := fun γ : Fin n → ℕ ↦ Finset.univ.sup γ) hβ).trans hN)

/-- Uniform convergence of box partial sums of the multivariate Cauchy series on
`Metric.closedBall a r` (`0 < r < ρ`) when `f` is holomorphic on `Metric.closedBall a ρ`. -/
theorem tendstoUniformlyOn_boxPartialSum {n : ℕ} {f : (Fin n → ℂ) → ℂ} {a : Fin n → ℂ}
    {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ)
    (hf : DifferentiableOn ℂ f (Metric.closedBall a ρ)) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun z : Fin n → ℂ ↦
        ∑ β ∈ Finset.Iic (fun _ : Fin n ↦ N),
          polydiscCauchyCoeff f a ρ β * ∏ j, (z j - a j) ^ β j)
      f atTop (Metric.closedBall a r) := by
  have hρ : 0 < ρ := hr.trans hrρ
  obtain ⟨M, hM⟩ := (isCompact_closedBall a ρ).exists_bound_of_continuousOn hf.continuousOn
  have hfc : ContinuousOn f (univ.pi fun j : Fin n ↦ closedBall (a j) ρ) :=
    (closedBall_pi a hρ.le) ▸ hf.continuousOn
  have hfd : ∀ z ∈ univ.pi (fun j : Fin n ↦ closedBall (a j) ρ), ∀ j,
      z j ∈ ball (a j) ρ → DifferentiableAt ℂ (fun t ↦ f (update z j t)) (z j) := by
    intro z hz j hzj
    have hupd_diff : Differentiable ℂ (Function.update z j) := by
      rw [differentiable_pi]
      intro i
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, differentiable_const]
    have hmem : ∀ t ∈ ball (a j) ρ, Function.update z j t ∈ closedBall a ρ := by
      intro t ht
      rw [closedBall_pi a hρ.le]
      exact (Set.update_mem_pi_iff_of_mem hz).2 fun _ ↦ ball_subset_closedBall ht
    exact (hf.comp hupd_diff.differentiableOn hmem).differentiableAt (isOpen_ball.mem_nhds hzj)
  have hfb : ∀ (_ : Unit) (_ : () ∈ ({()} : Set Unit)),
      ∀ z ∈ univ.pi (fun j : Fin n ↦ sphere (a j) ρ), ‖f z‖ ≤ M := fun _ _ z hz ↦
    hM z ((closedBall_pi a hρ.le).symm ▸ fun j _ ↦ sphere_subset_closedBall (hz j trivial))
  have hunif := TauCeti.tendstoUniformlyOn_torusIntegral_cauchyCoeff
    (f := fun (_ : Unit) ↦ f) (S := ({()} : Set Unit)) (c := a)
    (R := fun _ ↦ ρ) (r := fun _ ↦ r) (M := M) (fun _ ↦ hrρ)
    (fun _ _ ↦ hfc) (fun _ _ ↦ hfd) hfb
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  obtain ⟨A, hA⟩ := eventually_atTop.mp (hunif ε hε)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (tendsto_finsetIic_const_atTop n (eventually_ge_atTop A))
  refine eventually_atTop.mpr ⟨N₀, fun N hN z hz ↦ ?_⟩
  have hza : z - a ∈ univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) r := by
    intro j _
    rw [mem_closedBall_zero_iff, Pi.sub_apply, ← Complex.dist_eq]
    exact (dist_le_pi_dist z a j).trans (mem_closedBall.mp hz)
  have hpt := hA (Finset.Iic (fun _ : Fin n ↦ N)) (hN₀ N hN) ((), z - a) ⟨rfl, hza⟩
  simp only [Pi.sub_apply, add_sub_cancel, smul_eq_mul] at hpt
  refine hpt.trans_eq' ?_
  congr 1
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [polydiscCauchyCoeff_def]
  simp only [smul_eq_mul, mul_comm]

/-- A locally uniform limit of holomorphic functions on an open set `Ω ⊆ Fin n → ℂ` is
holomorphic on `Ω`. -/
theorem differentiableOn_pi_of_tendstoLocallyUniformlyOn {n : ℕ} {ι : Type*} {l : Filter ι}
    [l.NeBot] {f : ι → (Fin n → ℂ) → ℂ} {g : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (hf : ∀ k, DifferentiableOn ℂ (f k) Ω)
    (hlim : TendstoLocallyUniformlyOn f g l Ω) :
    DifferentiableOn ℂ g Ω := by
  intro x hx
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hΩ x hx
  have hsub : closedBall x (R / 2) ⊆ Ω :=
    Subset.trans (closedBall_subset_ball (half_lt_self hR)) hRU
  have hunif : TendstoUniformlyOn f g l (ball x (R / 2)) :=
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).mp hlim
      (closedBall x (R / 2)) hsub (isCompact_closedBall x (R / 2))).mono
      ball_subset_closedBall
  have hg : DifferentiableOn ℂ g (ball x (R / 2)) :=
    hunif.differentiableOn
      (Eventually.of_forall fun k ↦ (hf k).mono (ball_subset_closedBall.trans hsub))
      isOpen_ball
  exact (hg.differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_self (half_pos hR)))).differentiableWithinAt

/-- Composition `g ∘ Φ` is `DifferentiableOn ℂ` when each coordinate of `Φ` is
`DifferentiableOn ℂ`, `Φ` maps `Ω₁` into `Ω₂`, and `g` is `DifferentiableOn ℂ` on `Ω₂`. -/
theorem differentiableOn_comp_pi {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    {Φ : V → Fin n → ℂ} {g : (Fin n → ℂ) → E} {Ω₁ : Set V} {Ω₂ : Set (Fin n → ℂ)}
    (hΦ : ∀ j, DifferentiableOn ℂ (fun x ↦ Φ x j) Ω₁)
    (hmaps : Set.MapsTo Φ Ω₁ Ω₂) (hg : DifferentiableOn ℂ g Ω₂) :
    DifferentiableOn ℂ (g ∘ Φ) Ω₁ :=
  hg.comp (differentiableOn_pi.mpr hΦ) hmaps

end HolomorphicPreliminaries

/-! ### Bergman Representatives, Point-Evaluation Bounds & Completeness -/

section BergmanRepresentatives

/-- Unweighted Bergman space $L^2_a(U)$ on `U ⊆ Fin n → ℂ`, defined via
`Complex.bergmanSpace` on `EuclideanSpace ℂ (Fin n)` along `WithLp.ofLp`. -/
noncomputable abbrev polydiscBergmanSpace {n : ℕ} (U : Set (Fin n → ℂ)) : Type :=
  bergmanSpace (volume : Measure (EuclideanSpace ℂ (Fin n))) (WithLp.ofLp ⁻¹' U)

private noncomputable def toLpCLE (n : ℕ) : (Fin n → ℂ) ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)).symm

private noncomputable def ofLpCLE (n : ℕ) : EuclideanSpace ℂ (Fin n) ≃L[ℂ] (Fin n → ℂ) :=
  PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)

private lemma isOpen_preimage_ofLp {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U) :
    IsOpen (WithLp.ofLp ⁻¹' U : Set (EuclideanSpace ℂ (Fin n))) :=
  hU.preimage (ofLpCLE n).continuous

private lemma measurableEmbedding_ofLp (n : ℕ) :
    MeasurableEmbedding (WithLp.ofLp : EuclideanSpace ℂ (Fin n) → Fin n → ℂ) := by
  convert (MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm.measurableEmbedding
  rfl

private lemma measurableEmbedding_toLp (n : ℕ) :
    MeasurableEmbedding (WithLp.toLp 2 : (Fin n → ℂ) → EuclideanSpace ℂ (Fin n)) := by
  convert (MeasurableEquiv.toLp 2 (Fin n → ℂ)).measurableEmbedding
  rfl

private lemma volume_preserving_ofLp (n : ℕ) :
    MeasurePreserving (WithLp.ofLp : EuclideanSpace ℂ (Fin n) → Fin n → ℂ) volume volume := by
  convert PiLp.volume_preserving_symm_measurableEquiv_toLp (F := fun _ : Fin n ↦ ℂ); rfl

private lemma volume_preserving_toLp (n : ℕ) :
    MeasurePreserving (WithLp.toLp 2 : (Fin n → ℂ) → EuclideanSpace ℂ (Fin n)) volume volume := by
  convert (PiLp.volume_preserving_symm_measurableEquiv_toLp (F := fun _ : Fin n ↦ ℂ)).symm; rfl

private lemma measurePreserving_ofLp_restrict {n : ℕ} (U : Set (Fin n → ℂ)) :
    MeasurePreserving (WithLp.ofLp : EuclideanSpace ℂ (Fin n) → Fin n → ℂ)
      (volume.restrict (WithLp.ofLp ⁻¹' U)) (volume.restrict U) :=
  (volume_preserving_ofLp n).restrict_preimage_emb (measurableEmbedding_ofLp n) U

private lemma measurePreserving_toLp_restrict {n : ℕ} (U : Set (Fin n → ℂ)) :
    MeasurePreserving (WithLp.toLp 2 : (Fin n → ℂ) → EuclideanSpace ℂ (Fin n))
      (volume.restrict U) (volume.restrict (WithLp.ofLp ⁻¹' U)) :=
  (volume_preserving_toLp n).restrict_preimage_emb (measurableEmbedding_toLp n) (WithLp.ofLp ⁻¹' U)

private lemma differentiableOn_comp_ofLp {n : ℕ} {f : (Fin n → ℂ) → ℂ} {U : Set (Fin n → ℂ)}
    (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (f ∘ WithLp.ofLp : EuclideanSpace ℂ (Fin n) → ℂ) (WithLp.ofLp ⁻¹' U) :=
  hf.comp (ofLpCLE n).differentiable.differentiableOn fun _ hz ↦ hz

private lemma differentiableOn_comp_toLp {n : ℕ} {g : EuclideanSpace ℂ (Fin n) → ℂ}
    {U : Set (Fin n → ℂ)} (hg : DifferentiableOn ℂ g (WithLp.ofLp ⁻¹' U)) :
    DifferentiableOn ℂ (fun z : Fin n → ℂ ↦ g (WithLp.toLp 2 z)) U :=
  hg.comp (toLpCLE n).differentiable.differentiableOn fun _ hz ↦ hz

namespace PolydiscBergman

/-- Canonical holomorphic representative of a Bergman space element
`u : Complex.polydiscBergmanSpace U`. -/
@[expose] noncomputable def representative {n : ℕ} {U : Set (Fin n → ℂ)}
    (u : polydiscBergmanSpace U) : (Fin n → ℂ) → ℂ :=
  fun z ↦ BergmanSpace.representative u (WithLp.toLp 2 z)

/-- Definitional unfolding of `Complex.PolydiscBergman.representative`. -/
theorem representative_def {n : ℕ} {U : Set (Fin n → ℂ)} (u : polydiscBergmanSpace U) :
    representative u = fun z ↦ BergmanSpace.representative u (WithLp.toLp 2 z) := rfl

/-- The canonical representative of `u : Complex.polydiscBergmanSpace U` is holomorphic on `U`. -/
theorem differentiableOn_representative {n : ℕ} {U : Set (Fin n → ℂ)}
    (u : polydiscBergmanSpace U) : DifferentiableOn ℂ (representative u) U :=
  differentiableOn_comp_toLp (BergmanSpace.differentiableOn_representative u)

/-- The $L^2$ class `u` agrees almost everywhere on `WithLp.ofLp ⁻¹' U` with
`fun z ↦ representative u z.ofLp`. -/
theorem coeFn_ae_eq_representative {n : ℕ} {U : Set (Fin n → ℂ)}
    (u : polydiscBergmanSpace U) :
    (u.1 : EuclideanSpace ℂ (Fin n) → ℂ)
      =ᵐ[volume.restrict (WithLp.ofLp ⁻¹' U)]
      fun z : EuclideanSpace ℂ (Fin n) ↦ representative u z.ofLp := by
  simpa [representative] using BergmanSpace.coeFn_ae_eq_representative u

/-- Construct a Bergman space element from a holomorphic $L^2(U)$ function on `U ⊆ Fin n → ℂ`. -/
noncomputable def of {n : ℕ} {U : Set (Fin n → ℂ)}
    (f : (Fin n → ℂ) → ℂ) (hf : DifferentiableOn ℂ f U)
    (hm : MemLp f 2 (volume.restrict U)) : polydiscBergmanSpace U :=
  BergmanSpace.of (f ∘ WithLp.ofLp) (differentiableOn_comp_ofLp hf)
    (hm.comp_measurePreserving (measurePreserving_ofLp_restrict U))

/-- `PolydiscBergman.of f hf hm` equals `f ∘ WithLp.ofLp` almost everywhere. -/
theorem coeFn_of {n : ℕ} {U : Set (Fin n → ℂ)}
    (f : (Fin n → ℂ) → ℂ) (hf : DifferentiableOn ℂ f U)
    (hm : MemLp f 2 (volume.restrict U)) :
    ((of f hf hm).1 : EuclideanSpace ℂ (Fin n) → ℂ)
      =ᵐ[volume.restrict (WithLp.ofLp ⁻¹' U)] (f ∘ WithLp.ofLp) :=
  BergmanSpace.coeFn_of (f ∘ WithLp.ofLp) (differentiableOn_comp_ofLp hf)
    (hm.comp_measurePreserving (measurePreserving_ofLp_restrict U))

/-- The norm of `PolydiscBergman.of f hf hm` equals the $L^2(U)$ norm of `f`. -/
theorem norm_of {n : ℕ} {U : Set (Fin n → ℂ)}
    (f : (Fin n → ℂ) → ℂ) (hf : DifferentiableOn ℂ f U)
    (hm : MemLp f 2 (volume.restrict U)) :
    ‖of f hf hm‖ = (eLpNorm f 2 (volume.restrict U)).toReal := by
  dsimp only [of]
  rw [BergmanSpace.norm_of,
    eLpNorm_comp_measurePreserving hm.aestronglyMeasurable (measurePreserving_ofLp_restrict U)]

/-- Any holomorphic function representing `u` agrees with `representative u` on open `U`. -/
theorem eqOn_representative {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {u : polydiscBergmanSpace U} {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f U)
    (hu : (u.1 : EuclideanSpace ℂ (Fin n) → ℂ)
      =ᵐ[volume.restrict (WithLp.ofLp ⁻¹' U)] (f ∘ WithLp.ofLp)) :
    Set.EqOn (representative u) f U := fun z hz ↦
  BergmanSpace.eqOn_representative (isOpen_preimage_ofLp hU)
    (differentiableOn_comp_ofLp hf) hu (show WithLp.toLp 2 z ∈ WithLp.ofLp ⁻¹' U from hz)

/-- Bergman space elements on an open set `U` are determined by their representatives on `U`. -/
@[ext]
theorem ext {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {u v : polydiscBergmanSpace U}
    (h : ∀ z ∈ U, representative u z = representative v z) : u = v :=
  BergmanSpace.ext (isOpen_preimage_ofLp hU) fun z hz ↦ h z.ofLp hz

@[simp]
theorem representative_of {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (f : (Fin n → ℂ) → ℂ) (hf : DifferentiableOn ℂ f U)
    (hm : MemLp f 2 (volume.restrict U)) {z : Fin n → ℂ} (hz : z ∈ U) :
    representative (of f hf hm) z = f z :=
  BergmanSpace.representative_of (isOpen_preimage_ofLp hU) (f ∘ WithLp.ofLp)
    (differentiableOn_comp_ofLp hf) (hm.comp_measurePreserving (measurePreserving_ofLp_restrict U))
    (show WithLp.toLp 2 z ∈ WithLp.ofLp ⁻¹' U from hz)

@[simp]
theorem representative_zero {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {z : Fin n → ℂ} (hz : z ∈ U) :
    representative (0 : polydiscBergmanSpace U) z = 0 :=
  BergmanSpace.representative_zero (isOpen_preimage_ofLp hU)
    (show WithLp.toLp 2 z ∈ WithLp.ofLp ⁻¹' U from hz)

@[simp]
theorem representative_add {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (u v : polydiscBergmanSpace U) {z : Fin n → ℂ} (hz : z ∈ U) :
    representative (u + v) z = representative u z + representative v z :=
  BergmanSpace.representative_add (isOpen_preimage_ofLp hU) u v
    (show WithLp.toLp 2 z ∈ WithLp.ofLp ⁻¹' U from hz)

@[simp]
theorem representative_smul {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (c : ℂ) (u : polydiscBergmanSpace U) {z : Fin n → ℂ} (hz : z ∈ U) :
    representative (c • u) z = c * representative u z :=
  BergmanSpace.representative_smul (isOpen_preimage_ofLp hU) c u
    (show WithLp.toLp 2 z ∈ WithLp.ofLp ⁻¹' U from hz)

@[simp]
theorem representative_neg {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (u : polydiscBergmanSpace U) {z : Fin n → ℂ} (hz : z ∈ U) :
    representative (-u) z = -representative u z :=
  BergmanSpace.representative_neg (isOpen_preimage_ofLp hU) u
    (show WithLp.toLp 2 z ∈ WithLp.ofLp ⁻¹' U from hz)

@[simp]
theorem representative_sub {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (u v : polydiscBergmanSpace U) {z : Fin n → ℂ} (hz : z ∈ U) :
    representative (u - v) z = representative u z - representative v z :=
  BergmanSpace.representative_sub (isOpen_preimage_ofLp hU) u v
    (show WithLp.toLp 2 z ∈ WithLp.ofLp ⁻¹' U from hz)

/-- Uniform $L^\infty$ bound implies an $L^2(U)$ norm bound `‖u‖ ≤ √(volume.real U) * M`. -/
theorem norm_le_of_bound {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (u : polydiscBergmanSpace U) {M : ℝ} (hM : 0 ≤ M) (hvol : volume U ≠ ∞)
    (hbound : ∀ z ∈ U, ‖representative u z‖ ≤ M) :
    ‖u‖ ≤ Real.sqrt (volume.real U) * M := by
  have hvol_e : volume (WithLp.ofLp ⁻¹' U : Set (EuclideanSpace ℂ (Fin n))) = volume U :=
    (volume_preserving_ofLp n).measure_preimage_emb (measurableEmbedding_ofLp n) U
  have hpt : ∀ᵐ z ∂volume.restrict (WithLp.ofLp ⁻¹' U : Set (EuclideanSpace ℂ (Fin n))),
      ‖(u.1 : EuclideanSpace ℂ (Fin n) → ℂ) z‖ ≤ M := by
    filter_upwards [coeFn_ae_eq_representative u,
      ae_restrict_mem (isOpen_preimage_ofLp hU).measurableSet] with z hr hz
    exact hr ▸ hbound z.ofLp hz
  have hpow : (volume (WithLp.ofLp ⁻¹' U : Set (EuclideanSpace ℂ (Fin n)))) ^ (2⁻¹ : ℝ) =
      ENNReal.ofReal (Real.sqrt (volume.real U)) := by
    rw [hvol_e, Real.sqrt_eq_rpow, Measure.real_def,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_toReal hvol, one_div]
  have heLp := (eLpNorm_le_of_ae_bound (p := 2)
    (μ := volume.restrict (WithLp.ofLp ⁻¹' U)) (Lp.aestronglyMeasurable u.1) hpt).trans_eq
    (by rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat, hpow,
      ← ENNReal.ofReal_mul (by positivity)])
  change ‖u.1‖ ≤ _
  rw [Lp.norm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- If `g : (Fin n → ℂ) → ℂ` is continuous on open `U` and bounded pointwise on `U` by
`C * ‖representative u z‖`, then `g` belongs to `L^2(U)`. -/
theorem memLp_of_le_mul_representative {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (u : polydiscBergmanSpace U) {g : (Fin n → ℂ) → ℂ} (hg : ContinuousOn g U)
    {C : ℝ} (hbound : ∀ z ∈ U, ‖g z‖ ≤ C * ‖representative u z‖) :
    MemLp g 2 (volume.restrict U) := by
  have hm_u : MemLp (fun z : Fin n → ℂ ↦ representative u z) 2 (volume.restrict U) :=
    ((Lp.memLp u.1).ae_eq (coeFn_ae_eq_representative u)).comp_measurePreserving
      (measurePreserving_toLp_restrict U)
  exact hm_u.of_le_mul (hg.aestronglyMeasurable hU.measurableSet)
    (ae_restrict_of_forall_mem hU.measurableSet hbound)

/-- If `‖representative g z‖ ≤ C * ‖representative f z‖` on open `U` (`0 ≤ C`), then
`‖g‖ ≤ C * ‖f‖`. -/
theorem norm_le_mul_of_representative_le {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    {g f : polydiscBergmanSpace U} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ z ∈ U, ‖representative g z‖ ≤ C * ‖representative f z‖) :
    ‖g‖ ≤ C * ‖f‖ := by
  change ‖g.1‖ ≤ C * ‖f.1‖
  rw [Lp.norm_def, Lp.norm_def]
  have hae : ∀ᵐ z ∂volume.restrict (WithLp.ofLp ⁻¹' U : Set (EuclideanSpace ℂ (Fin n))),
      ‖(g.1 : EuclideanSpace ℂ (Fin n) → ℂ) z‖ ≤
        C * ‖(f.1 : EuclideanSpace ℂ (Fin n) → ℂ) z‖ := by
    filter_upwards [coeFn_ae_eq_representative g, coeFn_ae_eq_representative f,
      ae_restrict_mem (isOpen_preimage_ofLp hU).measurableSet] with z hgz hfz hz
    rw [hgz, hfz]; exact hbound z.ofLp hz
  have heLp := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable g.1) hae 2
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f.1))
    heLp).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC])

end PolydiscBergman

private lemma polarCoord_symm_eq_circleMap (r θ : ℝ) :
    Complex.polarCoord.symm (r, θ) = circleMap 0 r θ := by
  rw [Complex.polarCoord_symm_apply, circleMap_zero, Complex.exp_mul_I]
  norm_cast

private lemma circleIntegral_eq_two_pi_mul_of_differentiableOn {g : ℂ → ℂ} {r ρ : ℝ}
    (hr : 0 < r) (hrρ : r < ρ) (hg : DifferentiableOn ℂ g (Metric.closedBall 0 ρ)) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi, g (Complex.polarCoord.symm (r, θ)) =
      (2 * Real.pi : ℂ) * g 0 := by
  have hcauchy : (∮ z in C(0, r), (z - 0)⁻¹ • g z) = (2 * Real.pi * Complex.I : ℂ) • g 0 :=
    (hg.mono (closedBall_subset_closedBall hrρ.le)).circleIntegral_sub_inv_smul
      (mem_ball_self hr)
  have hcirc : (∮ z in C(0, r), (z - 0)⁻¹ • g z) =
      Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 r θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only
    rw [deriv_circleMap, sub_zero, smul_eq_mul, smul_eq_mul]
    have hne : circleMap 0 r θ ≠ 0 := by simp [circleMap_zero, hr.ne']
    field_simp [hne]
  rw [hcirc, smul_eq_mul] at hcauchy
  have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 r θ) = (2 * Real.pi : ℂ) * g 0 :=
    mul_left_cancel₀ Complex.I_ne_zero (by linear_combination hcauchy)
  have hper : Function.Periodic (fun θ : ℝ ↦ g (circleMap 0 r θ)) (2 * Real.pi) := fun θ ↦ by
    dsimp only
    rw [periodic_circleMap]
  have hint_pi : ∫ θ in (-Real.pi)..Real.pi, g (circleMap 0 r θ) = (2 * Real.pi : ℂ) * g 0 := by
    have hper_eq := hper.intervalIntegral_add_eq (-Real.pi) 0
    rw [show (-Real.pi : ℝ) + 2 * Real.pi = Real.pi by ring, zero_add] at hper_eq
    rw [hper_eq, hint0]
  rw [← hint_pi, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
  rw [polarCoord_symm_eq_circleMap]

/-- One-dimensional solid-disc mean-value formula for holomorphic functions:
`∫ z in Metric.ball c ρ, h z = (Real.pi * ρ ^ 2) • h c` for `0 ≤ ρ` and
`Metric.closedBall c ρ ⊆ U`. -/
theorem integral_disc_eq_of_differentiableOn {h : ℂ → ℂ} {U : Set ℂ} {c : ℂ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hsub : Metric.closedBall c ρ ⊆ U) (hh : DifferentiableOn ℂ h U) :
    ∫ z in Metric.ball c ρ, h z = (Real.pi * ρ ^ 2) • h c := by
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · simp
  let g : ℂ → ℂ := fun z ↦ h (c + z)
  have hg : DifferentiableOn ℂ g (Metric.closedBall 0 ρ) := by
    refine (hh.mono hsub).comp (differentiable_const c |>.add differentiable_id).differentiableOn
      fun z hz ↦ ?_
    simpa [g, dist_eq_norm] using hz
  have htrans : ∫ z in Metric.ball c ρ, h z = ∫ z in Metric.ball 0 ρ, g z := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
      ← integral_add_right_eq_self (fun z ↦ (Metric.ball c ρ).indicator h z) c]
    congr 1; ext z
    by_cases hz : z + c ∈ Metric.ball c ρ
    · have hz0 : z ∈ Metric.ball 0 ρ := by simpa [dist_eq_norm] using hz
      rw [indicator_of_mem hz, indicator_of_mem hz0, add_comm]
    · have hz0 : z ∉ Metric.ball 0 ρ := by simpa [dist_eq_norm] using hz
      rw [indicator_of_notMem hz, indicator_of_notMem hz0]
  rw [htrans, ← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm]
  change ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      p.1 • (Metric.ball (0 : ℂ) ρ).indicator g (Complex.polarCoord.symm p) =
    (Real.pi * ρ ^ 2) • h c
  have hind : EqOn
      (fun p : ℝ × ℝ ↦ p.1 • (Metric.ball (0 : ℂ) ρ).indicator g (Complex.polarCoord.symm p))
      ((Set.Ioo (0 : ℝ) ρ ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
        (fun p : ℝ × ℝ ↦ p.1 • g (Complex.polarCoord.symm p)))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    rintro ⟨r, θ⟩ ⟨hr0, hθ⟩
    dsimp only
    have hnorm := Complex.norm_polarCoord_symm (r, θ)
    have hr_abs : |r| = r := abs_of_pos (mem_Ioi.mp hr0)
    by_cases hrr : r < ρ
    · have hmem1 : Complex.polarCoord.symm (r, θ) ∈ Metric.ball (0 : ℂ) ρ := by
        rw [mem_ball_zero_iff, hnorm, hr_abs]; exact hrr
      have hmem2 : (r, θ) ∈ Set.Ioo (0 : ℝ) ρ ×ˢ Set.Ioo (-Real.pi) Real.pi :=
        ⟨⟨mem_Ioi.mp hr0, hrr⟩, hθ⟩
      rw [indicator_of_mem hmem1, indicator_of_mem hmem2]
    · have hmem1 : Complex.polarCoord.symm (r, θ) ∉ Metric.ball (0 : ℂ) ρ := by
        rw [mem_ball_zero_iff, hnorm, hr_abs]; exact hrr
      have hmem2 : (r, θ) ∉ Set.Ioo (0 : ℝ) ρ ×ˢ Set.Ioo (-Real.pi) Real.pi :=
        fun h ↦ hrr h.1.2
      rw [indicator_of_notMem hmem1, indicator_of_notMem hmem2, smul_zero]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hind,
    setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    inter_eq_right.mpr (Set.prod_mono Ioo_subset_Ioi_self Subset.rfl)]
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • g (Complex.polarCoord.symm p))
      (Set.Ioo (0 : ℝ) ρ ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    have hpolar_cont : Continuous (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
      have heq : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
          fun p ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) :=
        funext fun p ↦ by rw [polarCoord_symm_eq_circleMap, circleMap_zero]
      rw [heq]; fun_prop
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 • g (Complex.polarCoord.symm p))
        (Set.Icc (0 : ℝ) ρ ×ˢ Set.Icc (-Real.pi) Real.pi) := by
      refine continuous_fst.continuousOn.smul
        (hg.continuousOn.comp hpolar_cont.continuousOn fun p hp ↦ ?_)
      rw [mem_closedBall_zero_iff, Complex.norm_polarCoord_symm, abs_of_nonneg hp.1.1]
      exact hp.1.2
    exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint]
  have hinner : EqOn
      (fun r : ℝ ↦ ∫ θ in Set.Ioo (-Real.pi) Real.pi, r • g (Complex.polarCoord.symm (r, θ)))
      (fun r : ℝ ↦ ((2 * Real.pi * g 0 : ℂ) * (r : ℂ))) (Set.Ioo (0 : ℝ) ρ) := fun r hr ↦ by
    dsimp only; rw [integral_smul, circleIntegral_eq_two_pi_mul_of_differentiableOn hr.1 hr.2 hg,
      Complex.real_smul]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_const_mul]
  change (2 * Real.pi * g 0) * ∫ r in Set.Ioo (0 : ℝ) ρ, (RCLike.ofReal r : ℂ) =
    (Real.pi * ρ ^ 2) • h c
  rw [integral_ofReal, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hρ_pos.le, integral_id]
  change (2 * Real.pi * g 0) * (((ρ ^ 2 - 0 ^ 2) / 2 : ℝ) : ℂ) = (Real.pi * ρ ^ 2) • h c
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  dsimp only [g]; rw [add_zero]; ring

private lemma mem_ball_cons_iff {n : ℕ} {ζ : Fin (n + 1) → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (z₀ : ℂ) (z' : Fin n → ℂ) :
    Fin.cons z₀ z' ∈ Metric.ball ζ ρ ↔
      z₀ ∈ Metric.ball (ζ 0) ρ ∧ z' ∈ Metric.ball (Fin.tail ζ) ρ := by
  rw [ball_pi ζ hρ, ball_pi (Fin.tail ζ) hρ, mem_univ_pi, mem_univ_pi, Fin.forall_fin_succ]
  simp [Fin.tail]

private lemma mem_closedBall_cons_iff {n : ℕ} {ζ : Fin (n + 1) → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (z₀ : ℂ) (z' : Fin n → ℂ) :
    Fin.cons z₀ z' ∈ Metric.closedBall ζ ρ ↔
      z₀ ∈ Metric.closedBall (ζ 0) ρ ∧ z' ∈ Metric.closedBall (Fin.tail ζ) ρ := by
  rw [closedBall_pi ζ hρ, closedBall_pi (Fin.tail ζ) hρ, mem_univ_pi, mem_univ_pi,
    Fin.forall_fin_succ]
  simp [Fin.tail]

private lemma differentiable_finCons_right {n : ℕ} (z₀ : ℂ) :
    Differentiable ℂ (fun z' : Fin n → ℂ ↦ (Fin.cons z₀ z' : Fin (n + 1) → ℂ)) := by
  rw [differentiable_pi]; intro i
  exact Fin.cases (by simp [differentiable_const]) (fun j ↦ by simpa using differentiable_apply j) i

private lemma differentiable_finCons_left {n : ℕ} (z' : Fin n → ℂ) :
    Differentiable ℂ (fun z₀ : ℂ ↦ (Fin.cons z₀ z' : Fin (n + 1) → ℂ)) := by
  rw [differentiable_pi]; intro i
  exact Fin.cases (by simp) (fun j ↦ by simp [differentiable_const]) i

/-- Higher-dimensional polydisc mean-value formula for holomorphic functions:
`∫ z in Metric.ball ζ ρ, f z = (Real.pi * ρ ^ 2) ^ n • f ζ` for `0 < ρ` and
`Metric.closedBall ζ ρ ⊆ U`. -/
theorem integral_polydisc_eq_of_differentiableOn {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {U : Set (Fin n → ℂ)} {ζ : Fin n → ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hsub : Metric.closedBall ζ ρ ⊆ U) (hf : DifferentiableOn ℂ f U) :
    ∫ z in Metric.ball ζ ρ, f z = (Real.pi * ρ ^ 2) ^ n • f ζ := by
  induction n with
  | zero =>
    have hball : Metric.ball ζ ρ = Set.univ := by
      ext z; simp [mem_ball, Subsingleton.elim z ζ, hρ]
    have hvol : (volume : Measure (Fin 0 → ℂ)) = Measure.dirac ζ := by
      rw [MeasureTheory.volume_pi]; exact MeasureTheory.Measure.volume_pi_eq_dirac ζ
    rw [hball, setIntegral_univ, hvol, integral_dirac, pow_zero, one_smul]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0
    have hemp : MeasurePreserving e.symm (volume.prod volume) volume :=
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0).symm
    have hpre : e.symm ⁻¹' Metric.ball ζ ρ =
        Metric.ball (ζ 0) ρ ×ˢ Metric.ball (Fin.tail ζ) ρ := by
      ext ⟨z₀, z'⟩; rw [mem_preimage]; dsimp [e]
      rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]; exact mem_ball_cons_iff hρ z₀ z'
    rw [← hemp.setIntegral_preimage_emb e.symm.measurableEmbedding, hpre]
    have heq : EqOn (fun p : ℂ × (Fin n → ℂ) ↦ f (e.symm p))
        (fun p : ℂ × (Fin n → ℂ) ↦ f (Fin.cons p.1 p.2))
        (Metric.ball (ζ 0) ρ ×ˢ Metric.ball (Fin.tail ζ) ρ) := fun ⟨z₀, z'⟩ _ ↦ by
      dsimp [e]; rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
    rw [setIntegral_congr_fun (measurableSet_ball.prod measurableSet_ball) heq]
    have hint : IntegrableOn (fun p : ℂ × (Fin n → ℂ) ↦ f (Fin.cons p.1 p.2))
        (Metric.ball (ζ 0) ρ ×ˢ Metric.ball (Fin.tail ζ) ρ) := by
      have hcont : ContinuousOn (fun p : ℂ × (Fin n → ℂ) ↦ f (Fin.cons p.1 p.2))
          (Metric.closedBall (ζ 0) ρ ×ˢ Metric.closedBall (Fin.tail ζ) ρ) :=
        (hf.continuousOn.mono hsub).comp (Continuous.continuousOn (continuous_pi (Fin.cases
          continuous_fst fun j ↦ (continuous_apply j).comp continuous_snd)))
          fun ⟨z₀, z'⟩ ⟨hz₀, hz'⟩ ↦ (mem_closedBall_cons_iff hρ.le z₀ z').mpr ⟨hz₀, hz'⟩
      exact (hcont.integrableOn_compact
        ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).mono_set
        (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)
    rw [MeasureTheory.setIntegral_prod _ hint]
    have hinner : EqOn (fun z₀ : ℂ ↦ ∫ z' in Metric.ball (Fin.tail ζ) ρ, f (Fin.cons z₀ z'))
        (fun z₀ : ℂ ↦ (Real.pi * ρ ^ 2) ^ n • f (Fin.cons z₀ (Fin.tail ζ)))
        (Metric.ball (ζ 0) ρ) := fun z₀ hz₀ ↦ ih (U := Metric.closedBall (Fin.tail ζ) ρ)
      Subset.rfl ((hf.mono hsub).comp (differentiable_finCons_right z₀).differentiableOn
        fun z' hz' ↦ (mem_closedBall_cons_iff hρ.le z₀ z').mpr ⟨ball_subset_closedBall hz₀, hz'⟩)
    rw [setIntegral_congr_fun measurableSet_ball hinner, integral_smul]
    have houter : ∫ z₀ in Metric.ball (ζ 0) ρ, f (Fin.cons z₀ (Fin.tail ζ)) =
        (Real.pi * ρ ^ 2) • f ζ := by
      simpa only [Function.comp_apply, Fin.cons_self_tail] using
        integral_disc_eq_of_differentiableOn (U := Metric.closedBall (ζ 0) ρ) hρ.le Subset.rfl
          ((hf.mono hsub).comp (differentiable_finCons_left (Fin.tail ζ)).differentiableOn
            fun z₀ hz₀ ↦ (mem_closedBall_cons_iff hρ.le z₀ (Fin.tail ζ)).mpr
              ⟨hz₀, mem_closedBall_self hρ.le⟩)
    rw [houter, smul_smul, ← pow_succ]

private lemma volume_polydisc_eq {n : ℕ} (ζ : Fin n → ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    volume (Metric.ball ζ ρ) = ENNReal.ofReal ((Real.pi * ρ ^ 2) ^ n) := by
  rw [MeasureTheory.volume_pi_ball ζ hρ]
  have hpi : (NNReal.pi : ENNReal) = ENNReal.ofReal Real.pi := by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl
  have h1 (j : Fin n) : volume (Metric.ball (ζ j) ρ) = ENNReal.ofReal (Real.pi * ρ ^ 2) := by
    rw [Complex.volume_ball (ζ j) ρ, hpi, ← ENNReal.ofReal_pow hρ.le,
      ← ENNReal.ofReal_mul (sq_nonneg ρ), mul_comm]
  simp_rw [h1]
  rw [Finset.prod_const, Finset.card_fin, ← ENNReal.ofReal_pow (by positivity)]

/-- Pointwise evaluation estimate on `Complex.polydiscBergmanSpace`: if `0 < ρ`,
`Metric.closedBall ζ ρ ⊆ U`, `DifferentiableOn ℂ f U`, and `u.1 =ᵐ[...] (f ∘ WithLp.ofLp)`, then
`‖f ζ‖ ≤ (Real.pi * ρ ^ 2) ^ (-(n : ℝ) / 2) * ‖u‖`. -/
theorem norm_eval_le_of_closedBall_subset_bergmanSpace {n : ℕ} {U : Set (Fin n → ℂ)}
    {u : polydiscBergmanSpace U} {f : (Fin n → ℂ) → ℂ} {ζ : Fin n → ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hsub : Metric.closedBall ζ ρ ⊆ U)
    (hf : DifferentiableOn ℂ f U)
    (hu : (u.1 : EuclideanSpace ℂ (Fin n) → ℂ)
      =ᵐ[volume.restrict (WithLp.ofLp ⁻¹' U)] (f ∘ WithLp.ofLp)) :
    ‖f ζ‖ ≤ (Real.pi * ρ ^ 2) ^ (-(n : ℝ) / 2) * ‖u‖ := by
  let c : ℝ := Real.pi * ρ ^ 2
  have hc_pos : 0 < c := by positivity
  have hcn_pos : 0 < c ^ n := pow_pos hc_pos n
  have hmean := integral_polydisc_eq_of_differentiableOn hρ hsub hf
  have hnorm_mean : ‖f ζ‖ ≤ (c ^ n)⁻¹ * ∫ z in Metric.ball ζ ρ, ‖f z‖ := by
    calc ‖f ζ‖ = (c ^ n)⁻¹ * ‖c ^ n • f ζ‖ := by
          rw [norm_smul, Real.norm_of_nonneg hcn_pos.le, ← mul_assoc,
            inv_mul_cancel₀ hcn_pos.ne', one_mul]
      _ = (c ^ n)⁻¹ * ‖∫ z in Metric.ball ζ ρ, f z‖ := by rw [hmean]
      _ ≤ (c ^ n)⁻¹ * ∫ z in Metric.ball ζ ρ, ‖f z‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hcn_pos.le)
  have hle : volume.restrict (WithLp.ofLp ⁻¹' Metric.ball ζ ρ : Set (EuclideanSpace ℂ (Fin n))) ≤
      volume.restrict (WithLp.ofLp ⁻¹' U) :=
    Measure.restrict_mono_set volume (Set.preimage_mono (ball_subset_closedBall.trans hsub))
  have hae : (u.1 : EuclideanSpace ℂ (Fin n) → ℂ)
      =ᵐ[volume.restrict (WithLp.ofLp ⁻¹' Metric.ball ζ ρ : Set (EuclideanSpace ℂ (Fin n)))]
      (f ∘ (WithLp.ofLp : EuclideanSpace ℂ (Fin n) → Fin n → ℂ)) :=
    hu.filter_mono (ae_mono hle)
  have hfm : AEStronglyMeasurable f (volume.restrict (Metric.ball ζ ρ)) :=
    (hf.mono (ball_subset_closedBall.trans hsub)).continuousOn.aestronglyMeasurable
      measurableSet_ball
  have htwo_eu : eLpNorm (f ∘ (WithLp.ofLp : EuclideanSpace ℂ (Fin n) → Fin n → ℂ)) 2
        (volume.restrict (WithLp.ofLp ⁻¹' Metric.ball ζ ρ : Set (EuclideanSpace ℂ (Fin n)))) ≤
      eLpNorm u.1 2 (volume.restrict (WithLp.ofLp ⁻¹' U)) := by
    rw [← eLpNorm_congr_ae hae]; exact eLpNorm_mono_measure _ hle
  have htwo : eLpNorm f 2 (volume.restrict (Metric.ball ζ ρ)) ≤
      eLpNorm u.1 2 (volume.restrict (WithLp.ofLp ⁻¹' U)) := by
    rwa [← eLpNorm_comp_measurePreserving hfm (measurePreserving_ofLp_restrict (Metric.ball ζ ρ))]
  have hholder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two hfm
  have hpow : ((volume.restrict (Metric.ball ζ ρ)) univ) ^
      (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) =
      ENNReal.ofReal ((c ^ n) ^ (1 / 2 : ℝ)) := by
    rw [Measure.restrict_apply_univ, volume_polydisc_eq ζ hρ]; norm_num
    rw [ENNReal.ofReal_rpow_of_nonneg hcn_pos.le (by positivity)]
  rw [hpow] at hholder
  have hfin : eLpNorm u.1 2 (volume.restrict (WithLp.ofLp ⁻¹' U)) *
      ENNReal.ofReal ((c ^ n) ^ (1 / 2 : ℝ)) ≠ ∞ :=
    ENNReal.mul_ne_top (Lp.eLpNorm_ne_top u.1) ENNReal.ofReal_ne_top
  have hone : ∫ z in Metric.ball ζ ρ, ‖f z‖ ≤ ‖u‖ * (c ^ n) ^ (1 / 2 : ℝ) := by
    rw [integral_norm_eq_lintegral_eNorm hfm, ← eLpNorm_one_eq_lintegral_eNorm hfm]
    refine (ENNReal.toReal_mono hfin (hholder.trans
      (mul_le_mul htwo le_rfl (by positivity) (by positivity)))).trans_eq ?_
    rw [ENNReal.toReal_mul, ← Lp.norm_def, ENNReal.toReal_ofReal (by positivity)]; rfl
  have hconst : (c ^ n)⁻¹ * (c ^ n) ^ (1 / 2 : ℝ) = c ^ (-(n : ℝ) / 2) := by
    rw [← Real.rpow_natCast c n, ← Real.rpow_neg hc_pos.le, ← Real.rpow_mul hc_pos.le,
      ← Real.rpow_add hc_pos]; congr 1; ring
  calc ‖f ζ‖ ≤ (c ^ n)⁻¹ * ∫ z in Metric.ball ζ ρ, ‖f z‖ := hnorm_mean
    _ ≤ (c ^ n)⁻¹ * (‖u‖ * (c ^ n) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hone (inv_nonneg.mpr hcn_pos.le)
    _ = ((c ^ n)⁻¹ * (c ^ n) ^ (1 / 2 : ℝ)) * ‖u‖ := by ring
    _ = c ^ (-(n : ℝ) / 2) * ‖u‖ := by rw [hconst]

/-- Uniform point-evaluation bound on compact subsets `K ⊆ U` of an open set `U ⊆ Fin n → ℂ`
for elements of `Complex.polydiscBergmanSpace U`. -/
theorem exists_norm_eval_le_of_isCompact_bergmanSpace {n : ℕ} {U K : Set (Fin n → ℂ)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : polydiscBergmanSpace U, ∀ ζ ∈ K, ‖PolydiscBergman.representative u ζ‖ ≤ C * ‖u‖ := by
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  exact ⟨(Real.pi * r ^ 2) ^ (-(n : ℝ) / 2), Real.rpow_nonneg (by positivity) _,
    fun u ζ hζ ↦ norm_eval_le_of_closedBall_subset_bergmanSpace hr
      ((closedBall_subset_cthickening hζ r).trans hrU)
      (PolydiscBergman.differentiableOn_representative u)
      (PolydiscBergman.coeFn_ae_eq_representative u)⟩

/-- For any open set `U ⊆ Fin n → ℂ`, `Complex.polydiscBergmanSpace U` is closed in
`Lp ℂ 2 (volume.restrict (WithLp.ofLp ⁻¹' U))`. -/
theorem isClosed_bergmanSpace {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U) :
    IsClosed (SetLike.coe (bergmanSpace (volume : Measure (EuclideanSpace ℂ (Fin n)))
      (WithLp.ofLp ⁻¹' U))) :=
  BergmanSpace.isClosed (isOpen_preimage_ofLp hU)

/-- For any open set `U ⊆ Fin n → ℂ`, `Complex.polydiscBergmanSpace U` is a complete Hilbert
space. -/
theorem completeSpace_bergmanSpace {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U) :
    CompleteSpace (polydiscBergmanSpace U) :=
  BergmanSpace.completeSpace (isOpen_preimage_ofLp hU)

end BergmanRepresentatives

/-! ### Monomial Orthogonality and Parseval Formula on Polydiscs -/

section MonomialOrthogonality

private lemma integral_cexp_int_mul_Ioo_neg_pi_pi (k : ℤ) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi, Complex.exp ((k : ℂ) * θ * Complex.I) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, setIntegral_const,
      Complex.real_smul, mul_one]
    rw [Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    push_cast
    ring
  · have hne : (k : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have hderiv : ∀ θ ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ ↦ Complex.exp ((k : ℂ) * t * Complex.I) / ((k : ℂ) * Complex.I))
          (Complex.exp ((k : ℂ) * θ * Complex.I)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ ↦ (k : ℂ) * t * Complex.I) ((k : ℂ) * Complex.I) θ := by
        simpa using ((hasDerivAt_id θ).ofReal_comp.const_mul (k : ℂ)).mul_const Complex.I
      have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp ((k : ℂ) * t * Complex.I))
          (Complex.exp ((k : ℂ) * θ * Complex.I) * ((k : ℂ) * Complex.I)) θ :=
        (Complex.hasDerivAt_exp _).comp θ h1
      have h2' := h2.div_const ((k : ℂ) * Complex.I)
      rwa [mul_div_cancel_right₀ _ hne] at h2'
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo] at hint
    rw [hint]
    have hexp_eq : Complex.exp ((k : ℂ) * Real.pi * Complex.I) =
        Complex.exp ((k : ℂ) * (-Real.pi : ℝ) * Complex.I) := by
      have hper : (k : ℂ) * Real.pi * Complex.I =
          (k : ℂ) * (-Real.pi : ℝ) * Complex.I + k * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hper, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp_eq, sub_self]

/-- One-dimensional $L^2$-orthogonality of monomials $z^a$ and $z^b$ on `Metric.ball (0 : ℂ) r`
for `0 < r`. -/
theorem integral_disc_zpow_mul_conj (a b : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ z in Metric.ball (0 : ℂ) r, z ^ a * starRingEnd ℂ (z ^ b) =
      if a = b then ((Real.pi * r ^ (2 * a + 2) / (a + 1) : ℝ) : ℂ) else 0 := by
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm]
  change ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      p.1 • (Metric.ball (0 : ℂ) r).indicator
        (fun z : ℂ ↦ z ^ a * starRingEnd ℂ (z ^ b)) (Complex.polarCoord.symm p) =
    if a = b then ((Real.pi * r ^ (2 * a + 2) / (a + 1) : ℝ) : ℂ) else 0
  have hind : EqOn
      (fun p : ℝ × ℝ ↦ p.1 • (Metric.ball (0 : ℂ) r).indicator
        (fun z : ℂ ↦ z ^ a * starRingEnd ℂ (z ^ b)) (Complex.polarCoord.symm p))
      ((Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
        (fun p : ℝ × ℝ ↦
          ((p.1 ^ (a + b + 1) : ℝ) : ℂ) *
            Complex.exp ((((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * p.2 * Complex.I)))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
    rintro ⟨ρ, θ⟩ ⟨hρ0, hθ⟩
    dsimp only
    have hnorm := Complex.norm_polarCoord_symm (ρ, θ)
    have hρ_abs : |ρ| = ρ := abs_of_pos (mem_Ioi.mp hρ0)
    by_cases hρr : ρ < r
    · have hmem1 : Complex.polarCoord.symm (ρ, θ) ∈ Metric.ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff, hnorm, hρ_abs]; exact hρr
      have hmem2 : (ρ, θ) ∈ Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi :=
        ⟨⟨mem_Ioi.mp hρ0, hρr⟩, hθ⟩
      rw [indicator_of_mem hmem1, indicator_of_mem hmem2, polarCoord_symm_eq_circleMap,
        circleMap_zero, mul_pow, mul_pow, map_mul, map_pow, Complex.conj_ofReal,
        ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_conj, map_mul, map_mul,
        Complex.conj_natCast, Complex.conj_ofReal, Complex.conj_I, Complex.real_smul]
      have hexp_mul :
          Complex.exp ((a : ℂ) * θ * Complex.I) *
              Complex.exp ((b : ℂ) * θ * -Complex.I) =
            Complex.exp ((((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * θ * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      have hrpow : (ρ : ℂ) * ((ρ : ℂ) ^ a * (ρ : ℂ) ^ b) =
          ((ρ ^ (a + b + 1) : ℝ) : ℂ) := by
        push_cast
        ring
      calc
        (ρ : ℂ) * ((ρ : ℂ) ^ a * Complex.exp ((a : ℂ) * (θ * Complex.I)) *
            ((ρ : ℂ) ^ b * Complex.exp ((b : ℂ) * (θ * -Complex.I))))
            = ((ρ : ℂ) * ((ρ : ℂ) ^ a * (ρ : ℂ) ^ b)) *
              (Complex.exp ((a : ℂ) * θ * Complex.I) *
                Complex.exp ((b : ℂ) * θ * -Complex.I)) := by
              simp only [mul_assoc]
              ring
        _ = ((ρ ^ (a + b + 1) : ℝ) : ℂ) *
              Complex.exp ((((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * θ * Complex.I) := by
            rw [hrpow, hexp_mul]
    · have hmem1 : Complex.polarCoord.symm (ρ, θ) ∉ Metric.ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff, hnorm, hρ_abs]; exact hρr
      have hmem2 : (ρ, θ) ∉ Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi :=
        fun h ↦ hρr h.1.2
      rw [indicator_of_notMem hmem1, indicator_of_notMem hmem2, smul_zero]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hind,
    setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    inter_eq_right.mpr (Set.prod_mono Ioo_subset_Ioi_self Subset.rfl)]
  have hint : IntegrableOn
      (fun p : ℝ × ℝ ↦ ((p.1 ^ (a + b + 1) : ℝ) : ℂ) *
        Complex.exp ((((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * p.2 * Complex.I))
      (Set.Ioo (0 : ℝ) r ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc) |>.mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint]
  simp_rw [integral_const_mul, integral_cexp_int_mul_Ioo_neg_pi_pi ((a : ℤ) - (b : ℤ)),
    integral_mul_const]
  have hint_real : ∫ ρ in Set.Ioo (0 : ℝ) r, ((ρ ^ (a + b + 1) : ℝ) : ℂ) =
      ((∫ ρ in Set.Ioo (0 : ℝ) r, ρ ^ (a + b + 1) : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ)
  change ((∫ ρ in Set.Ioo (0 : ℝ) r, ((ρ ^ (a + b + 1) : ℝ) : ℂ)) *
      if (a : ℤ) - (b : ℤ) = 0 then (2 * Real.pi : ℂ) else 0) = _
  rw [hint_real]
  have hab_iff : (a : ℤ) - (b : ℤ) = 0 ↔ a = b := by omega
  by_cases hab : a = b
  · subst hab
    simp only [sub_self, ↓reduceIte]
    have hrad : ∫ ρ in Set.Ioo (0 : ℝ) r, ρ ^ (a + a + 1) = r ^ (2 * a + 2) / (2 * (a + 1)) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hr.le, integral_pow]
      have hne : a + a + 1 + 1 ≠ 0 := by omega
      rw [zero_pow hne, sub_zero]
      congr 1
      · congr 1; omega
      · push_cast; ring
    rw [hrad]
    push_cast
    field_simp
  · have hne : (a : ℤ) - (b : ℤ) ≠ 0 := fun h ↦ hab (hab_iff.mp h)
    simp [hab, hne]

/-- Multivariate $L^2$-orthogonality of monomials on `Metric.ball (0 : Fin n → ℂ) r`
for `0 < r`. -/
theorem integral_polydisc_monomial_mul_conj {n : ℕ} (α β : Fin n → ℕ) {r : ℝ}
    (hr : 0 < r) :
    ∫ u in Metric.ball (0 : Fin n → ℂ) r,
        (∏ j, u j ^ α j) * starRingEnd ℂ (∏ j, u j ^ β j) =
      if α = β then
        ((∏ j : Fin n, Real.pi * r ^ (2 * α j + 2) / (α j + 1) : ℝ) : ℂ)
      else 0 := by
  rw [← integral_indicator measurableSet_ball, ball_pi 0 hr]
  simp only [Pi.zero_apply]
  have hind : (fun u : Fin n → ℂ ↦
      (Set.univ.pi fun _ : Fin n ↦ Metric.ball (0 : ℂ) r).indicator
        (fun u : Fin n → ℂ ↦ (∏ j, u j ^ α j) * starRingEnd ℂ (∏ j, u j ^ β j)) u) =
      fun u : Fin n → ℂ ↦ ∏ j : Fin n,
        (Metric.ball (0 : ℂ) r).indicator (fun z : ℂ ↦ z ^ α j * starRingEnd ℂ (z ^ β j))
          (u j) := by
    ext u
    by_cases hu : u ∈ Set.univ.pi fun _ : Fin n ↦ Metric.ball (0 : ℂ) r
    · rw [indicator_of_mem hu, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [indicator_of_mem (hu j trivial)]
    · rw [indicator_of_notMem hu]
      simp only [mem_univ_pi, not_forall] at hu
      obtain ⟨j₀, hj₀⟩ := hu
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (indicator_of_notMem hj₀ _)).symm
  rw [hind, MeasureTheory.integral_fintype_prod_volume_eq_prod]
  have hcoord (j : Fin n) :
      ∫ z : ℂ, (Metric.ball (0 : ℂ) r).indicator
          (fun z : ℂ ↦ z ^ α j * starRingEnd ℂ (z ^ β j)) z =
        if α j = β j then ((Real.pi * r ^ (2 * α j + 2) / (α j + 1) : ℝ) : ℂ) else 0 := by
    rw [integral_indicator measurableSet_ball]
    exact integral_disc_zpow_mul_conj (α j) (β j) hr
  simp_rw [hcoord]
  by_cases hab : α = β
  · subst hab
    simp [Complex.ofReal_prod]
  · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hab
    simp only [hab, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right_iff.mpr fun h ↦ (hj₀ h).elim)

/-- Identification of `polydiscCauchyCoeff` with `holomorphicTaylorCoeff` on open domains. -/
theorem polydiscCauchyCoeff_eq_holomorphicTaylorCoeff {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    {U : Set (Fin n → ℂ)} {a : Fin n → ℂ} {ρ : ℝ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hρ : 0 < ρ)
    (hsub : Metric.closedBall a ρ ⊆ U) (α : Fin n → ℕ) :
    polydiscCauchyCoeff f a ρ α = holomorphicTaylorCoeff f a α := by
  rw [polydiscCauchyCoeff_def, ← cauchyPowerCoeff_def]
  exact (holomorphicTaylorCoeff_eq_cauchyPowerCoeff hU hf (fun _ ↦ hρ)
    (by rwa [← closedBall_pi a hρ.le]) α).symm

namespace PolydiscBergman

private lemma differentiableOn_monomial_polydisc (n : ℕ) (α : Fin n → ℕ)
    (U : Set (Fin n → ℂ)) :
    DifferentiableOn ℂ (fun z : Fin n → ℂ ↦ ∏ j : Fin n, z j ^ α j) U :=
  Differentiable.differentiableOn (by fun_prop)

private lemma memLp_monomial_polydisc (n : ℕ) (α : Fin n → ℕ) :
    MemLp (fun z : Fin n → ℂ ↦ ∏ j : Fin n, z j ^ α j) 2
      (volume.restrict (Metric.ball (0 : Fin n → ℂ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Fin n → ℂ) 1)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using isBounded_ball.measure_lt_top⟩
  refine MemLp.of_bound
    ((differentiableOn_monomial_polydisc n α (Metric.ball 0 1)).continuousOn.aestronglyMeasurable
      measurableSet_ball) 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _)
    ((norm_le_pi_norm z j).trans (mem_ball_zero_iff.mp hz).le)

/-- The monomial element $z \mapsto \prod_j z_j^{\alpha_j}$ in the Bergman space of the unit
polydisc `Metric.ball (0 : Fin n → ℂ) 1`. -/
noncomputable def polydiscMonomial (n : ℕ) (α : Fin n → ℕ) :
    polydiscBergmanSpace (Metric.ball (0 : Fin n → ℂ) 1) :=
  of (fun z : Fin n → ℂ ↦ ∏ j : Fin n, z j ^ α j)
    (differentiableOn_monomial_polydisc n α _) (memLp_monomial_polydisc n α)

private lemma coeFn_polydiscMonomial (n : ℕ) (α : Fin n → ℕ) :
    ((polydiscMonomial n α).1 : EuclideanSpace ℂ (Fin n) → ℂ)
      =ᵐ[volume.restrict (WithLp.ofLp ⁻¹' Metric.ball (0 : Fin n → ℂ) 1)]
      fun z : EuclideanSpace ℂ (Fin n) ↦ ∏ j : Fin n, z.ofLp j ^ α j :=
  coeFn_of _ _ _

@[simp]
theorem representative_polydiscMonomial (n : ℕ) (α : Fin n → ℕ)
    {z : Fin n → ℂ} (hz : z ∈ Metric.ball (0 : Fin n → ℂ) 1) :
    representative (polydiscMonomial n α) z = ∏ j : Fin n, z j ^ α j :=
  representative_of isOpen_ball (fun z : Fin n → ℂ ↦ ∏ j : Fin n, z j ^ α j) _ _ hz

/-- $L^2(\mathbb{D}^n)$ inner product of monomials in the Bergman space of the unit polydisc. -/
theorem inner_polydiscMonomial (n : ℕ) (α β : Fin n → ℕ) :
    ⟪polydiscMonomial n α, polydiscMonomial n β⟫_ℂ =
      if α = β then ((∏ j : Fin n, Real.pi / (α j + 1) : ℝ) : ℂ) else 0 := by
  have hae : (fun z : EuclideanSpace ℂ (Fin n) ↦
      inner ℂ ((polydiscMonomial n α).1 z) ((polydiscMonomial n β).1 z))
      =ᵐ[volume.restrict (WithLp.ofLp ⁻¹' Metric.ball (0 : Fin n → ℂ) 1)]
      fun z : EuclideanSpace ℂ (Fin n) ↦
        (∏ j, z.ofLp j ^ β j) * starRingEnd ℂ (∏ j, z.ofLp j ^ α j) := by
    filter_upwards [coeFn_polydiscMonomial n α, coeFn_polydiscMonomial n β] with z hα hβ
    rw [hα, hβ, RCLike.inner_apply, mul_comm]
  change ∫ z, inner ℂ ((polydiscMonomial n α).1 z) ((polydiscMonomial n β).1 z)
      ∂volume.restrict (WithLp.ofLp ⁻¹' Metric.ball (0 : Fin n → ℂ) 1) = _
  rw [integral_congr_ae hae]
  have hint_eq := (measurePreserving_ofLp_restrict (Metric.ball (0 : Fin n → ℂ) 1)).integral_comp'
    (f := (MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm)
    (fun z : Fin n → ℂ ↦ (∏ j, z j ^ β j) * starRingEnd ℂ (∏ j, z j ^ α j))
  change _ = _
  have hlhs : (∫ z : EuclideanSpace ℂ (Fin n),
      (∏ j, z.ofLp j ^ β j) * starRingEnd ℂ (∏ j, z.ofLp j ^ α j)
      ∂volume.restrict (WithLp.ofLp ⁻¹' Metric.ball (0 : Fin n → ℂ) 1)) =
      ∫ z in Metric.ball (0 : Fin n → ℂ) 1,
        (∏ j, z j ^ β j) * starRingEnd ℂ (∏ j, z j ^ α j) := hint_eq
  rw [hlhs, integral_polydisc_monomial_mul_conj β α zero_lt_one]
  by_cases hab : α = β
  · subst hab; simp
  · simp [hab, Ne.symm hab]

/-- $L^2(\mathbb{D}^n)$ norm of `polydiscMonomial n α`. -/
theorem norm_polydiscMonomial (n : ℕ) (α : Fin n → ℕ) :
    ‖polydiscMonomial n α‖ = Real.sqrt (∏ j : Fin n, Real.pi / (α j + 1)) := by
  have hsq : ((‖polydiscMonomial n α‖ ^ 2 : ℝ) : ℂ) =
      ((∏ j : Fin n, Real.pi / (α j + 1) : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    have hinner := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (polydiscMonomial n α)
    rw [inner_polydiscMonomial] at hinner; simpa using hinner.symm
  rw [← Complex.ofReal_injective hsq, Real.sqrt_sq (norm_nonneg _)]

private noncomputable def polydiscNormalizedMonomial (n : ℕ) (α : Fin n → ℕ) :
    polydiscBergmanSpace (Metric.ball (0 : Fin n → ℂ) 1) :=
  ((Real.sqrt (∏ j : Fin n, Real.pi / (α j + 1)) : ℝ)⁻¹ : ℂ) • polydiscMonomial n α

private lemma polydiscWeight_pos (n : ℕ) (α : Fin n → ℕ) :
    0 < ∏ j : Fin n, Real.pi / ((α j : ℝ) + 1) :=
  Finset.prod_pos fun j _ ↦ div_pos Real.pi_pos (by positivity)

private lemma orthonormal_polydiscNormalizedMonomial (n : ℕ) :
    Orthonormal ℂ (polydiscNormalizedMonomial n) := by
  classical
  rw [orthonormal_iff_ite]; intro α β; dsimp [polydiscNormalizedMonomial]
  rw [inner_smul_left, inner_smul_right]
  change (starRingEnd ℂ) (↑√(∏ j, π / (↑(α j) + 1)))⁻¹ *
      ((↑√(∏ j, π / (↑(β j) + 1)))⁻¹ * ⟪polydiscMonomial n α, polydiscMonomial n β⟫_ℂ) =
    if α = β then 1 else 0
  rw [inner_polydiscMonomial]
  by_cases hab : α = β
  · subst hab; simp only [↓reduceIte, map_inv₀, Complex.conj_ofReal]
    have hw := polydiscWeight_pos n α
    simp only [← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1; rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hw.le, inv_mul_cancel₀ hw.ne']
  · simp [hab]

private lemma setIntegral_subpolydisc_mul_conj_monomial {n : ℕ}
    (u : polydiscBergmanSpace (Metric.ball (0 : Fin n → ℂ) 1))
    {r ρ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (α : Fin n → ℕ) :
    (∫ z in Metric.ball (0 : Fin n → ℂ) r,
        representative u z * starRingEnd ℂ (∏ j, z j ^ α j)) =
      polydiscCauchyCoeff (representative u) 0 ρ α *
        ((∏ j : Fin n, Real.pi * r ^ (2 * α j + 2) / (α j + 1) : ℝ) : ℂ) := by
  let f := representative u
  have hf : DifferentiableOn ℂ f (Metric.ball 0 1) := differentiableOn_representative u
  let R : ℝ := (r + 1) / 2
  have hrR : r < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hR0 : 0 < R := hr0.trans hrR
  have hcauchy_eq : polydiscCauchyCoeff f 0 R α = polydiscCauchyCoeff f 0 ρ α := by
    rw [polydiscCauchyCoeff_eq_holomorphicTaylorCoeff isOpen_ball hf hR0
        (closedBall_subset_ball hR1),
      polydiscCauchyCoeff_eq_holomorphicTaylorCoeff isOpen_ball hf hρ0
        (closedBall_subset_ball hρ1)]
  let S : ℕ → (Fin n → ℂ) → ℂ := fun N z ↦
    ∑ β ∈ Finset.Iic (fun _ : Fin n ↦ N), polydiscCauchyCoeff f 0 R β * ∏ j, z j ^ β j
  have hunif : TendstoUniformlyOn S f atTop (Metric.closedBall 0 r) := by
    simpa [S] using tendstoUniformlyOn_boxPartialSum (f := f) (a := 0) hr0 hrR
      (hf.mono (closedBall_subset_ball hR1))
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hunif 1 zero_lt_one)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin n → ℂ) r).exists_bound_of_continuousOn
    (hf.mono (closedBall_subset_ball hr1)).continuousOn
  let μ : Measure (Fin n → ℂ) := volume.restrict (Metric.ball 0 r)
  have hfin : IsFiniteMeasure μ :=
    ⟨by simpa only [μ, Measure.restrict_apply_univ] using isBounded_ball.measure_lt_top⟩
  have hint_seq : ∀ N : ℕ, AEStronglyMeasurable
      (fun z : Fin n → ℂ ↦ S (N + N₀) z * starRingEnd ℂ (∏ j, z j ^ α j)) μ := fun N ↦
    (by dsimp [S]; fun_prop : Continuous fun z : Fin n → ℂ ↦
      S (N + N₀) z * starRingEnd ℂ (∏ j, z j ^ α j)).aestronglyMeasurable
  have hbound : ∀ N : ℕ, ∀ᵐ z ∂μ,
      ‖S (N + N₀) z * starRingEnd ℂ (∏ j, z j ^ α j)‖ ≤ M + 1 := fun N ↦ by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hzc : z ∈ Metric.closedBall (0 : Fin n → ℂ) r := ball_subset_closedBall hz
    have hdist : ‖S (N + N₀) z‖ ≤ M + 1 := by
      have hd := (hN₀ (N + N₀) (Nat.le_add_left N₀ N) z hzc).le
      rw [dist_comm, dist_eq_norm] at hd
      calc ‖S (N + N₀) z‖ = ‖(S (N + N₀) z - f z) + f z‖ := by ring_nf
        _ ≤ ‖S (N + N₀) z - f z‖ + ‖f z‖ := norm_add_le _ _
        _ ≤ 1 + M := add_le_add hd (hM z hzc)
        _ = M + 1 := add_comm 1 M
    have hmon_le : ‖starRingEnd ℂ (∏ j, z j ^ α j)‖ ≤ 1 := by
      rw [Complex.norm_conj, norm_prod]
      refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _)
        ((norm_le_pi_norm z j).trans ((mem_ball_zero_iff.mp hz).le.trans hr1.le))
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self hr0.le))
    rw [norm_mul]
    exact (mul_le_mul hdist hmon_le (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hlim_pt : ∀ᵐ z ∂μ, Tendsto
      (fun N : ℕ ↦ S (N + N₀) z * starRingEnd ℂ (∏ j, z j ^ α j))
      atTop (𝓝 (f z * starRingEnd ℂ (∏ j, z j ^ α j))) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have ht : Tendsto (fun N : ℕ ↦ S (N + N₀) z) atTop (𝓝 (f z)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hunif ε hε)
      refine eventually_atTop.mpr ⟨N₁, fun N hN ↦ ?_⟩
      rw [dist_comm]; exact hN₁ (N +
        N₀) (hN.trans (Nat.le_add_right N N₀)) z (ball_subset_closedBall hz)
    exact ht.mul_const _
  have hlim_int : Tendsto (fun N : ℕ ↦ ∫ z, S (N + N₀) z * starRingEnd ℂ (∏ j, z j ^ α j) ∂μ)
      atTop (𝓝 (∫ z, f z * starRingEnd ℂ (∏ j, z j ^ α j) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M + 1) hint_seq
      (integrable_const (M + 1)) hbound hlim_pt
  have hev_const : ∀ᶠ N : ℕ in atTop,
      (∫ z, S (N + N₀) z * starRingEnd ℂ (∏ j, z j ^ α j) ∂μ) =
        polydiscCauchyCoeff f 0 ρ α *
          ((∏ j : Fin n, Real.pi * r ^ (2 * α j + 2) / (α j + 1) : ℝ) : ℂ) := by
    refine eventually_atTop.mpr ⟨Finset.univ.sup α, fun N hN ↦ ?_⟩
    have hα_mem : α ∈ Finset.Iic (fun _ : Fin n ↦ N + N₀) := Finset.mem_Iic.mpr fun j ↦
      (Finset.le_sup (Finset.mem_univ j)).trans (hN.trans (Nat.le_add_right N N₀))
    have hsum_eq : (fun z : Fin n → ℂ ↦ S (N + N₀) z * starRingEnd ℂ (∏ j, z j ^ α j)) =
        fun z : Fin n → ℂ ↦ ∑ β ∈ Finset.Iic (fun _ : Fin n ↦ N + N₀),
          polydiscCauchyCoeff f 0 R β * ((∏ j, z j ^ β j) * starRingEnd ℂ (∏ j, z j ^ α j)) := by
      ext z; dsimp [S]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun β _ ↦ ?_; ring
    have hsum_int : ∀ s : Finset (Fin n → ℕ),
        (∫ z, ∑ β ∈ s, polydiscCauchyCoeff f 0 R β *
            ((∏ j, z j ^ β j) * starRingEnd ℂ (∏ j, z j ^ α j)) ∂μ) =
          ∑ β ∈ s, ∫ z, polydiscCauchyCoeff f 0 R β *
            ((∏ j, z j ^ β j) * starRingEnd ℂ (∏ j, z j ^ α j)) ∂μ := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert β s hβ ih =>
        have hint1 : Integrable (fun z : Fin n → ℂ ↦ polydiscCauchyCoeff f 0 R β *
            ((∏ j, z j ^ β j) * starRingEnd ℂ (∏ j, z j ^ α j))) μ :=
          (by fun_prop : Continuous fun z : Fin n → ℂ ↦ polydiscCauchyCoeff f 0 R β *
            ((∏ j, z j ^ β j) * starRingEnd ℂ (∏ j, z j ^ α j))).continuousOn.integrableOn_compact
            (isCompact_closedBall 0 r) |>.mono_set ball_subset_closedBall
        have hint2 : Integrable (fun z : Fin n → ℂ ↦ ∑ γ ∈ s, polydiscCauchyCoeff f 0 R γ *
            ((∏ j, z j ^ γ j) * starRingEnd ℂ (∏ j, z j ^ α j))) μ :=
          (by fun_prop : Continuous fun z : Fin n → ℂ ↦ ∑ γ ∈ s, polydiscCauchyCoeff f 0 R γ *
            ((∏ j, z j ^ γ j) * starRingEnd ℂ (∏ j, z j ^ α j))).continuousOn.integrableOn_compact
            (isCompact_closedBall 0 r) |>.mono_set ball_subset_closedBall
        simp only [Finset.sum_insert hβ]; rw [integral_add hint1 hint2, ih]
    rw [hsum_eq, hsum_int]
    have hterm (β : Fin n → ℕ) :
        (∫ z, polydiscCauchyCoeff f 0 R β *
            ((∏ j, z j ^ β j) * starRingEnd ℂ (∏ j, z j ^ α j)) ∂μ) =
          if β = α then polydiscCauchyCoeff f 0 R α *
            ((∏ j : Fin n, Real.pi * r ^ (2 * α j + 2) / (α j + 1) : ℝ) : ℂ) else 0 := by
      rw [integral_const_mul]
      change polydiscCauchyCoeff f 0 R β * (∫ z in Metric.ball (0 : Fin n → ℂ) r,
        (∏ j, z j ^ β j) * starRingEnd ℂ (∏ j, z j ^ α j)) = _
      rw [integral_polydisc_monomial_mul_conj β α hr0]
      by_cases hβα : β = α
      · subst hβα; simp
      · simp [hβα]
    simp_rw [hterm, Finset.sum_ite_eq']; simp [hα_mem, hcauchy_eq]
  change (∫ z, f z * starRingEnd ℂ (∏ j, z j ^ α j) ∂μ) = _
  exact tendsto_nhds_unique hlim_int (tendsto_const_nhds.congr' (hev_const.mono fun _ h ↦ h.symm))

private lemma inner_polydiscMonomial_eq_cauchyCoeff {n : ℕ}
    (u : polydiscBergmanSpace (Metric.ball (0 : Fin n → ℂ) 1)) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (α : Fin n → ℕ) :
    ⟪polydiscMonomial n α, u⟫_ℂ =
      polydiscCauchyCoeff (representative u) 0 ρ α *
        ((∏ j : Fin n, Real.pi / (α j + 1) : ℝ) : ℂ) := by
  let f := representative u
  let μ : Measure (Fin n → ℂ) := volume.restrict (Metric.ball 0 1)
  have hfin : IsFiniteMeasure μ :=
    ⟨by simpa only [μ, Measure.restrict_apply_univ] using isBounded_ball.measure_lt_top⟩
  have hinner : ⟪polydiscMonomial n α, u⟫_ℂ =
      ∫ z, f z * starRingEnd ℂ (∏ j, z j ^ α j) ∂μ := by
    have hae : (fun z : EuclideanSpace ℂ (Fin n) ↦
        inner ℂ ((polydiscMonomial n α).1 z) (u.1 z))
        =ᵐ[volume.restrict (WithLp.ofLp ⁻¹' Metric.ball (0 : Fin n → ℂ) 1)]
        fun z : EuclideanSpace ℂ (Fin n) ↦ f z.ofLp * starRingEnd ℂ (∏ j, z.ofLp j ^ α j) := by
      filter_upwards [coeFn_polydiscMonomial n α, coeFn_ae_eq_representative u] with z hα hu
      rw [hα, hu, RCLike.inner_apply]
    change ∫ z, inner ℂ ((polydiscMonomial n α).1 z) (u.1 z)
      ∂volume.restrict (WithLp.ofLp ⁻¹' Metric.ball (0 : Fin n → ℂ) 1) = _
    rw [integral_congr_ae hae]
    exact (measurePreserving_ofLp_restrict (Metric.ball (0 : Fin n → ℂ) 1)).integral_comp'
      (f := (MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm)
      (fun z : Fin n → ℂ ↦ f z * starRingEnd ℂ (∏ j, z j ^ α j))
  rw [hinner]
  have hf_int : Integrable f μ :=
    (((Lp.memLp u.1).ae_eq (coeFn_ae_eq_representative u)).comp_measurePreserving
      (measurePreserving_toLp_restrict (Metric.ball (0 : Fin n → ℂ) 1))).integrable one_le_two
  have hprod_int : Integrable (fun z : Fin n → ℂ ↦ f z * starRingEnd ℂ (∏ j, z j ^ α j)) μ := by
    refine hf_int.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [Complex.norm_conj, norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm z j).trans (mem_ball_zero_iff.mp hz).le)
  let r : ℕ → ℝ := fun k ↦ 1 - ((k + 2 : ℝ))⁻¹
  have hr0 (k : ℕ) : 0 < r k := by
    dsimp [r]; have : ((k + 2 : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith); linarith
  have hr1 (k : ℕ) : r k < 1 := by
    dsimp [r]; have : 0 < ((k + 2 : ℝ))⁻¹ := inv_pos.mpr (by positivity); linarith
  have hr_lim : Tendsto r atTop (𝓝 (1 : ℝ)) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k + 2 : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [r] using tendsto_const_nhds.sub hinv
  let F : ℕ → (Fin n → ℂ) → ℂ := fun k z ↦
    (Metric.ball (0 : Fin n → ℂ) (r k)).indicator (fun z ↦ f z * starRingEnd ℂ (∏ j, z j ^ α j)) z
  have hF_lim : ∀ᵐ z ∂μ, Tendsto (fun k ↦ F k z) atTop
      (𝓝 (f z * starRingEnd ℂ (∏ j, z j ^ α j))) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [mem_ball_zero_iff] at hz
    have hev : ∀ᶠ k in atTop, z ∈ Metric.ball (0 : Fin n → ℂ) (r k) := by
      filter_upwards [hr_lim.eventually (lt_mem_nhds hz)] with k hk; rwa [mem_ball_zero_iff]
    exact tendsto_const_nhds.congr' (hev.mono fun k hk ↦ (indicator_of_mem hk _).symm)
  have hlim_lhs : Tendsto
      (fun k ↦ ∫ z in Metric.ball (0 : Fin n → ℂ) (r k), f z * starRingEnd ℂ (∏ j, z j ^ α j))
      atTop (𝓝 (∫ z, f z * starRingEnd ℂ (∏ j, z j ^ α j) ∂μ)) := by
    refine (tendsto_integral_of_dominated_convergence
      (fun z ↦ ‖f z * starRingEnd ℂ (∏ j, z j ^ α j)‖)
      (fun _ ↦ hprod_int.aestronglyMeasurable.indicator measurableSet_ball) hprod_int.norm
      (fun _ ↦ ae_of_all _ fun z ↦ norm_indicator_le_norm_self _ z) hF_lim).congr fun k ↦ ?_
    dsimp [F, μ]
    rw [integral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
      inter_eq_left.mpr (ball_subset_ball (hr1 k).le)]
  have hlim_rhs : Tendsto
      (fun k ↦ polydiscCauchyCoeff f 0 ρ α *
        ((∏ j : Fin n, Real.pi * r k ^ (2 * α j + 2) / (α j + 1) : ℝ) : ℂ))
      atTop (𝓝 (polydiscCauchyCoeff f 0 ρ α *
        ((∏ j : Fin n, Real.pi / (α j + 1) : ℝ) : ℂ))) := by
    have hprod_lim : Tendsto (fun k ↦ ∏ j : Fin n, Real.pi * r k ^ (2 * α j + 2) / (α j + 1))
        atTop (𝓝 (∏ j : Fin n, Real.pi / (α j + 1))) := by
      have hsub : ∀ s : Finset (Fin n),
          Tendsto (fun k ↦ ∏ j ∈ s, Real.pi * r k ^ (2 * α j + 2) / (α j + 1))
            atTop (𝓝 (∏ j ∈ s, Real.pi / (α j + 1))) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert j s hj ih =>
          simp only [Finset.prod_insert hj]
          have hpow : Tendsto (fun k ↦ r k ^ (2 * α j + 2)) atTop (𝓝 ((1 : ℝ) ^ (2 * α j + 2))) :=
            hr_lim.pow _
          rw [one_pow] at hpow
          have hj_lim : Tendsto (fun k ↦ Real.pi * r k ^ (2 * α j + 2) / (α j + 1))
              atTop (𝓝 (Real.pi / (α j + 1))) := by
            simpa using (tendsto_const_nhds.mul hpow).div_const ((α j : ℝ) + 1)
          exact hj_lim.mul ih
      exact hsub Finset.univ
    exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hprod_lim)
  have heq_seq : (fun k ↦ ∫ z in Metric.ball (0 : Fin n → ℂ) (r k),
      f z * starRingEnd ℂ (∏ j, z j ^ α j)) =
      fun k ↦ polydiscCauchyCoeff f 0 ρ α *
        ((∏ j : Fin n, Real.pi * r k ^ (2 * α j + 2) / (α j + 1) : ℝ) : ℂ) :=
    funext fun k ↦ setIntegral_subpolydisc_mul_conj_monomial u (hr0 k) (hr1 k) hρ0 hρ1 α
  rw [heq_seq] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

private lemma dense_span_polydiscNormalizedMonomial (n : ℕ) :
    ⊤ ≤ (Submodule.span ℂ (Set.range (polydiscNormalizedMonomial n))).topologicalClosure := by
  have : CompleteSpace (polydiscBergmanSpace (Metric.ball (0 : Fin n → ℂ) 1)) :=
    completeSpace_bergmanSpace isOpen_ball
  refine le_of_eq
    ((Submodule.topologicalClosure_eq_top_iff.mpr (eq_bot_iff.mpr fun u hu ↦ ?_)).symm)
  rw [Submodule.mem_bot]; apply ext isOpen_ball; intro z hz; rw [representative_zero isOpen_ball hz]
  have hcoeff_half : ∀ α : Fin n → ℕ,
      polydiscCauchyCoeff (representative u) 0 (1 / 2 : ℝ) α = 0 := fun α ↦ by
    have horth : ⟪polydiscNormalizedMonomial n α, u⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ u).mp hu _ (Submodule.subset_span ⟨α, rfl⟩)
    dsimp only [polydiscNormalizedMonomial] at horth; rw [inner_smul_left] at horth
    have hsc : starRingEnd ℂ
        ((Real.sqrt (∏ j : Fin n, Real.pi / ((α j : ℝ) + 1)) : ℝ)⁻¹ : ℂ) ≠ 0 := by
      rw [map_inv₀, Complex.conj_ofReal]
      exact inv_ne_zero
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (polydiscWeight_pos n α)).ne')
    have hmon : ⟪polydiscMonomial n α, u⟫_ℂ = 0 := (mul_eq_zero.mp horth).resolve_left hsc
    rw [inner_polydiscMonomial_eq_cauchyCoeff u (ρ := 1 / 2) (by norm_num) (by norm_num) α] at hmon
    exact (mul_eq_zero.mp hmon).resolve_right
      (Complex.ofReal_ne_zero.mpr (polydiscWeight_pos n α).ne')
  let r : ℝ := (‖z‖ + 1) / 2; let R : ℝ := (r + 1) / 2
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg z]
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [R]; linarith
  have hR_lt : R < 1 := by dsimp [R]; linarith
  have hcoeff_R : ∀ β : Fin n → ℕ, polydiscCauchyCoeff (representative u) 0 R β = 0 := fun β ↦ by
    rw [polydiscCauchyCoeff_eq_holomorphicTaylorCoeff isOpen_ball
        (differentiableOn_representative u) (hr_pos.trans hrR) (closedBall_subset_ball hR_lt),
      ← polydiscCauchyCoeff_eq_holomorphicTaylorCoeff isOpen_ball
        (differentiableOn_representative u) (by norm_num : (0 : ℝ) < 1 / 2)
        (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1))]
    exact hcoeff_half β
  have hunif := tendstoUniformlyOn_boxPartialSum (f := representative u) (a := 0) hr_pos hrR
    ((differentiableOn_representative u).mono (closedBall_subset_ball hR_lt))
  have hlim : Tendsto (fun _ : ℕ ↦ (0 : ℂ)) atTop (𝓝 (representative u z)) := by
    simpa [hcoeff_R] using hunif.tendsto_at
      (mem_closedBall_zero_iff.mpr (by dsimp [r]; linarith) : z ∈ Metric.closedBall 0 r)
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Orthonormal Hilbert basis of normalized monomials in the Bergman space of the unit polydisc
`Metric.ball (0 : Fin n → ℂ) 1`. -/
noncomputable def polydiscOrthonormalBasis (n : ℕ) :
    HilbertBasis (Fin n → ℕ) ℂ (polydiscBergmanSpace (Metric.ball (0 : Fin n → ℂ) 1)) :=
  have : CompleteSpace (polydiscBergmanSpace (Metric.ball (0 : Fin n → ℂ) 1)) :=
    completeSpace_bergmanSpace isOpen_ball
  HilbertBasis.mk (orthonormal_polydiscNormalizedMonomial n)
    (dense_span_polydiscNormalizedMonomial n)

@[simp]
theorem polydiscOrthonormalBasis_apply (n : ℕ) (α : Fin n → ℕ) :
    polydiscOrthonormalBasis n α =
      ((Real.sqrt (∏ j : Fin n, Real.pi / (α j + 1)) : ℝ)⁻¹ : ℂ) • polydiscMonomial n α := by
  have : CompleteSpace (polydiscBergmanSpace (Metric.ball (0 : Fin n → ℂ) 1)) :=
    completeSpace_bergmanSpace isOpen_ball
  rw [polydiscOrthonormalBasis, HilbertBasis.coe_mk]; rfl

end PolydiscBergman

/-- Parseval identity and box partial sum $L^2(\mathbb{D}^n)$ convergence for elements of
`Complex.polydiscBergmanSpace (Metric.ball (0 : Fin n → ℂ) 1)`. -/
theorem tsum_cauchyCoeff_bergmanSpace_polydisc {n : ℕ}
    (u : polydiscBergmanSpace (Metric.ball (0 : Fin n → ℂ) 1)) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (∑' α : Fin n → ℕ,
      ‖polydiscCauchyCoeff (PolydiscBergman.representative u) 0 ρ α‖ ^ 2 *
        ∏ j : Fin n, Real.pi / (α j + 1)) = ‖u‖ ^ 2 ∧
    Tendsto
      (fun N : ℕ ↦ ∑ α ∈ Finset.Iic (fun _ : Fin n ↦ N),
        polydiscCauchyCoeff (PolydiscBergman.representative u) 0 ρ α •
          PolydiscBergman.polydiscMonomial n α)
      atTop (𝓝 u) := by
  let b := PolydiscBergman.polydiscOrthonormalBasis n
  let f := PolydiscBergman.representative u
  let w : (Fin n → ℕ) → ℝ := fun α ↦ ∏ j : Fin n, Real.pi / (α j + 1)
  have hw_pos (α : Fin n → ℕ) : 0 < w α :=
    Finset.prod_pos fun j _ ↦ div_pos Real.pi_pos (by positivity)
  have hrepr (α : Fin n → ℕ) :
      b.repr u α = (Real.sqrt (w α) : ℂ) * polydiscCauchyCoeff f 0 ρ α := by
    rw [b.repr_apply_apply, PolydiscBergman.polydiscOrthonormalBasis_apply]
    change ⟪((Real.sqrt (w α))⁻¹ : ℂ) • PolydiscBergman.polydiscMonomial n α, u⟫_ℂ = _
    rw [inner_smul_left, PolydiscBergman.inner_polydiscMonomial_eq_cauchyCoeff u hρ0 hρ1 α]
    simp only [map_inv₀, Complex.conj_ofReal]
    have hsqrt : (Real.sqrt (w α))⁻¹ * w α = Real.sqrt (w α) := by
      calc (Real.sqrt (w α))⁻¹ * w α
          = (Real.sqrt (w α))⁻¹ * (Real.sqrt (w α) * Real.sqrt (w α)) := by
              rw [Real.mul_self_sqrt (hw_pos α).le]
        _ = Real.sqrt (w α) := by
              rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hw_pos α)).ne', one_mul]
    calc ((Real.sqrt (w α))⁻¹ : ℂ) * (polydiscCauchyCoeff f 0 ρ α * (w α : ℂ))
        = (((Real.sqrt (w α))⁻¹ * w α : ℝ) : ℂ) * polydiscCauchyCoeff f 0 ρ α := by
            push_cast; ring
      _ = (Real.sqrt (w α) : ℂ) * polydiscCauchyCoeff f 0 ρ α := by rw [hsqrt]
  have hparseval : HasSum (fun α : Fin n → ℕ ↦ ‖polydiscCauchyCoeff f 0 ρ α‖ ^ 2 * w α)
      (‖u‖ ^ 2) := by
    have hsum_c := b.hasSum_inner_mul_inner u u
    have hterm (α : Fin n → ℕ) :
        ⟪u, b α⟫_ℂ * ⟪b α, u⟫_ℂ =
          ((‖polydiscCauchyCoeff f 0 ρ α‖ ^ 2 * w α : ℝ) : ℂ) := by
      have h1 : ⟪b α, u⟫_ℂ = (Real.sqrt (w α) : ℂ) * polydiscCauchyCoeff f 0 ρ α := by
        rw [← b.repr_apply_apply, hrepr α]
      rw [(inner_conj_symm (𝕜 := ℂ) u (b α)).symm, h1, map_mul, Complex.conj_ofReal]
      have hconj_mul : starRingEnd ℂ (polydiscCauchyCoeff f 0 ρ α) * polydiscCauchyCoeff f 0 ρ α =
          ((‖polydiscCauchyCoeff f 0 ρ α‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc (Real.sqrt (w α) : ℂ) * starRingEnd ℂ (polydiscCauchyCoeff f 0 ρ α) *
            ((Real.sqrt (w α) : ℂ) * polydiscCauchyCoeff f 0 ρ α)
          = ((Real.sqrt (w α) * Real.sqrt (w α) : ℝ) : ℂ) *
            (starRingEnd ℂ (polydiscCauchyCoeff f 0 ρ α) * polydiscCauchyCoeff f 0 ρ α) := by
            push_cast; ring
        _ = ((‖polydiscCauchyCoeff f 0 ρ α‖ ^ 2 * w α : ℝ) : ℂ) := by
            rw [Real.mul_self_sqrt (hw_pos α).le, hconj_mul]; push_cast; ring
    have hu_sq : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by simp [Complex.ofReal_pow]
    simp_rw [hterm, hu_sq] at hsum_c
    exact (Complex.reCLM.hasSum hsum_c).congr_fun (fun _ ↦ rfl)
  refine ⟨hparseval.tsum_eq, ?_⟩
  have hsum_u : HasSum (fun α : Fin n → ℕ ↦
      polydiscCauchyCoeff f 0 ρ α • PolydiscBergman.polydiscMonomial n α) u := by
    refine (b.hasSum_repr u).congr_fun fun α ↦ ?_
    rw [hrepr α, PolydiscBergman.polydiscOrthonormalBasis_apply, smul_smul]; dsimp only [w]
    have hcoeff : (Real.sqrt (w α) : ℂ) * polydiscCauchyCoeff f 0 ρ α *
        ((Real.sqrt (w α) : ℝ)⁻¹ : ℂ) = polydiscCauchyCoeff f 0 ρ α := by
      have hne : Real.sqrt (w α) ≠ 0 := (Real.sqrt_pos.mpr (hw_pos α)).ne'
      rw [mul_assoc, mul_comm (polydiscCauchyCoeff f 0 ρ α), ← mul_assoc, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, mul_inv_cancel₀ hne, Complex.ofReal_one, one_mul]
    exact congrArg (· • PolydiscBergman.polydiscMonomial n α) hcoeff.symm
  exact hsum_u.comp (tendsto_finsetIic_const_atTop n)

private lemma differentiable_mvPolynomial_eval_polydisc {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ (fun z : Fin n → ℂ ↦ MvPolynomial.eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact differentiable_const c
  | add p q hp hq => simp only [MvPolynomial.eval_add]; exact hp.add hq
  | mul_X p j hp =>
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    exact hp.mul (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).differentiable

private lemma memLp_mvPolynomial_polydisc {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    MemLp (fun z : Fin n → ℂ ↦ MvPolynomial.eval z p) 2
      (volume.restrict (Metric.ball (0 : Fin n → ℂ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Fin n → ℂ) 1)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using isBounded_ball.measure_lt_top⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin n → ℂ) 1).exists_bound_of_continuousOn
    (differentiable_mvPolynomial_eval_polydisc p).continuous.continuousOn
  exact MemLp.of_bound (differentiable_mvPolynomial_eval_polydisc p).continuous.aestronglyMeasurable
    M (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ hM z (ball_subset_closedBall hz))

namespace PolydiscBergman

/-- Embedding of `MvPolynomial (Fin n) ℂ` into `polydiscBergmanSpace (Metric.ball 0 1)`. -/
noncomputable def ofMvPolynomial (n : ℕ) :
    MvPolynomial (Fin n) ℂ →ₗ[ℂ] polydiscBergmanSpace (Metric.ball (0 : Fin n → ℂ) 1) where
  toFun p := of (fun z : Fin n → ℂ ↦ MvPolynomial.eval z p)
    (differentiable_mvPolynomial_eval_polydisc p).differentiableOn (memLp_mvPolynomial_polydisc p)
  map_add' p q := ext isOpen_ball fun z hz ↦ by
    rw [representative_add isOpen_ball _ _ hz, representative_of isOpen_ball _ _ _ hz,
      representative_of isOpen_ball _ _ _ hz, representative_of isOpen_ball _ _ _ hz,
      MvPolynomial.eval_add]
  map_smul' c p := ext isOpen_ball fun z hz ↦ by
    rw [RingHom.id_apply, representative_smul isOpen_ball _ _ hz,
      representative_of isOpen_ball _ _ _ hz, representative_of isOpen_ball _ _ _ hz,
      MvPolynomial.smul_eval]

@[simp]
theorem representative_ofMvPolynomial (n : ℕ) (p : MvPolynomial (Fin n) ℂ)
    {z : Fin n → ℂ} (hz : z ∈ Metric.ball (0 : Fin n → ℂ) 1) :
    representative (ofMvPolynomial n p) z = MvPolynomial.eval z p :=
  representative_of isOpen_ball _ (differentiable_mvPolynomial_eval_polydisc p).differentiableOn
    (memLp_mvPolynomial_polydisc p) hz

/-- Density of multivariate polynomials in `polydiscBergmanSpace (Metric.ball 0 1)`. -/
theorem denseRange_mvPolynomial (n : ℕ) : DenseRange (ofMvPolynomial n) := by
  rw [Metric.denseRange_iff]; intro u ε hε
  obtain ⟨_, hlim⟩ := tsum_cauchyCoeff_bergmanSpace_polydisc u (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  let S := Finset.Iic (fun _ : Fin n ↦ N)
  let c : (Fin n → ℕ) → ℂ := polydiscCauchyCoeff (representative u) 0 (1 / 2)
  let p : MvPolynomial (Fin n) ℂ :=
    ∑ α ∈ S, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) (c α)
  have heq : ofMvPolynomial n p = ∑ α ∈ S, c α • polydiscMonomial n α := by
    apply ext isOpen_ball; intro z hz
    rw [representative_ofMvPolynomial n p hz]
    have hsum_rep : ∀ s : Finset (Fin n → ℕ),
        representative (∑ α ∈ s, c α • polydiscMonomial n α) z =
          ∑ α ∈ s, c α * ∏ j : Fin n, z j ^ α j := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp [representative_zero isOpen_ball hz]
      | insert α s hα ih =>
        rw [Finset.sum_insert hα, Finset.sum_insert hα, representative_add isOpen_ball _ _ hz,
          representative_smul isOpen_ball _ _ hz, representative_polydiscMonomial n α hz, ih]
    rw [hsum_rep S]; simp only [p, map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]; simp [mul_comm]
  refine ⟨p, ?_⟩; rw [heq, dist_comm]; exact hN N le_rfl

end PolydiscBergman

end MonomialOrthogonality

end Complex
