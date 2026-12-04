module

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import PaperLib.Analysis.PDE.PlanarDiskRegularity
public import PaperLib.Geometry.MeasureTheory.IsoperimetricStability.Basic

import PaperLib.Analysis.PDE.PlanarDiskPohozaev
import PaperLib.Analysis.SobolevSymmetrization.CoareaShell
import PaperLib.Geometry.MeasureTheory.IsoperimetricStability.QuantitativeIsoperimetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.MaximumPrinciple.Strong
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.Analysis.Sobolev.W1p.Truncation

/-!
# Lions' Planar Semilinear Coarea--Pohozaev Sandwich on Disks

Establishes the analytic core of P.-L. Lions' (1981) and J. Serra's (2013, `p = n = 2`) radial
symmetry method for nonnegative weak Dirichlet solutions `u ∈ C¹(B(a, R)) ∩ C(B̄(a, R))` of
`-Δu = G(u)` on planar Euclidean disks with a Borel measurable, nonnegative, locally bounded
nonlinearity `G : ℝ → ℝ`:

1. The strong minimum principle on preconnected open subsets of `Metric.ball a R`
   (`eq_const_on_of_isWeakPoissonDisk_of_eq_min`) and strict interior positivity
   (`pos_on_ball_of_isWeakPoissonDisk_of_exists_pos`).
2. Coarea--Hessian vanishing of `G ∘ u` almost everywhere on preimages of one-dimensional
   Lebesgue-null sets (`ae_source_zero_of_mem_null_set`).
3. Homogeneous `W^{1,2}_0(B(a, R))` truncation, the pointwise a.e. coarea differential inequality
   `P(t)² ≤ (-s'(t)) m(t)`, and Lions' mass-square / Pohozaev sandwich yielding both constant
   boundary gradient norm (`norm_gradient_eq_const_on_sphere_of_isWeakPoissonDisk`) and zero
   Fraenkel asymmetry of almost every positive-source superlevel set
   (`ae_fraenkelAsymmetry_zero_of_isWeakPoissonDisk`).
4. Concrete unit-disk quadratic torsion checks (`pos_on_ball_unitDisk_quadratic` and
   `norm_gradient_eq_const_unitDisk_quadratic`).

All results are proved under standard Lean axioms.

## Main declarations

* `PlanarPDE.eq_const_on_of_isWeakPoissonDisk_of_eq_min`
* `PlanarPDE.pos_on_ball_of_isWeakPoissonDisk_of_exists_pos`
* `PlanarPDE.ae_source_zero_of_mem_null_set`
* `PlanarPDE.norm_gradient_eq_const_on_sphere_of_isWeakPoissonDisk`
* `PlanarPDE.ae_fraenkelAsymmetry_zero_of_isWeakPoissonDisk`
* `PlanarPDE.pos_on_ball_unitDisk_quadratic`
* `PlanarPDE.norm_gradient_eq_const_unitDisk_quadratic`
-/

public section

noncomputable section

namespace PlanarPDE

open Bornology Filter InnerProductSpace MeasureTheory Metric Module Set Topology TopologicalSpace
open scoped Distributions ENNReal Gradient NNReal RealInnerProductSpace

/-! ### 1. Strong Minimum Principle and Null-Value Source Vanishing -/

section MinimumPrincipleAndNullPullback

/-- Testing a weak planar Poisson solution `u` on an open subset `Ω ⊆ Metric.ball a R` against
any `v ∈ W^{1,2}_0(Ω)` yields the Dirichlet energy identity
`energyFormH1 I 0 0 U_Ω v = ∫_Ω f * v`. -/
private lemma energyFormH1_eq_setIntegral_of_isWeakPoissonDisk
    {a : EuclideanSpace ℝ (Fin 2)} {R : ℝ} {u f uExt : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsWeakPoissonDisk a R u f) (huExt_eq : ∀ x ∈ Metric.closedBall a R, uExt x = u x)
    {Ωo : Opens (EuclideanSpace ℝ (Fin 2))} (hΩ_sub : (Ωo : Set _) ⊆ Metric.ball a R)
    (U_Ω : TauCeti.W1p volume Ωo 2)
    (hU_grad : TauCeti.W1p.gradient U_Ω =ᵐ[volume.restrict (Ωo : Set _)] gradient uExt)
    (hf_memLp : MemLp f 2 (volume.restrict (Ωo : Set _))) :
    ∀ v : TauCeti.W1p0 volume Ωo 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 U_Ω
          (v : TauCeti.W1p volume Ωo 2) =
        ∫ x in Ωo, (hf_memLp.toLp f) x * TauCeti.W1p.value (v : TauCeti.W1p volume Ωo 2) x := by
  obtain ⟨-, -, -, -, -, -, hweak⟩ := (isWeakPoissonDisk_iff a R u f).1 h
  refine (TauCeti.PDE.forall_energyFormH1_eq_setIntegral_iff_forall_testFunction
    (memLp_top_const (TauCeti.PDE.energyIntegrand (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (0 : EuclideanSpace ℝ (Fin 2)) 0)) (hf_memLp.toLp f) U_Ω).2 fun φ ↦ ?_
  change TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 U_Ω _ = _
  rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
  let φB : 𝓓(⟨Metric.ball a R, Metric.isOpen_ball⟩, ℝ) :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hΩ_sub⟩
  have hL : ∫ x in Ωo, TauCeti.PDE.matrixBilinearForm (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ωo 2 φ) x)
        (TauCeti.W1p.gradient U_Ω x) =
      ∫ x in Metric.ball a R,
        ⟪gradient u x, gradient (φB : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ := by
    have h1 : ∫ x in Ωo, TauCeti.PDE.matrixBilinearForm (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume Ωo 2 φ) x)
          (TauCeti.W1p.gradient U_Ω x) =
        ∫ x in (Ωo : Set _), ⟪gradient u x, gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := Ωo)
          (p := 2) φ ▸ TauCeti.gradientTestFunctionLp_apply_ae 2 φ, hU_grad,
        ae_restrict_mem Ωo.isOpen.measurableSet] with x hφg hug hxΩ
      have hgu : gradient uExt x = gradient u x :=
        (eventuallyEq_of_mem (isOpen_ball.mem_nhds (hΩ_sub hxΩ)) fun z hz ↦
          huExt_eq z (ball_subset_closedBall hz)).gradient_eq
      rw [hφg, hug, hgu, TauCeti.PDE.matrixBilinearForm_one_apply, real_inner_comm]
      simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_two, mul_comm]
    have hgz : ∀ {s : Set (EuclideanSpace ℝ (Fin 2))}, tsupport (φ : _ → ℝ) ⊆ s →
        ∀ x ∉ s, ⟪gradient u x, gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x⟫_ℝ = 0 :=
      fun hs x hx ↦ by
        have h0 : (φ : EuclideanSpace ℝ (Fin 2) → ℝ) =ᶠ[𝓝 x] 0 :=
          eventuallyEq_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds
            fun ht ↦ hx (hs ht)) fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
        rw [h0.gradient_eq, show gradient (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 by
          simp [gradient], inner_zero_right]
    rw [h1, setIntegral_eq_integral_of_forall_compl_eq_zero (hgz φ.tsupport_subset)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (hgz (φ.tsupport_subset.trans hΩ_sub))).symm
  have hR_int : ∫ x in Metric.ball a R, f x * φB x =
      ∫ x in Ωo, (hf_memLp.toLp f) x * φ x := by
    have h1 : ∫ x in Metric.ball a R, f x * φB x = ∫ x in (Ωo : Set _), f x * φ x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball a R) fun x hx ↦ by
        rw [show φB x = 0 from image_eq_zero_of_notMem_tsupport fun ht ↦
          hx ((φ.tsupport_subset.trans hΩ_sub) ht), mul_zero]]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [show φB x = 0 from image_eq_zero_of_notMem_tsupport fun ht ↦ hx (φ.tsupport_subset ht),
          mul_zero]).symm
    rw [h1]
    exact integral_congr_ae (hf_memLp.coeFn_toLp.mono fun x hfx ↦ by dsimp only; rw [hfx])
  rw [hL, hweak φB, hR_int]

/-- Strong minimum principle on any preconnected open subset `Ω ⊆ Metric.ball a R` for a weak
planar Poisson solution `u` with nonnegative source `f`: if `m ≤ u` on `Ω` and `u y = m` at an
interior point `y ∈ Ω`, then `u = m` everywhere on `Ω`. -/
theorem eq_const_on_of_isWeakPoissonDisk_of_eq_min
    {a : EuclideanSpace ℝ (Fin 2)} {R m : ℝ} {u f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsWeakPoissonDisk a R u f) (hf_nn : ∀ x ∈ Metric.ball a R, 0 ≤ f x)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (hΩ_sub : Ω ⊆ Metric.ball a R) (hm : ∀ x ∈ Ω, m ≤ u x)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ Ω) (hy_eq : u y = m) :
    ∀ x ∈ Ω, u x = m := by
  obtain ⟨-, -, -, -, hf_meas, ⟨M, hf_bdd⟩, -⟩ := (isWeakPoissonDisk_iff a R u f).1 h
  obtain ⟨uExt, huExt_eq, huExt_c1, -⟩ := exists_kelvinExtension_of_isWeakPoissonDisk h
  let Ωo : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Ω, hΩ_open⟩
  have : IsFiniteMeasure (volume.restrict (Ωo : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.2 ((measure_mono hΩ_sub).trans_lt measure_ball_lt_top).ne
  obtain ⟨U_Ω, hU_val, hU_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := Ωo) (p := 2) isOpen_univ huExt_c1.contDiffOn
      (isCompact_closedBall a R) (hΩ_sub.trans ball_subset_closedBall) (subset_univ _)
  have hf_memLp : MemLp f 2 (volume.restrict (Ωo : Set (EuclideanSpace ℝ (Fin 2)))) :=
    MemLp.of_bound hf_meas.aestronglyMeasurable (max M 0)
      ((ae_restrict_mem hΩ_open.measurableSet).mono fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact (hf_bdd x (hΩ_sub hx)).trans (le_max_left _ _))
  have hU_eq := energyFormH1_eq_setIntegral_of_isWeakPoissonDisk h huExt_eq hΩ_sub U_Ω hU_grad
    hf_memLp
  have hsuper : ∀ v : TauCeti.W1p0 volume Ωo 2,
      (∀ᵐ x ∂volume.restrict Ωo, 0 ≤ TauCeti.W1p.value (v : TauCeti.W1p volume Ωo 2) x) →
        0 ≤ TauCeti.PDE.energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 U_Ω
          (v : TauCeti.W1p volume Ωo 2) := fun v hv ↦ by
    rw [hU_eq v]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hf_memLp.coeFn_toLp, hv, ae_restrict_mem hΩ_open.measurableSet]
      with x hfx hvx hxΩ
    rw [hfx]; exact mul_nonneg (hf_nn x (hΩ_sub hxΩ)) hvx
  have hu_ae : TauCeti.W1p.value U_Ω =ᵐ[volume.restrict Ω] u := by
    filter_upwards [hU_val, ae_restrict_mem hΩ_open.measurableSet] with x h1 hxΩ
    rw [h1, huExt_eq x (ball_subset_closedBall (hΩ_sub hxΩ))]
  have hae_eq := (TauCeti.PDE.uniformlyEllipticOn_const_one_one Ω).ae_value_eq_of_frequently_lt_add
    aestronglyMeasurable_const hΩ_conn hsuper (m := m) (by
      filter_upwards [hu_ae, ae_restrict_mem hΩ_open.measurableSet] with x hx hxΩ
      rw [hx]; exact hm x hxΩ) hy
    (fun ρ hρ hρΩ ε hε ↦ by
      let W := Metric.ball y ρ ∩ {z | uExt z < m + ε}
      have hW_open : IsOpen W :=
        isOpen_ball.inter (isOpen_lt huExt_c1.continuous continuous_const)
      have hyW : y ∈ W := ⟨mem_ball_self hρ, by
        change uExt y < m + ε
        rw [huExt_eq y (ball_subset_closedBall (hΩ_sub hy)), hy_eq]; linarith⟩
      have : NeBot (ae (volume.restrict W)) :=
        ae_restrict_neBot.2 (hW_open.measure_pos volume ⟨y, hyW⟩).ne'
      exact ((ae_restrict_of_ae_restrict_of_subset (inter_subset_left.trans hρΩ) hu_ae).and
        (ae_restrict_mem hW_open.measurableSet)).frequently.mono
        (fun z ⟨hz1, hzW⟩ ↦ by
          rw [hz1, ← huExt_eq z (ball_subset_closedBall (hΩ_sub (hρΩ hzW.1)))]
          exact hzW.2) |>.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl)))
  have hu_eq_ae : ∀ᵐ x ∂volume.restrict Ω, u x = m := by
    filter_upwards [hu_ae, hae_eq] with x h1 h2; exact h1.symm.trans h2
  intro x hxΩ
  by_contra hne
  let V := Ω ∩ {z | uExt z ≠ m}
  have hV_open : IsOpen V := hΩ_open.inter (isOpen_ne.preimage huExt_c1.continuous)
  have hxV : x ∈ V := ⟨hxΩ, by
    change uExt x ≠ m; rwa [huExt_eq x (ball_subset_closedBall (hΩ_sub hxΩ))]⟩
  have hV_null : volume V = 0 := by
    rw [ae_restrict_iff' hΩ_open.measurableSet, ae_iff] at hu_eq_ae
    refine measure_mono_null (fun z ⟨hzΩ, hzne⟩ ↦ ?_) hu_eq_ae
    change uExt z ≠ m at hzne
    rw [huExt_eq z (ball_subset_closedBall (hΩ_sub hzΩ))] at hzne
    exact fun h ↦ hzne (h hzΩ)
  exact (hV_open.measure_pos volume ⟨x, hxV⟩).ne' hV_null

/-- If `u ≥ 0` solves `-Δu = f ≥ 0` weakly on `Metric.ball a R` and `0 < u x₀` at some point
`x₀ ∈ Metric.ball a R`, then `0 < u x` everywhere on `Metric.ball a R`. -/
theorem pos_on_ball_of_isWeakPoissonDisk_of_exists_pos
    {a : EuclideanSpace ℝ (Fin 2)} {R : ℝ} {u f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsWeakPoissonDisk a R u f) (hf_nn : ∀ x ∈ Metric.ball a R, 0 ≤ f x)
    (hu_nn : ∀ x ∈ Metric.ball a R, 0 ≤ u x)
    (hex : ∃ x₀ ∈ Metric.ball a R, 0 < u x₀) :
    ∀ x ∈ Metric.ball a R, 0 < u x := by
  obtain ⟨x₀, hx₀, hx₀_pos⟩ := hex
  intro x hx
  refine lt_of_le_of_ne (hu_nn x hx) fun h0 ↦ hx₀_pos.ne' ?_
  exact eq_const_on_of_isWeakPoissonDisk_of_eq_min h hf_nn isOpen_ball
    (convex_ball a R).isPreconnected Subset.rfl hu_nn hx h0.symm x₀ hx₀

/-- Coarea local-diffeomorphism pullback: for `uExt ∈ C¹(ℝ²)` and a Borel null set `N' ⊆ ℝ`,
the regular preimage `{x ∈ Metric.ball a R | uExt x ∈ N' ∧ fderiv ℝ uExt x ≠ 0}` has zero
two-dimensional Lebesgue measure. -/
private lemma measure_ball_inter_preimage_null_fderiv_ne_zero
    {a : EuclideanSpace ℝ (Fin 2)} {R : ℝ} {uExt : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu_c1 : ContDiff ℝ 1 uExt) {N' : Set ℝ} (hN'_meas : MeasurableSet N')
    (hN'_null : volume N' = 0) :
    volume {x ∈ Metric.ball a R | uExt x ∈ N' ∧ fderiv ℝ uExt x ≠ 0} = 0 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hstrip_null : volume {y : EuclideanSpace ℝ (Fin 2) | ⟪b 0, y⟫_ℝ ∈ N'} = 0 := by
    let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
    have hmp : MeasurePreserving (Complex.measurableEquivRealProd ∘ e) volume volume :=
      Complex.volume_preserving_equiv_real_prod.comp e.measurePreserving
    have hpre : (Complex.measurableEquivRealProd ∘ e) ⁻¹' (N' ×ˢ (univ : Set ℝ)) =
        {y : EuclideanSpace ℝ (Fin 2) | ⟪b 0, y⟫_ℝ ∈ N'} := by
      ext y
      have hre : (e y).re = y 0 := by
        have h0 := Complex.orthonormalBasisOneI.repr_apply_apply (e y) 0
        rw [LinearIsometryEquiv.apply_symm_apply] at h0
        simpa [Complex.orthonormalBasisOneI, Complex.inner] using h0.symm
      have h0 : ⟪b 0, y⟫_ℝ = y 0 := by simp [b, PiLp.inner_apply]
      simp [Complex.measurableEquivRealProd, hre, h0]
    rw [← hpre, hmp.measure_preimage (hN'_meas.prod MeasurableSet.univ).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, hN'_null, zero_mul]
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x ∈ Metric.ball a R | uExt x ∈ N' ∧ fderiv ℝ uExt x ≠ 0}
  refine measure_null_of_locally_null S fun x₀ hx₀ ↦ ?_
  have hex_i : ∃ i : Fin 2, fderiv ℝ uExt x₀ (b i) ≠ 0 := by
    by_contra h; push Not at h; apply hx₀.2.2; ext v
    have hv : v = ⟪b 0, v⟫_ℝ • b 0 + ⟪b 1, v⟫_ℝ • b 1 := by
      simpa [Fin.sum_univ_two] using (b.sum_repr' v).symm
    rw [hv, map_add, map_smul, map_smul, h 0, h 1]; simp
  obtain ⟨i, hi⟩ := hex_i
  let j : Fin 2 := 1 - i
  let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ uExt x • b 0 + ⟪b j, x⟫_ℝ • b 1
  have hΦ_c1 : ContDiff ℝ 1 Φ :=
    (hu_c1.smul contDiff_const).add (((innerSL ℝ (b j)).contDiff).smul contDiff_const)
  let E2 := EuclideanSpace ℝ (Fin 2)
  let L : E2 →L[ℝ] E2 := (fderiv ℝ uExt x₀).smulRight (b 0) + (innerSL ℝ (b j)).smulRight (b 1)
  have hΦ_d0 : HasFDerivAt Φ L x₀ :=
    ((hu_c1.differentiable one_ne_zero x₀).hasFDerivAt.smul_const (b 0)).add
      ((innerSL ℝ (b j)).hasFDerivAt.smul_const (b 1))
  have hL_inj : Function.Injective (L : E2 →ₗ[ℝ] E2) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
    have hLv : L v = 0 := hv
    have h0 : fderiv ℝ uExt x₀ v = 0 := by
      have := congrArg (⟪b 0, ·⟫_ℝ) hLv
      simp only [L, add_apply, ContinuousLinearMap.smulRight_apply, inner_add_right,
        inner_smul_right, inner_zero_right, real_inner_self_eq_norm_sq, b.orthonormal.1,
        b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)] at this
      linarith
    have h1 : ⟪b j, v⟫_ℝ = 0 := by
      have := congrArg (⟪b 1, ·⟫_ℝ) hLv
      simp only [L, add_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        inner_add_right, inner_smul_right, inner_zero_right, real_inner_self_eq_norm_sq,
        b.orthonormal.1, b.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)] at this
      linarith
    have hv_eq : v = ⟪b i, v⟫_ℝ • b i + ⟪b j, v⟫_ℝ • b j := by
      have hv' := (b.sum_repr' v).symm
      fin_cases i
      · simp only [Fin.sum_univ_two, Fin.isValue] at hv'; simpa [j] using hv'
      · simp only [Fin.sum_univ_two, Fin.isValue, add_comm (⟪b 0, v⟫_ℝ • b 0)] at hv'
        simpa [j] using hv'
    rw [hv_eq, h1, zero_smul, add_zero] at h0 ⊢; rw [map_smul, smul_eq_mul] at h0
    rw [(mul_eq_zero.1 h0).resolve_right hi, zero_smul]
  let Le : E2 ≃L[ℝ] E2 :=
    (LinearEquiv.ofInjectiveEndo (L : E2 →ₗ[ℝ] E2) hL_inj).toContinuousLinearEquiv
  have hLe_coe : (Le : E2 →L[ℝ] E2) = L := by ext v; rfl
  let e_loc := hΦ_c1.contDiffAt.toOpenPartialHomeomorph Φ
    (f' := Le) (by rw [hLe_coe]; exact hΦ_d0) one_ne_zero
  have hdet_eq : ∀ A : E2 →L[ℝ] E2, LinearMap.det (A : E2 →ₗ[ℝ] E2) =
      ⟪b 0, A (b 0)⟫_ℝ * ⟪b 1, A (b 1)⟫_ℝ - ⟪b 0, A (b 1)⟫_ℝ * ⟪b 1, A (b 0)⟫_ℝ := fun A ↦ by
    rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply]
  have hdet_cont : Continuous (fun x ↦ LinearMap.det (fderiv ℝ Φ x : E2 →ₗ[ℝ] E2)) := by
    simp_rw [hdet_eq]; have hfd := hΦ_c1.continuous_fderiv one_ne_zero; fun_prop
  have hdet0 : LinearMap.det (fderiv ℝ Φ x₀ : E2 →ₗ[ℝ] E2) ≠ 0 := by
    rw [hΦ_d0.fderiv]; intro h0
    have h1 : LinearMap.det ((Le.symm : E2 →ₗ[ℝ] E2).comp (L : E2 →ₗ[ℝ] E2)) = 1 := by
      convert LinearMap.det_id (M := E2)
      exact LinearMap.ext fun v ↦ Le.symm_apply_apply v
    rw [LinearMap.det_comp, h0, mul_zero] at h1; exact zero_ne_one h1
  let W := e_loc.source ∩ {x | LinearMap.det (fderiv ℝ Φ x : E2 →ₗ[ℝ] E2) ≠ 0}
  have hW_open : IsOpen W := e_loc.open_source.inter (isOpen_ne.preimage hdet_cont)
  have hx₀W : x₀ ∈ W :=
    ⟨hΦ_c1.contDiffAt.mem_toOpenPartialHomeomorph_source
      (f' := Le) (by rw [hLe_coe]; exact hΦ_d0) one_ne_zero, hdet0⟩
  refine ⟨W ∩ uExt ⁻¹' N',
    mem_nhdsWithin.2 ⟨W, hW_open, hx₀W, fun x ⟨hxW, hxS⟩ ↦ ⟨hxW, hxS.2.1⟩⟩, ?_⟩
  let SW := W ∩ uExt ⁻¹' N'
  have hSW_meas : MeasurableSet SW :=
    hW_open.measurableSet.inter (hu_c1.continuous.measurable hN'_meas)
  have himg_sub : Φ '' SW ⊆ {y | ⟪b 0, y⟫_ℝ ∈ N'} := by
    rintro _ ⟨x, ⟨_, hxu⟩, rfl⟩
    simp only [mem_ofPred_eq, Φ, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
      b.orthonormal.1, b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1), one_pow, mul_one,
      mul_zero, add_zero]
    exact hxu
  have hlin := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := volume) hSW_meas
    (fun x _ ↦ (hΦ_c1.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
    (e_loc.injOn.mono fun x hx ↦ hx.1.1) (fun _ ↦ (1 : ℝ≥0∞))
  simp only [lintegral_const, one_mul, Measure.restrict_apply_univ, mul_one] at hlin
  have hae0 := (lintegral_eq_zero_iff (ENNReal.continuous_ofReal.comp
    (continuous_abs.comp hdet_cont)).measurable).1
    (hlin.symm.trans (measure_mono_null himg_sub hstrip_null))
  have hcont_ae : ∀ᵐ x ∂volume.restrict SW, False := by
    filter_upwards [hae0, ae_restrict_mem hSW_meas] with x h0 hx
    exact (ENNReal.ofReal_pos.2 (abs_pos.2 hx.1.2)).ne' h0
  rwa [ae_iff, not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at hcont_ae

/-- For a weak solution `u` of `-Δu = G(u)` on `Metric.ball a R` and any one-dimensional
Lebesgue-null set `Z ⊆ ℝ`, `G(u x) = 0` for almost every `x ∈ Metric.ball a R` with `u x ∈ Z`. -/
theorem ae_source_zero_of_mem_null_set
    {a : EuclideanSpace ℝ (Fin 2)} {R : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ} {G : ℝ → ℝ}
    (h : IsWeakPoissonDisk a R u (G ∘ u)) {Z : Set ℝ} (hZ : volume Z = 0) :
    ∀ᵐ x ∂volume.restrict (Metric.ball a R), u x ∈ Z → G (u x) = 0 := by
  obtain ⟨uExt, huExt_eq, huExt_c1, D2u, hD2u, hD2u_Lp, hD2u_tr⟩ :=
    exists_kelvinExtension_of_isWeakPoissonDisk h
  let B : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball a R, Metric.isOpen_ball⟩
  have : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  let N' : Set ℝ := toMeasurable volume Z
  have hS_null := measure_ball_inter_preimage_null_fderiv_ne_zero (a := a) (R := R) huExt_c1
    (measurableSet_toMeasurable volume Z) (by rw [measure_toMeasurable, hZ])
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hgrad_memLp : MemLp (gradient uExt) 2 (volume.restrict B) := by
    have hcg := huExt_c1.continuous_gradient one_ne_zero
    obtain ⟨C, hC⟩ := (isCompact_closedBall a R).exists_bound_of_continuousOn hcg.continuousOn
    exact MemLp.of_bound hcg.aestronglyMeasurable C
      ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ hC x (ball_subset_closedBall hx))
  have hcoord : ∀ i : Fin 2, ∀ᵐ x ∂volume.restrict (Metric.ball a R),
      ⟪b i, gradient uExt x⟫_ℝ = 0 → (innerSL ℝ (b i)).comp (D2u x) = 0 := fun i ↦ by
    let Li := innerSL ℝ (b i)
    obtain ⟨Wi, hWi_v, hWi_g⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      (Li.comp_memLp' hgrad_memLp)
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ
        Li).comp_memLp' hD2u_Lp) (hD2u.clm_comp Li)
    filter_upwards [hWi_v, hWi_g,
      TauCeti.W1p.gradient_ae_eq_zero_on_level_set (by decide : (2 : ℝ≥0∞) ≠ ∞) Wi 0]
      with x hv hg h0 hbi
    simpa [Li] using congrArg (toDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (hg.symm.trans (h0 (hv.trans hbi)))
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (show ∀ᵐ x, x ∉ {x ∈ Metric.ball a R | uExt x ∈ N' ∧ fderiv ℝ uExt x ≠ 0} by
      simpa [ae_iff] using hS_null),
    hcoord 0, hcoord 1, hD2u_tr] with x hx hnotS hc0 hc1 htr hxZ
  have hxN' : uExt x ∈ N' := by
    rw [huExt_eq x (ball_subset_closedBall hx)]; exact subset_toMeasurable volume Z hxZ
  have hfd0 : fderiv ℝ uExt x = 0 := by_contra fun hne ↦ hnotS ⟨hx, hxN', hne⟩
  have hgrad0 : gradient uExt x = 0 :=
    (toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective (by rw [toDual_gradient, hfd0, map_zero])
  have hd0 := hc0 (by simp [hgrad0]); have hd1 := hc1 (by simp [hgrad0])
  have hD2_zero : D2u x = 0 := by
    ext w
    have hw := (b.sum_repr' (D2u x w)).symm; simp only [Fin.sum_univ_two] at hw
    have h0w : ⟪b 0, D2u x w⟫_ℝ = 0 := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (· w) hd0
    have h1w : ⟪b 1, D2u x w⟫_ℝ = 0 := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (· w) hd1
    rw [hw, h0w, h1w, zero_smul, zero_smul, add_zero]; rfl
  rw [Function.comp_apply] at htr
  rw [← htr, hD2_zero, ContinuousLinearMap.toLinearMap_zero, map_zero, neg_zero]

end MinimumPrincipleAndNullPullback

/-! ### 2. Sobolev Truncation, Coarea Inequality, and Lions' Pohozaev Sandwich -/

section LionsSandwich

/-- Any nonnegative weak planar Poisson solution `u` on `Metric.ball a R` with `C¹` extension
`uExt` represents an element `u₀ ∈ W^{1,2}_0(Metric.ball a R)`. -/
private lemma exists_w1p0_of_isWeakPoissonDisk
    {a : EuclideanSpace ℝ (Fin 2)} {R : ℝ} {u f uExt : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : IsWeakPoissonDisk a R u f) (hu_nn : ∀ x ∈ Metric.ball a R, 0 ≤ u x)
    (huExt_eq : ∀ x ∈ Metric.closedBall a R, uExt x = u x) (huExt_c1 : ContDiff ℝ 1 uExt) :
    ∃ u₀ : TauCeti.W1p0 volume ⟨Metric.ball a R, Metric.isOpen_ball⟩ 2,
      TauCeti.W1p.value (u₀ : TauCeti.W1p volume ⟨Metric.ball a R, Metric.isOpen_ball⟩ 2) =ᵐ[
        volume.restrict (Metric.ball a R)] uExt ∧
      TauCeti.W1p.gradient (u₀ : TauCeti.W1p volume ⟨Metric.ball a R, Metric.isOpen_ball⟩ 2) =ᵐ[
        volume.restrict (Metric.ball a R)] gradient uExt := by
  obtain ⟨-, -, -, hu_zero, -⟩ := (isWeakPoissonDisk_iff a R u f).1 h
  let B : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball a R, Metric.isOpen_ball⟩
  have : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨U_B, hU_val, hU_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := B) (p := 2) isOpen_univ huExt_c1.contDiffOn
      (isCompact_closedBall a R) ball_subset_closedBall (subset_univ _)
  let k : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hk_pos : ∀ n, 0 < k n := fun n ↦ inv_pos.2 (by positivity)
  have hk_lim : Tendsto k atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let vn : ℕ → TauCeti.W1p volume B 2 :=
    fun n ↦ TauCeti.W1p.posPartAbove (by decide) (hk_pos n).le U_B
  have hvn_mem : ∀ n, vn n ∈ TauCeti.w1p0Submodule volume B 2 := fun n ↦ by
    let Kn := Metric.closedBall a R ∩ {x | k n ≤ uExt x}
    have hKn_cpt : IsCompact Kn :=
      (isCompact_closedBall a R).inter_right (isClosed_le continuous_const huExt_c1.continuous)
    have hKn_sub : Kn ⊆ Metric.ball a R := fun x ⟨hxc, hxk⟩ ↦ by
      by_contra hnb
      have hxs : x ∈ Metric.sphere a R := mem_sphere_iff_norm.2
        (le_antisymm (mem_closedBall_iff_norm.1 hxc) (not_lt.1 (mem_ball_iff_norm.not.1 hnb)))
      change k n ≤ uExt x at hxk
      rw [huExt_eq x hxc, hu_zero x hxs] at hxk; linarith [hk_pos n]
    refine TauCeti.W1p.mem_w1p0Submodule_of_isCompact (by decide) hKn_cpt hKn_sub ?_
    filter_upwards [TauCeti.W1p.value_posPartAbove_ae (by decide) (hk_pos n).le U_B, hU_val,
      ae_restrict_mem measurableSet_ball] with x hvp hv hxb hxKn
    have hlt : uExt x < k n := not_le.1 fun hle ↦ hxKn ⟨ball_subset_closedBall hxb, hle⟩
    rw [hvp, hv, max_eq_right (by linarith)]
  have hvn_lim : Tendsto vn atTop (𝓝 U_B) := by
    rw [TauCeti.W1p.tendsto_iff_value_gradient]
    refine ⟨?_, ?_⟩
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq : Tendsto (fun n ↦ ‖TauCeti.W1p.value (vn n) - TauCeti.W1p.value U_B‖ ^ 2)
          atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
          (by simpa using (hk_lim.pow 2).mul_const (volume.real (Metric.ball a R)))
        rw [← TauCeti.W1p.valueL_apply (vn n), ← TauCeti.W1p.valueL_apply U_B, ← map_sub,
          TauCeti.W1p.valueL_apply, ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
        have hle : ∀ᵐ x ∂volume.restrict B,
            (TauCeti.W1p.value (vn n - U_B) x) ^ 2 ≤ k n ^ 2 := by
          filter_upwards [TauCeti.W1p.value_sub_ae (vn n) U_B,
            TauCeti.W1p.value_posPartAbove_ae (by decide) (hk_pos n).le U_B, hU_val,
            ae_restrict_mem measurableSet_ball] with x hsub hvp hv hxb
          have hnn : 0 ≤ uExt x := by
            rw [huExt_eq x (ball_subset_closedBall hxb)]; exact hu_nn x hxb
          rw [hsub, Pi.sub_apply, hvp, hv]
          refine sq_le_sq.2 ?_
          rw [abs_of_nonneg (hk_pos n).le, abs_le]
          rcases le_total (k n) (uExt x) with hkx | hxk
          · rw [max_eq_left (sub_nonneg.2 hkx)]; constructor <;> linarith [hk_pos n]
          · rw [max_eq_right (sub_nonpos.2 hxk)]; constructor <;> linarith [hk_pos n]
        refine (integral_mono_ae ((Lp.memLp _).integrable_sq) (integrable_const _) hle).trans_eq ?_
        rw [integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ, mul_comm]
        rfl
      have h0 : Tendsto (fun n ↦ √(‖TauCeti.W1p.value (vn n) - TauCeti.W1p.value U_B‖ ^ 2))
          atTop (𝓝 0) := by
        rw [← Real.sqrt_zero]; exact (Real.continuous_sqrt.tendsto 0).comp hsq
      exact h0.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq : Tendsto (fun n ↦ ‖TauCeti.W1p.gradient (vn n) - TauCeti.W1p.gradient U_B‖ ^ 2)
          atTop (𝓝 0) := by
        simp_rw [← TauCeti.W1p.gradient_sub,
          ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
        have hcongr : ∀ n, ∫ x in B, ‖TauCeti.W1p.gradient (vn n - U_B) x‖ ^ 2 =
            ∫ x in Metric.ball a R,
              ‖{y | k n < uExt y}.indicator (gradient uExt) x - gradient uExt x‖ ^ 2 := fun n ↦ by
          refine integral_congr_ae ?_
          filter_upwards [TauCeti.W1p.gradient_sub (vn n) U_B ▸ Lp.coeFn_sub
              (TauCeti.W1p.gradient (vn n)) (TauCeti.W1p.gradient U_B),
            TauCeti.W1p.gradient_posPartAbove_ae (by decide) (hk_pos n).le U_B, hU_val, hU_grad]
            with x hsub hgp hv hg
          rw [hsub, Pi.sub_apply, hgp]
          by_cases hx : k n < TauCeti.W1p.value U_B x
          · have hx' : k n < uExt x := by rwa [← hv]
            simp [hx, hx', hg]
          · have hx' : ¬ k n < uExt x := by rwa [← hv]
            simp [hx, hx', hg]
        simp_rw [hcongr]
        obtain ⟨Mg, hMg⟩ := (isCompact_closedBall a R).exists_bound_of_continuousOn
          (huExt_c1.continuous_gradient one_ne_zero).continuousOn
        have hcg_meas := (huExt_c1.continuous_gradient one_ne_zero).measurable
        have h0_grad := TauCeti.gradient_ae_eq_zero_on_level_set_of_contDiffOn
          (mu := volume) (Omega := B) huExt_c1.contDiffOn 0
        rw [show (0 : ℝ) = ∫ _ in Metric.ball a R, (0 : ℝ) by simp]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * max Mg 0) ^ 2)
          (fun n ↦ (((hcg_meas.indicator (measurableSet_lt measurable_const
            huExt_c1.continuous.measurable)).sub hcg_meas).norm.pow_const 2).aestronglyMeasurable)
          (integrableOn_const (hs := measure_ball_lt_top.ne))
          (fun n ↦ (ae_restrict_mem measurableSet_ball).mono fun x hx ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            refine sq_le_sq.2 ?_
            rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
            have hgx : ‖gradient uExt x‖ ≤ max Mg 0 :=
              (hMg x (ball_subset_closedBall hx)).trans (le_max_left _ _)
            by_cases hkn : k n < uExt x
            · simp [hkn]
            · simp [hkn]; linarith [norm_nonneg (gradient uExt x)])
          ?_
        filter_upwards [ae_restrict_mem measurableSet_ball, h0_grad] with x hx h0g
        have hnn : 0 ≤ uExt x := by rw [huExt_eq x (ball_subset_closedBall hx)]; exact hu_nn x hx
        rcases eq_or_lt_of_le hnn with hu0 | hupos
        · exact tendsto_const_nhds.congr fun n ↦ by
            have hnot : ¬ k n < uExt x := by linarith [hk_pos n]
            simp [hnot, h0g hu0.symm]
        · exact tendsto_const_nhds.congr'
            ((hk_lim.eventually (Iio_mem_nhds hupos)).mono fun n hn ↦ by simp [mem_Iio.1 hn])
      exact ((Real.continuous_sqrt.tendsto 0).comp hsq).congr (fun n ↦ Real.sqrt_sq (norm_nonneg _))
        |>.trans (by rw [Real.sqrt_zero])
  exact ⟨⟨U_B, (TauCeti.w1p0Submodule volume B 2).isClosed.mem_of_tendsto hvn_lim
    (Eventually.of_forall hvn_mem)⟩, hU_val, hU_grad⟩

/-- Testing `-Δu = G(u)` with the clamped truncation `min(max(u - t₁, 0), t₂ - t₁)` bounds the
shell Dirichlet energy `∫_{t₁ < uExt ≤ t₂} ‖∇uExt‖²` by `(t₂ - t₁) * ∫_{t₁ < uExt} G(uExt)`. -/
private lemma setIntegral_norm_gradient_sq_shell_le_sub_mul_mass
    {a : EuclideanSpace ℝ (Fin 2)} {R : ℝ} {G : ℝ → ℝ} {u uExt : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hG_nn : ∀ s, 0 ≤ G s) (h : IsWeakPoissonDisk a R u (G ∘ u))
    (huExt_eq : ∀ x ∈ Metric.closedBall a R, uExt x = u x) (huExt_c1 : ContDiff ℝ 1 uExt)
    (u₀ : TauCeti.W1p0 volume ⟨Metric.ball a R, Metric.isOpen_ball⟩ 2)
    (hU_val : TauCeti.W1p.value (u₀ : TauCeti.W1p volume ⟨Metric.ball a R, Metric.isOpen_ball⟩ 2)
      =ᵐ[volume.restrict (Metric.ball a R)] uExt)
    (hU_grad : TauCeti.W1p.gradient
      (u₀ : TauCeti.W1p volume ⟨Metric.ball a R, Metric.isOpen_ball⟩ 2)
      =ᵐ[volume.restrict (Metric.ball a R)] gradient uExt)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    ∫ x in {x ∈ Metric.ball a R | t₁ < uExt x ∧ uExt x ≤ t₂}, ‖gradient uExt x‖ ^ 2 ≤
      (t₂ - t₁) * ∫ x in {x ∈ Metric.ball a R | t₁ < uExt x}, G (uExt x) := by
  obtain ⟨-, -, -, -, hf_meas, ⟨M, hf_bdd⟩, -⟩ := (isWeakPoissonDisk_iff a R u (G ∘ u)).1 h
  let B : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball a R, Metric.isOpen_ball⟩
  have : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  let U_B : TauCeti.W1p volume B 2 := u₀
  have hf_memLp : MemLp (G ∘ u) 2 (volume.restrict B) :=
    MemLp.of_bound hf_meas.aestronglyMeasurable (max M 0)
      ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact (hf_bdd x hx).trans (le_max_left _ _))
  have hU_eq := energyFormH1_eq_setIntegral_of_isWeakPoissonDisk h huExt_eq Subset.rfl U_B hU_grad
    hf_memLp
  let v₁ := TauCeti.W1p.posPartAbove (by decide) ht₁ U_B
  let v₂ := TauCeti.W1p.posPartAbove (by decide) (ht₁.trans ht₁₂) U_B
  let w : TauCeti.W1p0 volume B 2 := ⟨v₁ - v₂, sub_mem
    (TauCeti.W1p.posPartAbove_mem_w1p0Submodule (by decide) ht₁ u₀.2)
    (TauCeti.W1p.posPartAbove_mem_w1p0Submodule (by decide) (ht₁.trans ht₁₂) u₀.2)⟩
  have hw_eq := hU_eq w
  rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral] at hw_eq
  let S := {x ∈ Metric.ball a R | t₁ < uExt x ∧ uExt x ≤ t₂}
  have hS_meas : MeasurableSet S := measurableSet_ball.inter
    ((measurableSet_lt measurable_const huExt_c1.continuous.measurable).inter
      (measurableSet_le huExt_c1.continuous.measurable measurable_const))
  have hLHS : ∫ x in B, TauCeti.PDE.matrixBilinearForm (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (TauCeti.W1p.gradient (w : TauCeti.W1p volume B 2) x) (TauCeti.W1p.gradient U_B x) =
      ∫ x in S, ‖gradient uExt x‖ ^ 2 := by
    rw [show S = (B : Set (EuclideanSpace ℝ (Fin 2))) ∩ S from
      (inter_eq_right.2 (sep_subset _ _)).symm, ← setIntegral_indicator hS_meas]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.gradient_sub v₁ v₂ ▸ Lp.coeFn_sub
        (TauCeti.W1p.gradient v₁) (TauCeti.W1p.gradient v₂),
      TauCeti.W1p.gradient_posPartAbove_ae (by decide) ht₁ U_B,
      TauCeti.W1p.gradient_posPartAbove_ae (by decide) (ht₁.trans ht₁₂) U_B,
      hU_val, hU_grad, ae_restrict_mem measurableSet_ball] with x hsub hg1 hg2 hv hg hxb
    rw [hsub, Pi.sub_apply, hg1, hg2, TauCeti.PDE.matrixBilinearForm_one_apply]
    have h1_iff : t₁ < TauCeti.W1p.value U_B x ↔ t₁ < uExt x := by rw [hv]
    have h2_iff : t₂ < TauCeti.W1p.value U_B x ↔ t₂ < uExt x := by rw [hv]
    by_cases ht1x : t₁ < TauCeti.W1p.value U_B x
    · have ht1x' := h1_iff.1 ht1x
      by_cases ht2x : t₂ < TauCeti.W1p.value U_B x
      · have hnS : x ∉ S := fun hs ↦ hs.2.2.not_gt (h2_iff.1 ht2x)
        simp [ht1x, ht2x, hnS]
      · have hxS : x ∈ S := ⟨hxb, ht1x', not_lt.1 (mt h2_iff.2 ht2x)⟩
        have hg' : TauCeti.W1p.gradient U_B x = gradient uExt x := hg
        rw [indicator_of_mem hxS,
          indicator_of_mem (show x ∈ {z | t₁ < TauCeti.W1p.value U_B z} from ht1x),
          indicator_of_notMem (show x ∉ {z | t₂ < TauCeti.W1p.value U_B z} from ht2x),
          sub_zero, hg', EuclideanSpace.norm_sq_eq]
        simp [dotProduct, Fin.sum_univ_two, sq]
    · have ht2x : ¬ t₂ < TauCeti.W1p.value U_B x := fun h2 ↦ ht1x (ht₁₂.trans_lt h2)
      have hnS : x ∉ S := fun hs ↦ mt h1_iff.2 ht1x hs.2.1
      simp [ht1x, ht2x, hnS]
  rw [hLHS] at hw_eq
  let Et := {x ∈ Metric.ball a R | t₁ < uExt x}
  have hEt_meas : MeasurableSet Et :=
    measurableSet_ball.inter (measurableSet_lt measurable_const huExt_c1.continuous.measurable)
  have hRHS_eq : ∫ x in Et, G (uExt x) = ∫ x in Et, (G ∘ u) x :=
    setIntegral_congr_fun hEt_meas fun x hx ↦ congrArg G (huExt_eq x (ball_subset_closedBall hx.1))
  rw [hw_eq, hRHS_eq, ← integral_const_mul,
    show Et = (B : Set (EuclideanSpace ℝ (Fin 2))) ∩ Et from
      (inter_eq_right.2 (sep_subset _ _)).symm,
    ← setIntegral_indicator hEt_meas]
  have hf_int : IntegrableOn (G ∘ u) (Metric.ball a R) volume :=
    hf_memLp.integrable one_le_two
  refine integral_mono_ae
    ((Lp.memLp (hf_memLp.toLp (G ∘ u))).integrable_mul
      (Lp.memLp (TauCeti.W1p.value (w : TauCeti.W1p volume B 2))))
    ((hf_int.const_mul (t₂ - t₁)).indicator hEt_meas) ?_
  filter_upwards [hf_memLp.coeFn_toLp, TauCeti.W1p.value_sub_ae v₁ v₂,
    TauCeti.W1p.value_posPartAbove_ae (by decide) ht₁ U_B,
    TauCeti.W1p.value_posPartAbove_ae (by decide) (ht₁.trans ht₁₂) U_B,
    hU_val, ae_restrict_mem measurableSet_ball] with x hfx hsub hv1 hv2 hv hxb
  rw [hfx, hsub, Pi.sub_apply, hv1, hv2, hv, Function.comp_apply]
  by_cases ht1x : t₁ < uExt x
  · have hmem : x ∈ Et := ⟨hxb, ht1x⟩
    rw [indicator_of_mem hmem, mul_comm (t₂ - t₁)]
    refine mul_le_mul_of_nonneg_left ?_ (hG_nn _)
    rw [max_eq_left (sub_nonneg.2 ht1x.le)]
    rcases le_total t₂ (uExt x) with ht2x | hxt2
    · rw [max_eq_left (sub_nonneg.2 ht2x)]; linarith
    · rw [max_eq_right (sub_nonpos.2 hxt2)]; linarith
  · have hnmem : x ∉ Et := fun hm ↦ ht1x hm.2
    have hxt1 : uExt x ≤ t₁ := not_lt.1 ht1x
    rw [indicator_of_notMem hnmem, max_eq_right (sub_nonpos.2 hxt1),
      max_eq_right (sub_nonpos.2 (hxt1.trans ht₁₂)), sub_self, mul_zero]

/-- Pointwise a.e. coarea differential inequality on `(0, ∞)`:
`P(t)² ≤ (-deriv s t) * m(t)`, where `s(t) = volume.real {x ∈ B | t < uExt x}` and
`m(t) = ∫ x in {x ∈ B | t < uExt x}, G (uExt x)`. -/
private lemma ae_perimeter_sq_le_neg_deriv_mul_mass
    {a : EuclideanSpace ℝ (Fin 2)} {R : ℝ} {G : ℝ → ℝ} {u uExt : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hG_nn : ∀ s, 0 ≤ G s) (hu_nn : ∀ x ∈ Metric.ball a R, 0 ≤ u x)
    (h : IsWeakPoissonDisk a R u (G ∘ u))
    (huExt_eq : ∀ x ∈ Metric.closedBall a R, uExt x = u x) (huExt_c1 : ContDiff ℝ 1 uExt)
    (u₀ : TauCeti.W1p0 volume ⟨Metric.ball a R, Metric.isOpen_ball⟩ 2)
    (hU_val : TauCeti.W1p.value (u₀ : TauCeti.W1p volume ⟨Metric.ball a R, Metric.isOpen_ball⟩ 2)
      =ᵐ[volume.restrict (Metric.ball a R)] uExt)
    (hU_grad : TauCeti.W1p.gradient
      (u₀ : TauCeti.W1p volume ⟨Metric.ball a R, Metric.isOpen_ball⟩ 2)
      =ᵐ[volume.restrict (Metric.ball a R)] gradient uExt) :
    ∀ᵐ t ∂volume.restrict (Ioi 0),
      (TauCeti.perimeter volume ⊤ {x ∈ Metric.ball a R | t < uExt x}).toReal ^ 2 ≤
        (-deriv (distributionFun (volume.restrict (Metric.ball a R))
            (TauCeti.W1p.value
              (u₀ : TauCeti.W1p volume ⟨Metric.ball a R, Metric.isOpen_ball⟩ 2))) t) *
        ∫ x in {x ∈ Metric.ball a R | t < uExt x}, G (uExt x) := by
  let B : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball a R, Metric.isOpen_ball⟩
  have hB_bdd : IsBounded (B : Set (EuclideanSpace ℝ (Fin 2))) := Metric.isBounded_ball
  have hu₀_nn : 0 ≤ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2)))]
      TauCeti.W1p.value (u₀ : TauCeti.W1p volume B 2) := by
    filter_upwards [hU_val, ae_restrict_mem measurableSet_ball] with x hv hxb
    rw [hv, huExt_eq x (ball_subset_closedBall hxb)]; exact hu_nn x hxb
  have hval_abs : (fun x ↦ |TauCeti.W1p.value (u₀ : TauCeti.W1p volume B 2) x|) =ᵐ[
      volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2)))] uExt := by
    filter_upwards [hU_val, hu₀_nn] with x hv hnn; rw [abs_of_nonneg hnn, hv]
  have hP_eq : ∀ t : ℝ, TauCeti.perimeter volume ⊤
      {x ∈ (B : Set (EuclideanSpace ℝ (Fin 2))) |
        t < |TauCeti.W1p.value (u₀ : TauCeti.W1p volume B 2) x|} =
      TauCeti.perimeter volume ⊤ {x ∈ Metric.ball a R | t < uExt x} := fun t ↦
    TauCeti.perimeter_congr_ae (ae_restrict_of_ae (TauCeti.ae_eq_set_sep_of_ae_eq hval_abs (t < ·)))
  let Q : ℝ → ℝ := fun t ↦
    (TauCeti.perimeter volume ⊤ {x ∈ (B : Set (EuclideanSpace ℝ (Fin 2))) |
        t < |TauCeti.W1p.value (u₀ : TauCeti.W1p volume B 2) x|}).toReal ^ (2 : ℝ≥0∞).toReal /
      (-deriv (distributionFun (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2))))
        (TauCeti.W1p.value (u₀ : TauCeti.W1p volume B 2))) t) ^ ((2 : ℝ≥0∞).toReal - 1)
  have hQ_int := (TauCeti.integrableOn_perimeter_rpow_div_neg_deriv_distributionFun
    (by norm_num : (1 : ℝ≥0∞) < 2) (by decide : (2 : ℝ≥0∞) ≠ ∞) hB_bdd u₀
    measurableSet_Ioi Subset.rfl).1
  have hQ_shell : ∀ {t₁ t₂ : ℝ}, 0 < t₁ → t₁ < t₂ →
      ∫ τ in Ioo t₁ t₂, Q τ ≤ (t₂ - t₁) *
        ∫ x in {x ∈ Metric.ball a R | t₁ < uExt x}, G (uExt x) := fun {t₁ t₂} ht₁ ht₁₂ ↦ by
    have h1 := TauCeti.setIntegral_perimeter_rpow_div_neg_deriv_distributionFun_le
      (by norm_num : (1 : ℝ≥0∞) < 2) (by decide : (2 : ℝ≥0∞) ≠ ∞) hB_bdd u₀
      (A := Ioo t₁ t₂) measurableSet_Ioo (fun τ hτ ↦ ht₁.trans hτ.1)
    refine h1.trans ((?_ : ∫ x in {x ∈ (B : Set _) |
          |TauCeti.W1p.value (u₀ : TauCeti.W1p volume B 2) x| ∈ Ioo t₁ t₂},
        ‖TauCeti.W1p.gradient (u₀ : TauCeti.W1p volume B 2) x‖ ^ (2 : ℝ≥0∞).toReal ≤
      ∫ x in {x ∈ Metric.ball a R | t₁ < uExt x ∧ uExt x ≤ t₂}, ‖gradient uExt x‖ ^ 2).trans
      (setIntegral_norm_gradient_sq_shell_le_sub_mul_mass hG_nn h huExt_eq huExt_c1
        u₀ hU_val hU_grad ht₁.le ht₁₂.le))
    rw [setIntegral_congr_set (TauCeti.ae_eq_set_sep_of_ae_eq hval_abs (· ∈ Ioo t₁ t₂))]
    have hg_eq : ∀ᵐ x ∂volume.restrict {x ∈ (B : Set _) | uExt x ∈ Ioo t₁ t₂},
        ‖TauCeti.W1p.gradient (u₀ : TauCeti.W1p volume B 2) x‖ ^ (2 : ℝ≥0∞).toReal =
          ‖gradient uExt x‖ ^ 2 :=
      (ae_restrict_of_ae_restrict_of_subset (sep_subset _ _) hU_grad).mono fun x hx ↦ by simp [hx]
    rw [integral_congr_ae hg_eq]
    obtain ⟨Mg, hMg⟩ := (isCompact_closedBall a R).exists_bound_of_continuousOn
      (huExt_c1.continuous_gradient one_ne_zero).continuousOn
    have hg_int : IntegrableOn (fun x ↦ ‖gradient uExt x‖ ^ 2) (Metric.ball a R) volume :=
      (integrableOn_const (C := max Mg 0 ^ 2) (hs := measure_ball_lt_top.ne)).mono'
        (((huExt_c1.continuous_gradient one_ne_zero).norm.pow 2).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_ball).mono fun x hx ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact sq_le_sq.2 (by
            rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (le_max_right _ _)]
            exact (hMg x (ball_subset_closedBall hx)).trans (le_max_left _ _)))
    exact setIntegral_mono_set (hg_int.mono_set (sep_subset _ _)) (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun x ⟨hx1, hx2, hx3⟩ ↦ ⟨hx1, hx2, hx3.le⟩)
  have hQ_ae : ∀ᵐ t ∂volume.restrict (Ioi 0),
      Q t ≤ ∫ x in {x ∈ Metric.ball a R | t < uExt x}, G (uExt x) := by
    have hN : ∀ N : ℕ, ∀ᵐ t, t ∈ Ioo (0 : ℝ) ((N : ℝ) + 1) →
        Q t ≤ ∫ x in {x ∈ Metric.ball a R | t < uExt x}, G (uExt x) := fun N ↦ by
      have hII : IntervalIntegrable Q volume 0 ((N : ℝ) + 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).2
          (hQ_int.mono_set Ioc_subset_Ioi_self)
      filter_upwards [hII.ae_hasDerivAt_integral] with t ht ht_mem
      have hd : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, Q τ) (Q t) t :=
        ht (by rw [uIcc_of_le (by positivity)]; exact Ioo_subset_Icc_self ht_mem) 0
          (by rw [uIcc_of_le (by positivity)]; exact ⟨le_rfl, by positivity⟩)
      refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsGT_le_nhdsNE t)) ?_
      filter_upwards [Ioo_mem_nhdsGT ht_mem.2] with t₂ ht₂
      rw [slope_def_field]
      have hsub_int : (∫ τ in (0 : ℝ)..t₂, Q τ) - (∫ τ in (0 : ℝ)..t, Q τ) =
          ∫ τ in Ioo t t₂, Q τ := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (hII.mono_set (by
            rw [uIcc_of_le ht_mem.1.le, uIcc_of_le (by positivity)]
            exact Icc_subset_Icc_right ht_mem.2.le))
          (hII.mono_set (by
            rw [uIcc_of_le ht₂.1.le, uIcc_of_le (by positivity)]
            exact Icc_subset_Icc ht_mem.1.le ht₂.2.le))
        rw [intervalIntegral.integral_of_le ht₂.1.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hadj
        linarith
      rw [hsub_int, div_le_iff₀ (sub_pos.2 ht₂.1), mul_comm]; exact hQ_shell ht_mem.1 ht₂.1
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [ae_all_iff.2 hN] with t ht ht_pos
    obtain ⟨N, hN_gt⟩ := exists_nat_gt t; exact ht N ⟨ht_pos, by linarith⟩
  filter_upwards [hQ_ae,
    TauCeti.ae_neg_deriv_distributionFun_pos_of_perimeter_pos
      (by norm_num : (1 : ℝ≥0∞) < 2) (by decide : (2 : ℝ≥0∞) ≠ ∞) hB_bdd u₀] with t ht hpos
  have hQt : Q t = (TauCeti.perimeter volume ⊤ {x ∈ Metric.ball a R | t < uExt x}).toReal ^ 2 /
      (-deriv (distributionFun (volume.restrict (Metric.ball a R))
        (TauCeti.W1p.value (u₀ : TauCeti.W1p volume B 2))) t) := by
    dsimp only [Q]
    rw [hP_eq t, show (2 : ℝ≥0∞).toReal = 2 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num,
      Real.rpow_two, Real.rpow_one]; rfl
  rw [hQt] at ht
  have hd_nn : 0 ≤ -deriv (distributionFun (volume.restrict (Metric.ball a R))
      (TauCeti.W1p.value (u₀ : TauCeti.W1p volume B 2))) t :=
    neg_nonneg.2 (TauCeti.deriv_distributionFun_nonpos hB_bdd u₀ t)
  rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
  · have hP0 : (TauCeti.perimeter volume ⊤ {x ∈ Metric.ball a R | t < uExt x}).toReal = 0 := by
      refine le_antisymm (le_of_not_gt fun hp ↦ ?_) ENNReal.toReal_nonneg
      have hp' := hpos (by rwa [hP_eq t])
      change 0 < -deriv (distributionFun (volume.restrict (Metric.ball a R)) _) t at hp'
      linarith
    rw [hP0, ← hd0]; simp
  · rw [div_le_iff₀ hd_pos, mul_comm] at ht; exact ht

/-- Diagonal-symmetry tail bound for any finite Borel measure `ν` on `ℝ`:
`2 * ∫ t, ν.real (Ioi t) ∂ν ≤ (ν.real univ) ^ 2`. -/
private lemma two_mul_integral_measureReal_Ioi_le_sq (ν : Measure ℝ) [IsFiniteMeasure ν] :
    2 * ∫ t, ν.real (Ioi t) ∂ν ≤ (ν.real univ) ^ 2 := by
  let T₁ : Set (ℝ × ℝ) := {p | p.1 < p.2}; let T₂ : Set (ℝ × ℝ) := {p | p.2 < p.1}
  have hT₁_m : MeasurableSet T₁ := measurableSet_lt measurable_fst measurable_snd
  have hT₂_m : MeasurableSet T₂ := measurableSet_lt measurable_snd measurable_fst
  have hdisj : Disjoint T₁ T₂ :=
    disjoint_left.2 fun p (h1 : p.1 < p.2) (h2 : p.2 < p.1) ↦ lt_asymm h1 h2
  have hprod₁ : (ν.prod ν) T₁ = ∫⁻ t, ν (Ioi t) ∂ν := by rw [Measure.prod_apply hT₁_m]; rfl
  have hswap : (ν.prod ν) T₂ = (ν.prod ν) T₁ := by
    rw [show T₂ = Prod.swap ⁻¹' T₁ from rfl, ← Measure.map_apply measurable_swap hT₁_m,
      Measure.prod_swap]
  have hle_enn : 2 * ∫⁻ t, ν (Ioi t) ∂ν ≤ ν univ * ν univ := by
    calc 2 * ∫⁻ t, ν (Ioi t) ∂ν = (ν.prod ν) T₁ + (ν.prod ν) T₂ := by rw [two_mul, hswap, hprod₁]
      _ = (ν.prod ν) (T₁ ∪ T₂) := (measure_union hdisj hT₂_m).symm
      _ ≤ (ν.prod ν) univ := measure_mono (subset_univ _)
      _ = ν univ * ν univ := by rw [← univ_prod_univ, Measure.prod_prod]
  have hanti : Antitone (fun t : ℝ ↦ ν.real (Ioi t)) :=
    fun a b hab ↦ measureReal_mono (Ioi_subset_Ioi hab)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ measureReal_nonneg)
    hanti.measurable.aestronglyMeasurable,
    show ∫⁻ t, ENNReal.ofReal (ν.real (Ioi t)) ∂ν = ∫⁻ t, ν (Ioi t) ∂ν from
      lintegral_congr fun t ↦ ofReal_measureReal (measure_ne_top ν _)]
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (measure_ne_top ν _) (measure_ne_top ν _)) hle_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_mul] at htr
  simpa [Measure.real_def, sq] using htr

/-- If `uExt ∈ C¹(ℝ²)` is nonnegative on `Metric.ball a R` and vanishes on `Metric.sphere a R`
(`0 < R`), then `∇uExt y = (-‖∇uExt y‖) • (R⁻¹ • (y - a))` at every `y ∈ Metric.sphere a R`. -/
private lemma gradient_eq_neg_norm_smul_unitNormal_on_sphere
    {a : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 < R) {uExt : EuclideanSpace ℝ (Fin 2) → ℝ}
    (huExt_c1 : ContDiff ℝ 1 uExt) (hu_nn : ∀ x ∈ Metric.ball a R, 0 ≤ uExt x)
    (hu_zero : ∀ y ∈ Metric.sphere a R, uExt y = 0)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ Metric.sphere a R) :
    gradient uExt y = (-‖gradient uExt y‖) • (R⁻¹ • (y - a)) := by
  let ν : EuclideanSpace ℝ (Fin 2) := R⁻¹ • (y - a)
  let τ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.rotQuarterFinTwoₗᵢ ν
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), mem_sphere_iff_norm.1 hy,
      inv_mul_cancel₀ hR.ne']
  have hν_sq : ν 0 ^ 2 + ν 1 ^ 2 = 1 := by
    have := congrArg (· ^ 2) hν_norm; rw [EuclideanSpace.norm_sq_eq] at this
    simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using this
  have hντ : ⟪ν, τ⟫_ℝ = 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, τ,
      EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_zero, EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_one]
    ring
  have hτ_norm : ‖τ‖ = 1 := by simpa [τ] using hν_norm
  have hu_d : HasFDerivAt uExt (innerSL ℝ (gradient uExt y)) y :=
    (huExt_c1.differentiable one_ne_zero y).hasFDerivAt.congr_fderiv (by
      ext v; rw [innerSL_apply_apply, ← toDual_apply_apply, toDual_gradient])
  have htang : ⟪gradient uExt y, τ⟫_ℝ = 0 := by
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ a + R • (Real.cos t • ν + Real.sin t • τ)
    have hγ0 : γ 0 = y := by simp [γ, ν, smul_smul, mul_inv_cancel₀ hR.ne']
    have hγ_sphere : ∀ t, γ t ∈ Metric.sphere a R := fun t ↦ by
      rw [mem_sphere_iff_norm, show γ t - a = R • (Real.cos t • ν + Real.sin t • τ) by simp [γ],
        norm_smul, Real.norm_of_nonneg hR.le]
      have h1 : ‖Real.cos t • ν + Real.sin t • τ‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul (Real.cos t) ν, norm_smul (Real.sin t) τ,
          Real.norm_eq_abs, Real.norm_eq_abs, hν_norm, hτ_norm, mul_one, mul_one, sq_abs, sq_abs,
          real_inner_smul_left, real_inner_smul_right, hντ]
        nlinarith [Real.cos_sq_add_sin_sq t]
      rw [show ‖Real.cos t • ν + Real.sin t • τ‖ = 1 by
        nlinarith [norm_nonneg (Real.cos t • ν + Real.sin t • τ)], mul_one]
    have hγ_d : HasDerivAt γ (R • τ) 0 := by
      have h1 := ((Real.hasDerivAt_cos 0).smul_const ν).add ((Real.hasDerivAt_sin 0).smul_const τ)
      convert (h1.const_smul R).const_add a using 1; simp
    have hcomp : HasDerivAt (uExt ∘ γ) (R * ⟪gradient uExt y, τ⟫_ℝ) 0 := by
      have h1 := (show HasFDerivAt uExt (innerSL ℝ (gradient uExt y)) (γ 0) by
        rwa [hγ0]).comp_hasDerivAt 0 hγ_d
      rwa [innerSL_apply_apply, real_inner_smul_right] at h1
    have hconst : HasDerivAt (uExt ∘ γ) 0 0 := by
      simpa [Function.comp_def, fun t ↦ hu_zero (γ t) (hγ_sphere t)] using
        hasDerivAt_const (0 : ℝ) (0 : ℝ)
    nlinarith [hcomp.unique hconst]
  have hrad_le : ⟪gradient uExt y, ν⟫_ℝ ≤ 0 := by
    let ρ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ y + t • ν
    have hρ_d : HasDerivAt ρ ν 0 := by
      simpa [ρ, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const ν).const_add y
    have hcomp : HasDerivAt (uExt ∘ ρ) ⟪gradient uExt y, ν⟫_ℝ 0 := by
      have h1 := (show HasFDerivAt uExt (innerSL ℝ (gradient uExt y)) (ρ 0) by
        simpa [ρ] using hu_d).comp_hasDerivAt 0 hρ_d
      rwa [innerSL_apply_apply] at h1
    have hlim := (hasDerivAt_iff_tendsto_slope_zero.1 hcomp).mono_left
      (nhdsWithin_mono 0 fun t (ht : t ∈ Iio (0 : ℝ)) ↦ ne_of_lt ht)
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 hR)] with t ⟨ht1, ht2⟩
    have hy_sub : y - a = R • ν := by simp [ν, smul_smul, mul_inv_cancel₀ hR.ne']
    have hmem : ρ t ∈ Metric.ball a R := by
      rw [mem_ball, dist_eq_norm, show ρ t - a = (R + t) • ν by
        rw [show ρ t - a = (y - a) + t • ν by simp only [ρ]; abel, hy_sub, add_smul],
        norm_smul, Real.norm_of_nonneg (by linarith), hν_norm, mul_one]; linarith
    rw [zero_add, smul_eq_mul, Function.comp_apply, Function.comp_apply, show ρ 0 = y by simp [ρ],
      hu_zero y hy, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.2 ht2.le) (hu_nn _ hmem)
  have hpyth : ‖gradient uExt y‖ ^ 2 =
      ⟪gradient uExt y, ν⟫_ℝ ^ 2 + ⟪gradient uExt y, τ⟫_ℝ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Real.norm_eq_abs, sq_abs,
      show τ 0 = -ν 1 by simp [τ, EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_zero],
      show τ 1 = ν 0 by simp [τ, EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_one]]
    nlinarith [hν_sq]
  have hrad : ⟪gradient uExt y, ν⟫_ℝ = -‖gradient uExt y‖ := by
    rw [htang, zero_pow two_ne_zero, add_zero] at hpyth
    nlinarith [norm_nonneg (gradient uExt y)]
  have hdecomp : gradient uExt y = ⟪gradient uExt y, ν⟫_ℝ • ν + ⟪gradient uExt y, τ⟫_ℝ • τ := by
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, τ,
        EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_zero,
        EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_one]
    · linear_combination -(gradient uExt y 0) * hν_sq
    · linear_combination -(gradient uExt y 1) * hν_sq
  conv_lhs => rw [hdecomp, htang, zero_smul, add_zero, hrad]

/-- Polar variance identity on `Metric.sphere a R`: for any continuous `g : ℝ² → ℝ` and `0 < R`,
`(∫_{sphere a R} g)² ≤ 2π R ∫_{sphere a R} g²`, with equality forcing `g` to equal its circular
average `(2π R)⁻¹ ∫_{sphere a R} g` everywhere on `Metric.sphere a R`. -/
private lemma sphere_cauchy_schwarz_and_eq_const_of_continuous
    {a : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 < R)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : Continuous g) :
    let c := (2 * Real.pi * R)⁻¹ * ∫ y in Metric.sphere a R, g y ∂μHE[1]
    (∫ y in Metric.sphere a R, g y ∂μHE[1]) ^ 2 ≤
        2 * Real.pi * R * ∫ y in Metric.sphere a R, g y ^ 2 ∂μHE[1] ∧
      ((∫ y in Metric.sphere a R, g y ∂μHE[1]) ^ 2 =
          2 * Real.pi * R * ∫ y in Metric.sphere a R, g y ^ 2 ∂μHE[1] →
        ∀ y ∈ Metric.sphere a R, g y = c) := by
  intro c
  let ψ : ℝ → ℝ := fun θ ↦ g (a + R • InnerProductSpace.polarUnitVec θ)
  have hψ_cont : Continuous ψ :=
    hg.comp (continuous_const.add
      ((InnerProductSpace.contDiff_polarUnitVec (n := 0)).continuous.const_smul R))
  have hI1 : ∫ y in Metric.sphere a R, g y ∂μHE[1] = R * ∫ θ in (0 : ℝ)..(2 * Real.pi), ψ θ :=
    setIntegral_sphere_eq_mul_intervalIntegral_polarUnitVec a hR g
  have hI2 : ∫ y in Metric.sphere a R, g y ^ 2 ∂μHE[1] =
      R * ∫ θ in (0 : ℝ)..(2 * Real.pi), ψ θ ^ 2 :=
    setIntegral_sphere_eq_mul_intervalIntegral_polarUnitVec a hR (fun y ↦ g y ^ 2)
  have hc_eq : c = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ψ θ := by
    dsimp only [c]; rw [hI1]; field_simp [hR.ne', Real.pi_ne_zero]
  have hvar : 2 * Real.pi * R * (∫ y in Metric.sphere a R, g y ^ 2 ∂μHE[1]) -
      (∫ y in Metric.sphere a R, g y ∂μHE[1]) ^ 2 =
      2 * Real.pi * R ^ 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), (ψ θ - c) ^ 2 := by
    have hexp : (fun θ ↦ (ψ θ - c) ^ 2) = fun θ ↦ (ψ θ ^ 2 - 2 * c * ψ θ) + c ^ 2 :=
      funext fun θ ↦ by ring
    have hi2 : IntervalIntegrable (fun θ ↦ ψ θ ^ 2) volume 0 (2 * Real.pi) :=
      (hψ_cont.pow 2).intervalIntegrable _ _
    have hi1 : IntervalIntegrable ψ volume 0 (2 * Real.pi) := hψ_cont.intervalIntegrable _ _
    rw [hexp, intervalIntegral.integral_add (hi2.sub (hi1.const_mul (2 * c)))
        intervalIntegrable_const,
      intervalIntegral.integral_sub hi2 (hi1.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, hI1, hI2, hc_eq]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hpi]; ring
  have hvar_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (ψ θ - c) ^ 2 :=
    intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦ sq_nonneg _
  refine ⟨by nlinarith [hvar, hvar_nn, show 0 < 2 * Real.pi * R ^ 2 by positivity],
    fun heq y hy ↦ ?_⟩
  have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), (ψ θ - c) ^ 2 = 0 := by
    have hpos : 0 < 2 * Real.pi * R ^ 2 := by positivity
    nlinarith [hvar, heq]
  have hψ_eq : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ψ θ = c := by
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hint0
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun θ ↦ sq_nonneg (ψ θ - c))
      ((hψ_cont.sub continuous_const).pow 2).integrableOn_Ioc).1 hint0
    intro θ hθ; by_contra hne
    have hpos : 0 < (ψ θ - c) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hne)
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.1
      (isOpen_lt continuous_const ((hψ_cont.sub continuous_const).pow 2)) θ hpos
    let V := Ioo (0 : ℝ) (2 * Real.pi) ∩ {t | 0 < (ψ t - c) ^ 2}
    have hV_open : IsOpen V :=
      isOpen_Ioo.inter (isOpen_lt continuous_const ((hψ_cont.sub continuous_const).pow 2))
    let m : ℝ := min (δ / 2) (Real.pi / 2)
    have hm_pos : 0 < m := lt_min (half_pos hδ) (by positivity)
    have hm_pi : m ≤ Real.pi / 2 := min_le_right _ _
    have hm_δ : m < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    let θ' := if θ ≤ Real.pi then θ + m else θ - m
    have hV_ne : V.Nonempty := ⟨θ', ⟨by
      dsimp only [θ']; split_ifs <;> linarith [hθ.1, Real.pi_pos], by
      dsimp only [θ']; split_ifs <;> linarith [hθ.2, Real.pi_pos]⟩,
      hδ_sub (mem_ball.2 (by
        dsimp only [θ']; split_ifs <;> simp [abs_of_pos hm_pos, hm_δ]))⟩
    have hV_null : volume V = 0 := by
      have h0 : ∀ᵐ t ∂volume.restrict V, False := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
            (inter_subset_left.trans Ioo_subset_Ioc_self) hae0,
          ae_restrict_mem hV_open.measurableSet] with t ht0 htV
        exact (show 0 < (ψ t - c) ^ 2 from htV.2).ne' ht0
      rwa [ae_iff, not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at h0
    exact (hV_open.measure_pos volume hV_ne).ne' hV_null
  let z : ℂ := ⟨(y - a) 0, (y - a) 1⟩
  have hz_norm : ‖z‖ = R := by
    have hsq : ‖z‖ ^ 2 = ‖y - a‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq]
      simp [z, Fin.sum_univ_two, sq]
    rw [mem_sphere_iff_norm.1 hy] at hsq; nlinarith [norm_nonneg z, hR]
  let θ := if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi
  have hθ_mem : θ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    dsimp only [θ]; split_ifs with h0
    · exact ⟨h0, (Complex.arg_le_pi z).trans (by linarith [Real.pi_pos])⟩
    · exact ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩
  have hy_eq : a + R • InnerProductSpace.polarUnitVec θ = y := by
    have hcos : Real.cos θ = Real.cos (Complex.arg z) := by
      dsimp only [θ]; split_ifs <;> simp [Real.cos_add_two_pi]
    have hsin : Real.sin θ = Real.sin (Complex.arg z) := by
      dsimp only [θ]; split_ifs <;> simp [Real.sin_add_two_pi]
    ext i; fin_cases i
    · have hc := Complex.norm_mul_cos_arg z; rw [hz_norm] at hc
      change a 0 + R * Real.cos θ = y 0
      rw [hcos]; have : (y - a) 0 = y 0 - a 0 := rfl; linarith
    · have hs := Complex.norm_mul_sin_arg z; rw [hz_norm] at hs
      change a 1 + R * Real.sin θ = y 1
      rw [hsin]; have : (y - a) 1 = y 1 - a 1 := rfl; linarith
  simpa [ψ, hy_eq] using hψ_eq θ hθ_mem

/-- Lions' mass-square / Pohozaev sandwich: proves both boundary gradient constancy on
`Metric.sphere a R` and zero Fraenkel asymmetry of `{x ∈ Metric.ball a R | t < u x}` for a.e.
`t ∈ (0, ∞)` with `0 < G t`. -/
private lemma sphere_gradient_const_and_ae_asymmetry_zero
    {a : EuclideanSpace ℝ (Fin 2)} {R : ℝ} {G : ℝ → ℝ}
    (hG_meas : Measurable G) (hG_nn : ∀ s, 0 ≤ G s)
    (hG_bdd : ∀ M > 0, ∃ C, ∀ s ∈ Set.Icc 0 M, G s ≤ C)
    {u uExt : EuclideanSpace ℝ (Fin 2) → ℝ} (hu_nn : ∀ x ∈ Metric.ball a R, 0 ≤ u x)
    (h : IsWeakPoissonDisk a R u (G ∘ u))
    (huExt_eq : ∀ x ∈ Metric.closedBall a R, uExt x = u x) (huExt_c1 : ContDiff ℝ 1 uExt) :
    (∃ c ≥ 0, (2 * Real.pi * R * c = ∫ x in Metric.ball a R, G (u x)) ∧
      ∀ y ∈ Metric.sphere a R, gradient uExt y = (-c) • (R⁻¹ • (y - a))) ∧
    (∀ᵐ t ∂volume.restrict (Ioi 0), 0 < G t →
      PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry volume
        {x ∈ Metric.ball a R | t < u x} = 0) := by
  obtain ⟨hR, -, hu_cont, hu_zero, -⟩ := (isWeakPoissonDisk_iff a R u (G ∘ u)).1 h
  let B : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball a R, Metric.isOpen_ball⟩
  have hB_bdd : IsBounded (B : Set (EuclideanSpace ℝ (Fin 2))) := Metric.isBounded_ball
  have : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨u₀, hU_val, hU_grad⟩ := exists_w1p0_of_isWeakPoissonDisk h hu_nn huExt_eq huExt_c1
  have hu₀_nn : 0 ≤ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2)))]
      TauCeti.W1p.value (u₀ : TauCeti.W1p volume B 2) := by
    filter_upwards [hU_val, ae_restrict_mem measurableSet_ball] with x hv hxb
    rw [hv, huExt_eq x (ball_subset_closedBall hxb)]; exact hu_nn x hxb
  have hval_abs : (fun x ↦ |TauCeti.W1p.value (u₀ : TauCeti.W1p volume B 2) x|) =ᵐ[
      volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2)))] uExt := by
    filter_upwards [hU_val, hu₀_nn] with x hv hnn; rw [abs_of_nonneg hnn, hv]
  obtain ⟨M₀, hM₀_bd⟩ := (isCompact_closedBall a R).exists_bound_of_continuousOn hu_cont
  let M₁ : ℝ := max M₀ 0 + 1
  have hM₁_pos : 0 < M₁ := by positivity
  obtain ⟨C₀, hC₀⟩ := hG_bdd M₁ hM₁_pos
  let C : ℝ := max C₀ 0
  have hG_C : ∀ s ∈ Icc 0 M₁, G s ≤ C := fun s hs ↦ (hC₀ s hs).trans (le_max_left _ _)
  have hu_rng : ∀ x ∈ Metric.ball a R, uExt x ∈ Icc 0 M₁ := fun x hx ↦ by
    rw [huExt_eq x (ball_subset_closedBall hx)]
    have hbd : |u x| ≤ M₀ := by
      simpa [Real.norm_eq_abs] using hM₀_bd x (ball_subset_closedBall hx)
    exact ⟨hu_nn x hx, (le_abs_self _).trans ((hbd.trans (le_max_left _ _)).trans (by linarith))⟩
  let E_set : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun t ↦ {x ∈ Metric.ball a R | t < uExt x}
  have hE_meas : ∀ t, MeasurableSet (E_set t) := fun t ↦
    measurableSet_ball.inter (measurableSet_lt measurable_const huExt_c1.continuous.measurable)
  have hE_ne_top : ∀ t, volume (E_set t) ≠ ⊤ := fun t ↦
    ((measure_mono (sep_subset _ _)).trans_lt measure_ball_lt_top).ne
  have hE_eq : ∀ t, E_set t = {x ∈ Metric.ball a R | t < u x} := fun t ↦ by
    ext x; simp only [E_set, mem_ofPred_eq]; refine and_congr_right fun hx ↦ ?_
    rw [huExt_eq x (ball_subset_closedBall hx)]
  have hE_empty : ∀ {t : ℝ}, M₁ ≤ t → E_set t = ∅ := fun {t} ht ↦ by
    ext x; simp only [E_set, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
    exact fun hx ↦ (hu_rng x hx).2.trans ht
  have hint_GuExt : ∀ {s : Set (EuclideanSpace ℝ (Fin 2))},
      s ⊆ Metric.ball a R → MeasurableSet s → IntegrableOn (fun x ↦ G (uExt x)) s volume :=
    fun {s} hs hsm ↦ (integrableOn_const (C := C)
      (hs := ((measure_mono hs).trans_lt measure_ball_lt_top).ne)).mono'
      (hG_meas.comp huExt_c1.continuous.measurable).aestronglyMeasurable
      ((ae_restrict_mem hsm).mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hG_nn _)]; exact hG_C _ (hu_rng x (hs hx)))
  let sFun : ℝ → ℝ := distributionFun (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2))))
    (TauCeti.W1p.value (u₀ : TauCeti.W1p volume B 2))
  have hsFun_eq : ∀ t : ℝ, sFun t = volume.real (E_set t) := fun t ↦ by
    dsimp only [sFun]
    rw [TauCeti.distributionFun_restrict_eq_of_nonneg hu₀_nn t]
    exact measureReal_congr (TauCeti.ae_eq_set_sep_of_ae_eq hU_val (t < ·))
  have hsFun_anti : Antitone sFun := fun t₁ t₂ h12 ↦ by
    rw [hsFun_eq, hsFun_eq]
    exact measureReal_mono (fun x hx ↦ ⟨hx.1, h12.trans_lt hx.2⟩) (hE_ne_top t₁)
  let PFun : ℝ → ℝ := fun t ↦ (TauCeti.perimeter volume ⊤ (E_set t)).toReal
  let mFun : ℝ → ℝ := fun t ↦ ∫ x in E_set t, G (uExt x)
  have hmFun_eq : ∀ t, mFun t = ∫ x in {x ∈ Metric.ball a R | t < u x}, G (u x) := fun t ↦ by
    simp only [mFun, ← hE_eq t]
    exact setIntegral_congr_fun (hE_meas t)
      fun x hx ↦ congrArg G (huExt_eq x (ball_subset_closedBall hx.1))
  -- Planar quantitative isoperimetric bound `4π s(t) (1 + 2 α(E_t)² / C_FMP) ≤ P(t)²`.
  have hP_fin_ae : ∀ᵐ t ∂volume.restrict (Ioi 0), TauCeti.perimeter volume ⊤ (E_set t) < ∞ := by
    filter_upwards [TauCeti.ae_perimeter_setOf_lt_abs_lt_top_Ioi (by decide : (2 : ℝ≥0∞) ≠ ∞)
      hB_bdd u₀] with t ht
    change TauCeti.perimeter volume ⊤ {x ∈ (B : Set _) | t < uExt x} < ∞
    rwa [← TauCeti.perimeter_congr_ae
      (ae_restrict_of_ae (TauCeti.ae_eq_set_sep_of_ae_eq hval_abs (t < ·)))]
  have hball_vol : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal Real.pi_nonneg]
  have hisop_ae : ∀ᵐ t ∂volume.restrict (Ioi 0),
      4 * Real.pi * sFun t *
          (1 + 2 * PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry volume (E_set t) ^ 2 /
            PaperLib.Geometry.MeasureTheory.fmpIsoperimetricConst 2) ≤
        PFun t ^ 2 := by
    filter_upwards [hP_fin_ae] with t hPfin
    have hfmp := PaperLib.Geometry.MeasureTheory.quantitativeIsoperimetricFMP_sq_toReal
      (by decide : 2 ≤ 2) (hE_meas t).nullMeasurableSet (hE_ne_top t) hPfin.ne
    have hbase : ((2 : ℕ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ^
          ((2 : ℕ) : ℝ)⁻¹ * (volume.real (E_set t)) ^ (((2 : ℕ) - 1 : ℝ) / (2 : ℕ))) ^ 2 =
        4 * Real.pi * sFun t := by
      rw [Nat.cast_ofNat, hball_vol, show ((2 : ℝ) - 1) / 2 = (2 : ℝ)⁻¹ by norm_num, hsFun_eq t,
        mul_pow, mul_pow, ← Real.rpow_natCast (Real.pi ^ (2 : ℝ)⁻¹) 2,
        ← Real.rpow_natCast (volume.real (E_set t) ^ (2 : ℝ)⁻¹) 2,
        ← Real.rpow_mul Real.pi_nonneg, ← Real.rpow_mul measureReal_nonneg]
      norm_num
    rwa [hbase] at hfmp
  have h4s_le_P_ae : ∀ᵐ t ∂volume.restrict (Ioi 0), 4 * Real.pi * sFun t ≤ PFun t ^ 2 := by
    filter_upwards [hisop_ae] with t ht
    have hfmp_pos : 0 < PaperLib.Geometry.MeasureTheory.fmpIsoperimetricConst 2 :=
      PaperLib.Geometry.MeasureTheory.fmpIsoperimetricConst_pos (by decide)
    have hextra :
        0 ≤ 2 * PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry volume (E_set t) ^ 2 /
          PaperLib.Geometry.MeasureTheory.fmpIsoperimetricConst 2 :=
      div_nonneg (by positivity) hfmp_pos.le
    have hs_nn : 0 ≤ sFun t := by rw [hsFun_eq]; exact measureReal_nonneg
    calc 4 * Real.pi * sFun t
        = 4 * Real.pi * sFun t * 1 := (mul_one _).symm
      _ ≤ 4 * Real.pi * sFun t *
            (1 + 2 * PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry volume (E_set t) ^ 2 /
              PaperLib.Geometry.MeasureTheory.fmpIsoperimetricConst 2) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hextra) (by positivity)
      _ ≤ PFun t ^ 2 := ht
  have hlayer : ∫ t in Ioi (0 : ℝ), G t * sFun t =
      ∫ x in Metric.ball a R, (∫ t in (0 : ℝ)..(u x), G t) := by
    have hGs_nn : ∀ t, 0 ≤ G t * sFun t := fun t ↦ by
      rw [hsFun_eq]; exact mul_nonneg (hG_nn t) measureReal_nonneg
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hGs_nn)
      (hG_meas.mul hsFun_anti.measurable).aestronglyMeasurable]
    have hHu_nn : ∀ x ∈ Metric.ball a R, 0 ≤ ∫ t in (0 : ℝ)..(u x), G t := fun x hx ↦
      intervalIntegral.integral_nonneg (hu_nn x hx) fun t _ ↦ hG_nn t
    have hG_Icc : IntegrableOn G (Icc 0 M₁) volume :=
      (integrableOn_const (C := C) (hs := measure_Icc_lt_top.ne)).mono'
        hG_meas.aestronglyMeasurable ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hG_nn s)]; exact hG_C s hs)
    have hH_cont : ContinuousOn (fun s ↦ ∫ t in (0 : ℝ)..s, G t) (Icc 0 M₁) := fun s hs ↦
      (intervalIntegral.continuousOn_primitive_interval
        (by rwa [uIcc_of_le hM₁_pos.le]) s (by rwa [uIcc_of_le hM₁_pos.le])).mono Icc_subset_uIcc
    have hHu_m : AEStronglyMeasurable (fun x ↦ ∫ t in (0 : ℝ)..(u x), G t)
        (volume.restrict (Metric.ball a R)) :=
      (hH_cont.comp (hu_cont.mono ball_subset_closedBall) fun x hx ↦ by
        rw [← huExt_eq x (ball_subset_closedBall hx)]; exact hu_rng x hx).aestronglyMeasurable
        measurableSet_ball
    rw [integral_eq_lintegral_of_nonneg_ae ((ae_restrict_mem measurableSet_ball).mono hHu_nn) hHu_m]
    congr 1
    have hswap : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (G t * sFun t) =
        ∫⁻ x in Metric.ball a R, ∫⁻ t in Ioi (0 : ℝ),
          {x : EuclideanSpace ℝ (Fin 2) | t < uExt x}.indicator
            (fun _ ↦ ENNReal.ofReal (G t)) x := by
      calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (G t * sFun t)
          = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (G t) * volume (E_set t) := by
            refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
            rw [hsFun_eq t, ENNReal.ofReal_mul (hG_nn t), ofReal_measureReal (hE_ne_top t)]
        _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x in Metric.ball a R,
              {x : EuclideanSpace ℝ (Fin 2) | t < uExt x}.indicator
                (fun _ ↦ ENNReal.ofReal (G t)) x := by
            refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
            have hm_lt : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | t < uExt x} :=
              measurableSet_lt measurable_const huExt_c1.continuous.measurable
            rw [lintegral_indicator hm_lt, lintegral_const, Measure.restrict_restrict hm_lt,
              Measure.restrict_apply_univ, inter_comm]; rfl
        _ = _ := lintegral_lintegral_swap
            ((ENNReal.measurable_ofReal.comp (hG_meas.comp measurable_fst)).indicator
              (measurableSet_lt measurable_fst (huExt_c1.continuous.measurable.comp measurable_snd))
              |>.aemeasurable)
    rw [hswap]
    refine setLIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
    have hux_eq : uExt x = u x := huExt_eq x (ball_subset_closedBall hx)
    have hux_nn : 0 ≤ u x := hu_nn x hx
    have hind : (fun t : ℝ ↦ {z : EuclideanSpace ℝ (Fin 2) | t < uExt z}.indicator
        (fun _ ↦ ENNReal.ofReal (G t)) x) =
        (Iio (u x)).indicator (fun t ↦ ENNReal.ofReal (G t)) := by
      ext t; by_cases ht : t < u x <;> simp [ht, hux_eq, mem_Iio]
    have hG_Ioo : IntegrableOn G (Ioo 0 (u x)) volume :=
      hG_Icc.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (hux_eq ▸ (hu_rng x hx).2)))
    rw [hind, lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, intervalIntegral.integral_of_le hux_nn, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t ↦ hG_nn t) hG_Ioo.aestronglyMeasurable,
      ENNReal.ofReal_toReal]
    exact (hG_Ioo.hasFiniteIntegral.trans_eq' (setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
      rw [Real.eNorm_eq_ofReal (hG_nn t)])).ne
  let μ_u : Measure ℝ := (volume.restrict (Metric.ball a R)).map uExt
  have : IsFiniteMeasure μ_u := Measure.isFiniteMeasure_map _ _
  let F_u : ℝ → ℝ := fun t ↦ μ_u.real (Iic t)
  have hFu_eq : ∀ t, F_u t = volume.real (Metric.ball a R) - sFun t := fun t ↦ by
    have h1 : μ_u (Iic t) + μ_u (Ioi t) = μ_u univ := by
      rw [← measure_union (disjoint_left.2 fun (s : ℝ) (h1 : s ≤ t) (h2 : t < s) ↦ h2.not_ge h1)
          measurableSet_Ioi, Iic_union_Ioi]
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_add (measure_ne_top μ_u _) (measure_ne_top μ_u _)] at h2
    have h3 : μ_u.real (Ioi t) = sFun t := by
      rw [hsFun_eq, Measure.real_def, Measure.map_apply huExt_c1.continuous.measurable
        measurableSet_Ioi, Measure.restrict_apply' measurableSet_ball, Measure.real_def, inter_comm]
      rfl
    have h4 : μ_u.real univ = volume.real (Metric.ball a R) := by
      rw [Measure.real_def, Measure.map_apply huExt_c1.continuous.measurable MeasurableSet.univ,
        preimage_univ, Measure.restrict_apply_univ]; rfl
    change μ_u.real (Iic t) + μ_u.real (Ioi t) = μ_u.real univ at h2; linarith
  let F_st : StieltjesFunction ℝ :=
    { toFun := F_u
      mono' := fun _ _ h12 ↦ measureReal_mono (Iic_subset_Iic.2 h12)
      right_continuous' := fun t ↦
        (continuousWithinAt_const.sub (continuousWithinAt_distributionFun_Ici
          (volume.restrict (B : Set (EuclideanSpace ℝ (Fin 2))))
          (⇑(TauCeti.W1p.value (u₀ : TauCeti.W1p volume B 2))) t)).congr
          (fun s _ ↦ hFu_eq s) (hFu_eq t) }
  have hF_bot : Tendsto F_st atBot (𝓝 0) :=
    tendsto_const_nhds.congr' <| (eventually_lt_atBot (0 : ℝ)).mono fun t (ht : t < 0) ↦ by
      change 0 = μ_u.real (Iic t); symm
      have hem : uExt ⁻¹' Iic t ∩ Metric.ball a R = ∅ := by
        ext x; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false,
          not_and]; intro hxt hxb; linarith [(hu_rng x hxb).1]
      rw [Measure.real_def, Measure.map_apply huExt_c1.continuous.measurable measurableSet_Iic,
        Measure.restrict_apply' measurableSet_ball, hem, measure_empty, ENNReal.toReal_zero]
  have hF_top : Tendsto F_st atTop (𝓝 (volume.real (Metric.ball a R))) :=
    tendsto_const_nhds.congr' <| (eventually_ge_atTop M₁).mono fun t (ht : M₁ ≤ t) ↦ by
      change volume.real (Metric.ball a R) = F_u t
      rw [hFu_eq t, hsFun_eq t, hE_empty ht, measureReal_empty, sub_zero]
  have : IsFiniteMeasure F_st.measure :=
    ⟨by rw [StieltjesFunction.measure_univ F_st hF_bot hF_top]; exact ENNReal.ofReal_lt_top⟩
  have hF_meas_eq : F_st.measure = μ_u := Measure.ext_of_Iic F_st.measure μ_u fun t ↦ by
    rw [StieltjesFunction.measure_Iic F_st hF_bot, sub_zero]
    exact ofReal_measureReal (measure_ne_top μ_u _)
  have hrn_ae : ∀ᵐ t : ℝ, -deriv sFun t = (μ_u.rnDeriv volume t).toReal :=
    F_st.ae_hasDerivAt.mono fun t ht ↦ by
      rw [hF_meas_eq] at ht
      have hd : deriv (F_st : ℝ → ℝ) t = -deriv sFun t := by
        rw [show (F_st : ℝ → ℝ) = fun τ ↦ volume.real (Metric.ball a R) - sFun τ from funext hFu_eq,
          deriv_const_sub]
      linarith [ht.deriv]
  let g_enn : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (G t)
  have hg_enn_m : Measurable g_enn := ENNReal.measurable_ofReal.comp hG_meas
  let ν : Measure ℝ := (μ_u.restrict (Ioi 0)).withDensity g_enn
  have hν_univ_lt : ν univ < ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ t in Ioi (0 : ℝ), g_enn t ∂μ_u ≤ ∫⁻ _, ENNReal.ofReal C ∂μ_u :=
          (setLIntegral_le_lintegral _ _).trans (lintegral_mono_ae <| by
            rw [ae_map_iff huExt_c1.continuous.measurable.aemeasurable
              (measurableSet_le hg_enn_m measurable_const)]
            exact (ae_restrict_mem measurableSet_ball).mono fun x hx ↦
              ENNReal.ofReal_le_ofReal (hG_C _ (hu_rng x hx)))
      _ = ENNReal.ofReal C * μ_u univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ_u _)
  have : IsFiniteMeasure ν := ⟨hν_univ_lt⟩
  have hm_eq_ν : ∀ {t : ℝ}, 0 ≤ t → mFun t = ν.real (Ioi t) := fun {t} ht ↦ by
    rw [Measure.real_def, withDensity_apply _ measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi ht),
      setLIntegral_map measurableSet_Ioi hg_enn_m huExt_c1.continuous.measurable,
      Measure.restrict_restrict (huExt_c1.continuous.measurable measurableSet_Ioi),
      show uExt ⁻¹' Ioi t ∩ Metric.ball a R = E_set t by ext x; simp [E_set, and_comm]]
    rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ hG_nn _)
      (hint_GuExt (sep_subset _ _) (hE_meas t)).aestronglyMeasurable]
  have hν_univ_le : ν.real univ ≤ ∫ x in Metric.ball a R, G (u x) := by
    have h0 : ν univ = ν (Ioi 0) := by
      rw [withDensity_apply _ MeasurableSet.univ, withDensity_apply _ measurableSet_Ioi,
        Measure.restrict_univ, Measure.restrict_restrict measurableSet_Ioi, inter_self]
    rw [show ν.real univ = mFun 0 by rw [hm_eq_ν le_rfl, Measure.real_def, Measure.real_def, h0],
      hmFun_eq 0]
    have hint : IntegrableOn (G ∘ u) (Metric.ball a R) volume :=
      (hint_GuExt Subset.rfl measurableSet_ball).congr_fun
        (fun x hx ↦ congrArg G (huExt_eq x (ball_subset_closedBall hx))) measurableSet_ball
    exact setIntegral_mono_set hint (ae_of_all _ fun x ↦ hG_nn (u x))
      (Eventually.of_forall fun x hx ↦ hx.1)
  have hm_anti : Antitone mFun := fun t₁ t₂ h12 ↦
    setIntegral_mono_set (hint_GuExt (sep_subset _ _) (hE_meas t₁))
      (ae_of_all _ fun x ↦ hG_nn (uExt x))
      (Eventually.of_forall fun x hx ↦ ⟨hx.1, h12.trans_lt hx.2⟩)
  have hRHS_chain : ∫ t in Ioi (0 : ℝ), G t * (-deriv sFun t) * mFun t ≤
      (1 / 2 : ℝ) * (∫ x in Metric.ball a R, G (u x)) ^ 2 := by
    have hnn_int : ∀ t, 0 ≤ G t * (-deriv sFun t) * mFun t := fun t ↦
      mul_nonneg (mul_nonneg (hG_nn t)
        (neg_nonneg.2 (TauCeti.deriv_distributionFun_nonpos hB_bdd u₀ t)))
        (integral_nonneg fun x ↦ hG_nn (uExt x))
    have hmeas_int : AEStronglyMeasurable (fun t ↦ G t * (-deriv sFun t) * mFun t)
        (volume.restrict (Ioi 0)) :=
      ((hG_meas.aestronglyMeasurable.mul
        (TauCeti.integrable_neg_deriv_distributionFun hB_bdd u₀).aestronglyMeasurable).mul
          hm_anti.measurable.aestronglyMeasurable).restrict
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn_int) hmeas_int]
    let tail_enn : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (ν.real (Ioi t))
    have htail_m : Measurable tail_enn := ENNReal.measurable_ofReal.comp
      (Antitone.measurable (f := fun t : ℝ ↦ ν.real (Ioi t))
        fun a b hab ↦ measureReal_mono (Ioi_subset_Ioi hab))
    have hle_lint : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (G t * (-deriv sFun t) * mFun t) ≤
        ∫⁻ t, tail_enn t ∂ν := by
      have hcongr_ae : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
          ENNReal.ofReal (G t * (-deriv sFun t) * mFun t) ≤
            (tail_enn t * g_enn t) * μ_u.rnDeriv volume t := by
        filter_upwards [ae_restrict_of_ae hrn_ae, ae_restrict_mem measurableSet_Ioi] with t hrn ht
        rw [hm_eq_ν ht.le, hrn, ENNReal.ofReal_mul (mul_nonneg (hG_nn t) ENNReal.toReal_nonneg),
          ENNReal.ofReal_mul (hG_nn t)]
        calc ENNReal.ofReal (G t) * ENNReal.ofReal (μ_u.rnDeriv volume t).toReal * tail_enn t
            = (tail_enn t * g_enn t) * ENNReal.ofReal (μ_u.rnDeriv volume t).toReal := by
              dsimp only [g_enn]; ring
          _ ≤ (tail_enn t * g_enn t) * μ_u.rnDeriv volume t := by
              gcongr; exact ENNReal.ofReal_toReal_le
      calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (G t * (-deriv sFun t) * mFun t)
          ≤ ∫⁻ t in Ioi (0 : ℝ), (tail_enn t * g_enn t) * μ_u.rnDeriv volume t :=
            lintegral_mono_ae hcongr_ae
        _ = ∫⁻ t in Ioi (0 : ℝ), μ_u.rnDeriv volume t * (tail_enn t * g_enn t) :=
            lintegral_congr fun t ↦ mul_comm _ _
        _ = ∫⁻ t in Ioi (0 : ℝ), tail_enn t * g_enn t ∂volume.withDensity (μ_u.rnDeriv volume) :=
            (setLIntegral_withDensity_eq_setLIntegral_mul volume
              (Measure.measurable_rnDeriv μ_u volume) (htail_m.mul hg_enn_m)
              measurableSet_Ioi).symm
        _ ≤ ∫⁻ t in Ioi (0 : ℝ), tail_enn t * g_enn t ∂μ_u :=
            lintegral_mono' (Measure.restrict_mono Subset.rfl
              (Measure.withDensity_rnDeriv_le μ_u volume)) le_rfl
        _ = ∫⁻ t, tail_enn t ∂ν := by
            dsimp only [ν]
            rw [lintegral_withDensity_eq_lintegral_mul₀ hg_enn_m.aemeasurable htail_m.aemeasurable]
            exact lintegral_congr fun t ↦ mul_comm _ _
    have htail_fin : ∫⁻ t, tail_enn t ∂ν ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν _)) <|
        (lintegral_mono fun t ↦
          ENNReal.ofReal_le_ofReal (measureReal_mono (subset_univ _))).trans_eq (lintegral_const _)
    have htr := ENNReal.toReal_mono htail_fin hle_lint
    have hrhs_eq : (∫⁻ t, tail_enn t ∂ν).toReal = ∫ t, ν.real (Ioi t) ∂ν :=
      (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ measureReal_nonneg)
        (Antitone.measurable (f := fun t : ℝ ↦ ν.real (Ioi t))
          fun a b hab ↦ measureReal_mono (Ioi_subset_Ioi hab)).aestronglyMeasurable).symm
    rw [hrhs_eq] at htr
    have h2 := two_mul_integral_measureReal_Ioi_le_sq ν
    have hsq_mono : (ν.real univ) ^ 2 ≤ (∫ x in Metric.ball a R, G (u x)) ^ 2 :=
      sq_le_sq.2 (by
        rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg (integral_nonneg fun x ↦ hG_nn (u x))]
        exact hν_univ_le)
    linarith only [htr, h2, hsq_mono]
  have hcoarea_ae : ∀ᵐ t ∂volume.restrict (Ioi 0), PFun t ^ 2 ≤ (-deriv sFun t) * mFun t :=
    ae_perimeter_sq_le_neg_deriv_mul_mass hG_nn hu_nn h huExt_eq huExt_c1 u₀ hU_val hU_grad
  have hGs_int : IntegrableOn (fun t ↦ 4 * Real.pi * G t * sFun t) (Ioi 0) volume := by
    refine (integrableOn_const (C := 4 * Real.pi * C * volume.real (Metric.ball a R))
      (s := Ioc 0 M₁) (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
      |>.integrableOn.mono'
      (((measurable_const.mul hG_meas).mul hsFun_anti.measurable).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    by_cases htM : t ≤ M₁
    · rw [indicator_of_mem (⟨ht, htM⟩ : t ∈ Ioc 0 M₁), Real.norm_of_nonneg (by
        rw [hsFun_eq]; exact mul_nonneg (mul_nonneg (by positivity) (hG_nn t)) measureReal_nonneg),
        hsFun_eq]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hG_C t ⟨ht.le, htM⟩) (by positivity))
        (measureReal_mono (sep_subset _ _) measure_ball_lt_top.ne) measureReal_nonneg
        (mul_nonneg (by positivity) (le_max_right _ _))
    · rw [indicator_of_notMem (fun hm : t ∈ Ioc 0 M₁ ↦ htM hm.2), hsFun_eq t,
        hE_empty (le_of_not_ge htM), measureReal_empty, mul_zero, norm_zero]
  have hGRHS_int : IntegrableOn (fun t ↦ G t * (-deriv sFun t) * mFun t) (Ioi 0) volume := by
    refine (((TauCeti.integrable_neg_deriv_distributionFun hB_bdd u₀).integrableOn
      (s := Ioi 0)).const_mul (C * mFun 0)).mono'
      (((hG_meas.aestronglyMeasurable.mul
        (TauCeti.integrable_neg_deriv_distributionFun hB_bdd u₀).aestronglyMeasurable).mul
          hm_anti.measurable.aestronglyMeasurable).restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hd_nn : 0 ≤ -deriv sFun t :=
      neg_nonneg.2 (TauCeti.deriv_distributionFun_nonpos hB_bdd u₀ t)
    have hm_nn : 0 ≤ mFun t := integral_nonneg fun x ↦ hG_nn (uExt x)
    by_cases htM : t ≤ M₁
    · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hG_nn t) hd_nn) hm_nn),
        show C * mFun 0 * (-deriv sFun t) = C * (-deriv sFun t) * mFun 0 by ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hG_C t ⟨ht.le, htM⟩) hd_nn)
        (hm_anti ht.le) hm_nn (mul_nonneg (le_max_right _ _) hd_nn)
    · rw [show mFun t = 0 by simp [mFun, hE_empty (le_of_not_ge htM)], mul_zero, norm_zero]
      exact mul_nonneg (mul_nonneg (le_max_right _ _) (integral_nonneg fun x ↦ hG_nn (uExt x)))
        hd_nn
  have hGP_int : IntegrableOn (fun t ↦ G t * PFun t ^ 2) (Ioi 0) volume := by
    have hPm : AEMeasurable PFun (volume.restrict (Ioi 0)) :=
      ((TauCeti.aemeasurable_perimeter_setOf_lt_abs_Ioi u₀).ennreal_toReal).congr
        (ae_of_all _ fun t ↦ congrArg ENNReal.toReal (TauCeti.perimeter_congr_ae
          (ae_restrict_of_ae (TauCeti.ae_eq_set_sep_of_ae_eq hval_abs (t < ·)))))
    exact hGRHS_int.mono' (hG_meas.aemeasurable.restrict.mul (hPm.pow_const 2)).aestronglyMeasurable
      (hcoarea_ae.mono fun t ht ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hG_nn t) (sq_nonneg _)), mul_assoc]
        exact mul_le_mul_of_nonneg_left ht (hG_nn t))
  have hflux := disk_flux_identity_of_isWeakPoissonDisk h hu_nn huExt_eq huExt_c1
  have hpoh := disk_pohozaev_identity_weak hG_meas hG_nn hG_bdd hu_nn h huExt_eq huExt_c1
  obtain ⟨hcs_le, hcs_eq⟩ := sphere_cauchy_schwarz_and_eq_const_of_continuous (a := a) hR
    (huExt_c1.continuous_gradient one_ne_zero).norm
  have hL_eq : ∫ t in Ioi (0 : ℝ), 4 * Real.pi * G t * sFun t =
      4 * Real.pi * ∫ x in Metric.ball a R, (∫ t in (0 : ℝ)..(u x), G t) := by
    rw [← hlayer, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
  have h1_le : ∫ t in Ioi (0 : ℝ), 4 * Real.pi * G t * sFun t ≤
      ∫ t in Ioi (0 : ℝ), G t * PFun t ^ 2 :=
    integral_mono_ae hGs_int hGP_int (h4s_le_P_ae.mono fun t h4s ↦ by
      have := mul_le_mul_of_nonneg_left h4s (hG_nn t); linarith only [this])
  have h2_le : ∫ t in Ioi (0 : ℝ), G t * PFun t ^ 2 ≤
      ∫ t in Ioi (0 : ℝ), G t * (-deriv sFun t) * mFun t :=
    integral_mono_ae hGP_int hGRHS_int (hcoarea_ae.mono fun t ht ↦ by
      dsimp only; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ht (hG_nn t))
  have hpoh_scaled : 4 * Real.pi * ∫ x in Metric.ball a R, (∫ t in (0 : ℝ)..(u x), G t) =
      Real.pi * R * ∫ x in Metric.sphere a R, ‖gradient uExt x‖ ^ 2 ∂μHE[1] := by
    have := congrArg (2 * Real.pi * ·) hpoh; linarith only [this]
  have hflux_sq : (1 / 2 : ℝ) * (∫ x in Metric.ball a R, G (u x)) ^ 2 =
      (1 / 2 : ℝ) * (∫ y in Metric.sphere a R, ‖gradient uExt y‖ ∂μHE[1]) ^ 2 :=
    congrArg (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) hflux
  have hcs_tight : (∫ y in Metric.sphere a R, ‖gradient uExt y‖ ∂μHE[1]) ^ 2 =
      2 * Real.pi * R * ∫ y in Metric.sphere a R, ‖gradient uExt y‖ ^ 2 ∂μHE[1] := by
    linarith only [hL_eq, h1_le, h2_le, hRHS_chain, hflux_sq, hcs_le, hpoh_scaled]
  have h1_tight : ∫ t in Ioi (0 : ℝ), (G t * PFun t ^ 2 - 4 * Real.pi * G t * sFun t) = 0 := by
    rw [integral_sub hGP_int hGs_int]
    linarith only [hL_eq, h1_le, h2_le, hRHS_chain, hflux_sq, hcs_le, hpoh_scaled]
  refine ⟨?_, ?_⟩
  · let c := (2 * Real.pi * R)⁻¹ * ∫ y in Metric.sphere a R, ‖gradient uExt y‖ ∂μHE[1]
    refine ⟨c, mul_nonneg (inv_nonneg.2 (by positivity)) (integral_nonneg fun _ ↦ norm_nonneg _),
      by
        dsimp only [c]; rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
        exact hflux.symm,
      fun y hy ↦ by
        rw [gradient_eq_neg_norm_smul_unitNormal_on_sphere hR huExt_c1
          (fun x hx ↦ by rw [huExt_eq x (ball_subset_closedBall hx)]; exact hu_nn x hx)
          (fun z hz ↦ by rw [huExt_eq z (sphere_subset_closedBall hz)]; exact hu_zero z hz) hy,
          hcs_eq hcs_tight y hy]⟩
  · have hae_diff0 := (integral_eq_zero_iff_of_nonneg_ae (h4s_le_P_ae.mono fun t h4s ↦ by
        simp only [Pi.zero_apply, Pi.sub_apply, sub_nonneg]
        have := mul_le_mul_of_nonneg_left h4s (hG_nn t); linarith only [this])
      (hGP_int.sub hGs_int)).1 h1_tight
    filter_upwards [hae_diff0, hisop_ae] with t ht0 hisop hGt_pos
    rw [← hE_eq t]
    by_cases hvol0 : volume (E_set t) = 0
    · exact PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry_of_measure_zero hvol0
    · have hs_pos : 0 < sFun t := by
        rw [hsFun_eq, Measure.real_def]; exact ENNReal.toReal_pos hvol0 (hE_ne_top t)
      have hP_eq_4s : PFun t ^ 2 = 4 * Real.pi * sFun t := by
        simp only [Pi.sub_apply, Pi.zero_apply] at ht0
        exact mul_left_cancel₀ hGt_pos.ne' (by linarith only [ht0])
      have hfmp_pos : 0 < PaperLib.Geometry.MeasureTheory.fmpIsoperimetricConst 2 :=
        PaperLib.Geometry.MeasureTheory.fmpIsoperimetricConst_pos (by decide)
      have hsq0 : PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry volume (E_set t) ^ 2 ≤ 0 := by
        rw [hP_eq_4s] at hisop
        have h1 : 1 + 2 * PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry volume (E_set t) ^ 2 /
            PaperLib.Geometry.MeasureTheory.fmpIsoperimetricConst 2 ≤ 1 :=
          le_of_mul_le_mul_left (by simpa only [mul_one] using hisop)
            (mul_pos (by positivity) hs_pos)
        have h2 : 2 * PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry volume (E_set t) ^ 2 /
            PaperLib.Geometry.MeasureTheory.fmpIsoperimetricConst 2 ≤ 0 := by linarith only [h1]
        rw [div_le_iff₀ hfmp_pos, zero_mul] at h2; linarith only [h2]
      exact sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))

/-- **Constant boundary gradient norm for weak planar semilinear Poisson solutions.**
If `G : ℝ → ℝ` is Borel measurable, nonnegative, and bounded on `[0, M]` for each `M > 0`, and
`u ≥ 0` satisfies `IsWeakPoissonDisk a R u (G ∘ u)` with global `C¹` extension `uExt` agreeing
with `u` on `Metric.closedBall a R`, then `‖∇uExt‖` is constant on `Metric.sphere a R` with
`∇uExt y = (-c) • (R⁻¹ • (y - a))` and `2π R c = ∫_{B(a, R)} G(u)`. -/
theorem norm_gradient_eq_const_on_sphere_of_isWeakPoissonDisk
    {a : EuclideanSpace ℝ (Fin 2)} {R : ℝ} {G : ℝ → ℝ}
    (hG_meas : Measurable G) (hG_nn : ∀ s, 0 ≤ G s)
    (hG_bdd : ∀ M > 0, ∃ C, ∀ s ∈ Set.Icc 0 M, G s ≤ C)
    {u uExt : EuclideanSpace ℝ (Fin 2) → ℝ} (hu_nn : ∀ x ∈ Metric.ball a R, 0 ≤ u x)
    (h : IsWeakPoissonDisk a R u (G ∘ u))
    (huExt_eq : ∀ x ∈ Metric.closedBall a R, uExt x = u x) (huExt_c1 : ContDiff ℝ 1 uExt) :
    ∃ c ≥ 0, (2 * Real.pi * R * c = ∫ x in Metric.ball a R, G (u x)) ∧
      ∀ y ∈ Metric.sphere a R, gradient uExt y = (-c) • (R⁻¹ • (y - a)) :=
  (sphere_gradient_const_and_ae_asymmetry_zero hG_meas hG_nn hG_bdd hu_nn h huExt_eq huExt_c1).1

/-- **Zero Fraenkel asymmetry of almost every positive-source superlevel set.**
Under the hypotheses of Lions' sandwich theorem on `Metric.ball a R`, for almost every `t > 0`
with `0 < G t`, the open superlevel set `{x ∈ Metric.ball a R | t < u x}` has vanishing Fraenkel
asymmetry. -/
theorem ae_fraenkelAsymmetry_zero_of_isWeakPoissonDisk
    {a : EuclideanSpace ℝ (Fin 2)} {R : ℝ} {G : ℝ → ℝ}
    (hG_meas : Measurable G) (hG_nn : ∀ s, 0 ≤ G s)
    (hG_bdd : ∀ M > 0, ∃ C, ∀ s ∈ Set.Icc 0 M, G s ≤ C)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu_nn : ∀ x ∈ Metric.ball a R, 0 ≤ u x)
    (h : IsWeakPoissonDisk a R u (G ∘ u)) :
    ∀ᵐ t ∂volume.restrict (Ioi 0), 0 < G t →
      PaperLib.Geometry.MeasureTheory.fraenkelAsymmetry volume
        {x ∈ Metric.ball a R | t < u x} = 0 := by
  obtain ⟨uExt, huExt_eq, huExt_c1, -⟩ := exists_kelvinExtension_of_isWeakPoissonDisk h
  exact (sphere_gradient_const_and_ae_asymmetry_zero hG_meas hG_nn hG_bdd hu_nn h huExt_eq
    huExt_c1).2

end LionsSandwich

/-! ### 3. Base-Case Non-Vacuity Witnesses -/

section BaseCases

/-- Non-vacuity witness for `pos_on_ball_of_isWeakPoissonDisk_of_exists_pos`: the unit-disk
quadratic torsion function `u(x) = 1 - ‖x‖²` is strictly positive throughout `Metric.ball 0 1`. -/
theorem pos_on_ball_unitDisk_quadratic :
    ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, 0 < 1 - ‖x‖ ^ 2 :=
  pos_on_ball_of_isWeakPoissonDisk_of_exists_pos isWeakPoissonDisk_unitDisk_quadratic
    (fun _ _ ↦ by norm_num)
    (fun x hx ↦ by
      have hx' : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      nlinarith [norm_nonneg x])
    ⟨0, Metric.mem_ball_self zero_lt_one, by norm_num⟩

/-- Non-vacuity witness for `norm_gradient_eq_const_on_sphere_of_isWeakPoissonDisk`: on the unit
circle `Metric.sphere 0 1`, the quadratic torsion solution `u(x) = 1 - ‖x‖²` satisfies
`∇u(y) = (-2) • y` with constant boundary gradient norm `2`. -/
theorem norm_gradient_eq_const_unitDisk_quadratic :
    ∃ c ≥ 0,
      (2 * Real.pi * 1 * c = ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, (4 : ℝ)) ∧
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        gradient (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖x‖ ^ 2) y =
          (-c) • ((1 : ℝ)⁻¹ • (y - 0)) := by
  have hu_c1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 - ‖x‖ ^ 2) :=
    contDiff_const.sub (contDiff_id.norm_sq ℝ)
  exact norm_gradient_eq_const_on_sphere_of_isWeakPoissonDisk
    (G := fun _ ↦ (4 : ℝ)) measurable_const (fun _ ↦ by norm_num)
    (fun _ _ ↦ ⟨4, fun _ _ ↦ le_rfl⟩)
    (fun x hx ↦ (pos_on_ball_unitDisk_quadratic x hx).le)
    isWeakPoissonDisk_unitDisk_quadratic (fun _ _ ↦ rfl) hu_c1

end BaseCases

end PlanarPDE
