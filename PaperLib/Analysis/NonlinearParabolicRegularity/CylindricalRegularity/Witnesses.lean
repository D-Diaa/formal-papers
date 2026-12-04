/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Barriers
public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Domain
public import PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalOperator.Predicates

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen

/-!
# Cylindrical Regularity Examples and Sharpness Counterexamples

Explicit examples and hypothesis-sharpness counterexamples (proved under standard Lean axioms)
for nonlinear parabolic and mixed Dirichlet–Neumann elliptic equations on unbounded Euclidean
cylinders `D(Ω) = ℝ × Ω ⊆ ℝⁿ`.

## Main declarations

In `namespace PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalRegularity`:

* Huxley wave and bistable polynomial examples: `huxleyWave`, `huxleyWave_apply`,
  `isPosInvadingBistableWave_huxley`, `isEntireCylSol_planarCylWave_huxley`,
  `degenerateThresholdPoly_admissible`.
* Axial and constant-one cylindrical examples: `isStationaryCylSol_axialCoord`,
  `isWeakMixedCylCriticalPoint_axialCoord`, `isStationaryCylSol_constOne`,
  `isClassicalSlabStationarySeq_constOne`, `dampedHuxley_asymptoticallyTrapped_not_zeroDefect`.
* Sharpness counterexamples: `not_isInterfaceStationarySupersol_cusp`,
  `cosineMixedBoundary_not_strictlyConfined`, `not_isClassicalSlabStationarySeq_constZero`,
  `not_radiatesFromWaveAtBot_zero_huxley`, `not_isAsymptoticallyTrappedBetweenWaves_zero_huxley`,
  `not_isStationaryCylSol_const_half_huxley`, `not_isEntireCylSol_const_half_huxley`,
  `not_isPosInvadingBistableWave_const`, `not_isWeakMixedCylCriticalPoint_const`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalRegularity

open Filter MeasureTheory Metric Set Topology
open TauCeti.PDE
open scoped ContDiff ENNReal NNReal

/-! ### Huxley wave and bistable polynomial examples -/

section BistableExamples

private lemma cylCoordInsert_mem_closure_cylDomain {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} {y : EuclideanSpace ℝ (Fin (n - 1))}
    (hy : y ∈ Ω) (s : ℝ) :
    cylCoordInsert (n := n) y s ∈ closure (cylDomain (n := n) Ω) :=
  subset_closure (mem_cylDomain_iff.mpr ⟨hn, by
    rw [cylCrossProj_cylCoordInsert hn]; exact hy⟩)

/-- Explicit Huxley bistable traveling wave profile `φ(z) = (1 + exp(-z / √2))⁻¹`. -/
def huxleyWave (z : ℝ) : ℝ := (1 + Real.exp (-z / Real.sqrt 2))⁻¹

/-- Pointwise evaluation formula for `huxleyWave`. -/
@[simp, grind =]
theorem huxleyWave_apply (z : ℝ) : huxleyWave z = (1 + Real.exp (-z / Real.sqrt 2))⁻¹ := by
  rw [huxleyWave]

private lemma huxleyWave_mem_Ioo (z : ℝ) : huxleyWave z ∈ Ioo (0 : ℝ) 1 := by
  have he : 0 < Real.exp (-z / Real.sqrt 2) := Real.exp_pos _
  rw [huxleyWave_apply]
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

private lemma hasDerivAt_huxleyWave (z : ℝ) :
    HasDerivAt huxleyWave (huxleyWave z * (1 - huxleyWave z) / Real.sqrt 2) z := by
  have hsq2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hden : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-s / Real.sqrt 2))
      (Real.exp (-z / Real.sqrt 2) * (-1 / Real.sqrt 2)) z := by
    simpa using (((hasDerivAt_neg' z).div_const (Real.sqrt 2)).exp).const_add (1 : ℝ)
  have hden_pos : 0 < 1 + Real.exp (-z / Real.sqrt 2) := by
    linarith [Real.exp_pos (-z / Real.sqrt 2)]
  refine (hden.inv hden_pos.ne').congr_deriv ?_
  rw [huxleyWave_apply]; set e : ℝ := Real.exp (-z / Real.sqrt 2)
  have h1e : 1 + e ≠ 0 := hden_pos.ne'
  field_simp [hsq2, h1e]; ring

/-- For every threshold `θ ∈ (0, 1 / 2)`, `(huxleyWave, √2 * (1 / 2 - θ))` is a positively
invading bistable traveling wave for `f_θ(u) = u * (1 - u) * (u - θ)`. -/
theorem isPosInvadingBistableWave_huxley {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (1 / 2)) :
    IsPosInvadingBistableWave (fun u : ℝ ↦ u * (1 - u) * (u - θ))
      huxleyWave (Real.sqrt 2 * (1 / 2 - θ)) := by
  have hsq2_pos : 0 < Real.sqrt 2 := by positivity
  have hc_pos : 0 < Real.sqrt 2 * (1 / 2 - θ) := mul_pos hsq2_pos (sub_pos.mpr hθ.2)
  have hd_eq : deriv huxleyWave = fun z ↦ huxleyWave z * (1 - huxleyWave z) / Real.sqrt 2 :=
    funext fun z ↦ (hasDerivAt_huxleyWave z).deriv
  have hd2 : ∀ z : ℝ, HasDerivAt (deriv huxleyWave)
      ((1 - 2 * huxleyWave z) * (huxleyWave z * (1 - huxleyWave z) / Real.sqrt 2) / Real.sqrt 2)
      z := fun z ↦ by
    rw [hd_eq]
    exact (((hasDerivAt_huxleyWave z).mul ((hasDerivAt_huxleyWave z).const_sub 1)).div_const
      (Real.sqrt 2)).congr_deriv (by ring)
  refine isPosInvadingBistableWave_iff.mpr
    ⟨hc_pos, fun z ↦ (hasDerivAt_huxleyWave z).differentiableAt,
      fun z ↦ (hd2 z).differentiableAt, fun z ↦ ?_, huxleyWave_mem_Ioo, fun z ↦ ?_, ?_, ?_⟩
  · rw [(hd2 z).deriv, hd_eq]
    have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hsq2_ne : Real.sqrt 2 ≠ 0 := hsq2_pos.ne'
    field_simp [hsq2_ne]; rw [hsq2_sq]; ring
  · rw [hd_eq]; have hm := huxleyWave_mem_Ioo z
    exact div_pos (mul_pos hm.1 (sub_pos.mpr hm.2)) hsq2_pos
  · exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atBot 1
      (Real.tendsto_exp_atTop.comp (by simpa [div_eq_mul_inv] using
        tendsto_neg_atBot_atTop.atTop_mul_const (inv_pos.mpr hsq2_pos))))
  · have harg : Tendsto (fun z : ℝ ↦ -z / Real.sqrt 2) atTop atBot := by
      simpa [div_eq_mul_inv] using tendsto_neg_atTop_atBot.atBot_mul_const (inv_pos.mpr hsq2_pos)
    have hden : Tendsto (fun z : ℝ ↦ 1 + Real.exp (-z / Real.sqrt 2)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp harg)
    have hinv : Tendsto (fun z : ℝ ↦ (1 + Real.exp (-z / Real.sqrt 2))⁻¹) atTop (𝓝 1) := by
      simpa using hden.inv₀ (by norm_num)
    exact hinv.congr fun z ↦ (huxleyWave_apply z).symm

/-- Under zero drift on any cylinder `D(Ω) ⊆ ℝⁿ`, the planar cylindrical Huxley wave with
threshold `θ ∈ (0, 1 / 2)` is a classical entire cylindrical solution. -/
theorem isEntireCylSol_planarCylWave_huxley {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (1 / 2)) :
    IsEntireCylSol Ω 0 (fun u : ℝ ↦ u * (1 - u) * (u - θ))
      (planarCylWave huxleyWave (Real.sqrt 2 * (1 / 2 - θ))) :=
  isEntireCylSol_planarCylWave
    ((continuous_id.mul (continuous_const.sub continuous_id)).mul
      (continuous_id.sub continuous_const)).continuousOn
    (isPosInvadingBistableWave_huxley hθ) (fun _ _ ↦ by simp)

/-- For every `θ ∈ (0, 1 / 2)`, `u ↦ u * (1 - u) * (u - θ)^3` satisfies
`IsAdmissibleInvadingBistable` at threshold `θ` despite having vanishing derivative at `θ`. -/
theorem degenerateThresholdPoly_admissible {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (1 / 2)) :
    IsAdmissibleInvadingBistable (fun u : ℝ ↦ u * (1 - u) * (u - θ) ^ 3) θ ∧
    derivWithin (fun u : ℝ ↦ u * (1 - u) * (u - θ) ^ 3) (Icc 0 1) θ = 0 := by
  let f : ℝ → ℝ := fun u ↦ u * (1 - u) * (u - θ) ^ 3
  have hf_c2 : ContDiff ℝ 2 f :=
    (contDiff_id.mul (contDiff_const.sub contDiff_id)).mul ((contDiff_id.sub contDiff_const).pow 3)
  have hderiv : ∀ u : ℝ,
      HasDerivAt f ((1 - 2 * u) * (u - θ) ^ 3 + 3 * u * (1 - u) * (u - θ) ^ 2) u :=
    fun u ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 - 2 * u) u :=
        ((hasDerivAt_id' u).mul ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u))).congr_deriv
          (by simp; ring)
      have h2 : HasDerivAt (fun x : ℝ ↦ (x - θ) ^ 3) (3 * (u - θ) ^ 2) u :=
        (((hasDerivAt_id' u).sub_const θ).pow 3).congr_deriv (by ring)
      exact (h1.mul h2).congr_deriv (by ring)
  have hud : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hint : ∫ s in (0 : ℝ)..1, f s = (1 / 2 - θ) / 40 + (1 / 2 - θ) ^ 3 / 6 := by
    let F : ℝ → ℝ := fun x ↦
      -x ^ 6 / 6 + (1 + 3 * θ) * x ^ 5 / 5 - (3 * θ + 3 * θ ^ 2) * x ^ 4 / 4 +
        (3 * θ ^ 2 + θ ^ 3) * x ^ 3 / 3 - θ ^ 3 * x ^ 2 / 2
    have hprim : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt F (f u) u := fun u _ ↦
      ((((((((hasDerivAt_id' u).pow 6).neg).div_const 6).add
        ((((hasDerivAt_id' u).pow 5).const_mul (1 + 3 * θ)).div_const 5)).sub
        ((((hasDerivAt_id' u).pow 4).const_mul (3 * θ + 3 * θ ^ 2)).div_const 4)).add
        ((((hasDerivAt_id' u).pow 3).const_mul (3 * θ ^ 2 + θ ^ 3)).div_const 3)).sub
        ((((hasDerivAt_id' u).pow 2).const_mul (θ ^ 3)).div_const 2)).congr_deriv
        (by dsimp [f]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      (hf_c2.continuous.intervalIntegrable 0 1)]
    ring
  have hθ0 : 0 < θ := hθ.1
  have hθ1 : θ < 1 := hθ.2.trans (by norm_num)
  have hδ_pos : 0 < 1 / 2 - θ := sub_pos.mpr hθ.2
  refine ⟨isAdmissibleInvadingBistable_iff.mpr ⟨hθ0, hθ1, hf_c2.contDiffOn,
      by ring, by ring,
      by rw [(hderiv 0).hasDerivWithinAt.derivWithin (hud 0 ⟨le_rfl, zero_le_one⟩)]
         nlinarith [pow_pos hθ0 3],
      by rw [(hderiv 1).hasDerivWithinAt.derivWithin (hud 1 ⟨zero_le_one, le_rfl⟩)]
         have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
         nlinarith [pow_pos h1θ 3],
      fun u hu ↦ mul_neg_of_pos_of_neg (mul_pos hu.1 (by linarith [hu.2, hθ1]))
        (Odd.pow_neg (by decide) (by linarith [hu.2])),
      fun u hu ↦ mul_pos (mul_pos (by linarith [hu.1, hθ0]) (by linarith [hu.2]))
        (pow_pos (by linarith [hu.1]) 3),
      by rw [hint]; positivity⟩, ?_⟩
  rw [(hderiv θ).hasDerivWithinAt.derivWithin (hud θ ⟨hθ0.le, hθ1.le⟩)]
  ring

end BistableExamples

/-! ### Axial coordinate and constant-one cylindrical examples -/

section CylindricalExamples

private lemma measurePreserving_cylSplitEquiv {n : ℕ} (hn : 0 < n) :
    MeasurePreserving (cylSplitEquiv (n := n) hn) volume (volume.prod volume) := by
  let eIso : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) :=
    { toLinearEquiv :=
        (cylSplitEquiv (n := n) hn).toLinearEquiv.trans
          (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (n - 1)) × ℝ)).symm
      norm_map' := fun x ↦ by
        have hsq : ‖(WithLp.toLp 2 (cylSplitEquiv (n := n) hn x) :
            WithLp 2 (EuclideanSpace ℝ (Fin (n - 1)) × ℝ))‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          simp only [cylSplitEquiv_apply, Real.norm_eq_abs, sq_abs]
          conv_rhs => rw [← cylCoordInsert_cylCrossProj_axialCoord hn x]
          exact (norm_cylCoordInsert_sq hn (cylCrossProj x) (axialCoord x)).symm
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  have hcomp := (WithLp.volume_preserving_ofLp (U := EuclideanSpace ℝ (Fin (n - 1))) (V := ℝ)).comp
    eIso.measurePreserving
  have hfn : (cylSplitEquiv (n := n) hn :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n - 1)) × ℝ) =
      WithLp.ofLp ∘ eIso := funext fun x ↦ rfl
  rwa [hfn]

private lemma cylSlab_eq_split_preimage {n : ℕ} (hn : 0 < n)
    (Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))) (a b : ℝ) :
    cylSlab (n := n) Ω a b = (cylSplitEquiv (n := n) hn) ⁻¹' (Ω ×ˢ Ioo a b) := by
  ext x
  simp only [mem_cylSlab_iff, mem_cylDomain_iff, mem_preimage, mem_prod, mem_Ioo,
    cylSplitEquiv_apply, hn, true_and]

private lemma volume_cylSlab {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : MeasurableSet Ω) (a b : ℝ) :
    volume (cylSlab (n := n) Ω a b) = volume Ω * ENNReal.ofReal (b - a) := by
  rw [cylSlab_eq_split_preimage hn, (measurePreserving_cylSplitEquiv hn).measure_preimage
    (hΩ.prod measurableSet_Ioo).nullMeasurableSet, Measure.prod_prod, Real.volume_Ioo]

private lemma measurableSet_cylSlab {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : MeasurableSet Ω) (a b : ℝ) :
    MeasurableSet (cylSlab (n := n) Ω a b) := by
  rw [cylSlab_eq_split_preimage hn]
  exact (hΩ.prod measurableSet_Ioo).preimage (cylSplitEquiv hn).continuous.measurable

private lemma inner_single_zero_cylLiftNormal {n : ℕ} (hn : 0 < n)
    (ν' : EuclideanSpace ℝ (Fin (n - 1))) :
    inner ℝ (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) (cylLiftNormal (n := n) ν') = 0 := by
  rw [EuclideanSpace.inner_single_left]
  have h0 : (cylLiftNormal (n := n) ν') ⟨0, hn⟩ = 0 := by
    simpa [axialCoord_of_pos hn] using axialCoord_cylLiftNormal (n := n) ν'
  simp [h0]

private lemma gradient_axialCoord {n : ℕ} (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (axialCoord (n := n)) x = EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) := by
  apply ext_inner_right ℝ; intro v
  rw [gradient, InnerProductSpace.toDual_symm_apply,
    show (axialCoord : EuclideanSpace ℝ (Fin n) → ℝ) = EuclideanSpace.proj ⟨0, hn⟩ from
      funext (axialCoord_of_pos hn),
    ContinuousLinearMap.fderiv, EuclideanSpace.inner_single_left]; simp

/-- In any positive dimension `n`, `axialCoord` is a classical stationary cylindrical solution of
`L_0 w = 0` with homogeneous lateral Neumann boundary condition on every slice `cylSlice Ω I`. -/
theorem isStationaryCylSol_axialCoord {n : ℕ} (hn : 0 < n)
    (Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))) (I : Set ℝ) :
    IsStationaryCylSol Ω I 0 (fun _ ↦ 0) (axialCoord (n := n)) := by
  have hax : (axialCoord : EuclideanSpace ℝ (Fin n) → ℝ) = EuclideanSpace.proj ⟨0, hn⟩ :=
    funext (axialCoord_of_pos hn)
  have hc2 : ContDiff ℝ 2 (axialCoord (n := n)) := by
    rw [hax]; exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, hn⟩ : Fin n)).contDiff
  refine isStationaryCylSol_iff.mpr ⟨fun _ _ ↦ hc2.contDiffAt,
    fun _ _ ↦ (hc2.of_le one_le_two).contDiffAt, fun x _ ↦ ?_, fun x _ ν' _ ↦ by
      rw [gradient_axialCoord hn]; exact inner_single_zero_cylLiftNormal hn ν'⟩
  have hlap : Laplacian.laplacian (axialCoord (n := n)) x = 0 := by
    rw [← sum_diag_hessianMatrix_eq_laplacian]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hessianMatrix_apply, hax,
      show fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, hn⟩ : Fin n)) =
        fun _ ↦ EuclideanSpace.proj (⟨0, hn⟩ : Fin n) from
        funext fun _ ↦ ContinuousLinearMap.fderiv _, fderiv_const_apply]; rfl
  rw [stationaryDriftOp_apply, hlap, Pi.zero_apply, inner_zero_left]; ring

private lemma weakMixed_ibp_axialCoord {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : MeasurableSet Ω)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ)
    (htsupp : tsupport φ ⊆ cylSlab Ω 0 1) (i : Fin n) :
    ∫ x in cylSlab Ω 0 1, axialCoord x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
      -∫ x in cylSlab Ω 0 1, (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) i * φ x := by
  let S := cylSlab (n := n) Ω 0 1
  let eᵢ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  have hprod_c1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨0, hn⟩ * φ x) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, hn⟩ : Fin n)).contDiff.mul (hφ.of_le (by simp))
  have hF_c1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ (x ⟨0, hn⟩ * φ x) • eᵢ) :=
    hprod_c1.smul contDiff_const
  have hF_supp : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) ↦ (x ⟨0, hn⟩ * φ x) • eᵢ) :=
    hsupp.mul_left.comp_left (g := fun t : ℝ ↦ t • eᵢ) (zero_smul ℝ eᵢ)
  have hzero := integral_divVec_eq_zero hF_c1 hF_supp
  have hdiv : ∀ x : EuclideanSpace ℝ (Fin n),
      divVec (fun y : EuclideanSpace ℝ (Fin n) ↦ (y ⟨0, hn⟩ * φ y) • eᵢ) x =
        (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) i * φ x +
          x ⟨0, hn⟩ * fderiv ℝ φ x eᵢ := fun x ↦ by
    have hdiff_prod : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y ⟨0, hn⟩ * φ y) x :=
      (hprod_c1.differentiable one_ne_zero) x
    rw [divVec_smul_fun hdiff_prod (differentiableAt_const eᵢ)]
    have hdiv_c : divVec (fun _ : EuclideanSpace ℝ (Fin n) ↦ eᵢ) x = 0 := by
      rw [divVec_eq_sum_single (differentiableAt_const eᵢ)]
      simp [fderiv_const_apply]
    rw [hdiv_c, mul_zero, add_zero, gradient, InnerProductSpace.toDual_symm_apply]
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y ⟨0, hn⟩ * φ y)
        ((EuclideanSpace.proj ⟨0, hn⟩ x) • fderiv ℝ φ x +
          φ x • EuclideanSpace.proj ⟨0, hn⟩) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (⟨0, hn⟩ : Fin n)).hasFDerivAt (x := x)).mul
        ((hφ.of_le (by simp) : ContDiff ℝ 1 φ).differentiable one_ne_zero x).hasFDerivAt
    rw [h1.fderiv]
    simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, eᵢ]
    by_cases hi : i = ⟨0, hn⟩
    · subst hi; simp; ring
    · have hi' : (⟨0, hn⟩ : Fin n) ≠ i := Ne.symm hi
      simp [hi, hi']
  simp_rw [hdiv] at hzero
  have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) i * φ x) volume :=
    (continuous_const.mul hφ.continuous).integrable_of_hasCompactSupport hsupp.mul_left
  have hproj : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨0, hn⟩) := by
    change Continuous (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, hn⟩ : Fin n))
    exact ContinuousLinearMap.continuous _
  have hc2 : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨0, hn⟩ * fderiv ℝ φ x eᵢ) :=
    hproj.mul (((hφ.of_le (by simp) : ContDiff ℝ 1 φ).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)
  have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      x ⟨0, hn⟩ * fderiv ℝ φ x eᵢ) volume :=
    hc2.integrable_of_hasCompactSupport (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (hsupp.fderiv_apply (𝕜 := ℝ) eᵢ).mul_left
  rw [integral_add hint1 hint2] at hzero
  have hset1 : ∫ x in S, (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) i * φ x =
      ∫ x, (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) i * φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxS ↦ by
      simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hxS (htsupp h))]
  have hset2 : ∫ x in S, axialCoord x * fderiv ℝ φ x eᵢ =
      ∫ x, x ⟨0, hn⟩ * fderiv ℝ φ x eᵢ := by
    rw [setIntegral_congr_fun (measurableSet_cylSlab hn hΩ 0 1)
      (g := fun x ↦ x ⟨0, hn⟩ * fderiv ℝ φ x eᵢ) (fun x _ ↦ by rw [axialCoord_of_pos hn])]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxS ↦ ?_
    rw [fderiv_of_notMem_tsupport ℝ (fun h ↦ hxS (htsupp h))]; simp
  linarith

private lemma weakMixed_el_axialCoord {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}
    (hΩ_bdd : Bornology.IsBounded Ω) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hφ : ContDiff ℝ ∞ φ)
    (hcap : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ cylSlab Ω 0 1,
      (axialCoord x ≤ 0 + ε ∨ 1 - ε ≤ axialCoord x) → φ x = 0) :
    ∫ x in cylSlab Ω 0 1,
      (inner ℝ (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) (gradient φ x) - 0 * φ x) *
        Real.exp (-0) = 0 := by
  let e := cylSplitEquiv (n := n) hn
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have h_int : ∀ x : EuclideanSpace ℝ (Fin n),
      (inner ℝ e₀ (gradient φ x) - 0 * φ x) * Real.exp (-0) = fderiv ℝ φ x e₀ := fun x ↦ by
    rw [zero_mul, sub_zero, neg_zero, Real.exp_zero, mul_one, real_inner_comm, gradient,
      InnerProductSpace.toDual_symm_apply]
  change ∫ x in cylSlab Ω 0 1,
      (inner ℝ e₀ (gradient φ x) - 0 * φ x) * Real.exp (-0) = 0
  simp_rw [h_int]
  have hp_cont : Continuous (fun x ↦ fderiv ℝ φ x e₀) :=
    ((hφ.of_le (by simp) : ContDiff ℝ 1 φ).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hchg : ∫ x in cylSlab (n := n) Ω 0 1, fderiv ℝ φ x e₀ =
      ∫ p in Ω ×ˢ Ioo (0 : ℝ) 1, fderiv ℝ φ (e.symm p) e₀ ∂(volume.prod volume) := by
    rw [cylSlab_eq_split_preimage hn]
    have hmp := (measurePreserving_cylSplitEquiv hn).setIntegral_preimage_emb
      e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun p ↦ fderiv ℝ φ (e.symm p) e₀) (Ω ×ˢ Ioo (0 : ℝ) 1)
    simpa only [e, ContinuousLinearEquiv.symm_apply_apply] using hmp
  have hint_prod : IntegrableOn (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦
      fderiv ℝ φ (e.symm p) e₀) (Ω ×ˢ Ioo (0 : ℝ) 1) (volume.prod volume) :=
    ((hp_cont.comp e.symm.continuous).continuousOn.integrableOn_compact
      (hΩ_bdd.prod (Metric.isBounded_Ioo 0 1)).isCompact_closure).mono_set
      subset_closure
  rw [hchg, setIntegral_prod _ hint_prod]
  obtain ⟨ε, hε_pos, hε_zero⟩ := hcap
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hyΩ ↦ ?_
  have hins : ∀ r : ℝ, cylCoordInsert (n := n) y r = e.symm (y, r) := fun r ↦
    (cylSplitEquiv_symm_apply hn (y, r)).symm
  have hslice_cont : Continuous (fun r : ℝ ↦ φ (cylCoordInsert (n := n) y r)) := by
    simp_rw [hins]
    exact hφ.continuous.comp (e.symm.continuous.comp (continuous_const.prodMk continuous_id))
  have hfn : cylCoordInsert (n := n) y = fun r ↦ cylCoordInsert (n := n) y 0 + r • e₀ :=
    funext fun r ↦ by
      calc cylCoordInsert (n := n) y r = cylCoordInsert (n := n) (y + 0) (0 + r) := by simp
        _ = cylCoordInsert (n := n) y 0 + cylCoordInsert (n := n) 0 r :=
          cylCoordInsert_add (n := n) y 0 0 r
        _ = cylCoordInsert (n := n) y 0 + r • e₀ := by
          rw [cylCoordInsert_zero_left hn]
  have hderiv_slice : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ φ (cylCoordInsert (n := n) y r))
      (fderiv ℝ φ (cylCoordInsert (n := n) y s) e₀) s := fun s ↦
    ((hφ.of_le (by simp) : ContDiff ℝ 1 φ).differentiable one_ne_zero
      (cylCoordInsert y s)).hasFDerivAt.comp_hasDerivAt s (by
        rw [hfn]; simpa using ((hasDerivAt_id s).smul_const e₀).const_add
          (cylCoordInsert (n := n) y 0))
  have hmem_slab : ∀ {r : ℝ}, 0 < r → r < 1 → cylCoordInsert (n := n) y r ∈ cylSlab Ω 0 1 :=
    fun hr0 hr1 ↦ mem_cylSlab_iff.mpr ⟨mem_cylDomain_iff.mpr ⟨hn, by
      rw [cylCrossProj_cylCoordInsert hn]; exact hyΩ⟩,
      by rw [axialCoord_cylCoordInsert hn]; exact ⟨hr0, hr1⟩⟩
  have hφ0 : φ (cylCoordInsert (n := n) y 0) = 0 :=
    tendsto_nhds_unique (hslice_cont.tendsto 0 |>.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hε_pos zero_lt_one))] with r hr0 hr1
        exact (hε_zero _ (hmem_slab (mem_Ioi.mp hr0) ((mem_Iio.mp hr1).trans_le (min_le_right _ _)))
          (Or.inl (by rw [axialCoord_cylCoordInsert hn]
                      linarith [mem_Iio.mp hr1, min_le_left ε 1]))).symm))
  have hφ1 : φ (cylCoordInsert (n := n) y 1) = 0 :=
    tendsto_nhds_unique (hslice_cont.tendsto 1 |>.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioi_mem_nhds (max_lt (by linarith : 1 - ε < 1) zero_lt_one))] with
          r hr1 hr0
        exact (hε_zero _ (hmem_slab ((le_max_right _ _).trans_lt (mem_Ioi.mp hr0)) (mem_Iio.mp hr1))
          (Or.inr (by rw [axialCoord_cylCoordInsert hn]
                      linarith [mem_Ioi.mp hr0, le_max_left (1 - ε) 0]))).symm))
  have hcont_d : Continuous (fun s : ℝ ↦ fderiv ℝ φ (cylCoordInsert (n := n) y s) e₀) := by
    simp_rw [hins]
    exact hp_cont.comp (e.symm.continuous.comp (continuous_const.prodMk continuous_id))
  simp_rw [← hins]
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv_slice s)
      (hcont_d.intervalIntegrable 0 1), hφ1, hφ0, sub_self]

private lemma tendsto_cap_sq_avg {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (hg_cont : Continuous g) (a_fn b_fn : ℝ → ℝ) (hlen : ∀ h : ℝ, 0 < h → b_fn h - a_fn h = h)
    (hbound : ∀ h : ℝ, 0 < h →
      ∀ x ∈ cylSlab (n := n) Ω (a_fn h) (b_fn h), g x ^ 2 ≤ h ^ 2) :
    Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ x in cylSlab (n := n) Ω (a_fn h) (b_fn h), g x ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  let vΩ : ℝ := (volume Ω).toReal
  refine squeeze_zero_norm' (a := fun h : ℝ ↦ vΩ * h ^ 2) ?_
    (by simpa using (tendsto_const_nhds.mul (tendsto_id.pow 2) :
      Tendsto (fun h : ℝ ↦ vΩ * h ^ 2) (𝓝 0) (𝓝 (vΩ * 0 ^ 2))).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  let Sh := cylSlab (n := n) Ω (a_fn h) (b_fn h)
  have hSh_meas : MeasurableSet Sh := measurableSet_cylSlab hn hΩ_meas (a_fn h) (b_fn h)
  have hvol : volume Sh = volume Ω * ENNReal.ofReal h := by
    rw [show Sh = cylSlab (n := n) Ω (a_fn h) (b_fn h) from rfl,
      volume_cylSlab hn hΩ_meas, hlen h hh]
  have hvol_lt_top : volume Sh < ⊤ :=
    hvol ▸ ENNReal.mul_lt_top hΩ_bdd.measure_lt_top ENNReal.ofReal_lt_top
  have hle := setIntegral_mono_on
    (IntegrableOn.of_bound hvol_lt_top (hg_cont.pow 2).aestronglyMeasurable (h ^ 2)
      ((ae_restrict_iff' hSh_meas).mpr (Eventually.of_forall fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hbound h hh x hx)))
    (integrableOn_const hvol_lt_top.ne) hSh_meas (hbound h hh)
  rw [setIntegral_const, smul_eq_mul, Measure.real, hvol,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hh.le] at hle
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hh.le)
    (setIntegral_nonneg hSh_meas fun x _ ↦ sq_nonneg _))]
  calc h⁻¹ * ∫ x in Sh, g x ^ 2 ≤ h⁻¹ * (vΩ * h * h ^ 2) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hh.le)
    _ = vΩ * h ^ 2 := by field_simp [hh.ne']

/-- On any measurable bounded cross-section `Ω ⊆ ℝⁿ⁻¹` (`0 < n`), `(axialCoord, fun _ ↦ e₀)`
satisfies `IsWeakMixedCylCriticalPoint` on `cylSlab Ω 0 1` with `H = 0` and `f = 0`. -/
theorem isWeakMixedCylCriticalPoint_axialCoord {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) :
    IsWeakMixedCylCriticalPoint (n := n) Ω 0 1 (fun _ ↦ 0) (fun _ ↦ 0) axialCoord
      (fun _ ↦ EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)) := by
  let S := cylSlab (n := n) Ω 0 1
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ, show S = cylSlab (n := n) Ω 0 1 from rfl,
          volume_cylSlab hn hΩ_meas]
        exact ENNReal.mul_lt_top hΩ_bdd.measure_lt_top ENNReal.ofReal_lt_top⟩
  have hae_Icc : ∀ᵐ x ∂(volume.restrict S), axialCoord x ∈ Icc (0 : ℝ) 1 :=
    (ae_restrict_iff' (measurableSet_cylSlab hn hΩ_meas 0 1)).mpr
      (Eventually.of_forall fun x hx ↦ let ⟨_, h0, h1⟩ := mem_cylSlab_iff.mp hx; ⟨h0.le, h1.le⟩)
  refine isWeakMixedCylCriticalPoint_iff.mpr
    ⟨memLp_of_bounded hae_Icc continuous_axialCoord.aestronglyMeasurable 2,
      memLp_const (EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)),
      weakMixed_ibp_axialCoord hn hΩ_meas, hae_Icc, weakMixed_el_axialCoord hn hΩ_bdd,
      tendsto_cap_sq_avg hn hΩ_meas hΩ_bdd axialCoord continuous_axialCoord
        (fun _ ↦ 0) (fun h ↦ 0 + h) (fun h _ ↦ by ring) (fun h hh x hx ↦ by
          obtain ⟨_, h0, h1⟩ := mem_cylSlab_iff.mp hx; nlinarith),
      tendsto_cap_sq_avg hn hΩ_meas hΩ_bdd (fun x ↦ axialCoord x - 1)
        (continuous_axialCoord.sub continuous_const) (fun h ↦ 1 - h) (fun _ ↦ 1)
        (fun h _ ↦ by ring) (fun h hh x hx ↦ by
          obtain ⟨_, h0, h1⟩ := mem_cylSlab_iff.mp hx; nlinarith)⟩

/-- For every reaction `f` with `f 1 = 0` and every drift `k`, the constant function `1` is a
classical stationary cylindrical solution on `cylSlice Ω I`. -/
theorem isStationaryCylSol_constOne {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (n - 1))))
    (I : Set ℝ) (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {f : ℝ → ℝ} (hf1 : f 1 = 0) :
    IsStationaryCylSol Ω I k f (fun _ ↦ 1) :=
  isStationaryCylSol_iff.mpr ⟨fun _ _ ↦ contDiffAt_const, fun _ _ ↦ contDiffAt_const,
    fun x _ ↦ by
      have hlap : Laplacian.laplacian (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) x = 0 := by
        rw [InnerProductSpace.laplacian_const]; rfl
      rw [stationaryDriftOp_apply, hlap, hf1]
      simp [gradient],
    fun _ _ _ _ ↦ by simp [gradient]⟩

/-- For every reaction `f` with `f 1 = 0`, every drift `k`, and every `a : ℝ`, the constant-`1`
sequence on invading slabs `D_{a-(m+1)}^a(Ω)` satisfies `IsClassicalSlabStationarySeq`. -/
theorem isClassicalSlabStationarySeq_constOne {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin (n - 1))))
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {f : ℝ → ℝ} (hf1 : f 1 = 0) (a : ℝ) :
    IsClassicalSlabStationarySeq Ω k f a (fun m : ℕ ↦ a - ((m : ℝ) + 1)) (fun _ _ ↦ 1) := by
  refine isClassicalSlabStationarySeq_iff.mpr ⟨fun m ↦ by linarith, ?_,
    fun m ↦ ⟨continuousOn_const, fun _ _ ↦ contDiffAt_const, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩,
      fun _ _ _ ↦ rfl, isStationaryCylSol_constOne Ω _ k hf1⟩⟩
  refine tendsto_atBot.mpr fun B_low ↦ eventually_atTop.mpr ?_
  obtain ⟨N, hN⟩ := exists_nat_ge (a - B_low)
  exact ⟨N, fun m hm ↦ by have hm' : (N : ℝ) ≤ m := Nat.cast_le.mpr hm; linarith⟩

/-- For any positive dimension `n`, nonempty cross-section `Ω`, and wave speed `c`, the damped
profile `(1 - (1/2) * exp(-t)) * planarCylWave huxleyWave c` is asymptotically trapped with
decaying defects `q_low = q_high = exp(-t)` from `t₀ = 0`, yet fails zero-defect trapping at
`t₀ = 0`. -/
theorem dampedHuxley_asymptoticallyTrapped_not_zeroDefect {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : Ω.Nonempty) (c : ℝ) :
    let u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
      fun t x ↦ (1 - (1 / 2) * Real.exp (-t)) * planarCylWave huxleyWave c t x
    IsAsymptoticallyTrappedBetweenWaves Ω huxleyWave c 0 0 0
      (fun t ↦ Real.exp (-t)) (fun t ↦ Real.exp (-t)) u ∧
    ¬ IsTrappedBetweenShiftedWaves Ω huxleyWave c 0 0 0 u := by
  have hexp_zero : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  refine ⟨isAsymptoticallyTrappedBetweenWaves_iff.mpr ⟨hexp_zero, hexp_zero, fun t _ x _ ↦ ?_⟩, ?_⟩
  · have hm := huxleyWave_mem_Ioo (axialCoord x + c * t)
    have he : 0 < Real.exp (-t) := Real.exp_pos (-t)
    simp only [planarCylWave_apply, add_zero]
    exact ⟨by nlinarith [hm.1, hm.2], by nlinarith [hm.1, hm.2]⟩
  · intro h
    obtain ⟨y₀, hy₀⟩ := hΩ
    have hle := (isTrappedBetweenShiftedWaves_iff.mp h 0 le_rfl (cylCoordInsert y₀ 0)
      (cylCoordInsert_mem_closure_cylDomain hn hy₀ 0)).1
    simp only [planarCylWave_apply, axialCoord_cylCoordInsert hn, mul_zero, add_zero,
      neg_zero, Real.exp_zero, huxleyWave_apply] at hle
    norm_num at hle

end CylindricalExamples

/-! ### Hypothesis-sharpness counterexamples -/

section SharpnessCounterexamples

private lemma isStationaryCylSupersol_abs_axial_side {n : ℕ} (hn : 0 < n)
    (Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))) {I : Set ℝ} (s : ℝ)
    (heq : ∀ z : EuclideanSpace ℝ (Fin n), axialCoord z ∈ I →
      (fun y : EuclideanSpace ℝ (Fin n) ↦ |axialCoord y|) =ᶠ[𝓝 z] fun y ↦ s * y ⟨0, hn⟩) :
    IsStationaryCylSupersol Ω I 0 (fun _ ↦ 0) (fun y ↦ |axialCoord y|) := by
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ s * y ⟨0, hn⟩
  have hg_c2 : ContDiff ℝ 2 g :=
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (⟨0, hn⟩ : Fin n)).contDiff
  have hfd_g : ∀ x, HasFDerivAt g (s • EuclideanSpace.proj (𝕜 := ℝ) (⟨0, hn⟩ : Fin n)) x :=
    fun x ↦ ((EuclideanSpace.proj (𝕜 := ℝ) (⟨0, hn⟩ : Fin n)).hasFDerivAt (x := x)).const_mul s
  have hgrad_g : ∀ x, gradient g x =
      s • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) := fun x ↦ by
    apply ext_inner_right ℝ; intro v
    rw [gradient, InnerProductSpace.toDual_symm_apply, (hfd_g x).fderiv, inner_smul_left,
      EuclideanSpace.inner_single_left]; simp
  refine isStationaryCylSupersol_iff.mpr
    ⟨fun x hx ↦ hg_c2.contDiffAt.congr_of_eventuallyEq (heq x (mem_cylSlice_iff.mp hx).2),
      fun x hx ↦ (hg_c2.of_le one_le_two).contDiffAt.congr_of_eventuallyEq
        (heq x (mem_cylLateralSlice_iff.mp hx).2),
      fun x hx ↦ ?_, fun x hx ν' _ ↦ ?_⟩
  · have hlap_g : Laplacian.laplacian g x = 0 := by
      rw [← sum_diag_hessianMatrix_eq_laplacian]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hessianMatrix_apply, show fderiv ℝ g = fun _ ↦
        s • EuclideanSpace.proj (𝕜 := ℝ) (⟨0, hn⟩ : Fin n) from funext fun y ↦ (hfd_g y).fderiv,
        fderiv_const_apply]; rfl
    have hlap : Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin n) ↦ |axialCoord y|) x = 0 := by
      rw [(InnerProductSpace.laplacian_congr_nhds
        (heq x (mem_cylSlice_iff.mp hx).2)).self_of_nhds, hlap_g]
    rw [stationaryDriftOp_apply, hlap, Pi.zero_apply, inner_zero_left]; norm_num
  · rw [show gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ |axialCoord y|) x = gradient g x by
        rw [gradient, gradient, (heq x (mem_cylLateralSlice_iff.mp hx).2).fderiv_eq],
      hgrad_g, inner_smul_left, inner_single_zero_cylLiftNormal hn, mul_zero]

/-- Sharpness counterexample: `W(x) = |axialCoord x|` is a classical stationary supersolution on
both `Iio 0` and `Ioi 0`, yet fails `IsInterfaceStationarySupersol` across `x₀ = 0` because the
one-sided axial slopes satisfy `d_- = -1 < +1 = d_+`. -/
theorem not_isInterfaceStationarySupersol_cusp {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : Ω.Nonempty) :
    IsStationaryCylSupersol Ω (Iio 0) 0 (fun _ ↦ 0) (fun x ↦ |axialCoord x|) ∧
    IsStationaryCylSupersol Ω (Ioi 0) 0 (fun _ ↦ 0) (fun x ↦ |axialCoord x|) ∧
    ¬ IsInterfaceStationarySupersol Ω 0 0 (fun _ ↦ 0) (fun x ↦ |axialCoord x|) := by
  refine ⟨isStationaryCylSupersol_abs_axial_side hn Ω (-1) (fun z hz ↦ by
        filter_upwards [(isOpen_lt continuous_axialCoord continuous_const).mem_nhds hz] with y hy
        rw [abs_of_neg hy, axialCoord_of_pos hn]; change -(y ⟨0, hn⟩) = -1 * y ⟨0, hn⟩; ring),
    isStationaryCylSupersol_abs_axial_side hn Ω 1 (fun z hz ↦ by
        filter_upwards [(isOpen_lt continuous_const continuous_axialCoord).mem_nhds hz] with y hy
        rw [abs_of_pos hy, axialCoord_of_pos hn]; change y ⟨0, hn⟩ = 1 * y ⟨0, hn⟩; ring), ?_⟩
  intro h; obtain ⟨_, _, _, hjump⟩ := isInterfaceStationarySupersol_iff.mp h
  obtain ⟨y₀, hy₀⟩ := hΩ
  let x₀ : EuclideanSpace ℝ (Fin n) := cylCoordInsert y₀ 0
  have hx₀_dom : x₀ ∈ cylDomain Ω :=
    mem_cylDomain_iff.mpr ⟨hn, by rw [cylCrossProj_cylCoordInsert hn]; exact hy₀⟩
  obtain ⟨d_minus, d_plus, hminus, hplus, hle⟩ :=
    hjump x₀ hx₀_dom (axialCoord_cylCoordInsert hn y₀ 0)
  have hfn : (fun s : ℝ ↦ |axialCoord (x₀ + cylCoordInsert 0 s)|) = fun s : ℝ ↦ |s| :=
    funext fun s ↦ by
      rw [axialCoord_add, axialCoord_cylCoordInsert hn, axialCoord_cylCoordInsert hn, zero_add]
  rw [hfn] at hminus hplus
  have hdm : d_minus = -1 := (uniqueDiffOn_Iic 0 0 le_rfl).eq_deriv (Iic 0) hminus
    ((hasDerivAt_id (0 : ℝ)).neg.hasDerivWithinAt.congr
      (fun s hs ↦ abs_of_nonpos (mem_Iic.mp hs)) (by simp))
  have hdp : d_plus = 1 := (uniqueDiffOn_Ici 0 0 le_rfl).eq_deriv (Ici 0) hplus
    ((hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr
      (fun s hs ↦ abs_of_nonneg (mem_Ici.mp hs)) (by simp))
  linarith

/-- Sharpness counterexample for the sign conditions `0 ≤ f 0` and `f 1 ≤ 0`: with
`f(u) = 9 π² (u - 1/2)` (so `f 0 < 0` and `0 < f 1`), `w(x) = (1 - cos(3 π x₀)) / 2` is a
`[0, 1]`-valued classical stationary solution on `D_0^1(Ω)` with cap values `0` at `x₀ = 0` and
`1` at `x₀ = 1`, yet attains `0` and `1` at interior axial coordinates `2/3` and `1/3`. -/
theorem cosineMixedBoundary_not_strictlyConfined {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : Ω.Nonempty) :
    let f : ℝ → ℝ := fun u ↦ 9 * Real.pi ^ 2 * (u - 1 / 2)
    let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (1 - Real.cos (3 * Real.pi * axialCoord x)) / 2
    f 0 < 0 ∧ 0 < f 1 ∧
    (∀ x : EuclideanSpace ℝ (Fin n), w x ∈ Icc 0 1) ∧
    (∀ x ∈ closure (cylDomain Ω), axialCoord x = 0 → w x = 0) ∧
    (∀ x ∈ closure (cylDomain Ω), axialCoord x = 1 → w x = 1) ∧
    IsStationaryCylSol Ω (Ioo 0 1) 0 f w ∧
    (∃ x ∈ closure (cylDomain Ω), 0 < axialCoord x ∧ axialCoord x < 1 ∧ w x = 0) ∧
    (∃ x ∈ closure (cylDomain Ω), 0 < axialCoord x ∧ axialCoord x < 1 ∧ w x = 1) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hn⟩
  let φ : ℝ → ℝ := fun s ↦ (1 - Real.cos (3 * Real.pi * s)) / 2
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (1 - Real.cos (3 * Real.pi * axialCoord x)) / 2
  have hw_eq : w = fun x ↦ φ (L x) := funext fun x ↦ by simp [w, φ, L, axialCoord_of_pos hn]
  have hlin : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ 3 * Real.pi * r) (3 * Real.pi) s := fun s ↦ by
    simpa using (hasDerivAt_id s).const_mul (3 * Real.pi)
  have hφ_d1 : ∀ s : ℝ, HasDerivAt φ ((3 * Real.pi / 2) * Real.sin (3 * Real.pi * s)) s := fun s ↦
    (((hlin s).cos.const_sub (1 : ℝ)).div_const 2).congr_deriv (by ring)
  have hφ_d2 : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ (3 * Real.pi / 2) * Real.sin (3 * Real.pi * r))
      ((9 * Real.pi ^ 2 / 2) * Real.cos (3 * Real.pi * s)) s := fun s ↦
    ((hlin s).sin.const_mul (3 * Real.pi / 2)).congr_deriv (by ring)
  have hw_c2 : ContDiff ℝ 2 w := hw_eq ▸
    (contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul L.contDiff))).div_const 2
  have hw_fderiv : ∀ x : EuclideanSpace ℝ (Fin n),
      fderiv ℝ w x = ((3 * Real.pi / 2) * Real.sin (3 * Real.pi * L x)) • L := fun x ↦ by
    rw [hw_eq]; exact ((hφ_d1 (L x)).comp_hasFDerivAt x L.hasFDerivAt).fderiv
  have hw_grad : ∀ x : EuclideanSpace ℝ (Fin n), gradient w x =
      ((3 * Real.pi / 2) * Real.sin (3 * Real.pi * L x)) •
        EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ) := fun x ↦ by
    apply ext_inner_right ℝ; intro v
    rw [gradient, InnerProductSpace.toDual_symm_apply, hw_fderiv x, inner_smul_left,
      EuclideanSpace.inner_single_left]; simp [L]
  have hcos3 : Real.cos (3 * Real.pi) = -1 := by
    rw [show (3 : ℝ) * Real.pi = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
  obtain ⟨y₀, hy₀⟩ := hΩ
  have h23 : w (cylCoordInsert y₀ (2 / 3)) = 0 := by
    dsimp [w]; rw [axialCoord_cylCoordInsert hn,
      show 3 * Real.pi * (2 / 3 : ℝ) = 2 * Real.pi by ring, Real.cos_two_pi]; norm_num
  have h13 : w (cylCoordInsert y₀ (1 / 3)) = 1 := by
    dsimp [w]; rw [axialCoord_cylCoordInsert hn,
      show 3 * Real.pi * (1 / 3 : ℝ) = Real.pi by ring, Real.cos_pi]; norm_num
  refine ⟨by nlinarith [sq_pos_of_pos Real.pi_pos], by nlinarith [sq_pos_of_pos Real.pi_pos],
    fun x ↦ ⟨by linarith [Real.cos_le_one (3 * Real.pi * axialCoord x)],
      by linarith [Real.neg_one_le_cos (3 * Real.pi * axialCoord x)]⟩,
    fun x _ hx0 ↦ by dsimp [w]; rw [hx0, mul_zero, Real.cos_zero]; norm_num,
    fun x _ hx1 ↦ by dsimp [w]; rw [hx1, mul_one, hcos3]; norm_num, ?_,
    ⟨cylCoordInsert y₀ (2 / 3), cylCoordInsert_mem_closure_cylDomain hn hy₀ (2 / 3),
      by rw [axialCoord_cylCoordInsert hn]; norm_num,
      by rw [axialCoord_cylCoordInsert hn]; norm_num, h23⟩,
    ⟨cylCoordInsert y₀ (1 / 3), cylCoordInsert_mem_closure_cylDomain hn hy₀ (1 / 3),
      by rw [axialCoord_cylCoordInsert hn]; norm_num,
      by rw [axialCoord_cylCoordInsert hn]; norm_num, h13⟩⟩
  refine isStationaryCylSol_iff.mpr ⟨fun _ _ ↦ hw_c2.contDiffAt,
    fun _ _ ↦ (hw_c2.of_le one_le_two).contDiffAt, fun x _ ↦ ?_, fun x _ ν' _ ↦ by
      change inner ℝ (gradient w x) (cylLiftNormal ν') = 0
      rw [hw_grad x, inner_smul_left, inner_single_zero_cylLiftNormal hn, mul_zero]⟩
  have h2 : HasFDerivAt (fderiv ℝ w)
      ((((9 * Real.pi ^ 2 / 2) * Real.cos (3 * Real.pi * L x)) • L).smulRight L) x := by
    rw [show fderiv ℝ w = fun y ↦ ((3 * Real.pi / 2) * Real.sin (3 * Real.pi * L y)) • L from
      funext hw_fderiv]
    exact ((hφ_d2 (L x)).comp_hasFDerivAt x L.hasFDerivAt).smul_const L
  have hlap : Laplacian.laplacian w x = (9 * Real.pi ^ 2 / 2) * Real.cos (3 * Real.pi * L x) := by
    rw [← sum_diag_hessianMatrix_eq_laplacian]
    have hterm : ∀ i : Fin n, hessianMatrix w x i i =
        if i = ⟨0, hn⟩ then (9 * Real.pi ^ 2 / 2) * Real.cos (3 * Real.pi * L x) else 0 :=
      fun i ↦ by
        rw [hessianMatrix_apply, h2.fderiv]
        simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
          smul_eq_mul, L, EuclideanSpace.coe_proj, PiLp.single_apply]
        by_cases hi : i = ⟨0, hn⟩
        · subst hi; simp
        · have hi' : (⟨0, hn⟩ : Fin n) ≠ i := fun h ↦ hi h.symm
          simp [hi, hi']
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change stationaryDriftOp 0 w x = 9 * Real.pi ^ 2 * (w x - 1 / 2)
  rw [stationaryDriftOp_apply, hlap, Pi.zero_apply, inner_zero_left, add_zero]
  dsimp [w, L]; rw [axialCoord_of_pos hn]
  change -((9 * Real.pi ^ 2 / 2) * Real.cos (3 * Real.pi * x ⟨0, hn⟩)) =
    9 * Real.pi ^ 2 * ((1 - Real.cos (3 * Real.pi * x ⟨0, hn⟩)) / 2 - 1 / 2); ring

/-- Sharpness counterexample: the constant-`0` sequence fails `IsClassicalSlabStationarySeq`
because it violates the right-cap Dirichlet condition `w = 1` at `axialCoord x = a`. -/
theorem not_isClassicalSlabStationarySeq_constZero {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : Ω.Nonempty)
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (f : ℝ → ℝ)
    (a : ℝ) (R_seq : ℕ → ℝ) :
    ¬ IsClassicalSlabStationarySeq Ω k f a R_seq (fun _ _ ↦ 0) := by
  intro h; obtain ⟨_, _, hseq⟩ := isClassicalSlabStationarySeq_iff.mp h
  obtain ⟨y₀, hy₀⟩ := hΩ
  have h1 := (hseq 0).2.2.2.1 (cylCoordInsert y₀ a)
    (cylCoordInsert_mem_closure_cylDomain hn hy₀ a) (axialCoord_cylCoordInsert hn y₀ a)
  norm_num at h1

/-- Sharpness counterexample: the identically zero profile does not radiate from the Huxley wave as
`t → -∞` on `closure (cylDomain Ω)`. -/
theorem not_radiatesFromWaveAtBot_zero_huxley {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : Ω.Nonempty) (c : ℝ) :
    ¬ RadiatesFromWaveAtBot Ω huxleyWave c (fun _ _ ↦ 0) := by
  intro h; obtain ⟨T, hT⟩ := radiatesFromWaveAtBot_iff.mp h (1 / 4) (by norm_num)
  obtain ⟨y₀, hy₀⟩ := hΩ
  let x : EuclideanSpace ℝ (Fin n) := cylCoordInsert y₀ (-c * T)
  have hlt := hT T le_rfl x (cylCoordInsert_mem_closure_cylDomain hn hy₀ (-c * T))
  rw [show axialCoord x + c * T = 0 by rw [axialCoord_cylCoordInsert hn]; ring,
    huxleyWave_apply] at hlt
  norm_num at hlt

/-- Sharpness counterexample: the identically zero profile is not asymptotically trapped between
shifted Huxley waves for any parameters `(t₀, z_low, z_high, q_low, q_high)`. -/
theorem not_isAsymptoticallyTrappedBetweenWaves_zero_huxley {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : Ω.Nonempty)
    (c t₀ z_low z_high : ℝ) (q_low q_high : ℝ → ℝ) :
    ¬ IsAsymptoticallyTrappedBetweenWaves Ω huxleyWave c t₀ z_low z_high q_low q_high
      (fun _ _ ↦ 0) := by
  intro h; obtain ⟨hq_low, _, htrap⟩ := isAsymptoticallyTrappedBetweenWaves_iff.mp h
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    (hq_low.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  obtain ⟨y₀, hy₀⟩ := hΩ
  let t : ℝ := max t₀ T₁
  let x : EuclideanSpace ℝ (Fin n) := cylCoordInsert y₀ (-c * t - z_low)
  have hle := (htrap t (le_max_left t₀ T₁) x
    (cylCoordInsert_mem_closure_cylDomain hn hy₀ (-c * t - z_low))).1
  rw [show axialCoord x + c * t + z_low = 0 by rw [axialCoord_cylCoordInsert hn]; ring,
    huxleyWave_apply] at hle
  have hq_lt : q_low t < 1 / 4 := hT₁ t (le_max_right t₀ T₁)
  norm_num at hle; linarith

/-- Sharpness counterexample: the constant profile `1 / 2` fails `IsStationaryCylSol` for the
cubic bistable reaction `f_θ(u) = u * (1 - u) * (u - θ)` whenever `θ ≠ 1 / 2` and `I` is
nonempty. -/
theorem not_isStationaryCylSol_const_half_huxley {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : Ω.Nonempty) {I : Set ℝ} (hI : I.Nonempty)
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {θ : ℝ} (hθ : θ ≠ 1 / 2) :
    ¬ IsStationaryCylSol Ω I k (fun u : ℝ ↦ u * (1 - u) * (u - θ)) (fun _ ↦ 1 / 2) := by
  intro h
  obtain ⟨y₀, hy₀⟩ := hΩ
  obtain ⟨s₀, hs₀⟩ := hI
  have hpde := (isStationaryCylSol_iff.mp h).2.2.1 (cylCoordInsert y₀ s₀)
    (mem_cylSlice_iff.mpr ⟨mem_cylDomain_iff.mpr ⟨hn, by
      rw [cylCrossProj_cylCoordInsert hn]; exact hy₀⟩,
      by rw [axialCoord_cylCoordInsert hn]; exact hs₀⟩)
  have hlap : Laplacian.laplacian (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ))
      (cylCoordInsert y₀ s₀) = 0 := by
    rw [InnerProductSpace.laplacian_const]; rfl
  rw [stationaryDriftOp_apply, hlap] at hpde
  simp only [gradient, fderiv_const_apply, map_zero, inner_zero_right, neg_zero, add_zero] at hpde
  have hne : (1 / 2 : ℝ) * (1 - 1 / 2) * (1 / 2 - θ) ≠ 0 :=
    mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm hθ))
  exact hne hpde.symm

/-- Sharpness counterexample: the constant profile `1 / 2` fails `IsEntireCylSol` for the cubic
bistable reaction `f_θ(u) = u * (1 - u) * (u - θ)` whenever `θ ≠ 1 / 2`. -/
theorem not_isEntireCylSol_const_half_huxley {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ : Ω.Nonempty)
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {θ : ℝ} (hθ : θ ≠ 1 / 2) :
    ¬ IsEntireCylSol Ω k (fun u : ℝ ↦ u * (1 - u) * (u - θ)) (fun _ _ ↦ 1 / 2) := by
  intro h
  obtain ⟨y₀, hy₀⟩ := hΩ
  have hpde := (isEntireCylSol_iff.mp h).2.2.2.2.1 0 (cylCoordInsert y₀ 0)
    (mem_cylDomain_iff.mpr ⟨hn, by rw [cylCrossProj_cylCoordInsert hn]; exact hy₀⟩)
  have hlap : Laplacian.laplacian (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ))
      (cylCoordInsert y₀ 0) = 0 := by
    rw [InnerProductSpace.laplacian_const]; rfl
  rw [deriv_const, stationaryDriftOp_apply, hlap] at hpde
  simp only [gradient, fderiv_const_apply, map_zero, inner_zero_right, neg_zero, add_zero] at hpde
  have hne : (1 / 2 : ℝ) * (1 - 1 / 2) * (1 / 2 - θ) ≠ 0 :=
    mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm hθ))
  exact hne hpde.symm

/-- Sharpness counterexample: every constant profile fails `IsPosInvadingBistableWave` for every
reaction `f` and wave speed `c` because its derivative vanishes identically. -/
theorem not_isPosInvadingBistableWave_const (f : ℝ → ℝ) (u₀ c : ℝ) :
    ¬ IsPosInvadingBistableWave f (fun _ ↦ u₀) c := by
  intro h
  have hpos := (isPosInvadingBistableWave_iff.mp h).2.2.2.2.2.1 0
  rw [deriv_const] at hpos
  exact lt_irrefl 0 hpos

/-- Sharpness counterexample: any constant profile `u₀ ∉ [0, 1]` fails
`IsWeakMixedCylCriticalPoint` on `cylSlab Ω R a` (`R < a`) over a nonempty open cross-section `Ω`
for every candidate weak gradient `G`. -/
theorem not_isWeakMixedCylCriticalPoint_const {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    {R a : ℝ} (hRa : R < a) (H : EuclideanSpace ℝ (Fin n) → ℝ) (f : ℝ → ℝ)
    {u₀ : ℝ} (hu₀ : u₀ ∉ Icc (0 : ℝ) 1)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    ¬ IsWeakMixedCylCriticalPoint Ω R a H f (fun _ ↦ u₀) G := by
  intro h
  have hae := (isWeakMixedCylCriticalPoint_iff.mp h).2.2.2.1
  have hzero : volume (cylSlab Ω R a) = 0 := by
    have hcompl :
        {x : EuclideanSpace ℝ (Fin n) | ¬ u₀ ∈ Icc (0 : ℝ) 1} = Set.univ := by
      ext x; simp [hu₀]
    rw [ae_iff, hcompl, Measure.restrict_apply_univ] at hae
    exact hae
  obtain ⟨y₀, hy₀⟩ := hΩ_ne
  have hne : (cylSlab Ω R a).Nonempty :=
    ⟨cylCoordInsert y₀ ((R + a) / 2), mem_cylSlab_iff.mpr
      ⟨mem_cylDomain_iff.mpr ⟨hn, by rw [cylCrossProj_cylCoordInsert hn]; exact hy₀⟩,
        by rw [axialCoord_cylCoordInsert hn]; constructor <;> linarith⟩⟩
  have hopen : IsOpen (cylSlab Ω R a) := by
    rw [cylSlab_def]; exact isOpen_cylSlice hΩ_open isOpen_Ioo
  exact hopen.measure_ne_zero volume hne hzero

end SharpnessCounterexamples

end PaperLib.Analysis.NonlinearParabolicRegularity.CylindricalRegularity

end
