module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundWeights
public import PaperLib.Analysis.SeveralComplexVariablesDbar.DolbeaultForm
public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexDomain
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Complex.Pompeiu.Basic

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import PaperLib.Analysis.SeveralComplexVariablesDbar.CompoundProof
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Complex.Pompeiu.Lp
import TauCeti.Analysis.Complex.Pompeiu.Weak
import TauCeti.Analysis.Complex.QuadraticLeviForm
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Demailly–Hörmander Compound-Matrix Weighted `L²` `∂̄`-Existence Theorem

Pure-formalization under standard Lean axioms of the Demailly–Hörmander compound-matrix weighted
`L²` `∂̄`-existence
theorem on pseudoconvex domains `D ⊆ EuclideanSpace ℂ (Fin n)` for smooth `(q + 1)`-positive
plurisubharmonic weights and admissible continuous plurisubharmonic weights approximated by
pseudoconvex exhaustions, together with its standard specializations, base-case witnesses,
Hilbert-space Bochner–Kodaira–Nakano bridge, and sharpness counterexamples.

## Main declarations

* **Foundational weight and estimate predicates (re-exported from `CompoundWeights`)**:
  `Complex.IsSmoothCompoundPosWeightOn`, `Complex.IsAdmissibleHormanderWeightOn`,
  `Complex.DemaillyHormanderEstimateAt`, with complete `_def`/`_iff` APIs,
  `Complex.weightedCurvatureQuad_deg_one_eq`, and `Complex.continuousOn_weightedCurvatureQuad`.
* **Base-case (under standard Lean axioms) witnesses, planar realization, BKN bridge, and
  sharpness**:
  `Complex.isSmoothCompoundPosWeightOn_norm_sq_sub_one`,
  `Complex.isAdmissibleHormanderWeightOn_of_smooth`,
  `Complex.exists_weighted_l2_dbar0_fin1_of_isBounded`,
  `Complex.exists_hilbert_dbar_solution_of_bkn_coercivity`,
  `Complex.not_isSmoothCompoundPosWeightOn_zero`,
  `Complex.not_isAdmissibleHormanderWeightOn_neg_norm_sq_univ`,
  `Complex.not_demaillyHormanderEstimateAt_of_nonpos`,
  `Complex.integrableOn_weightedCurvatureQuad_conjShearOneForm_ball`,
  `Complex.not_exists_dbar0_solution_conjShearOneForm_ball`.
* **Main theorem**: `Complex.demaillyHormander_weighted_l2`
  (Hörmander 1965, *Acta Math.* 113, 89–152; Richberg 1968, *Math. Ann.* 175, 257–286;
  Demailly 1982, *Ann. Sci. ÉNS* 15, 457–511).
* **Standard specializations**:
  `Complex.exists_dbar_solution_smooth_compound_weighted_l2`,
  `Complex.exists_dbar_solution_admissible_compound_weighted_l2`,
  `Complex.exists_dbar_solution_smooth_deg_one_weighted_l2`,
  `Complex.exists_dbar_solution_admissible_deg_one_weighted_l2`,
  `Complex.exists_dbar_solution_smooth_fin3_deg_two_weighted_l2`,
  `Complex.exists_dbar_solution_admissible_fin3_deg_two_weighted_l2`,
  `Complex.exists_dbar_solution_add_psh_weighted_l2`,
  `Complex.exists_dbar_solution_add_sum_psh_weighted_l2`.
-/

@[expose] public section

open Bornology ComplexConjugate Filter MeasureTheory Metric Set TauCeti
open scoped ComplexOrder ContDiff ENNReal Matrix NNReal Topology

namespace Complex

/-! ### standard Lean axioms Weight Witnesses -/

section StandardAxiomsHelpersAndWitnesses

variable {n q : ℕ}

/-- Under standard Lean axioms, positive witness for `Complex.IsSmoothCompoundPosWeightOn`: on any
subset
`D ⊆ EuclideanSpace ℂ (Fin (n + 1))`, the strictly plurisubharmonic unit-ball weight
`z ↦ ‖z‖ ^ 2 - 1` is a smooth `(q + 1)`-compound positive plurisubharmonic weight. -/
theorem isSmoothCompoundPosWeightOn_norm_sq_sub_one {n q : ℕ}
    (D : Set (EuclideanSpace ℂ (Fin (n + 1)))) :
    IsSmoothCompoundPosWeightOn (q + 1) D
      (fun z : EuclideanSpace ℂ (Fin (n + 1)) ↦ ‖z‖ ^ 2 - 1) := by
  have hc2 : ContDiff ℝ 2 (fun z : EuclideanSpace ℂ (Fin (n + 1)) ↦ ‖z‖ ^ 2 - 1) :=
    (contDiff_norm_sq ℂ).sub contDiff_const
  have hpsh_univ :
      IsPlurisubharmonicOn (fun z : EuclideanSpace ℂ (Fin (n + 1)) ↦ ((‖z‖ ^ 2 - 1 : ℝ) : EReal))
        univ := by
    refine (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ hc2.contDiffOn).2
      fun z _ v ↦ ?_
    have hsplit : (fun w : EuclideanSpace ℂ (Fin (n + 1)) ↦ ‖w‖ ^ 2 - 1) =
        (fun w ↦ ‖w‖ ^ 2) + fun _ ↦ (-1 : ℝ) := by ext w; simp [sub_eq_add_neg]
    rw [hsplit, TauCeti.leviForm_add (contDiff_norm_sq ℂ).contDiffAt contDiffAt_const,
      TauCeti.leviForm_norm_sq]
    have hc0 : TauCeti.leviForm (fun _ : EuclideanSpace ℂ (Fin (n + 1)) ↦ (-1 : ℝ)) z v v = 0 := by
      apply Complex.ext <;> simp [TauCeti.re_leviForm_apply, TauCeti.im_leviForm_apply]
    simp [hc0, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  exact ⟨hc2.contDiffOn, hpsh_univ.mono (subset_univ D),
    fun z _ ↦ isCompoundPosDef_norm_sq_sub_one (Nat.succ_pos q) z⟩

/-- Under standard Lean axioms, positive witness for `Complex.IsAdmissibleHormanderWeightOn`:
every smooth
`q`-compound positive plurisubharmonic weight `ρ` on a pseudoconvex domain `D` whose exponentially
weighted inverse-curvature density is integrable on `D` is admissible via the constant exhaustion
`D_k = D`, `ρ_k = ρ`. -/
theorem isAdmissibleHormanderWeightOn_of_smooth {D : Set (EuclideanSpace ℂ (Fin n))}
    (hD : IsPseudoconvex D) {ρ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hρ : IsSmoothCompoundPosWeightOn q D ρ) {v : DolbeaultForm n q}
    (hint : IntegrableOn (fun z ↦ weightedCurvatureQuad ρ v z * Real.exp (-ρ z)) D volume) :
    IsAdmissibleHormanderWeightOn q D ρ v
      (fun z ↦ weightedCurvatureQuad ρ v z * Real.exp (-ρ z)) := by
  refine ⟨hρ.1.continuousOn, hρ.2.1, hint,
    fun z hz ↦ mul_nonneg (weightedCurvatureQuad_nonneg (hρ.2.2 z hz) v) (Real.exp_nonneg _),
    fun _ ↦ D, fun _ ↦ ρ, fun _ ↦ ⟨hD, Subset.rfl⟩, monotone_const, iUnion_const D,
    fun _ ↦ hρ, fun _ _ ↦ tendsto_const_nhds, fun K hKD hK ↦ ?_, fun _ _ _ ↦ le_rfl⟩
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn (hρ.1.continuousOn.mono hKD)).bddAbove
  exact ⟨M, Eventually.of_forall fun _ z hz ↦ hM ⟨z, hz, rfl⟩⟩

end StandardAxiomsHelpersAndWitnesses

/-! ### standard Lean axioms Dimension-One Planar Cauchy–Pompeiu Weighted `L²` Realization -/

section PlanarRealization

/-- Canonical complex linear isometry equivalence `EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℂ] ℂ`. -/
private noncomputable def euclideanFin1EquivComplex : EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℂ] ℂ where
  toFun z := z.ofLp 0
  invFun w := EuclideanSpace.single 0 w
  left_inv z := by
    ext i; obtain rfl : i = 0 := Subsingleton.elim i 0; simp
  right_inv w := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' z := by
    change ‖z.ofLp 0‖ = ‖z‖
    have hsq : ‖z‖ ^ 2 = ‖z.ofLp 0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    nlinarith [norm_nonneg z, norm_nonneg (z.ofLp 0)]

/-- Real-linear isometry view of `euclideanFin1EquivComplex` for Haar measure preservation. -/
private noncomputable def euclideanFin1EquivComplexR : EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℝ] ℂ where
  toFun z := z.ofLp 0
  invFun w := EuclideanSpace.single 0 w
  left_inv z := euclideanFin1EquivComplex.left_inv z
  right_inv w := euclideanFin1EquivComplex.right_inv w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' z := euclideanFin1EquivComplex.norm_map z

private lemma cauchyTransform_differentiableAt_complex_of_zero_on_ball {g : ℂ → ℂ}
    (hg_int : Integrable g volume) {w₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hzero : ∀ z ∈ ball w₀ r, g z = 0) :
    DifferentiableAt ℂ (TauCeti.cauchyTransform g) w₀ := by
  let s : Set ℂ := ball w₀ (r / 2)
  have hs : s ∈ 𝓝 w₀ := ball_mem_nhds w₀ (half_pos hr)
  let F : ℂ → ℂ → ℂ := fun w z ↦ (w - z)⁻¹ * g z
  let F' : ℂ → ℂ → ℂ := fun w z ↦ -((w - z) ^ 2)⁻¹ * g z
  have hsep : ∀ z, g z ≠ 0 → ∀ w ∈ s, r / 2 ≤ ‖w - z‖ := fun z hgz w hw ↦ by
    have hz_out : r ≤ dist z w₀ := not_lt.mp fun hlt ↦ hgz (hzero z (mem_ball.mpr hlt))
    have htri : dist z w₀ ≤ dist w z + dist w w₀ := by
      rw [dist_comm w z]; exact dist_triangle z w w₀
    have hww₀ : dist w w₀ < r / 2 := mem_ball.mp hw
    rw [dist_eq_norm w z] at htri
    linarith
  have hF_int (w : ℂ) (hw : w ∈ s) : Integrable (F w) volume := by
    refine (hg_int.norm.const_mul (r / 2)⁻¹).mono'
      (((measurable_const.sub measurable_id).inv).aestronglyMeasurable.mul
        hg_int.aestronglyMeasurable) ?_
    refine Eventually.of_forall fun z ↦ ?_
    by_cases hgz : g z = 0
    · simp [F, hgz]
    · have hne : 0 < ‖w - z‖ := lt_of_lt_of_le (half_pos hr) (hsep z hgz w hw)
      rw [norm_mul, norm_inv]
      exact mul_le_mul_of_nonneg_right
        ((inv_le_inv₀ hne (half_pos hr)).mpr (hsep z hgz w hw)) (norm_nonneg _)
  have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) volume :=
    Filter.eventually_of_mem hs fun w hw ↦ (hF_int w hw).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' w₀) volume :=
    ((((measurable_const.sub measurable_id).pow_const 2).inv.neg).aestronglyMeasurable).mul
      hg_int.aestronglyMeasurable
  have hbound : ∀ᵐ z ∂volume, ∀ w ∈ s, ‖F' w z‖ ≤ ((r / 2) ^ 2)⁻¹ * ‖g z‖ := by
    refine Eventually.of_forall fun z w hw ↦ ?_
    by_cases hgz : g z = 0
    · simp [F', hgz]
    · have hge : (r / 2) ^ 2 ≤ ‖w - z‖ ^ 2 :=
        pow_le_pow_left₀ (half_pos hr).le (hsep z hgz w hw) 2
      have hpos : 0 < ‖w - z‖ ^ 2 := lt_of_lt_of_le (sq_pos_of_pos (half_pos hr)) hge
      rw [norm_mul, norm_neg, norm_inv, norm_pow]
      exact mul_le_mul_of_nonneg_right
        ((inv_le_inv₀ hpos (sq_pos_of_pos (half_pos hr))).mpr hge) (norm_nonneg _)
  have hdiff : ∀ᵐ z ∂volume, ∀ w ∈ s, HasDerivAt (F · z) (F' w z) w := by
    refine Eventually.of_forall fun z w hw ↦ ?_
    by_cases hgz : g z = 0
    · simpa [F, F', hgz] using hasDerivAt_const w (0 : ℂ)
    · have hne : w - z ≠ 0 :=
        norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (half_pos hr) (hsep z hgz w hw)))
      have hd1 : HasDerivAt (fun x : ℂ ↦ x - z) 1 w := (hasDerivAt_id w).sub_const z
      have hd2 : HasDerivAt (fun x : ℂ ↦ (x - z)⁻¹) (-1 / (w - z) ^ 2) w := hd1.inv hne
      simpa [F, F', div_eq_mul_inv] using hd2.mul_const (g z)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas
    (hF_int w₀ (mem_ball_self (half_pos hr))) hF'_meas hbound
    (hg_int.norm.const_mul ((r / 2) ^ 2)⁻¹) hdiff).2
  have hT_eq : TauCeti.cauchyTransform g = fun w ↦ (Real.pi : ℂ)⁻¹ * ∫ z, F w z := by
    ext w; simp [TauCeti.cauchyTransform_apply, F]
  rw [hT_eq]
  exact (hderiv.const_mul (Real.pi : ℂ)⁻¹).differentiableAt

/-- **standard Lean axioms Interior Planar Cauchy–Pompeiu `∂̄`-Inversion**: for any open set `U
⊆ ℂ` and
`C¹` function `f : ℂ → ℂ` on `U` whose indicator `U.indicator f` is integrable, the Cauchy
transform `TauCeti.cauchyTransform (U.indicator f)` is real-differentiable at every `w₀ ∈ U` with
`∂̄`-derivative `f w₀`. -/
theorem cauchyTransform_indicator_solves_dbar {U : Set ℂ} (hU_open : IsOpen U)
    {f : ℂ → ℂ} (hf_c1 : ContDiffOn ℝ 1 f U) (hg_int : Integrable (U.indicator f) volume)
    {w₀ : ℂ} (hw₀ : w₀ ∈ U) :
    DifferentiableAt ℝ (TauCeti.cauchyTransform (U.indicator f)) w₀ ∧
      TauCeti.conjWirtingerDeriv (TauCeti.cauchyTransform (U.indicator f)) w₀ 1 = f w₀ := by
  let g : ℂ → ℂ := U.indicator f
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hU_open w₀ hw₀
  let r : ℝ := r₀ / 3
  have hr_pos : 0 < r := by positivity
  let χ : ContDiffBump w₀ := ⟨r, 2 * r, hr_pos, by linarith⟩
  let g_in : ℂ → ℂ := fun z ↦ (χ z : ℂ) * g z
  let g_out : ℂ → ℂ := fun z ↦ (1 - (χ z : ℂ)) * g z
  have hg_in_c1 : ContDiff ℝ 1 g_in := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · have hev : g_in =ᶠ[𝓝 z] fun y ↦ (χ y : ℂ) * f y := by
        filter_upwards [hU_open.mem_nhds hz] with y hy; simp [g_in, g, Set.indicator_of_mem hy]
      exact ((Complex.ofRealCLM.contDiff.comp χ.contDiff).contDiffAt.mul
        (hf_c1.contDiffAt (hU_open.mem_nhds hz))).congr_of_eventuallyEq hev
    · have hout : z ∈ (closedBall w₀ (2 * r))ᶜ := fun hm ↦
        hz (hr₀_sub (closedBall_subset_ball (by dsimp [r]; linarith) hm))
      have hev : g_in =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hout] with y hy
        have hd : χ.rOut ≤ dist y w₀ := le_of_lt (lt_of_not_ge (by simpa [χ] using hy))
        simp [g_in, χ.zero_of_le_dist hd]
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev
  have hg_in_supp : HasCompactSupport g_in := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall w₀ (2 * r))
      fun z hz ↦ ?_
    by_contra hnot
    have hd : χ.rOut ≤ dist z w₀ := le_of_lt (lt_of_not_ge (by simpa [χ] using hnot))
    exact hz (by simp [g_in, χ.zero_of_le_dist hd])
  have hg_in_int : Integrable g_in volume :=
    hg_in_c1.continuous.integrable_of_hasCompactSupport hg_in_supp
  have hg_out_int : Integrable g_out volume := by
    have heq : g_out = g - g_in := by ext z; simp only [g_out, g_in, Pi.sub_apply]; ring
    rw [heq]; exact hg_int.sub hg_in_int
  have hg_out_zero : ∀ z ∈ ball w₀ r, g_out z = 0 := fun z hz ↦ by
    have h1 : χ z = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hz)
    simp [g_out, h1]
  have hdiff_in : DifferentiableAt ℝ (TauCeti.cauchyTransform g_in) w₀ :=
    (hg_in_supp.hasFDerivAt_cauchyTransform hg_in_c1 w₀).differentiableAt
  have hdbar_in : TauCeti.conjWirtingerDeriv (TauCeti.cauchyTransform g_in) w₀ 1 = f w₀ := by
    rw [hg_in_supp.conjWirtingerDeriv_cauchyTransform hg_in_c1 w₀]
    have h1 : χ w₀ = 1 := χ.one_of_mem_closedBall (mem_closedBall_self hr_pos.le)
    simp [g_in, g, h1, Set.indicator_of_mem hw₀]
  have hdiff_out_C : DifferentiableAt ℂ (TauCeti.cauchyTransform g_out) w₀ :=
    cauchyTransform_differentiableAt_complex_of_zero_on_ball hg_out_int hr_pos hg_out_zero
  have hdiff_out : DifferentiableAt ℝ (TauCeti.cauchyTransform g_out) w₀ :=
    hdiff_out_C.restrictScalars ℝ
  have hdbar_out : TauCeti.conjWirtingerDeriv (TauCeti.cauchyTransform g_out) w₀ 1 = 0 := by
    rw [hdiff_out_C.conjWirtingerDeriv_eq_zero]; simp
  have hT_split : TauCeti.cauchyTransform g =ᶠ[𝓝 w₀]
      TauCeti.cauchyTransform g_in + TauCeti.cauchyTransform g_out := by
    filter_upwards [ball_mem_nhds w₀ (half_pos hr_pos)] with w hw
    have hint1 : Integrable (fun z ↦ (w - z)⁻¹ • g_in z) volume :=
      (Complex.locallyIntegrable_sub_inv w).integrable_smul_right_of_hasCompactSupport
        hg_in_c1.continuous hg_in_supp
    have hint2 : Integrable (fun z ↦ (w - z)⁻¹ • g_out z) volume := by
      refine (hg_out_int.norm.const_mul (r / 2)⁻¹).mono'
        (((measurable_const.sub measurable_id).inv).aestronglyMeasurable.smul
          hg_out_int.aestronglyMeasurable) ?_
      refine Eventually.of_forall fun z ↦ ?_
      by_cases hgz : g_out z = 0
      · simp [hgz]
      · have hz_out : r ≤ dist z w₀ := not_lt.mp fun hlt ↦ hgz (hg_out_zero z (mem_ball.mpr hlt))
        have htri : dist z w₀ ≤ dist w z + dist w w₀ := by
          rw [dist_comm w z]; exact dist_triangle z w w₀
        have hww₀ : dist w w₀ < r / 2 := mem_ball.mp hw
        rw [dist_eq_norm w z] at htri
        have hsep : r / 2 ≤ ‖w - z‖ := by linarith
        rw [smul_eq_mul, norm_mul, norm_inv]
        exact mul_le_mul_of_nonneg_right
          ((inv_le_inv₀ (lt_of_lt_of_le (half_pos hr_pos) hsep) (half_pos hr_pos)).mpr hsep)
          (norm_nonneg _)
    simp only [Pi.add_apply, TauCeti.cauchyTransform_apply, ← smul_add, ← integral_add hint1 hint2]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [smul_eq_mul, g_in, g_out]; ring
  refine ⟨(hdiff_in.add hdiff_out).congr_of_eventuallyEq hT_split, ?_⟩
  rw [hT_split.conjWirtingerDeriv_eq, TauCeti.conjWirtingerDeriv_add hdiff_in hdiff_out]
  simp [hdbar_in, hdbar_out]

/-- **Under standard Lean axioms, dimension-one bounded open domain weighted `L²`
`∂̄`-solvability**:
every bounded open set `D ⊆ EuclideanSpace ℂ (Fin 1)` is pseudoconvex, and with the strictly
plurisubharmonic weight `ρ(z) = ‖z‖ ^ 2 - 1` there exists an explicit constant `C > 0` depending
only on `D` such that every `C¹` `(0, 1)`-form `v` on `D` with integrable exponentially weighted
inverse-curvature density admits a classical `(0, 0)`-form solution `u` of `∂̄ u = v` on `D`
satisfying
`∫ z in D, weightedL2Density ρ u z ≤ C * ∫ z in D, weightedCurvatureQuad ρ v z * exp (-ρ z)`. -/
theorem exists_weighted_l2_dbar0_fin1_of_isBounded
    {D : Set (EuclideanSpace ℂ (Fin 1))} (hD_open : IsOpen D) (hD_bdd : IsBounded D) :
    IsPseudoconvex D ∧
      let ρ : EuclideanSpace ℂ (Fin 1) → ℝ := fun z ↦ ‖z‖ ^ 2 - 1
      ∃ C : ℝ, 0 < C ∧
        ∀ v : DolbeaultForm 1 1,
          IsClosedDolbeaultFormOn D v →
          IntegrableOn (fun z ↦ weightedCurvatureQuad ρ v z * Real.exp (-ρ z)) D volume →
          ∃ u : DolbeaultForm 1 0,
            IsDbarSolutionOn D v u ∧
            IntegrableOn (weightedL2Density ρ u) D volume ∧
            ∫ z in D, weightedL2Density ρ u z ≤
              C * ∫ z in D, weightedCurvatureQuad ρ v z * Real.exp (-ρ z) := by
  let e : EuclideanSpace ℂ (Fin 1) ≃ₗᵢ[ℂ] ℂ := euclideanFin1EquivComplex
  let eCL : EuclideanSpace ℂ (Fin 1) ≃L[ℂ] ℂ := e.toContinuousLinearEquiv
  let eM : EuclideanSpace ℂ (Fin 1) ≃ᵐ ℂ := e.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving eM volume volume := euclideanFin1EquivComplexR.measurePreserving
  let U : Set ℂ := e '' D
  have hU_open : IsOpen U := e.toHomeomorph.isOpenMap D hD_open
  have hD_pc : IsPseudoconvex D :=
    (isPseudoconvex_image_continuousLinearEquiv eCL).mp (isPseudoconvex_of_isOpen_complex hU_open)
  refine ⟨hD_pc, ?_⟩
  dsimp only
  let ρ : EuclideanSpace ℂ (Fin 1) → ℝ := fun z ↦ ‖z‖ ^ 2 - 1
  obtain ⟨R₀, hR₀_sub⟩ := hD_bdd.subset_closedBall (0 : EuclideanSpace ℂ (Fin 1))
  let R : ℝ≥0 := ⟨max R₀ 0 + 1, by positivity⟩
  have hR_coe : (R : ℝ) = max R₀ 0 + 1 := rfl
  have hR_pos : 0 < (R : ℝ) := by rw [hR_coe]; positivity
  have hD_R : ∀ z ∈ D, ‖z‖ ≤ (R : ℝ) := fun z hz ↦
    (mem_closedBall_zero_iff.mp (hR₀_sub hz)).trans (by rw [hR_coe]; linarith [le_max_left R₀ 0])
  have hU_sub : U ⊆ closedBall (0 : ℂ) (R : ℝ) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff, e.norm_map]; exact hD_R z hz
  have hU_pre : eM ⁻¹' U = D := by ext z; simp [U, eM, e.injective.mem_set_image]
  have hU_symm : eM.symm ⁻¹' D = U := by rw [← hU_pre, preimage_preimage]; simp
  have hmp_res : MeasurePreserving eM (volume.restrict D) (volume.restrict U) :=
    hU_pre ▸ hmp.restrict_preimage hU_open.measurableSet
  have hmp_symm_res : MeasurePreserving eM.symm (volume.restrict U) (volume.restrict D) :=
    hU_symm ▸ (hmp.symm eM).restrict_preimage hD_open.measurableSet
  have hquad_eq (v : DolbeaultForm 1 1) (z : EuclideanSpace ℂ (Fin 1)) :
      weightedCurvatureQuad ρ v z = ‖v (singleOrderEmb 0) z‖ ^ 2 := by
    rw [weightedCurvatureQuad_deg_one_eq, leviMatrix_norm_sq_sub_const, inv_one,
      Matrix.one_mulVec, dotProduct, Fin.sum_univ_one, Pi.star_apply, RCLike.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hexp_upper (z : EuclideanSpace ℂ (Fin 1)) : Real.exp (-ρ z) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (by dsimp [ρ]; nlinarith [sq_nonneg ‖z‖])
  have hexp_lower {z : EuclideanSpace ℂ (Fin 1)} (hz : z ∈ D) :
      Real.exp (1 - (R : ℝ) ^ 2) ≤ Real.exp (-ρ z) :=
    Real.exp_le_exp.mpr (by
      dsimp [ρ]
      have hsq : ‖z‖ ^ 2 ≤ (R : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) (hD_R z hz) 2
      linarith)
  let C_out : ℝ := (4 * (R : ℝ)) ^ 2 * Real.exp ((R : ℝ) ^ 2)
  refine ⟨C_out, by positivity, fun v hv_cl hv_int ↦ ?_⟩
  let f₀ : EuclideanSpace ℂ (Fin 1) → ℂ := v (singleOrderEmb 0)
  have hf₀_c1 : ContDiffOn ℝ 1 f₀ D := (isClosedDolbeaultFormOn_iff.mp hv_cl).1 (singleOrderEmb 0)
  have hf₀_unw : IntegrableOn (fun z ↦ ‖f₀ z‖ ^ 2) D volume := by
    refine (hv_int.const_mul (Real.exp ((R : ℝ) ^ 2 - 1))).mono'
      ((hf₀_c1.continuousOn.norm.pow 2).aestronglyMeasurable hD_open.measurableSet) ?_
    filter_upwards [ae_restrict_mem hD_open.measurableSet] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _), hquad_eq v z, mul_comm (Real.exp ((R : ℝ) ^ 2 - 1)),
      mul_assoc, ← Real.exp_add]
    have hge1 : 1 ≤ Real.exp (-ρ z + ((R : ℝ) ^ 2 - 1)) := Real.one_le_exp <| by
      dsimp [ρ]
      have hsq : ‖z‖ ^ 2 ≤ (R : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) (hD_R z hz) 2
      linarith
    nlinarith [sq_nonneg ‖f₀ z‖]
  let f : ℂ → ℂ := f₀ ∘ eM.symm
  let g : ℂ → ℂ := U.indicator f
  have hf_c1 : ContDiffOn ℝ 1 f U :=
    hf₀_c1.comp ((e.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffOn)
      (fun w hw ↦ by obtain ⟨z, hz, rfl⟩ := hw; simpa [eM] using hz)
  have hf_mem : MemLp f 2 (volume.restrict U) :=
    ((memLp_two_iff_integrable_sq_norm
      (hf₀_c1.continuousOn.aestronglyMeasurable hD_open.measurableSet)).mpr hf₀_unw
      |>.comp_measurePreserving hmp_symm_res)
  have hg_supp : Function.support g ⊆ closedBall (0 : ℂ) (R : ℝ) :=
    Set.support_indicator_subset.trans hU_sub
  have hg_mem_cb : MemLp g 2 (volume.restrict (closedBall (0 : ℂ) (R : ℝ))) := by
    refine (memLp_indicator_iff_restrict hU_open.measurableSet.nullMeasurableSet).mpr ?_
    rwa [Measure.restrict_restrict hU_open.measurableSet, inter_eq_self_of_subset_left hU_sub]
  have hg_eLp_eq : eLpNorm g 2 (volume.restrict (closedBall (0 : ℂ) (R : ℝ))) =
      eLpNorm f 2 (volume.restrict U) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hU_open.measurableSet.nullMeasurableSet,
      Measure.restrict_restrict hU_open.measurableSet, inter_eq_self_of_subset_left hU_sub]
  have hg_int : Integrable g volume := by
    have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) (R : ℝ))) :=
      isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
    have h1 := (integrable_indicator_iff measurableSet_closedBall).mpr
      (hg_mem_cb.integrable one_le_two)
    rwa [indicator_eq_self.mpr hg_supp] at h1
  have hTg_mem_U : MemLp (TauCeti.cauchyTransform g) 2 (volume.restrict U) :=
    (TauCeti.memLp_cauchyTransform (R := R) one_le_two hg_mem_cb hg_supp).mono_measure
      (Measure.restrict_mono hU_sub le_rfl)
  have hTg_sq_le : ∫ w in U, ‖TauCeti.cauchyTransform g w‖ ^ 2 ≤
      (4 * (R : ℝ)) ^ 2 * ∫ w in U, ‖f w‖ ^ 2 := by
    have hTg_eLp : eLpNorm (TauCeti.cauchyTransform g) 2 (volume.restrict U) ≤
        (4 * R : ℝ≥0) * eLpNorm f 2 (volume.restrict U) := by
      have h2 := TauCeti.eLpNorm_cauchyTransform_le (f := g) (c := (0 : ℂ)) (r := R) (R := R)
        (p := 2) one_le_two hg_mem_cb.aestronglyMeasurable hg_supp
      rw [show (2 * (R + R) : ℝ≥0) = 4 * R by ring, hg_eLp_eq] at h2
      exact (eLpNorm_mono_measure _ (Measure.restrict_mono hU_sub le_rfl)).trans h2
    rw [← hTg_mem_U.norm_toLp_sq, Lp.norm_toLp, ← hf_mem.norm_toLp_sq, Lp.norm_toLp, ← mul_pow]
    have hle := (ENNReal.toReal_le_toReal hTg_mem_U.eLpNorm_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top hf_mem.eLpNorm_ne_top)).mpr hTg_eLp
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_ofNat] at hle
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hle 2
  let u₀ : EuclideanSpace ℂ (Fin 1) → ℂ := TauCeti.cauchyTransform g ∘ e
  let u : DolbeaultForm 1 0 := fun _ ↦ u₀
  have hu₀_sol : IsDbar0SolutionOn D v u₀ := by
    refine isDbar0SolutionOn_iff.mpr ⟨fun z hz ↦ ?_, fun I z hz ↦ ?_⟩
    · have h1 := (cauchyTransform_indicator_solves_dbar hU_open hf_c1 hg_int ⟨z, hz, rfl⟩).1
      exact (h1.comp z
        (e.toContinuousLinearMap.restrictScalars ℝ).differentiableAt).differentiableWithinAt
    · obtain ⟨hdiff_T, hdbar_T⟩ :=
        cauchyTransform_indicator_solves_dbar hU_open hf_c1 hg_int ⟨z, hz, rfl⟩
      have hI : I = singleOrderEmb 0 := by
        rw [← singleOrderEmb_apply_zero I]; congr 1; exact Subsingleton.elim _ _
      subst hI
      rw [dbar0_apply, singleOrderEmb_apply, dbarCoord_def]
      have hdir : e (EuclideanSpace.single (0 : Fin 1) (1 : ℂ)) = 1 := by
        change (EuclideanSpace.single (0 : Fin 1) (1 : ℂ)).ofLp 0 = 1; simp
      have he_diff : DifferentiableAt ℝ u₀ z :=
        hdiff_T.comp z (e.toContinuousLinearMap.restrictScalars ℝ).differentiableAt
      have hline : (fun t : ℂ ↦ u₀ (z + t • EuclideanSpace.single (0 : Fin 1) 1)) =
          fun t : ℂ ↦ TauCeti.cauchyTransform g (e z + t • (1 : ℂ)) := by
        ext t; simp [u₀, map_add, map_smul, hdir]
      rw [TauCeti.conjWirtingerDeriv_apply_eq_conjWirtingerDeriv_line he_diff, hline,
        ← TauCeti.conjWirtingerDeriv_apply_eq_conjWirtingerDeriv_line hdiff_T, hdbar_T]
      simp [f, f₀, eM]
  have hu_sol : IsDbarSolutionOn D v u :=
    isDbarSolutionOn_zero_deg_iff_isDbar0SolutionOn.mpr hu₀_sol
  have hu₀_mem : MemLp u₀ 2 (volume.restrict D) := hTg_mem_U.comp_measurePreserving hmp_res
  have hu₀_unw : IntegrableOn (fun z ↦ ‖u₀ z‖ ^ 2) D volume :=
    (memLp_two_iff_integrable_sq_norm hu₀_mem.aestronglyMeasurable).mp hu₀_mem
  have hdens_eq (z : EuclideanSpace ℂ (Fin 1)) :
      weightedL2Density ρ u z = ‖u₀ z‖ ^ 2 * Real.exp (-ρ z) := by
    rw [weightedL2Density_apply,
      show (Finset.univ : Finset (Fin 0 ↪o Fin 1)) = {emptyOrderEmb 1} by
        ext I; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        ext a; exact Fin.elim0 a,
      Finset.sum_singleton]
  have hu_int : IntegrableOn (weightedL2Density ρ u) D volume := by
    refine (hu₀_unw.const_mul (Real.exp 1)).mono' ?_ ?_
    · have hcont_ρ : Continuous ρ := (continuous_norm.pow 2).sub continuous_const
      have hm := (hu₀_mem.aestronglyMeasurable.norm.pow 2).mul
        (Real.continuous_exp.comp hcont_ρ.neg).aestronglyMeasurable
      exact hm.congr (Eventually.of_forall fun z ↦ (hdens_eq z).symm)
    · filter_upwards [ae_restrict_mem hD_open.measurableSet] with z _
      rw [hdens_eq z, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)),
        mul_comm (Real.exp 1)]
      exact mul_le_mul_of_nonneg_left (hexp_upper z) (sq_nonneg _)
  have hu₀_sq_le : ∫ z in D, ‖u₀ z‖ ^ 2 ≤ (4 * (R : ℝ)) ^ 2 * ∫ z in D, ‖f₀ z‖ ^ 2 := by
    have h1 : ∫ z in D, ‖u₀ z‖ ^ 2 = ∫ w in U, ‖TauCeti.cauchyTransform g w‖ ^ 2 := by
      simpa [u₀, eM] using hmp_res.integral_comp eM.measurableEmbedding
        (fun w ↦ ‖TauCeti.cauchyTransform g w‖ ^ 2)
    have h2 : ∫ z in D, ‖f₀ z‖ ^ 2 = ∫ w in U, ‖f w‖ ^ 2 := by
      simpa [f, eM] using hmp_res.integral_comp eM.measurableEmbedding (fun w ↦ ‖f w‖ ^ 2)
    rw [h1, h2]; exact hTg_sq_le
  refine ⟨u, hu_sol, hu_int, ?_⟩
  have h1 : ∫ z in D, weightedL2Density ρ u z ≤ Real.exp 1 * ∫ z in D, ‖u₀ z‖ ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hu_int (hu₀_unw.const_mul (Real.exp 1)) hD_open.measurableSet
      fun z _ ↦ ?_
    rw [hdens_eq z, mul_comm (Real.exp 1)]
    exact mul_le_mul_of_nonneg_left (hexp_upper z) (sq_nonneg _)
  have h2 : Real.exp (1 - (R : ℝ) ^ 2) * ∫ z in D, ‖f₀ z‖ ^ 2 ≤
      ∫ z in D, weightedCurvatureQuad ρ v z * Real.exp (-ρ z) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hf₀_unw.const_mul (Real.exp (1 - (R : ℝ) ^ 2))) hv_int
      hD_open.measurableSet fun z hz ↦ ?_
    rw [hquad_eq v z, mul_comm (Real.exp (1 - (R : ℝ) ^ 2))]
    exact mul_le_mul_of_nonneg_left (hexp_lower hz) (sq_nonneg _)
  have hexp_id : Real.exp 1 * (4 * (R : ℝ)) ^ 2 =
      C_out * Real.exp (1 - (R : ℝ) ^ 2) := by
    dsimp only [C_out]
    rw [mul_assoc, ← Real.exp_add, show (R : ℝ) ^ 2 + (1 - (R : ℝ) ^ 2) = 1 by ring, mul_comm]
  calc ∫ z in D, weightedL2Density ρ u z
      ≤ Real.exp 1 * ∫ z in D, ‖u₀ z‖ ^ 2 := h1
    _ ≤ Real.exp 1 * ((4 * (R : ℝ)) ^ 2 * ∫ z in D, ‖f₀ z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hu₀_sq_le (Real.exp_nonneg _)
    _ = C_out * (Real.exp (1 - (R : ℝ) ^ 2) * ∫ z in D, ‖f₀ z‖ ^ 2) := by
        rw [← mul_assoc, hexp_id, mul_assoc]
    _ ≤ C_out * ∫ z in D, weightedCurvatureQuad ρ v z * Real.exp (-ρ z) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

end PlanarRealization

/-! ### Unbundled standard Lean axioms Hilbert-Space Bochner–Kodaira–Nakano Existence Bridge -/

section HilbertBKNBridge

private lemma norm_inner_pos_symm_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (hsymm : ∀ x y : H, inner ℂ (A x) y = inner ℂ x (A y))
    (hpos : ∀ x : H, 0 ≤ (inner ℂ (A x) x).re) (x y : H) :
    ‖inner ℂ (A x) y‖ ^ 2 ≤ (inner ℂ (A x) x).re * (inner ℂ (A y) y).re := by
  by_cases hxy : inner ℂ (A x) y = 0
  · rw [hxy, norm_zero, zero_pow two_ne_zero]; exact mul_nonneg (hpos x) (hpos y)
  · let c : ℂ := (inner ℂ (A x) y)⁻¹ * (‖inner ℂ (A x) y‖ : ℂ)
    have hc_norm : ‖c‖ = 1 := by
      simp [c, norm_inv, Complex.norm_real, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hxy)]
    have hc_mul : c * inner ℂ (A x) y = (‖inner ℂ (A x) y‖ : ℂ) := by
      dsimp [c]; rw [mul_comm _ (‖_‖ : ℂ), mul_assoc, inv_mul_cancel₀ hxy, mul_one]
    have hquad (t : ℝ) : 0 ≤ (inner ℂ (A x) x).re + 2 * t * ‖inner ℂ (A x) y‖ +
        t ^ 2 * (inner ℂ (A y) y).re := by
      have h0 := hpos (x + (t : ℂ) • (c • y))
      have hexp : inner ℂ (A (x + (t : ℂ) • (c • y))) (x + (t : ℂ) • (c • y)) =
          inner ℂ (A x) x + (t : ℂ) * (c * inner ℂ (A x) y) +
          (t : ℂ) * conj (c * inner ℂ (A x) y) +
          ((t : ℂ) * (t : ℂ)) * (conj c * c * inner ℂ (A y) y) := by
        simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
          inner_smul_right, Complex.conj_ofReal, hsymm y x, ← inner_conj_symm (A x) y,
          map_mul, starRingEnd_self_apply]
        ring
      have hcc : conj c * c = 1 := by
        rw [Complex.conj_mul', hc_norm]; simp
      rw [hexp, hc_mul, hcc, one_mul, Complex.conj_ofReal] at h0
      simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, mul_zero, add_zero, sub_zero] at h0
      nlinarith
    set a := (inner ℂ (A x) x).re
    set b := ‖inner ℂ (A x) y‖
    set d := (inner ℂ (A y) y).re
    have hd_nn : 0 ≤ d := hpos y
    rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
    · have hlin (t : ℝ) : 0 ≤ a + 2 * t * b := by
        have ht := hquad t; rw [← hd0, mul_zero, add_zero] at ht; exact ht
      have hb0 : b = 0 := by
        by_contra hb_ne
        have hb_pos : 0 < b := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hb_ne)
        have ht := hlin (-(a + 1) / (2 * b))
        have hcalc : a + 2 * (-(a + 1) / (2 * b)) * b = -1 := by field_simp; ring
        linarith
      rw [hb0, zero_pow two_ne_zero]; exact mul_nonneg (hpos x) hd_nn
    · have ht := hquad (-b / d)
      have hcalc : d * (a + 2 * (-b / d) * b + (-b / d) ^ 2 * d) = a * d - b ^ 2 := by
        field_simp [hd_pos.ne']; ring
      nlinarith [mul_nonneg hd_pos.le ht]

/-- **standard Lean axioms Unbundled Hilbert-Space Bochner–Kodaira–Nakano Existence Bridge**:
given Hilbert spaces `H₀, H₁`, a complex inner-product space `H₂`, a complex `dbar₁ ∘ dbar₀ = 0` of
continuous linear operators, and a positive symmetric curvature operator `curvOp` with right
inverse `curvInv` satisfying the Bochner–Kodaira–Nakano coercivity bound
`(inner ℂ (curvOp φ) φ).re ≤ C * (‖dbar₀.adjoint φ‖ ^ 2 + ‖dbar₁ φ‖ ^ 2)`, every `v ∈ ker dbar₁`
admits a solution `u : H₀` of `dbar₀ u = v` satisfying `‖u‖ ^ 2 ≤ C * (inner ℂ v (curvInv v)).re`.
-/
theorem exists_hilbert_dbar_solution_of_bkn_coercivity
    {H₀ H₁ H₂ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (dbar₀ : H₀ →L[ℂ] H₁) (dbar₁ : H₁ →L[ℂ] H₂)
    (curvOp curvInv : H₁ →L[ℂ] H₁) {C : ℝ} (hC : 0 ≤ C)
    (hcplx : dbar₁.comp dbar₀ = 0)
    (hsymm : ∀ x y : H₁, inner ℂ (curvOp x) y = inner ℂ x (curvOp y))
    (hpos : ∀ x : H₁, 0 ≤ (inner ℂ (curvOp x) x).re)
    (hinv : ∀ x : H₁, curvOp (curvInv x) = x)
    (hbkn : ∀ φ : H₁, (inner ℂ (curvOp φ) φ).re ≤ C * (‖dbar₀.adjoint φ‖ ^ 2 + ‖dbar₁ φ‖ ^ 2))
    {v : H₁} (hv : dbar₁ v = 0) :
    ∃ u : H₀, dbar₀ u = v ∧ ‖u‖ ^ 2 ≤ C * (inner ℂ v (curvInv v)).re := by
  let K : Submodule ℂ H₁ := LinearMap.ker dbar₁.toLinearMap
  have hK_closed : IsClosed (K : Set H₁) := dbar₁.isClosed_ker
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have h_quad_nn : 0 ≤ (inner ℂ v (curvInv v)).re := by
    have h1 := hpos (curvInv v)
    rwa [hinv v] at h1
  let Ival : ℝ := C * (inner ℂ v (curvInv v)).re
  have hIval_nn : 0 ≤ Ival := mul_nonneg hC h_quad_nn
  have hbound (φ : H₁) : ‖inner ℂ v φ‖ ≤ Real.sqrt Ival * ‖dbar₀.adjoint φ‖ := by
    obtain ⟨φ₁, hφ₁_ker, φ₂, hφ₂_orth, hadd⟩ := K.exists_add_mem_mem_orthogonal φ
    have hinner_eq : inner ℂ v φ = inner ℂ v φ₁ := by
      have h0 : inner ℂ v φ₂ = 0 := hφ₂_orth v hv
      conv_lhs => rw [hadd, inner_add_right, h0, add_zero]
    have hadj_eq : dbar₀.adjoint φ₁ = dbar₀.adjoint φ := by
      have hadj₂ : dbar₀.adjoint φ₂ = 0 := by
        refine ext_inner_left ℂ fun x ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
        have hxK : dbar₀ x ∈ K := by
          change dbar₁ (dbar₀ x) = 0
          simpa using DFunLike.congr_fun hcplx x
        exact hφ₂_orth (dbar₀ x) hxK
      conv_rhs => rw [hadd, map_add, hadj₂, add_zero]
    have hcs : ‖inner ℂ v φ₁‖ ^ 2 ≤
        (inner ℂ v (curvInv v)).re * (inner ℂ (curvOp φ₁) φ₁).re := by
      have h1 := norm_inner_pos_symm_sq_le curvOp hsymm hpos (curvInv v) φ₁
      rwa [hinv v] at h1
    have hsq : ‖inner ℂ v φ‖ ^ 2 ≤ (Real.sqrt Ival * ‖dbar₀.adjoint φ‖) ^ 2 := by
      rw [hinner_eq, mul_pow, Real.sq_sqrt hIval_nn]
      calc ‖inner ℂ v φ₁‖ ^ 2
          ≤ (inner ℂ v (curvInv v)).re * (inner ℂ (curvOp φ₁) φ₁).re := hcs
        _ ≤ (inner ℂ v (curvInv v)).re * (C * (‖dbar₀.adjoint φ₁‖ ^ 2 + ‖dbar₁ φ₁‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hbkn φ₁) h_quad_nn
        _ = Ival * ‖dbar₀.adjoint φ‖ ^ 2 := by
            have hd1 : dbar₁ φ₁ = 0 := hφ₁_ker
            rw [hd1, norm_zero, zero_pow two_ne_zero, add_zero, hadj_eq]; dsimp [Ival]; ring
    nlinarith [norm_nonneg (inner ℂ v φ),
      mul_nonneg (Real.sqrt_nonneg Ival) (norm_nonneg (dbar₀.adjoint φ))]
  let V : Submodule ℂ H₀ := LinearMap.range dbar₀.adjoint.toLinearMap
  let Vbar : Submodule ℂ H₀ := V.topologicalClosure
  have : CompleteSpace Vbar := V.isClosed_topologicalClosure.completeSpace_coe
  let e : H₁ →ₗ[ℂ] Vbar :=
    dbar₀.adjoint.toLinearMap.codRestrict Vbar fun φ ↦
      V.le_topologicalClosure (LinearMap.mem_range_self _ φ)
  have he_dense : DenseRange e := fun y ↦ mem_closure_iff_nhds.2 fun U hU ↦ by
    rw [nhds_induced] at hU
    obtain ⟨W, hW_nhds, hWU⟩ := hU
    obtain ⟨_, hw_W, φ, rfl⟩ := mem_closure_iff_nhds.1 y.2 W hW_nhds
    exact ⟨e φ, hWU hw_W, ⟨φ, rfl⟩⟩
  let L : H₁ →ₗ[ℂ] ℂ := (innerSL ℂ v).toLinearMap
  have hL_bound (φ : H₁) : ‖L φ‖ ≤ Real.sqrt Ival * ‖e φ‖ := hbound φ
  let ℓ : StrongDual ℂ Vbar := L.extendOfNorm e
  have hℓ_norm : ‖ℓ‖ ≤ Real.sqrt Ival :=
    LinearMap.opNorm_extendOfNorm_le he_dense (Real.sqrt_nonneg Ival) hL_bound
  let U_sub : Vbar := (InnerProductSpace.toDual ℂ Vbar).symm ℓ
  let u : H₀ := U_sub.1
  have hu_norm : ‖u‖ ≤ Real.sqrt Ival :=
    (LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℂ Vbar).symm ℓ).trans_le hℓ_norm
  refine ⟨u, ?_, (pow_le_pow_left₀ (norm_nonneg u) hu_norm 2).trans_eq (Real.sq_sqrt hIval_nn)⟩
  refine ext_inner_right ℂ fun φ ↦ ?_
  rw [← ContinuousLinearMap.adjoint_inner_right]
  have h1 : inner ℂ U_sub (e φ) = L φ :=
    InnerProductSpace.toDual_symm_apply.trans
      (LinearMap.extendOfNorm_eq he_dense ⟨Real.sqrt Ival, hL_bound⟩ φ)
  exact h1

end HilbertBKNBridge

/-! ### Sharpness Counterexamples (under standard Lean axioms) -/

section SharpnessCounterexamples

/-- Negative witness for `Complex.IsSmoothCompoundPosWeightOn`: on any nonempty subset `D ⊆ ℂ³`,
the zero weight fails `IsSmoothCompoundPosWeightOn 2 D 0`. -/
theorem not_isSmoothCompoundPosWeightOn_zero {D : Set (EuclideanSpace ℂ (Fin 3))}
    (hD : D.Nonempty) : ¬ IsSmoothCompoundPosWeightOn 2 D 0 := by
  rintro ⟨_, _, hpos⟩
  obtain ⟨z, hz⟩ := hD
  exact not_isCompoundPosDef_zero (n := 3) (q := 2) (by decide) z (hpos z hz)

/-- Negative witness for `Complex.IsAdmissibleHormanderWeightOn`: on `univ ⊆ ℂ^{n + 1}`,
`z ↦ -‖z‖ ^ 2` fails `IsAdmissibleHormanderWeightOn` for every form `v` and majorant `B`
because `-‖z‖ ^ 2` is not plurisubharmonic. -/
theorem not_isAdmissibleHormanderWeightOn_neg_norm_sq_univ (n q : ℕ)
    (v : DolbeaultForm (n + 1) q) (B : EuclideanSpace ℂ (Fin (n + 1)) → ℝ) :
    ¬ IsAdmissibleHormanderWeightOn q (univ : Set (EuclideanSpace ℂ (Fin (n + 1))))
      (fun z ↦ -‖z‖ ^ 2) v B := by
  rintro ⟨_, hpsh, _⟩
  exact not_isPlurisubharmonicOn_neg_norm_sq isOpen_univ univ_nonempty hpsh

/-- Negative witness for `Complex.DemaillyHormanderEstimateAt`: no nonpositive constant `C ≤ 0`
satisfies `Complex.DemaillyHormanderEstimateAt`. -/
theorem not_demaillyHormanderEstimateAt_of_nonpos {n q : ℕ}
    (D : Set (EuclideanSpace ℂ (Fin n))) {C : ℝ} (hC : C ≤ 0) :
    ¬ DemaillyHormanderEstimateAt n q D C :=
  fun h ↦ not_lt_of_ge hC h.1

/-- On the unit ball `ball 0 1 ⊆ ℂ³`, the smooth non-closed `(0, 1)`-form `conjShearOneForm 1`
has integrable exponentially weighted inverse-curvature density for `ρ(z) = ‖z‖ ^ 2 - 1`. -/
theorem integrableOn_weightedCurvatureQuad_conjShearOneForm_ball :
    let ρ : EuclideanSpace ℂ (Fin 3) → ℝ := fun z ↦ ‖z‖ ^ 2 - 1
    IntegrableOn (fun z ↦ weightedCurvatureQuad ρ (conjShearOneForm 1) z * Real.exp (-ρ z))
      (ball (0 : EuclideanSpace ℂ (Fin 3)) 1) volume := by
  let ρ : EuclideanSpace ℂ (Fin 3) → ℝ := fun z ↦ ‖z‖ ^ 2 - 1
  have hquad_eq (z : EuclideanSpace ℂ (Fin 3)) :
      weightedCurvatureQuad ρ (conjShearOneForm 1) z = ‖z.ofLp 1‖ ^ 2 := by
    rw [weightedCurvatureQuad_deg_one_eq, leviMatrix_norm_sq_sub_const, inv_one,
      Matrix.one_mulVec, dotProduct, Fin.sum_univ_three]
    simp [conjShearOneForm_apply, Complex.mul_conj', ← Complex.ofReal_pow]
  have hcont : Continuous (fun z : EuclideanSpace ℂ (Fin 3) ↦
      ‖z.ofLp 1‖ ^ 2 * Real.exp (-ρ z)) :=
    ((((continuous_apply (1 : Fin 3)).comp (PiLp.continuous_ofLp 2 _)).norm).pow 2).mul
      (Real.continuous_exp.comp (((continuous_norm.pow 2).sub continuous_const).neg))
  refine (integrableOn_const (C := Real.exp 1) (hs := isBounded_ball.measure_lt_top.ne)).mono'
    ((hcont.continuousOn.aestronglyMeasurable isOpen_ball.measurableSet).congr
      (Eventually.of_forall fun z ↦ by dsimp only; rw [hquad_eq z])) ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
  rw [hquad_eq z, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
  have hz1 : ‖z.ofLp 1‖ ^ 2 ≤ 1 :=
    (sq_le_one_iff₀ (norm_nonneg _)).mpr
      ((PiLp.norm_apply_le z 1).trans (mem_ball_zero_iff.mp hz).le)
  have hexp1 : Real.exp (-ρ z) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (by dsimp [ρ]; nlinarith [sq_nonneg ‖z‖])
  calc ‖z.ofLp 1‖ ^ 2 * Real.exp (-ρ z) ≤ 1 * Real.exp 1 :=
        mul_le_mul hz1 hexp1 (Real.exp_nonneg _) zero_le_one
    _ = Real.exp 1 := one_mul _

/-- **Sharpness of `∂̄`-closedness on `ball 0 1 ⊆ ℂ³`**: the unit ball `ball 0 1 ⊆ ℂ³` is
pseudoconvex, `ρ(z) = ‖z‖ ^ 2 - 1` is a smooth `1`-compound positive plurisubharmonic weight on
`ball 0 1`, and `conjShearOneForm 1` has finite weighted curvature integral on `ball 0 1`, yet
`conjShearOneForm 1` is not `∂̄`-closed and admits no `C²` solution of `∂̄_0 u = conjShearOneForm 1`
on `ball 0 1`. -/
theorem not_exists_dbar0_solution_conjShearOneForm_ball :
    let D : Set (EuclideanSpace ℂ (Fin 3)) := ball 0 1
    let ρ : EuclideanSpace ℂ (Fin 3) → ℝ := fun z ↦ ‖z‖ ^ 2 - 1
    IsPseudoconvex D ∧
    IsSmoothCompoundPosWeightOn 1 D ρ ∧
    IntegrableOn (fun z ↦ weightedCurvatureQuad ρ (conjShearOneForm 1) z * Real.exp (-ρ z))
      D volume ∧
    ¬ IsClosedDolbeaultFormOn D (conjShearOneForm 1) ∧
    ¬ ∃ u : EuclideanSpace ℂ (Fin 3) → ℂ,
      ContDiffOn ℝ 2 u D ∧ IsDbar0SolutionOn D (conjShearOneForm 1) u :=
  ⟨isPseudoconvex_ball_euclideanSpace 0 zero_lt_one,
    isSmoothCompoundPosWeightOn_norm_sq_sub_one (n := 2) (q := 0) (ball 0 1),
    integrableOn_weightedCurvatureQuad_conjShearOneForm_ball,
    not_isClosedDolbeaultFormOn_conjShearOneForm 1 ⟨0, mem_ball_self zero_lt_one⟩,
    not_exists_isDbar0SolutionOn_conjShearOneForm 1 isOpen_ball ⟨0, mem_ball_self zero_lt_one⟩⟩

end SharpnessCounterexamples

/-! ### Demailly–Hörmander Compound-Matrix Weighted `L²` `∂̄`-Existence Theorem -/

/-- **Demailly–Hörmander Compound-Matrix Weighted `L²` `∂̄`-Existence Theorem**
(L. Hörmander, *Acta Math.* **113** (1965), 89–152; R. Richberg, *Math. Ann.* **175** (1968),
257–286; J.-P. Demailly, *Ann. Sci. ÉNS* **15** (1982), 457–511).
For every dimension `n ≥ 1` and form degree `q + 1 ≤ n`, there exists a constant `C > 0`
depending only on `(n, q)` such that every pseudoconvex domain `D ⊆ EuclideanSpace ℂ (Fin n)`
satisfies `Complex.DemaillyHormanderEstimateAt n q D C` (both smooth `(q + 1)`-compound positive
weights and admissible continuous plurisubharmonic exhaustion weights). -/
theorem demaillyHormander_weighted_l2 {n q : ℕ} (hn : 1 ≤ n) (hqn : q + 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : Set (EuclideanSpace ℂ (Fin n)), IsPseudoconvex D →
      DemaillyHormanderEstimateAt n q D C :=
  demaillyHormander_weighted_l2_proof hn hqn

/-! ### Standard Corollaries of Demailly–Hörmander Weighted `L²` Existence -/

section CompoundHormanderCorollaries

/-- **Smooth compound-matrix weighted `L²` `∂̄`-existence** on pseudoconvex domains
`D ⊆ EuclideanSpace ℂ (Fin n)` for `1 ≤ n` and `q + 1 ≤ n`. -/
theorem exists_dbar_solution_smooth_compound_weighted_l2 {n q : ℕ} (hn : 1 ≤ n) (hqn : q + 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Set (EuclideanSpace ℂ (Fin n))), IsPseudoconvex D →
        ∀ (ρ : EuclideanSpace ℂ (Fin n) → ℝ) (v : DolbeaultForm n (q + 1)),
          IsSmoothCompoundPosWeightOn (q + 1) D ρ →
          IsClosedDolbeaultFormOn D v →
          IntegrableOn (fun z ↦ weightedCurvatureQuad ρ v z * Real.exp (-ρ z)) D volume →
          ∃ u : DolbeaultForm n q,
            IsDbarSolutionOn D v u ∧
            IntegrableOn (weightedL2Density ρ u) D volume ∧
            ∫ z in D, weightedL2Density ρ u z ≤
              C * ∫ z in D, weightedCurvatureQuad ρ v z * Real.exp (-ρ z) := by
  obtain ⟨C, hC_pos, hC⟩ := demaillyHormander_weighted_l2 hn hqn
  exact ⟨C, hC_pos, fun D hD ↦ (hC D hD).2.1⟩

/-- **Admissible singular/exhaustion compound-matrix weighted `L²` `∂̄`-existence** on pseudoconvex
domains `D ⊆ EuclideanSpace ℂ (Fin n)` with integrable curvature majorant `B`. -/
theorem exists_dbar_solution_admissible_compound_weighted_l2 {n q : ℕ} (hn : 1 ≤ n)
    (hqn : q + 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Set (EuclideanSpace ℂ (Fin n))), IsPseudoconvex D →
        ∀ (ρ : EuclideanSpace ℂ (Fin n) → ℝ) (v : DolbeaultForm n (q + 1))
          (B : EuclideanSpace ℂ (Fin n) → ℝ),
          IsAdmissibleHormanderWeightOn (q + 1) D ρ v B →
          IsClosedDolbeaultFormOn D v →
          ∃ u : DolbeaultForm n q,
            IsDbarSolutionOn D v u ∧
            IntegrableOn (weightedL2Density ρ u) D volume ∧
            ∫ z in D, weightedL2Density ρ u z ≤ C * ∫ z in D, B z := by
  obtain ⟨C, hC_pos, hC⟩ := demaillyHormander_weighted_l2 hn hqn
  exact ⟨C, hC_pos, fun D hD ↦ (hC D hD).2.2⟩

private lemma weightedL2Density_zero_deg_eq {n : ℕ} (ρ : EuclideanSpace ℂ (Fin n) → ℝ)
    (u : DolbeaultForm n 0) (z : EuclideanSpace ℂ (Fin n)) :
    weightedL2Density ρ u z = ‖u (emptyOrderEmb n) z‖ ^ 2 * Real.exp (-ρ z) := by
  rw [weightedL2Density_apply,
    show (Finset.univ : Finset (Fin 0 ↪o Fin n)) = {emptyOrderEmb n} by
      ext I; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext a; exact Fin.elim0 a,
    Finset.sum_singleton]

private lemma exists_dbar0_scalar_of_zero_deg_solution {n : ℕ}
    {D : Set (EuclideanSpace ℂ (Fin n))} {ρ : EuclideanSpace ℂ (Fin n) → ℝ}
    {v : DolbeaultForm n 1} {u : DolbeaultForm n 0} {I : ℝ}
    (hu_sol : IsDbarSolutionOn D v u) (hu_int : IntegrableOn (weightedL2Density ρ u) D volume)
    (hu_le : ∫ z in D, weightedL2Density ρ u z ≤ I) :
    ∃ u₀ : EuclideanSpace ℂ (Fin n) → ℂ,
      IsDbar0SolutionOn D v u₀ ∧
      IntegrableOn (fun z ↦ ‖u₀ z‖ ^ 2 * Real.exp (-ρ z)) D volume ∧
      ∫ z in D, ‖u₀ z‖ ^ 2 * Real.exp (-ρ z) ≤ I := by
  let u₀ : EuclideanSpace ℂ (Fin n) → ℂ := u (emptyOrderEmb n)
  have hu_eq : u = fun _ ↦ u₀ := by
    ext K z; congr 1; ext a; exact Fin.elim0 a
  have hdens_eq : (fun z ↦ ‖u₀ z‖ ^ 2 * Real.exp (-ρ z)) = weightedL2Density ρ u :=
    funext fun z ↦ (weightedL2Density_zero_deg_eq ρ u z).symm
  refine ⟨u₀, ?_, hdens_eq.symm ▸ hu_int, hdens_eq.symm ▸ hu_le⟩
  rw [← isDbarSolutionOn_zero_deg_iff_isDbar0SolutionOn, ← hu_eq]
  exact hu_sol

/-- **Degree-`(0, 1)` Complex-Hessian Specialization (smooth weights)**: on every pseudoconvex
domain `D ⊆ ℂ^n` (`n ≥ 1`), for any `C²` plurisubharmonic weight `ρ` with positive definite
`Complex.leviMatrix ρ z` on `D` and any `C¹` `∂̄`-closed `(0, 1)`-form `v` with integrable
inverse-Hessian density, there exists a scalar solution `u` of `∂̄_0 u = v` on `D` satisfying the
explicit inverse-Hessian weighted `L²` bound. -/
theorem exists_dbar_solution_smooth_deg_one_weighted_l2 {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Set (EuclideanSpace ℂ (Fin n))), IsPseudoconvex D →
        ∀ (ρ : EuclideanSpace ℂ (Fin n) → ℝ) (v : DolbeaultForm n 1),
          ContDiffOn ℝ 2 ρ D →
          IsPlurisubharmonicOn (fun z ↦ (ρ z : EReal)) D →
          (∀ z ∈ D, (leviMatrix ρ z).PosDef) →
          IsClosedDolbeaultFormOn D v →
          IntegrableOn (fun z ↦
            (star (fun j : Fin n ↦ v (singleOrderEmb j) z) ⬝ᵥ
              ((leviMatrix ρ z)⁻¹ *ᵥ (fun j : Fin n ↦ v (singleOrderEmb j) z))).re *
              Real.exp (-ρ z)) D volume →
          ∃ u : EuclideanSpace ℂ (Fin n) → ℂ,
            IsDbar0SolutionOn D v u ∧
            IntegrableOn (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-ρ z)) D volume ∧
            ∫ z in D, ‖u z‖ ^ 2 * Real.exp (-ρ z) ≤
              C * ∫ z in D,
                (star (fun j : Fin n ↦ v (singleOrderEmb j) z) ⬝ᵥ
                  ((leviMatrix ρ z)⁻¹ *ᵥ (fun j : Fin n ↦ v (singleOrderEmb j) z))).re *
                  Real.exp (-ρ z) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_dbar_solution_smooth_compound_weighted_l2 (q := 0) hn hn
  refine ⟨C, hC_pos, fun D hD ρ v hρ_c2 hρ_psh hρ_pd hv_cl hint ↦ ?_⟩
  have hsm : IsSmoothCompoundPosWeightOn 1 D ρ :=
    ⟨hρ_c2, hρ_psh, fun z hz ↦
      isCompoundPosDef_iff.mpr (posDef_compoundCurvatureMatrix_of_posDef le_rfl (hρ_pd z hz))⟩
  have hfn : (fun z ↦ weightedCurvatureQuad ρ v z * Real.exp (-ρ z)) = fun z ↦
      (star (fun j : Fin n ↦ v (singleOrderEmb j) z) ⬝ᵥ
        ((leviMatrix ρ z)⁻¹ *ᵥ (fun j : Fin n ↦ v (singleOrderEmb j) z))).re *
        Real.exp (-ρ z) :=
    funext fun z ↦ by rw [weightedCurvatureQuad_deg_one_eq]
  rw [← hfn] at hint ⊢
  obtain ⟨u, hu_sol, hu_int, hu_le⟩ := hC D hD ρ v hsm hv_cl hint
  exact exists_dbar0_scalar_of_zero_deg_solution hu_sol hu_int hu_le

/-- **Degree-`(0, 1)` Admissible Specialization**: on every pseudoconvex domain `D ⊆ ℂ^n` (`n ≥ 1`),
any `C¹` `∂̄`-closed `(0, 1)`-form `v` and admissible plurisubharmonic weight `ρ` with integrable
majorant `B` admit a scalar solution `u` of `∂̄_0 u = v` on `D` with
`∫ z in D, ‖u z‖ ^ 2 * Real.exp (-ρ z) ≤ C * ∫ z in D, B z`. -/
theorem exists_dbar_solution_admissible_deg_one_weighted_l2 {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Set (EuclideanSpace ℂ (Fin n))), IsPseudoconvex D →
        ∀ (ρ : EuclideanSpace ℂ (Fin n) → ℝ) (v : DolbeaultForm n 1)
          (B : EuclideanSpace ℂ (Fin n) → ℝ),
          IsAdmissibleHormanderWeightOn 1 D ρ v B →
          IsClosedDolbeaultFormOn D v →
          ∃ u : EuclideanSpace ℂ (Fin n) → ℂ,
            IsDbar0SolutionOn D v u ∧
            IntegrableOn (fun z ↦ ‖u z‖ ^ 2 * Real.exp (-ρ z)) D volume ∧
            ∫ z in D, ‖u z‖ ^ 2 * Real.exp (-ρ z) ≤ C * ∫ z in D, B z := by
  obtain ⟨C, hC_pos, hC⟩ := exists_dbar_solution_admissible_compound_weighted_l2 (q := 0) hn hn
  refine ⟨C, hC_pos, fun D hD ρ v B hadm hv_cl ↦ ?_⟩
  obtain ⟨u, hu_sol, hu_int, hu_le⟩ := hC D hD ρ v B hadm hv_cl
  exact exists_dbar0_scalar_of_zero_deg_solution hu_sol hu_int hu_le

/-- **`ℂ³` Degree-`(0, 2)` Smooth Compound-Curvature Specialization**: on every pseudoconvex
domain `D ⊆ ℂ³`, for any `C²` plurisubharmonic weight `ρ` whose `2`-nd additive compound Levi
matrix is positive definite on `D` and any `C¹` `∂̄`-closed `(0, 2)`-form `w` with integrable
weighted inverse-curvature density, there exists a `(0, 1)`-form `u` solving `∂̄ u = w` on `D`
with the weighted `L²` bound. -/
theorem exists_dbar_solution_smooth_fin3_deg_two_weighted_l2 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Set (EuclideanSpace ℂ (Fin 3))), IsPseudoconvex D →
        ∀ (ρ : EuclideanSpace ℂ (Fin 3) → ℝ) (w : DolbeaultForm 3 2),
          ContDiffOn ℝ 2 ρ D →
          IsPlurisubharmonicOn (fun z ↦ (ρ z : EReal)) D →
          (∀ z ∈ D, (compoundCurvatureMatrix (q := 2) ρ z).PosDef) →
          IsClosedDolbeaultFormOn D w →
          IntegrableOn (fun z ↦ weightedCurvatureQuad ρ w z * Real.exp (-ρ z)) D volume →
          ∃ u : DolbeaultForm 3 1,
            IsDbarSolutionOn D w u ∧
            IntegrableOn (weightedL2Density ρ u) D volume ∧
            ∫ z in D, weightedL2Density ρ u z ≤
              C * ∫ z in D, weightedCurvatureQuad ρ w z * Real.exp (-ρ z) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_dbar_solution_smooth_compound_weighted_l2 (n := 3) (q := 1) (by decide) (by decide)
  exact ⟨C, hC_pos, fun D hD ρ w hρ_c2 hρ_psh hρ_pd hw_cl hint ↦
    hC D hD ρ w ⟨hρ_c2, hρ_psh, fun z hz ↦ isCompoundPosDef_iff.mpr (hρ_pd z hz)⟩ hw_cl hint⟩

/-- **`ℂ³` Degree-`(0, 2)` Admissible Specialization**: on every pseudoconvex domain `D ⊆ ℂ³`,
any `C¹` `∂̄`-closed `(0, 2)`-form `w` and admissible plurisubharmonic weight `ρ` with integrable
majorant `B` admit a `(0, 1)`-form `u` solving `∂̄ u = w` on `D` with
`∫ z in D, weightedL2Density ρ u z ≤ C * ∫ z in D, B z`. -/
theorem exists_dbar_solution_admissible_fin3_deg_two_weighted_l2 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Set (EuclideanSpace ℂ (Fin 3))), IsPseudoconvex D →
        ∀ (ρ : EuclideanSpace ℂ (Fin 3) → ℝ) (w : DolbeaultForm 3 2)
          (B : EuclideanSpace ℂ (Fin 3) → ℝ),
          IsAdmissibleHormanderWeightOn 2 D ρ w B →
          IsClosedDolbeaultFormOn D w →
          ∃ u : DolbeaultForm 3 1,
            IsDbarSolutionOn D w u ∧
            IntegrableOn (weightedL2Density ρ u) D volume ∧
            ∫ z in D, weightedL2Density ρ u z ≤ C * ∫ z in D, B z :=
  exists_dbar_solution_admissible_compound_weighted_l2 (n := 3) (q := 1) (by decide) (by decide)

/-- **Additive Plurisubharmonic Perturbation Elimination**: if `ρ₁` is a smooth `(q + 1)`-compound
positive plurisubharmonic weight on a pseudoconvex domain `D ⊆ ℂ^n` and `ρ₂` is `C²`
plurisubharmonic on `D`, then any `C¹` `∂̄`-closed `(0, q + 1)`-form `v` with integrable
`z ↦ weightedCurvatureQuad ρ₁ v z * Real.exp (-(ρ₁ + ρ₂) z)` admits a `(0, q)`-form solution
`∂̄ u = v` on `D` bounded by that single-summand Loewner majorant via
`Complex.weightedCurvatureQuad_add_psh_le`. -/
theorem exists_dbar_solution_add_psh_weighted_l2 {n q : ℕ} (hn : 1 ≤ n) (hqn : q + 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Set (EuclideanSpace ℂ (Fin n))), IsPseudoconvex D →
        ∀ (ρ₁ ρ₂ : EuclideanSpace ℂ (Fin n) → ℝ) (v : DolbeaultForm n (q + 1)),
          IsSmoothCompoundPosWeightOn (q + 1) D ρ₁ →
          ContDiffOn ℝ 2 ρ₂ D →
          IsPlurisubharmonicOn (fun z ↦ (ρ₂ z : EReal)) D →
          IsClosedDolbeaultFormOn D v →
          IntegrableOn (fun z ↦ weightedCurvatureQuad ρ₁ v z * Real.exp (-(ρ₁ + ρ₂) z))
            D volume →
          ∃ u : DolbeaultForm n q,
            IsDbarSolutionOn D v u ∧
            IntegrableOn (weightedL2Density (ρ₁ + ρ₂) u) D volume ∧
            ∫ z in D, weightedL2Density (ρ₁ + ρ₂) u z ≤
              C * ∫ z in D, weightedCurvatureQuad ρ₁ v z * Real.exp (-(ρ₁ + ρ₂) z) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_dbar_solution_smooth_compound_weighted_l2 hn hqn
  refine ⟨C, hC_pos, fun D hD ρ₁ ρ₂ v hρ₁ hρ₂_c2 hρ₂_psh hv_cl hint_dom ↦ ?_⟩
  have hD_open : IsOpen D := hD.isOpen
  have hadd_sm : IsSmoothCompoundPosWeightOn (q + 1) D (ρ₁ + ρ₂) :=
    hρ₁.add_psh hD_open hρ₂_c2 hρ₂_psh
  have hle_pt : ∀ z ∈ D,
      weightedCurvatureQuad (ρ₁ + ρ₂) v z * Real.exp (-(ρ₁ + ρ₂) z) ≤
        weightedCurvatureQuad ρ₁ v z * Real.exp (-(ρ₁ + ρ₂) z) := fun z hz ↦
    mul_le_mul_of_nonneg_right
      (weightedCurvatureQuad_add_psh_le hD_open hρ₁.1 hρ₂_c2 hρ₂_psh hz (hρ₁.2.2 z hz) v)
      (Real.exp_nonneg _)
  have hcont_add : ContinuousOn
      (fun z ↦ weightedCurvatureQuad (ρ₁ + ρ₂) v z * Real.exp (-(ρ₁ + ρ₂) z)) D :=
    (continuousOn_weightedCurvatureQuad hD_open hadd_sm.1 hadd_sm.2.2
      fun I ↦ ((isClosedDolbeaultFormOn_iff.mp hv_cl).1 I).continuousOn).mul
      (Real.continuous_exp.comp_continuousOn hadd_sm.1.continuousOn.neg)
  have hint_add : IntegrableOn
      (fun z ↦ weightedCurvatureQuad (ρ₁ + ρ₂) v z * Real.exp (-(ρ₁ + ρ₂) z)) D volume := by
    refine hint_dom.mono' (hcont_add.aestronglyMeasurable hD_open.measurableSet) ?_
    filter_upwards [ae_restrict_mem hD_open.measurableSet] with z hz
    rw [Real.norm_of_nonneg (mul_nonneg (weightedCurvatureQuad_nonneg (hadd_sm.2.2 z hz) v)
      (Real.exp_nonneg _))]
    exact hle_pt z hz
  obtain ⟨u, hu_sol, hu_int, hu_le⟩ := hC D hD (ρ₁ + ρ₂) v hadd_sm hv_cl hint_add
  refine ⟨u, hu_sol, hu_int, hu_le.trans (mul_le_mul_of_nonneg_left ?_ hC_pos.le)⟩
  exact setIntegral_mono_on hint_add hint_dom hD_open.measurableSet hle_pt

/-- **Finite-Sum Plurisubharmonic Perturbation Elimination**: adding any finite sum
`∑ i ∈ s, η i` of `C²` plurisubharmonic weights to a smooth `(q + 1)`-compound positive
plurisubharmonic weight `ρ₀` on a pseudoconvex domain `D ⊆ ℂ^n` yields a `(0, q)`-form solution
`∂̄ u = v` bounded by the base-weight Loewner majorant via
`Complex.weightedCurvatureQuad_add_sum_psh_le`. -/
theorem exists_dbar_solution_add_sum_psh_weighted_l2 {n q : ℕ} (hn : 1 ≤ n) (hqn : q + 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Set (EuclideanSpace ℂ (Fin n))), IsPseudoconvex D →
        ∀ {ι : Type*} (s : Finset ι) (ρ₀ : EuclideanSpace ℂ (Fin n) → ℝ)
          (η : ι → EuclideanSpace ℂ (Fin n) → ℝ) (v : DolbeaultForm n (q + 1)),
          IsSmoothCompoundPosWeightOn (q + 1) D ρ₀ →
          (∀ i ∈ s, ContDiffOn ℝ 2 (η i) D) →
          (∀ i ∈ s, IsPlurisubharmonicOn (fun z ↦ (η i z : EReal)) D) →
          IsClosedDolbeaultFormOn D v →
          IntegrableOn (fun z ↦
            weightedCurvatureQuad ρ₀ v z * Real.exp (-(ρ₀ + ∑ i ∈ s, η i) z)) D volume →
          ∃ u : DolbeaultForm n q,
            IsDbarSolutionOn D v u ∧
            IntegrableOn (weightedL2Density (ρ₀ + ∑ i ∈ s, η i) u) D volume ∧
            ∫ z in D, weightedL2Density (ρ₀ + ∑ i ∈ s, η i) u z ≤
              C * ∫ z in D, weightedCurvatureQuad ρ₀ v z *
                Real.exp (-(ρ₀ + ∑ i ∈ s, η i) z) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_dbar_solution_add_psh_weighted_l2 hn hqn
  refine ⟨C, hC_pos, fun D hD {ι} s ρ₀ η v hρ₀ hη_c2 hη_psh hv_cl hint_dom ↦ ?_⟩
  have hD_open : IsOpen D := hD.isOpen
  have hsum_c2 : ContDiffOn ℝ 2 (∑ i ∈ s, η i) D := by
    rw [show (∑ i ∈ s, η i) = fun z ↦ ∑ i ∈ s, η i z by ext z; simp]
    exact ContDiffOn.sum hη_c2
  have hsum_psh : IsPlurisubharmonicOn (fun z ↦ ((∑ i ∈ s, η i) z : EReal)) D := by
    refine (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hD_open hsum_c2).2 fun z hz w ↦ ?_
    rw [TauCeti.leviForm_sum s fun i hi ↦ (hη_c2 i hi).contDiffAt (hD_open.mem_nhds hz),
      LinearMap.sum_apply, LinearMap.sum_apply, Complex.re_sum]
    exact Finset.sum_nonneg fun i hi ↦
      (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hD_open (hη_c2 i hi)).1 (hη_psh i hi) z hz w
  exact hC D hD ρ₀ (∑ i ∈ s, η i) v hρ₀ hsum_c2 hsum_psh hv_cl hint_dom

end CompoundHormanderCorollaries

end Complex
