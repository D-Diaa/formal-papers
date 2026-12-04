module

public import PaperLib.Analysis.Complex.ThreeCircles
public import PaperLib.Analysis.Complex.PlanarCapacity.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.FDeriv.OfReal
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Smooth Truncations, Boundary Closure, and Hedberg Localization Cutoffs

Smooth `[0, 1]`-truncation via `Real.smoothTransition`, boundary closure for set differences of
closed sets inside sets on `ℂ`, Hedberg's `L²`-gradient product localization inequality for
`1 ≤ q < 2`, explicit globally smooth (`C^∞`) radial disk and dyadic annulus cutoffs via
`Complex.normSq`, localized `q`-capacity competitor existence on balls and dyadic annuli, and the
Wirtinger-to-gradient bound for real-valued planar maps.

## Main declarations

* `PaperLib.Complex.exists_deriv_smoothTransition_bound`,
  `PaperLib.Complex.smoothTransitionDerivBound`,
  `PaperLib.Complex.smoothTransitionDerivBound_spec`,
  `PaperLib.Complex.one_le_smoothTransitionDerivBound`,
  `PaperLib.Complex.smoothTransitionDerivBound_pos`,
  `PaperLib.Complex.norm_deriv_smoothTransition_le`: universal bound `≥ 1` on
  `‖deriv Real.smoothTransition t‖`.
* `PaperLib.Complex.tsupport_smoothTransition_comp_subset`,
  `PaperLib.Complex.isQCapacityAdmissible_smoothTransition_comp`,
  `PaperLib.Complex.integral_fderiv_smoothTransition_comp_rpow_le`,
  `PaperLib.Complex.eQCapacity_le_iInf_zero_one`,
  `PaperLib.Complex.iInf_zero_one_eQCapacity_le`: smooth `[0, 1]`-truncation preserving capacity
  admissibility, support containment, and `L^q` gradient energy up to
  `smoothTransitionDerivBound ^ q`, with `[0, 1]`-restricted capacity bounds.
* `PaperLib.Complex.closure_sdiff_subset_closure_sdiff`,
  `PaperLib.Complex.isQCapacityAdmissible_closure_sdiff`,
  `PaperLib.Complex.isQCapacityAdmissible_closure_sdiff_iff`,
  `PaperLib.Complex.eQCapacity_closure_sdiff`, `PaperLib.Complex.qCapacity_closure_sdiff`:
  boundary closure `closure O \ X ⊆ closure (O \ X)` and invariance of capacity admissibility and
  `q`-capacity.
* `PaperLib.Complex.integral_fderiv_mul_rpow_le`: general Hedberg `L^q` gradient localization
  bound for `1 ≤ q < 2`.
* `PaperLib.Complex.radialDiskCutoff`, `PaperLib.Complex.radialDiskCutoff_def`,
  `PaperLib.Complex.radialDiskCutoff_add_right`, `PaperLib.Complex.contDiff_radialDiskCutoff`,
  `PaperLib.Complex.radialDiskCutoff_nonneg`, `PaperLib.Complex.radialDiskCutoff_le_one`,
  `PaperLib.Complex.radialDiskCutoff_eq_one_of_mem_closedBall`,
  `PaperLib.Complex.radialDiskCutoff_eq_zero_of_notMem_ball`,
  `PaperLib.Complex.tsupport_radialDiskCutoff_subset`,
  `PaperLib.Complex.hasCompactSupport_radialDiskCutoff`,
  `PaperLib.Complex.norm_fderiv_radialDiskCutoff_le`,
  `PaperLib.Complex.integral_fderiv_radialDiskCutoff_sq_le`: globally `C^∞` radial disk cutoff
  and its gradient and `L²` Dirichlet energy bounds.
* `PaperLib.Complex.hedbergBallRatioConst`, `PaperLib.Complex.hedbergBallRatioConst_def`,
  `PaperLib.Complex.hedbergBallRatioConst_pos`, `PaperLib.Complex.hedbergBallRatioConst_mono`,
  `PaperLib.Complex.exists_localized_qCapacity_competitor_ball_ratio`,
  `PaperLib.Complex.hedbergBallConst`, `PaperLib.Complex.hedbergBallConst_eq`,
  `PaperLib.Complex.hedbergBallConst_pos`, `PaperLib.Complex.hedbergBallConst_antitone_right`,
  `PaperLib.Complex.exists_localized_qCapacity_competitor_ball`: localized `q`-capacity
  competitors on balls with explicit scale-invariant Hedberg constants.
* `PaperLib.Complex.dyadicAnnulusCutoff`, `PaperLib.Complex.dyadicAnnulusCutoff_def`,
  `PaperLib.Complex.dyadicAnnulusCutoff_add_right`,
  `PaperLib.Complex.contDiff_dyadicAnnulusCutoff`,
  `PaperLib.Complex.dyadicAnnulusCutoff_nonneg`, `PaperLib.Complex.dyadicAnnulusCutoff_le_one`,
  `PaperLib.Complex.dyadicAnnulusCutoff_eq_one_of_mem_closedAnnulusAt`,
  `PaperLib.Complex.tsupport_dyadicAnnulusCutoff_subset`,
  `PaperLib.Complex.hasCompactSupport_dyadicAnnulusCutoff`,
  `PaperLib.Complex.integral_fderiv_dyadicAnnulusCutoff_sq_le`: globally `C^∞` dyadic annulus
  cutoff and scale-invariant `L²` energy bound.
* `PaperLib.Complex.hedbergAnnulusConst`, `PaperLib.Complex.hedbergAnnulusConst_def`,
  `PaperLib.Complex.hedbergAnnulusConst_pos`,
  `PaperLib.Complex.exists_localized_qCapacity_competitor_dyadicAnnulus`: localized `q`-capacity
  competitors on dyadic annuli minus a closed set.
* `PaperLib.Complex.norm_conjWirtingerDeriv_ofReal_le`: pointwise bound
  `‖TauCeti.conjWirtingerDeriv (fun w ↦ (u w : ℂ)) z 1‖ ≤ ‖fderiv ℝ u z‖`.

## References

* D. R. Adams and L. I. Hedberg, *Function Spaces and Potential Theory*, Grundlehren der
  mathematischen Wissenschaften 314, Springer, 1996, `doi:10.1007/978-3-662-03282-4`.
* L. I. Hedberg, *On Certain Convolution Inequalities*, Proceedings of the American Mathematical
  Society (1972), `doi:10.1090/s0002-9939-1972-0312232-4`.
* L. I. Hedberg, *Non-linear potentials and approximation in the mean by analytic functions*,
  Mathematische Zeitschrift 129 (1972), no. 4, 299–319, `doi:10.1007/bf01181619`.
* V. Maz'ya, *Sobolev Spaces*, Springer, 2011, `doi:10.1007/978-3-642-15564-2`.
* N. G. Meyers, *A Theory of Capacities for Potentials of Functions in Lebesgue Classes*,
  Mathematica Scandinavica (1970), `doi:10.7146/math.scand.a-10981`.
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace PaperLib.Complex

/-! ### Private integration and geometry helpers -/

private lemma integrable_norm_fderiv_rpow_local {q : ℝ} (hq : 0 < q) {u : ℂ → ℝ}
    (hu : ContDiff ℝ 1 u) (hus : HasCompactSupport u) :
    Integrable (fun z : ℂ ↦ ‖fderiv ℝ u z‖ ^ q) volume := by
  have hcont : Continuous (fun z : ℂ ↦ ‖fderiv ℝ u z‖ ^ q) :=
    (hu.continuous_fderiv one_ne_zero).norm.rpow_const fun _ ↦ Or.inr hq.le
  have hsupp : HasCompactSupport (fun z : ℂ ↦ ‖fderiv ℝ u z‖ ^ q) :=
    (hus.fderiv ℝ).norm.comp_left (g := (· ^ q)) (Real.zero_rpow hq.ne')
  exact hcont.integrable_of_hasCompactSupport hsupp

private lemma lintegral_enorm_fderiv_rpow_eq_ofReal_local {q : ℝ} (hq : 0 < q) {u : ℂ → ℝ}
    (hu : ContDiff ℝ 1 u) (hus : HasCompactSupport u) :
    ∫⁻ z : ℂ, ‖fderiv ℝ u z‖ₑ ^ q ∂volume =
      ENNReal.ofReal (∫ z : ℂ, ‖fderiv ℝ u z‖ ^ q ∂volume) := by
  have hint := integrable_norm_fderiv_rpow_local hq hu hus
  have hfun : (fun z : ℂ ↦ ‖fderiv ℝ u z‖ₑ ^ q) =
      fun z : ℂ ↦ ENNReal.ofReal (‖fderiv ℝ u z‖ ^ q) := funext fun z ↦ by
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]
  rw [hfun]
  exact (ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦
    Real.rpow_nonneg (norm_nonneg _) _)).symm

private lemma volume_closedBall_sdiff_ball (a : ℂ) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    volume (closedBall a R \ ball a r) = ENNReal.ofReal (Real.pi * (R ^ 2 - r ^ 2)) := by
  have hsub : ball a r ⊆ closedBall a R :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hrR)
  rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    Complex.volume_closedBall, Complex.volume_ball, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi, ← ENNReal.ofReal_pow (hr.trans hrR) 2,
    ← ENNReal.ofReal_pow hr 2, ← ENNReal.ofReal_mul (sq_nonneg R),
    ← ENNReal.ofReal_mul (sq_nonneg r), ← ENNReal.ofReal_sub _ (mul_nonneg (sq_nonneg r)
      Real.pi_pos.le)]
  ring_nf

private lemma exists_isQCapacityAdmissible_integral_le {q : ℝ} (hq : 0 < q) {E : Set ℂ}
    (hE : Bornology.IsBounded E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : ℂ → ℝ, IsQCapacityAdmissible E u ∧
      ∫ z : ℂ, ‖fderiv ℝ u z‖ ^ q ∂volume ≤ qCapacity q E + δ := by
  obtain ⟨u₀, hu₀⟩ := exists_isQCapacityAdmissible_of_isBounded hE
  obtain ⟨hu₀_cd, hu₀_supp, -⟩ := (isQCapacityAdmissible_iff E u₀).mp hu₀
  have he_lt : eQCapacity q E < ⊤ := by
    refine (eQCapacity_le_of_isQCapacityAdmissible q hu₀).trans_lt ?_
    rw [lintegral_enorm_fderiv_rpow_eq_ofReal_local hq (hu₀_cd.of_le (by simp)) hu₀_supp]
    exact ENNReal.ofReal_lt_top
  have he_eq : eQCapacity q E = ENNReal.ofReal (qCapacity q E) := by
    rw [qCapacity_def, ENNReal.ofReal_toReal he_lt.ne]
  have hlt_b : eQCapacity q E < ENNReal.ofReal (qCapacity q E + δ) := by
    rw [he_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff
      (add_pos_of_nonneg_of_pos (qCapacity_nonneg q E) hδ)).mpr (lt_add_of_pos_right _ hδ)
  have hnot : ¬ ∀ u, IsQCapacityAdmissible E u →
      ENNReal.ofReal (qCapacity q E + δ) ≤ ∫⁻ z : ℂ, ‖fderiv ℝ u z‖ₑ ^ q ∂volume := by
    intro hle
    exact hlt_b.not_ge (le_eQCapacity hle)
  push Not at hnot
  obtain ⟨u, hu, hu_lt⟩ := hnot
  obtain ⟨hu_cd, hu_supp, -⟩ := (isQCapacityAdmissible_iff E u).mp hu
  refine ⟨u, hu, ?_⟩
  rw [lintegral_enorm_fderiv_rpow_eq_ofReal_local hq (hu_cd.of_le (by simp)) hu_supp] at hu_lt
  exact ((ENNReal.ofReal_lt_ofReal_iff
    (add_pos_of_nonneg_of_pos (qCapacity_nonneg q E) hδ)).mp hu_lt).le

/-! ### Smooth `[0, 1]`-truncation and boundary closure -/

/-- Existence of a global bound `M ≥ 1` on `‖deriv Real.smoothTransition t‖` for all `t : ℝ`. -/
theorem exists_deriv_smoothTransition_bound :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ M := by
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  exact ⟨max 1 L, le_max_left 1 L, fun t ↦ (hL t).trans (le_max_right 1 L)⟩

/-- Canonical universal bound `≥ 1` on `‖deriv Real.smoothTransition t‖` for all `t : ℝ`. -/
def smoothTransitionDerivBound : ℝ :=
  Classical.choose exists_deriv_smoothTransition_bound

/-- Specification of `PaperLib.Complex.smoothTransitionDerivBound`. -/
theorem smoothTransitionDerivBound_spec :
    1 ≤ smoothTransitionDerivBound ∧
      ∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ smoothTransitionDerivBound :=
  Classical.choose_spec exists_deriv_smoothTransition_bound

/-- `PaperLib.Complex.smoothTransitionDerivBound` is at least `1`. -/
theorem one_le_smoothTransitionDerivBound : 1 ≤ smoothTransitionDerivBound :=
  smoothTransitionDerivBound_spec.1

/-- `PaperLib.Complex.smoothTransitionDerivBound` is strictly positive. -/
theorem smoothTransitionDerivBound_pos : 0 < smoothTransitionDerivBound :=
  zero_lt_one.trans_le one_le_smoothTransitionDerivBound

/-- Uniform bound on the derivative of `Real.smoothTransition`. -/
theorem norm_deriv_smoothTransition_le (t : ℝ) :
    ‖deriv Real.smoothTransition t‖ ≤ smoothTransitionDerivBound :=
  smoothTransitionDerivBound_spec.2 t

/-- Smooth truncation by `Real.smoothTransition` does not enlarge the topological support. -/
theorem tsupport_smoothTransition_comp_subset (u : ℂ → ℝ) :
    tsupport (fun z ↦ Real.smoothTransition (u z)) ⊆ tsupport u := by
  refine closure_mono (Function.support_subset_iff'.mpr fun z hz ↦ ?_)
  rw [Function.mem_support, not_not] at hz
  rw [hz, Real.smoothTransition.zero]

/-- Smooth `[0, 1]`-truncation preserves planar capacity admissibility. -/
theorem isQCapacityAdmissible_smoothTransition_comp {E : Set ℂ} {u : ℂ → ℝ}
    (hu : IsQCapacityAdmissible E u) :
    IsQCapacityAdmissible E (fun z ↦ Real.smoothTransition (u z)) := by
  obtain ⟨hu_cd, hu_supp, hu_one⟩ := (isQCapacityAdmissible_iff E u).mp hu
  refine (isQCapacityAdmissible_iff E _).mpr ⟨Real.smoothTransition.contDiff.comp hu_cd,
    hu_supp.comp_left Real.smoothTransition.zero, fun z hz ↦ ?_⟩
  rw [hu_one z hz, Real.smoothTransition.one]

/-- Smooth `[0, 1]`-truncation multiplies the `L^q` gradient energy (`q > 0`) by at most
`smoothTransitionDerivBound ^ q`. -/
theorem integral_fderiv_smoothTransition_comp_rpow_le {q : ℝ} (hq : 0 < q) {u : ℂ → ℝ}
    (hu : ContDiff ℝ 1 u) (hus : HasCompactSupport u) :
    ∫ z : ℂ, ‖fderiv ℝ (fun w ↦ Real.smoothTransition (u w)) z‖ ^ q ∂volume ≤
      smoothTransitionDerivBound ^ q * ∫ z : ℂ, ‖fderiv ℝ u z‖ ^ q ∂volume := by
  have hu_comp : ContDiff ℝ 1 (fun w ↦ Real.smoothTransition (u w)) :=
    (Real.smoothTransition.contDiff (n := 1)).comp hu
  have hus_comp : HasCompactSupport (fun w ↦ Real.smoothTransition (u w)) :=
    hus.comp_left Real.smoothTransition.zero
  have hpt : ∀ z : ℂ, ‖fderiv ℝ (fun w ↦ Real.smoothTransition (u w)) z‖ ^ q ≤
      smoothTransitionDerivBound ^ q * ‖fderiv ℝ u z‖ ^ q := fun z ↦ by
    have hfd : fderiv ℝ (fun w ↦ Real.smoothTransition (u w)) z =
        deriv Real.smoothTransition (u z) • fderiv ℝ u z :=
      ((hu.differentiable one_ne_zero z).hasFDerivAt.smoothTransition).fderiv
    have hnorm : ‖fderiv ℝ (fun w ↦ Real.smoothTransition (u w)) z‖ ≤
        smoothTransitionDerivBound * ‖fderiv ℝ u z‖ := by
      rw [hfd, norm_smul]
      exact mul_le_mul_of_nonneg_right (norm_deriv_smoothTransition_le (u z)) (norm_nonneg _)
    calc ‖fderiv ℝ (fun w ↦ Real.smoothTransition (u w)) z‖ ^ q
        ≤ (smoothTransitionDerivBound * ‖fderiv ℝ u z‖) ^ q :=
          Real.rpow_le_rpow (norm_nonneg _) hnorm hq.le
      _ = smoothTransitionDerivBound ^ q * ‖fderiv ℝ u z‖ ^ q :=
          Real.mul_rpow smoothTransitionDerivBound_pos.le (norm_nonneg _)
  rw [← integral_const_mul]
  exact integral_mono (integrable_norm_fderiv_rpow_local hq hu_comp hus_comp)
    ((integrable_norm_fderiv_rpow_local hq hu hus).const_mul _) hpt

/-- Restricting planar `q`-capacity admissibility to `[0, 1]`-valued test functions never
decreases extended `q`-capacity. -/
theorem eQCapacity_le_iInf_zero_one (q : ℝ) (E : Set ℂ) :
    eQCapacity q E ≤
      ⨅ (v : ℂ → ℝ) (_ : IsQCapacityAdmissible E v) (_ : ∀ z, 0 ≤ v z ∧ v z ≤ 1),
        ∫⁻ z : ℂ, ‖fderiv ℝ v z‖ₑ ^ q ∂volume :=
  le_iInf fun _ ↦ le_iInf fun hv ↦ le_iInf fun _ ↦ eQCapacity_le_of_isQCapacityAdmissible q hv

/-- Restricting planar `q`-capacity admissibility to `[0, 1]`-valued test functions increases
extended `q`-capacity by at most `smoothTransitionDerivBound ^ q`. -/
theorem iInf_zero_one_eQCapacity_le {q : ℝ} (hq : 0 < q) (E : Set ℂ) :
    (⨅ (v : ℂ → ℝ) (_ : IsQCapacityAdmissible E v) (_ : ∀ z, 0 ≤ v z ∧ v z ≤ 1),
        ∫⁻ z : ℂ, ‖fderiv ℝ v z‖ₑ ^ q ∂volume) ≤
      ENNReal.ofReal (smoothTransitionDerivBound ^ q) * eQCapacity q E := by
  let c : ℝ≥0∞ := ENNReal.ofReal (smoothTransitionDerivBound ^ q)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr
    (Real.rpow_pos_of_pos smoothTransitionDerivBound_pos q)).ne'
  have hdiv : c⁻¹ * (⨅ (v : ℂ → ℝ) (_ : IsQCapacityAdmissible E v) (_ : ∀ z, 0 ≤ v z ∧ v z ≤ 1),
      ∫⁻ z : ℂ, ‖fderiv ℝ v z‖ₑ ^ q ∂volume) ≤ eQCapacity q E := by
    refine le_eQCapacity fun u hu ↦ ?_
    let v : ℂ → ℝ := fun z ↦ Real.smoothTransition (u z)
    have hv_adm : IsQCapacityAdmissible E v := isQCapacityAdmissible_smoothTransition_comp hu
    have hv_01 : ∀ z : ℂ, 0 ≤ v z ∧ v z ≤ 1 := fun z ↦
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    obtain ⟨hu_cd, hu_supp, -⟩ := (isQCapacityAdmissible_iff E u).mp hu
    obtain ⟨hv_cd, hv_supp, -⟩ := (isQCapacityAdmissible_iff E v).mp hv_adm
    have hinf_le : (⨅ (w : ℂ → ℝ) (_ : IsQCapacityAdmissible E w) (_ : ∀ z, 0 ≤ w z ∧ w z ≤ 1),
        ∫⁻ z : ℂ, ‖fderiv ℝ w z‖ₑ ^ q ∂volume) ≤
        ∫⁻ z : ℂ, ‖fderiv ℝ v z‖ₑ ^ q ∂volume :=
      iInf₂_le_of_le v hv_adm (iInf_le_of_le hv_01 le_rfl)
    have hle : (⨅ (w : ℂ → ℝ) (_ : IsQCapacityAdmissible E w) (_ : ∀ z, 0 ≤ w z ∧ w z ≤ 1),
        ∫⁻ z : ℂ, ‖fderiv ℝ w z‖ₑ ^ q ∂volume) ≤
        c * ∫⁻ z : ℂ, ‖fderiv ℝ u z‖ₑ ^ q ∂volume := by
      refine hinf_le.trans ?_
      rw [lintegral_enorm_fderiv_rpow_eq_ofReal_local hq (hv_cd.of_le (by simp)) hv_supp,
        lintegral_enorm_fderiv_rpow_eq_ofReal_local hq (hu_cd.of_le (by simp)) hu_supp,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg smoothTransitionDerivBound_pos.le q)]
      exact ENNReal.ofReal_le_ofReal
        (integral_fderiv_smoothTransition_comp_rpow_le hq (hu_cd.of_le (by simp)) hu_supp)
    exact (mul_le_mul_right hle c⁻¹).trans_eq (by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul])
  exact (by rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 ENNReal.ofReal_ne_top, one_mul] :
    (⨅ (v : ℂ → ℝ) (_ : IsQCapacityAdmissible E v) (_ : ∀ z, 0 ≤ v z ∧ v z ≤ 1),
        ∫⁻ z : ℂ, ‖fderiv ℝ v z‖ₑ ^ q ∂volume) = _).trans_le (mul_le_mul_right hdiv c)

/-- Boundary closure for subtracting a closed set: `closure O \ X ⊆ closure (O \ X)` whenever
`X` is closed. -/
theorem closure_sdiff_subset_closure_sdiff {O X : Set ℂ} (hX : IsClosed X) :
    closure O \ X ⊆ closure (O \ X) := by
  intro z hz
  have hsub : O ⊆ (O \ X) ∪ X := fun w hw ↦ by
    by_cases hwX : w ∈ X
    · exact Or.inr hwX
    · exact Or.inl ⟨hw, hwX⟩
  have hcl : closure O ⊆ closure (O \ X) ∪ X := by
    calc closure O ⊆ closure ((O \ X) ∪ X) := closure_mono hsub
      _ = closure (O \ X) ∪ closure X := closure_union
      _ = closure (O \ X) ∪ X := by rw [hX.closure_eq]
  rcases hcl hz.1 with h | h
  · exact h
  · exact False.elim (hz.2 h)

/-- Capacity admissibility on `O \ X` extends automatically to `closure O \ X` whenever `X` is
closed. -/
theorem isQCapacityAdmissible_closure_sdiff {O X : Set ℂ} (hX : IsClosed X) {u : ℂ → ℝ}
    (hu : IsQCapacityAdmissible (O \ X) u) : IsQCapacityAdmissible (closure O \ X) u := by
  obtain ⟨hu_cd, hu_supp, hu_one⟩ := (isQCapacityAdmissible_iff (O \ X) u).mp hu
  refine (isQCapacityAdmissible_iff (closure O \ X) u).mpr ⟨hu_cd, hu_supp, fun z hz ↦ ?_⟩
  have hcl : closure (O \ X) ⊆ u ⁻¹' {1} :=
    closure_minimal (fun w hw ↦ hu_one w hw) (isClosed_singleton.preimage hu_cd.continuous)
  exact hcl (closure_sdiff_subset_closure_sdiff hX hz)

/-- Capacity admissibility is identical on `closure O \ X` and `O \ X` when `X` is closed. -/
theorem isQCapacityAdmissible_closure_sdiff_iff {O X : Set ℂ} (hX : IsClosed X) {u : ℂ → ℝ} :
    IsQCapacityAdmissible (closure O \ X) u ↔ IsQCapacityAdmissible (O \ X) u :=
  ⟨isQCapacityAdmissible_mono (sdiff_subset_sdiff_left subset_closure),
    isQCapacityAdmissible_closure_sdiff hX⟩

/-- Extended planar `q`-capacity is invariant under taking the closure of `O` before subtracting a
closed set `X`. -/
@[simp]
theorem eQCapacity_closure_sdiff (q : ℝ) {O X : Set ℂ} (hX : IsClosed X) :
    eQCapacity q (closure O \ X) = eQCapacity q (O \ X) := by
  refine le_antisymm ?_ (eQCapacity_mono q (sdiff_subset_sdiff_left subset_closure))
  exact le_eQCapacity fun _ hu ↦
    eQCapacity_le_of_isQCapacityAdmissible q (isQCapacityAdmissible_closure_sdiff hX hu)

/-- Real planar `q`-capacity is invariant under taking the closure of `O` before subtracting a
closed set `X`. -/
@[simp]
theorem qCapacity_closure_sdiff (q : ℝ) {O X : Set ℂ} (hX : IsClosed X) :
    qCapacity q (closure O \ X) = qCapacity q (O \ X) := by
  rw [qCapacity_def, eQCapacity_closure_sdiff q hX, qCapacity_def]

/-! ### General Hedberg localization bound -/

private lemma real_add_rpow_le {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 ≤ q) :
    (a + b) ^ q ≤ (2 : ℝ) ^ (q - 1) * (a ^ q + b ^ q) := by
  have h := NNReal.rpow_add_le_mul_rpow_add_rpow ⟨a, ha⟩ ⟨b, hb⟩ hq
  exact_mod_cast h

private lemma integral_rpow_abs_mul_norm_fderiv_le {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2)
    {f ξ : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hfs : HasCompactSupport f)
    (hξ : ContDiff ℝ ∞ ξ) (hξs : HasCompactSupport ξ) :
    ∫ z : ℂ, |f z| ^ q * ‖fderiv ℝ ξ z‖ ^ q ∂volume ≤
      (SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) q : ℝ) ^ q *
        (∫ z : ℂ, ‖fderiv ℝ f z‖ ^ q ∂volume) *
        (∫ z : ℂ, ‖fderiv ℝ ξ z‖ ^ 2 ∂volume) ^ (q / 2) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hden : 0 < 2 - q := sub_pos.mpr hq2
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hξ1 : ContDiff ℝ 1 ξ := hξ.of_le (by simp)
  have hξ2_int : Integrable (fun z : ℂ ↦ ‖fderiv ℝ ξ z‖ ^ 2) volume := by
    simpa only [Real.rpow_two] using integrable_norm_fderiv_rpow_local two_pos hξ1 hξs
  let α : ℝ := 2 / (2 - q)
  let β : ℝ := 2 / q
  have hαβ_real : Real.HolderConjugate α β := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hden).mpr (by linarith), ?_⟩
    dsimp [α, β]
    field_simp [hden.ne', hq0.ne']
    ring
  have hαβ : ENNReal.HolderConjugate (ENNReal.ofReal α) (ENNReal.ofReal β) :=
    hαβ_real.ennrealOfReal
  have hα_pos : 0 < α := hαβ_real.pos
  have hβ_pos : 0 < β := hαβ_real.symm.pos
  let u : ℂ → ℝ := fun z ↦ |f z| ^ q
  let v : ℂ → ℝ := fun z ↦ ‖fderiv ℝ ξ z‖ ^ q
  have hu_eLp : eLpNorm u (ENNReal.ofReal α) volume =
      ENNReal.ofReal ((∫ z : ℂ, |f z| ^ (2 * q / (2 - q)) ∂volume) ^ ((2 - q) / 2)) := by
    have hpstar_pos : 0 < 2 * q / (2 - q) := by positivity
    have hu_int : Integrable (fun z : ℂ ↦ |f z| ^ (2 * q / (2 - q))) volume :=
      (hf.continuous.abs.rpow_const fun _ ↦ Or.inr hpstar_pos.le).integrable_of_hasCompactSupport
        (hfs.abs.comp_left (g := (· ^ (2 * q / (2 - q)))) (Real.zero_rpow hpstar_pos.ne'))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hα_pos).ne'
        ENNReal.ofReal_ne_top
        (hf.continuous.abs.rpow_const fun _ ↦ Or.inr hq0.le).aestronglyMeasurable,
      ENNReal.toReal_ofReal hα_pos.le]
    have hfun : (fun z : ℂ ↦ ‖u z‖ₑ ^ α) =
        fun z : ℂ ↦ ENNReal.ofReal (|f z| ^ (2 * q / (2 - q))) := funext fun z ↦ by
      dsimp [u]
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hα_pos.le,
        ← Real.rpow_mul (abs_nonneg _), show q * α = 2 * q / (2 - q) by dsimp [α]; ring]
    rw [hfun, ← ofReal_integral_eq_lintegral_ofReal hu_int
        (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (by positivity : 0 ≤ 1 / α),
      show 1 / α = (2 - q) / 2 by dsimp [α]; field_simp]
  have hv_eLp : eLpNorm v (ENNReal.ofReal β) volume =
      ENNReal.ofReal ((∫ z : ℂ, ‖fderiv ℝ ξ z‖ ^ 2 ∂volume) ^ (q / 2)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hβ_pos).ne'
        ENNReal.ofReal_ne_top
        ((hξ1.continuous_fderiv one_ne_zero).norm.rpow_const fun _ ↦
          Or.inr hq0.le).aestronglyMeasurable,
      ENNReal.toReal_ofReal hβ_pos.le]
    have hfun : (fun z : ℂ ↦ ‖v z‖ₑ ^ β) =
        fun z : ℂ ↦ ENNReal.ofReal (‖fderiv ℝ ξ z‖ ^ 2) := funext fun z ↦ by
      dsimp [v]
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hβ_pos.le,
        ← Real.rpow_mul (norm_nonneg _),
        show q * β = 2 by dsimp [β]; field_simp [hq0.ne'], Real.rpow_two]
    rw [hfun, ← ofReal_integral_eq_lintegral_ofReal hξ2_int
        (.of_forall fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
        (by positivity : 0 ≤ 1 / β),
      show 1 / β = q / 2 by dsimp [β]; field_simp]
  have hholder_enorm :
      ‖∫ z : ℂ, u z * v z ∂volume‖ₑ ≤ eLpNorm u (ENNReal.ofReal α) volume *
        eLpNorm v (ENNReal.ofReal β) volume :=
    TauCeti.enorm_integral_mul_le (μ := (volume : Measure ℂ))
      (p := ENNReal.ofReal α) (q := ENNReal.ofReal β) (u := u) (v := v)
  have hholder_real : ∫ z : ℂ, |f z| ^ q * ‖fderiv ℝ ξ z‖ ^ q ∂volume ≤
      (∫ z : ℂ, |f z| ^ (2 * q / (2 - q)) ∂volume) ^ ((2 - q) / 2) *
        (∫ z : ℂ, ‖fderiv ℝ ξ z‖ ^ 2 ∂volume) ^ (q / 2) := by
    have hnn_lhs : 0 ≤ ∫ z : ℂ, u z * v z ∂volume :=
      integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)
    have hnn_a : 0 ≤ (∫ z : ℂ, |f z| ^ (2 * q / (2 - q)) ∂volume) ^ ((2 - q) / 2) :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
    have hnn_b : 0 ≤ (∫ z : ℂ, ‖fderiv ℝ ξ z‖ ^ 2 ∂volume) ^ (q / 2) :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn_lhs, hu_eLp, hv_eLp,
      ← ENNReal.ofReal_mul hnn_a] at hholder_enorm
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hnn_a hnn_b)).mp hholder_enorm
  exact hholder_real.trans (mul_le_mul_of_nonneg_right
    (integral_rpow_sobolev_le_of_contDiff_hasCompactSupport hq1 hq2 hf1 hfs)
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _))

/-- **General Hedberg localization bound.** For `1 ≤ q < 2`, `f ∈ C_c^∞(ℂ; ℝ)`, and
`ξ ∈ C_c^∞(ℂ; [0, 1])`, the product `ξ * f` has `L^q` gradient energy bounded in terms of the
`L²` gradient energy of `ξ` and the `L^q` gradient energy of `f`. -/
theorem integral_fderiv_mul_rpow_le {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2)
    {f ξ : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hfs : HasCompactSupport f)
    (hξ : ContDiff ℝ ∞ ξ) (hξs : HasCompactSupport ξ) (hξ01 : ∀ z, 0 ≤ ξ z ∧ ξ z ≤ 1) :
    ∫ z : ℂ, ‖fderiv ℝ (fun w ↦ ξ w * f w) z‖ ^ q ∂volume ≤
      (2 : ℝ) ^ (q - 1) *
        max 1 ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) q : ℝ) ^ q) *
        (1 + (∫ z : ℂ, ‖fderiv ℝ ξ z‖ ^ 2 ∂volume) ^ (q / 2)) *
        ∫ z : ℂ, ‖fderiv ℝ f z‖ ^ q ∂volume := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hξ1 : ContDiff ℝ 1 ξ := hξ.of_le (by simp)
  have hmul1 : ContDiff ℝ 1 (fun w ↦ ξ w * f w) := (hξ.mul hf).of_le (by simp)
  have hmuls : HasCompactSupport (fun w ↦ ξ w * f w) := hξs.mul_right
  have hpt : ∀ z : ℂ, ‖fderiv ℝ (fun w ↦ ξ w * f w) z‖ ^ q ≤
      (2 : ℝ) ^ (q - 1) * (‖fderiv ℝ f z‖ ^ q + |f z| ^ q * ‖fderiv ℝ ξ z‖ ^ q) := fun z ↦ by
    have hfd : fderiv ℝ (fun w ↦ ξ w * f w) z =
        ξ z • fderiv ℝ f z + f z • fderiv ℝ ξ z :=
      fderiv_fun_mul (hξ1.differentiable one_ne_zero z) (hf1.differentiable one_ne_zero z)
    have hnorm : ‖fderiv ℝ (fun w ↦ ξ w * f w) z‖ ≤
        ‖fderiv ℝ f z‖ + |f z| * ‖fderiv ℝ ξ z‖ := by
      rw [hfd]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hξ01 z).1, Real.norm_eq_abs]
      gcongr
      exact mul_le_of_le_one_left (norm_nonneg _) (hξ01 z).2
    have hrpow : (‖fderiv ℝ f z‖ + |f z| * ‖fderiv ℝ ξ z‖) ^ q ≤
        (2 : ℝ) ^ (q - 1) * (‖fderiv ℝ f z‖ ^ q + (|f z| * ‖fderiv ℝ ξ z‖) ^ q) :=
      real_add_rpow_le (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hq1
    rw [Real.mul_rpow (abs_nonneg _) (norm_nonneg _)] at hrpow
    exact (Real.rpow_le_rpow (norm_nonneg _) hnorm hq0.le).trans hrpow
  have hf_int : Integrable (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ q) volume :=
    integrable_norm_fderiv_rpow_local hq0 hf1 hfs
  have hcross_int : Integrable (fun z : ℂ ↦ |f z| ^ q * ‖fderiv ℝ ξ z‖ ^ q) volume := by
    have hcont : Continuous (fun z : ℂ ↦ |f z| ^ q * ‖fderiv ℝ ξ z‖ ^ q) :=
      (hf.continuous.abs.rpow_const fun _ ↦ Or.inr hq0.le).mul
        ((hξ1.continuous_fderiv one_ne_zero).norm.rpow_const fun _ ↦ Or.inr hq0.le)
    have hsupp : HasCompactSupport (fun z : ℂ ↦ |f z| ^ q * ‖fderiv ℝ ξ z‖ ^ q) :=
      (hfs.abs.comp_left (g := (· ^ q)) (Real.zero_rpow hq0.ne')).mul_right
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hcross_le := integral_rpow_abs_mul_norm_fderiv_le hq1 hq2 hf hfs hξ hξs
  let Cq : ℝ := (SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) q : ℝ) ^ q
  let M : ℝ := max 1 Cq
  calc ∫ z : ℂ, ‖fderiv ℝ (fun w ↦ ξ w * f w) z‖ ^ q ∂volume
      ≤ ∫ z : ℂ, (2 : ℝ) ^ (q - 1) *
          (‖fderiv ℝ f z‖ ^ q + |f z| ^ q * ‖fderiv ℝ ξ z‖ ^ q) ∂volume :=
        integral_mono (integrable_norm_fderiv_rpow_local hq0 hmul1 hmuls)
          ((hf_int.add hcross_int).const_mul _) hpt
    _ = (2 : ℝ) ^ (q - 1) *
          (∫ z : ℂ, ‖fderiv ℝ f z‖ ^ q ∂volume +
            ∫ z : ℂ, |f z| ^ q * ‖fderiv ℝ ξ z‖ ^ q ∂volume) := by
        rw [integral_const_mul, integral_add hf_int hcross_int]
    _ ≤ (2 : ℝ) ^ (q - 1) *
          (1 * ∫ z : ℂ, ‖fderiv ℝ f z‖ ^ q ∂volume +
            Cq * (∫ z : ℂ, ‖fderiv ℝ ξ z‖ ^ 2 ∂volume) ^ (q / 2) *
              ∫ z : ℂ, ‖fderiv ℝ f z‖ ^ q ∂volume) := by
        gcongr
        · exact (one_mul _).ge
        · rw [mul_right_comm]
          exact hcross_le
    _ ≤ (2 : ℝ) ^ (q - 1) *
          (M * ∫ z : ℂ, ‖fderiv ℝ f z‖ ^ q ∂volume +
            M * (∫ z : ℂ, ‖fderiv ℝ ξ z‖ ^ 2 ∂volume) ^ (q / 2) *
              ∫ z : ℂ, ‖fderiv ℝ f z‖ ^ q ∂volume) := by
        gcongr
        · exact le_max_left 1 Cq
        · exact le_max_right 1 Cq
    _ = (2 : ℝ) ^ (q - 1) * M *
          (1 + (∫ z : ℂ, ‖fderiv ℝ ξ z‖ ^ 2 ∂volume) ^ (q / 2)) *
          ∫ z : ℂ, ‖fderiv ℝ f z‖ ^ q ∂volume := by
        ring

private lemma exists_hedberg_cutoff_competitor {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2)
    {E F : Set ℂ} (hE : Bornology.IsBounded E)
    (hEF : ∀ u : ℂ → ℝ, IsQCapacityAdmissible E u → IsQCapacityAdmissible F u)
    {ξ : ℂ → ℝ} (hξ_cd : ContDiff ℝ ∞ ξ) (hξ_supp : HasCompactSupport ξ)
    (hξ_01 : ∀ z : ℂ, 0 ≤ ξ z ∧ ξ z ≤ 1) (hξ_one : ∀ z ∈ F, ξ z = 1)
    {B : ℝ} (hB : 0 ≤ B) (hξ_en : ∫ z : ℂ, ‖fderiv ℝ ξ z‖ ^ 2 ∂volume ≤ B)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : ℂ → ℝ, IsQCapacityAdmissible F P ∧ (∀ z : ℂ, 0 ≤ P z ∧ P z ≤ 1) ∧
      tsupport P ⊆ tsupport ξ ∧
      ∫ z : ℂ, ‖fderiv ℝ P z‖ ^ q ∂volume ≤
        smoothTransitionDerivBound ^ q *
          ((2 : ℝ) ^ (q - 1) *
            max 1 ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) q : ℝ) ^ q) *
            (1 + B ^ (q / 2))) *
          (qCapacity q E + δ) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  obtain ⟨u, hu, hu_int⟩ := exists_isQCapacityAdmissible_integral_le hq0 hE hδ
  let ut : ℂ → ℝ := fun z ↦ Real.smoothTransition (u z)
  have hut_adm := isQCapacityAdmissible_smoothTransition_comp (hEF u hu)
  obtain ⟨hut_cd, hut_supp, hut_one⟩ := (isQCapacityAdmissible_iff F ut).mp hut_adm
  obtain ⟨hu_cd, hu_supp, -⟩ := (isQCapacityAdmissible_iff E u).mp hu
  have hut_int : ∫ z : ℂ, ‖fderiv ℝ ut z‖ ^ q ∂volume ≤
      smoothTransitionDerivBound ^ q * ∫ z : ℂ, ‖fderiv ℝ u z‖ ^ q ∂volume :=
    integral_fderiv_smoothTransition_comp_rpow_le hq0 (hu_cd.of_le (by simp)) hu_supp
  let P : ℂ → ℝ := fun z ↦ ξ z * ut z
  refine ⟨P, (isQCapacityAdmissible_iff F P).mpr ⟨hξ_cd.mul hut_cd, hξ_supp.mul_right,
      fun z hz ↦ ?_⟩, fun z ↦ ?_, tsupport_mul_subset_left (f := ξ) (g := ut), ?_⟩
  · dsimp only [P]
    rw [hξ_one z hz, hut_one z hz, mul_one]
  · exact ⟨mul_nonneg (hξ_01 z).1 (Real.smoothTransition.nonneg _),
      (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (hξ_01 z).2).trans
        (Real.smoothTransition.le_one _)⟩
  · have hmul := integral_fderiv_mul_rpow_le hq1 hq2 hut_cd hut_supp hξ_cd hξ_supp hξ_01
    have hC0 : 0 ≤ (2 : ℝ) ^ (q - 1) *
        max 1 ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) q : ℝ) ^ q) := by positivity
    have hE2_pow : (∫ z : ℂ, ‖fderiv ℝ ξ z‖ ^ 2 ∂volume) ^ (q / 2) ≤ B ^ (q / 2) :=
      Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hξ_en (by positivity)
    have hfac_nonneg : 0 ≤ (2 : ℝ) ^ (q - 1) *
        max 1 ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) q : ℝ) ^ q) *
        (1 + B ^ (q / 2)) :=
      mul_nonneg hC0 (add_nonneg zero_le_one (Real.rpow_nonneg hB _))
    calc ∫ z : ℂ, ‖fderiv ℝ P z‖ ^ q ∂volume
        ≤ (2 : ℝ) ^ (q - 1) *
            max 1 ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) q : ℝ) ^ q) *
            (1 + B ^ (q / 2)) * ∫ z : ℂ, ‖fderiv ℝ ut z‖ ^ q ∂volume :=
          hmul.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add_right hE2_pow 1) hC0)
            (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
      _ ≤ (2 : ℝ) ^ (q - 1) *
            max 1 ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) q : ℝ) ^ q) *
            (1 + B ^ (q / 2)) * (smoothTransitionDerivBound ^ q * (qCapacity q E + δ)) :=
          mul_le_mul_of_nonneg_left (hut_int.trans (mul_le_mul_of_nonneg_left hu_int
            (Real.rpow_nonneg smoothTransitionDerivBound_pos.le _))) hfac_nonneg
      _ = smoothTransitionDerivBound ^ q *
            ((2 : ℝ) ^ (q - 1) *
              max 1 ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) q : ℝ) ^ q) *
              (1 + B ^ (q / 2))) * (qCapacity q E + δ) := by
          ring

/-! ### Smooth radial disk cutoffs and ball localization -/

/-- Globally smooth radial disk cutoff on `ℂ` equal to `1` on `closedBall a r` and vanishing outside
`ball a R`, constructed via `Real.smoothTransition` and `Complex.normSq (z - a) = ‖z - a‖ ^ 2`. -/
def radialDiskCutoff (a : ℂ) (r R : ℝ) (z : ℂ) : ℝ :=
  Real.smoothTransition ((R ^ 2 - normSq (z - a)) / (R ^ 2 - r ^ 2))

/-- Definitional formula for `PaperLib.Complex.radialDiskCutoff`. -/
theorem radialDiskCutoff_def (a : ℂ) (r R : ℝ) (z : ℂ) :
    radialDiskCutoff a r R z =
      Real.smoothTransition ((R ^ 2 - normSq (z - a)) / (R ^ 2 - r ^ 2)) := by
  rw [radialDiskCutoff]

/-- Translation equivariance of `PaperLib.Complex.radialDiskCutoff`. -/
@[simp]
theorem radialDiskCutoff_add_right (a c : ℂ) (r R : ℝ) (z : ℂ) :
    radialDiskCutoff (a + c) r R (z + c) = radialDiskCutoff a r R z := by
  simp [radialDiskCutoff, add_sub_add_right_eq_sub]

/-- `PaperLib.Complex.radialDiskCutoff` is globally `C^∞` on `ℂ`. -/
theorem contDiff_radialDiskCutoff (a : ℂ) (r R : ℝ) :
    ContDiff ℝ ∞ (radialDiskCutoff a r R) := by
  have hnormSq : ContDiff ℝ ∞ (fun z : ℂ ↦ normSq (z - a)) := by
    simp_rw [normSq_eq_norm_sq]
    exact (contDiff_id.sub contDiff_const).norm_sq ℝ
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hnormSq).div_const _)

/-- `PaperLib.Complex.radialDiskCutoff` takes nonnegative values. -/
theorem radialDiskCutoff_nonneg (a : ℂ) (r R : ℝ) (z : ℂ) :
    0 ≤ radialDiskCutoff a r R z :=
  Real.smoothTransition.nonneg _

/-- `PaperLib.Complex.radialDiskCutoff` takes values at most `1`. -/
theorem radialDiskCutoff_le_one (a : ℂ) (r R : ℝ) (z : ℂ) :
    radialDiskCutoff a r R z ≤ 1 :=
  Real.smoothTransition.le_one _

/-- For `0 ≤ r < R`, `PaperLib.Complex.radialDiskCutoff a r R` equals `1` on `closedBall a r`. -/
theorem radialDiskCutoff_eq_one_of_mem_closedBall {a : ℂ} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    {z : ℂ} (hz : z ∈ closedBall a r) : radialDiskCutoff a r R z = 1 := by
  have hden : 0 < R ^ 2 - r ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hrR)
  have hle : normSq (z - a) ≤ r ^ 2 := by
    rw [normSq_eq_norm_sq]
    exact sq_le_sq' (by linarith [norm_nonneg (z - a)]) (by simpa [dist_eq_norm] using hz)
  exact Real.smoothTransition.one_of_one_le ((one_le_div hden).mpr (by linarith))

/-- For `0 ≤ r < R`, `PaperLib.Complex.radialDiskCutoff a r R` vanishes outside `ball a R`. -/
theorem radialDiskCutoff_eq_zero_of_notMem_ball {a : ℂ} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    {z : ℂ} (hz : z ∉ ball a R) : radialDiskCutoff a r R z = 0 := by
  have hden : 0 < R ^ 2 - r ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hrR)
  have hR : 0 < R := hr.trans_lt hrR
  have hge : R ^ 2 ≤ normSq (z - a) := by
    rw [mem_ball, dist_eq_norm, not_lt] at hz
    rw [normSq_eq_norm_sq]
    exact sq_le_sq' (by linarith) hz
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)

/-- For `0 ≤ r < R`, the topological support of `PaperLib.Complex.radialDiskCutoff a r R` lies in
`closedBall a R`. -/
theorem tsupport_radialDiskCutoff_subset {a : ℂ} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    tsupport (radialDiskCutoff a r R) ⊆ closedBall a R := by
  refine closure_minimal (Function.support_subset_iff'.mpr fun z hz ↦ ?_) isClosed_closedBall
  exact radialDiskCutoff_eq_zero_of_notMem_ball hr hrR fun hball ↦ hz (ball_subset_closedBall hball)

/-- For `0 ≤ r < R`, `PaperLib.Complex.radialDiskCutoff a r R` has compact support. -/
theorem hasCompactSupport_radialDiskCutoff {a : ℂ} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    HasCompactSupport (radialDiskCutoff a r R) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a R)
    ((subset_tsupport _).trans (tsupport_radialDiskCutoff_subset hr hrR))

private lemma hasFDerivAt_normSq_sub (a z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ normSq (w - a)) ((2 : ℝ) • innerSL ℝ (z - a)) z := by
  have hsub : HasFDerivAt (fun w : ℂ ↦ w - a) (ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id (𝕜 := ℝ) z).sub_const a
  have hsq := hsub.norm_sq
  rw [ContinuousLinearMap.comp_id, ← Nat.cast_smul_eq_nsmul ℝ 2, Nat.cast_ofNat] at hsq
  have hfun : (fun w : ℂ ↦ normSq (w - a)) = fun w : ℂ ↦ ‖w - a‖ ^ 2 :=
    funext fun w ↦ normSq_eq_norm_sq _
  exact hfun ▸ hsq

private lemma norm_fderiv_normSq_sub_le (a z : ℂ) :
    ‖fderiv ℝ (fun w : ℂ ↦ normSq (w - a)) z‖ ≤ 2 * ‖z - a‖ := by
  rw [(hasFDerivAt_normSq_sub a z).fderiv, norm_smul, Real.norm_of_nonneg zero_le_two,
    innerSL_apply_norm]

/-- Pointwise upper bound on `‖fderiv ℝ (radialDiskCutoff a r R) z‖`, supported on
`closedBall a R \ ball a r` for `0 ≤ r < R`. -/
theorem norm_fderiv_radialDiskCutoff_le (a : ℂ) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (z : ℂ) :
    ‖fderiv ℝ (radialDiskCutoff a r R) z‖ ≤
      (closedBall a R \ ball a r).indicator
        (fun _ ↦ 2 * smoothTransitionDerivBound * R / (R ^ 2 - r ^ 2)) z := by
  have hden : 0 < R ^ 2 - r ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hrR)
  by_cases hzs : z ∈ closedBall a R \ ball a r
  · rw [Set.indicator_of_mem hzs]
    have hzR : ‖z - a‖ ≤ R := by simpa [dist_eq_norm] using hzs.1
    let φ : ℂ → ℝ := fun w ↦ (R ^ 2 - normSq (w - a)) / (R ^ 2 - r ^ 2)
    have hφ_has : HasFDerivAt φ ((R ^ 2 - r ^ 2)⁻¹ • (-((2 : ℝ) • innerSL ℝ (z - a)))) z := by
      have h1 := ((hasFDerivAt_normSq_sub a z).const_sub (R ^ 2)).const_mul (R ^ 2 - r ^ 2)⁻¹
      exact (show (fun w : ℂ ↦ (R ^ 2 - r ^ 2)⁻¹ * (R ^ 2 - normSq (w - a))) = φ from
        funext fun w ↦ by simp [φ, div_eq_inv_mul]) ▸ h1
    rw [show radialDiskCutoff a r R = fun w ↦ Real.smoothTransition (φ w) from rfl,
      hφ_has.smoothTransition.fderiv, norm_smul, norm_smul, norm_neg, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hden).le, Real.norm_of_nonneg zero_le_two,
      innerSL_apply_norm]
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzR zero_le_two)
      (inv_pos.mpr hden).le
    calc ‖deriv Real.smoothTransition (φ z)‖ * ((R ^ 2 - r ^ 2)⁻¹ * (2 * ‖z - a‖))
        ≤ smoothTransitionDerivBound * ((R ^ 2 - r ^ 2)⁻¹ * (2 * R)) :=
          mul_le_mul (norm_deriv_smoothTransition_le (φ z)) hmul (by positivity)
            smoothTransitionDerivBound_pos.le
      _ = 2 * smoothTransitionDerivBound * R / (R ^ 2 - r ^ 2) := by ring
  · rw [Set.indicator_of_notMem hzs]
    have hfd0 : fderiv ℝ (radialDiskCutoff a r R) z = 0 := by
      by_cases hball : z ∈ ball a r
      · have hev : radialDiskCutoff a r R =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) := by
          filter_upwards [isOpen_ball.mem_nhds hball] with w hw
          exact radialDiskCutoff_eq_one_of_mem_closedBall hr hrR (ball_subset_closedBall hw)
        rw [hev.fderiv_eq, fderiv_const_apply]
      · have hnotcl : z ∉ closedBall a R := fun hcl ↦ hzs ⟨hcl, hball⟩
        have hev : radialDiskCutoff a r R =ᶠ[𝓝 z] fun _ ↦ (0 : ℝ) := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnotcl] with w hw
          exact radialDiskCutoff_eq_zero_of_notMem_ball hr hrR
            fun hb ↦ hw (ball_subset_closedBall hb)
        rw [hev.fderiv_eq, fderiv_const_apply]
    rw [hfd0, norm_zero]

/-- Scale-invariant `L²` gradient energy bound for `PaperLib.Complex.radialDiskCutoff`:
for `0 ≤ r < R`, `∫ z, ‖fderiv ℝ (radialDiskCutoff a r R) z‖ ^ 2 ≤ 4 * π * M² * (R + r) / (R - r)`,
where `M = smoothTransitionDerivBound`. -/
theorem integral_fderiv_radialDiskCutoff_sq_le (a : ℂ) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    ∫ z : ℂ, ‖fderiv ℝ (radialDiskCutoff a r R) z‖ ^ 2 ∂volume ≤
      4 * Real.pi * smoothTransitionDerivBound ^ 2 * (R + r) / (R - r) := by
  have hR : 0 < R := hr.trans_lt hrR
  have hden : 0 < R ^ 2 - r ^ 2 := sub_pos.mpr (sq_lt_sq' (by linarith) hrR)
  let s : Set ℂ := closedBall a R \ ball a r
  let K : ℝ := (2 * smoothTransitionDerivBound * R / (R ^ 2 - r ^ 2)) ^ 2
  have hs_meas : MeasurableSet s :=
    isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet
  have hs_vol : volume s = ENNReal.ofReal (Real.pi * (R ^ 2 - r ^ 2)) :=
    volume_closedBall_sdiff_ball a hr hrR.le
  have hpt : ∀ z : ℂ,
      ‖fderiv ℝ (radialDiskCutoff a r R) z‖ ^ 2 ≤ s.indicator (fun _ ↦ K) z := fun z ↦ by
    have hn := norm_fderiv_radialDiskCutoff_le a hr hrR z
    by_cases hzs : z ∈ s
    · rw [Set.indicator_of_mem hzs] at hn ⊢
      exact pow_le_pow_left₀ (norm_nonneg _) hn 2
    · rw [Set.indicator_of_notMem hzs] at hn ⊢
      rw [le_antisymm hn (norm_nonneg _), zero_pow two_ne_zero]
  have hint_lhs : Integrable (fun z : ℂ ↦ ‖fderiv ℝ (radialDiskCutoff a r R) z‖ ^ 2) volume := by
    simpa only [Real.rpow_two] using integrable_norm_fderiv_rpow_local two_pos
      ((contDiff_radialDiskCutoff a r R).of_le (by simp))
      (hasCompactSupport_radialDiskCutoff hr hrR)
  have hint_rhs : Integrable (s.indicator fun _ ↦ K) volume := by
    rw [integrable_indicator_iff hs_meas]
    exact integrableOn_const (hs := by rw [hs_vol]; exact ENNReal.ofReal_lt_top.ne)
  have hint_le : ∫ z : ℂ, ‖fderiv ℝ (radialDiskCutoff a r R) z‖ ^ 2 ∂volume ≤
      (volume s).toReal * K := by
    refine (integral_mono hint_lhs hint_rhs hpt).trans_eq ?_
    rw [integral_indicator hs_meas, setIntegral_const, smul_eq_mul, Measure.real_def]
  have hvol_real : (volume s).toReal = Real.pi * (R ^ 2 - r ^ 2) := by
    rw [hs_vol, ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le hden.le)]
  refine hint_le.trans ?_
  rw [hvol_real]
  have hcalc : Real.pi * (R ^ 2 - r ^ 2) * K =
      4 * Real.pi * smoothTransitionDerivBound ^ 2 * (R ^ 2 / (R ^ 2 - r ^ 2)) := by
    dsimp [K]
    field_simp [hden.ne']
    ring
  rw [hcalc]
  have hRR : R ^ 2 / (R ^ 2 - r ^ 2) ≤ (R + r) / (R - r) := by
    have hRr_pos : 0 < R + r := by linarith
    have hsub_pos : 0 < R - r := sub_pos.mpr hrR
    have hsq_le : R ^ 2 ≤ (R + r) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    calc R ^ 2 / (R ^ 2 - r ^ 2)
        ≤ (R + r) ^ 2 / (R ^ 2 - r ^ 2) := div_le_div_of_nonneg_right hsq_le hden.le
      _ = (R + r) / (R - r) := by
          have hfac : R ^ 2 - r ^ 2 = (R - r) * (R + r) := by ring
          rw [hfac]
          field_simp [hRr_pos.ne', hsub_pos.ne']
  calc 4 * Real.pi * smoothTransitionDerivBound ^ 2 * (R ^ 2 / (R ^ 2 - r ^ 2))
      ≤ 4 * Real.pi * smoothTransitionDerivBound ^ 2 * ((R + r) / (R - r)) := by
        have := smoothTransitionDerivBound_pos
        gcongr
    _ = 4 * Real.pi * smoothTransitionDerivBound ^ 2 * (R + r) / (R - r) := by ring

/-- Scale-invariant Hedberg localization constant for ball cutoffs as a function of `q` and the
inner-to-outer radius ratio `ρ = r / R ∈ [0, 1)`. -/
def hedbergBallRatioConst (q ρ : ℝ) : ℝ :=
  smoothTransitionDerivBound ^ q *
    ((2 : ℝ) ^ (q - 1) *
      max 1 ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) q : ℝ) ^ q) *
      (1 + (4 * Real.pi * smoothTransitionDerivBound ^ 2 * ((1 + 3 * ρ) / (1 - ρ))) ^ (q / 2)))

/-- Definitional formula for `PaperLib.Complex.hedbergBallRatioConst`. -/
theorem hedbergBallRatioConst_def (q ρ : ℝ) :
    hedbergBallRatioConst q ρ =
      smoothTransitionDerivBound ^ q *
        ((2 : ℝ) ^ (q - 1) *
          max 1 ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) q : ℝ) ^ q) *
          (1 + (4 * Real.pi * smoothTransitionDerivBound ^ 2 *
            ((1 + 3 * ρ) / (1 - ρ))) ^ (q / 2))) := by
  rw [hedbergBallRatioConst]

/-- `PaperLib.Complex.hedbergBallRatioConst q ρ` is strictly positive for `0 ≤ ρ < 1`. -/
theorem hedbergBallRatioConst_pos (q : ℝ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    0 < hedbergBallRatioConst q ρ := by
  have h1 : 0 < smoothTransitionDerivBound ^ q :=
    Real.rpow_pos_of_pos smoothTransitionDerivBound_pos q
  have h2 : 0 < (2 : ℝ) ^ (q - 1) := Real.rpow_pos_of_pos two_pos _
  have h3 : 0 < max 1 ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) q : ℝ) ^ q) :=
    zero_lt_one.trans_le (le_max_left 1 _)
  have hfrac : 0 ≤ (1 + 3 * ρ) / (1 - ρ) := div_nonneg (by linarith) (sub_pos.mpr hρ1).le
  have h4 : 0 < 1 + (4 * Real.pi * smoothTransitionDerivBound ^ 2 *
      ((1 + 3 * ρ) / (1 - ρ))) ^ (q / 2) :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (Real.rpow_nonneg (mul_nonneg (by positivity) hfrac) (q / 2))
  dsimp [hedbergBallRatioConst]
  exact mul_pos h1 (mul_pos (mul_pos h2 h3) h4)

/-- Monotonicity of `PaperLib.Complex.hedbergBallRatioConst` in `ρ ∈ [0, 1)` for `0 ≤ q`. -/
theorem hedbergBallRatioConst_mono {q : ℝ} (hq : 0 ≤ q) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁)
    (hρ₁₂ : ρ₁ ≤ ρ₂) (hρ₂ : ρ₂ < 1) :
    hedbergBallRatioConst q ρ₁ ≤ hedbergBallRatioConst q ρ₂ := by
  have hfrac : (1 + 3 * ρ₁) / (1 - ρ₁) ≤ (1 + 3 * ρ₂) / (1 - ρ₂) := by
    have h1 : 0 < 1 - ρ₁ := sub_pos.mpr (hρ₁₂.trans_lt hρ₂)
    have h2 : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂
    rw [div_le_div_iff₀ h1 h2]
    nlinarith
  have hnn : 0 ≤ 4 * Real.pi * smoothTransitionDerivBound ^ 2 * ((1 + 3 * ρ₁) / (1 - ρ₁)) :=
    mul_nonneg (by positivity) (div_nonneg (by linarith) (sub_pos.mpr (hρ₁₂.trans_lt hρ₂)).le)
  have hpow : 0 ≤ smoothTransitionDerivBound ^ q :=
    Real.rpow_nonneg smoothTransitionDerivBound_pos.le q
  dsimp [hedbergBallRatioConst]
  gcongr

/-- **Localized capacity competitor on a ball** (ratio form): for `1 ≤ q < 2`, `0 ≤ r < R`,
`E ⊆ closedBall a r`, and `δ > 0`, there exists a `[0, 1]`-valued `E`-admissible competitor `P`
supported inside `ball a R` whose `L^q` gradient energy is bounded by
`hedbergBallRatioConst q (r / R) * (qCapacity q E + δ)`. -/
theorem exists_localized_qCapacity_competitor_ball_ratio {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2)
    {a : ℂ} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) {E : Set ℂ} (hE : E ⊆ closedBall a r)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : ℂ → ℝ, IsQCapacityAdmissible E P ∧ (∀ z : ℂ, 0 ≤ P z ∧ P z ≤ 1) ∧
      tsupport P ⊆ ball a R ∧
      ∫ z : ℂ, ‖fderiv ℝ P z‖ ^ q ∂volume ≤
        hedbergBallRatioConst q (r / R) * (qCapacity q E + δ) := by
  have hR : 0 < R := hr.trans_lt hrR
  let R' : ℝ := (r + R) / 2
  have hrR' : r < R' := by dsimp [R']; linarith
  have hR'R : R' < R := by dsimp [R']; linarith
  have hratio_eq : (R' + r) / (R' - r) = (1 + 3 * (r / R)) / (1 - r / R) := by
    dsimp [R']
    have h1 : (r + R) / 2 - r = (R - r) / 2 := by ring
    rw [h1]
    field_simp [hR.ne', (sub_pos.mpr hrR).ne']
    ring
  let B : ℝ := 4 * Real.pi * smoothTransitionDerivBound ^ 2 * ((1 + 3 * (r / R)) / (1 - r / R))
  have hB : 0 ≤ B :=
    mul_nonneg (by positivity) (div_nonneg (by linarith [div_nonneg hr hR.le])
      (sub_pos.mpr ((div_lt_one hR).mpr hrR)).le)
  have hξ_en : ∫ z : ℂ, ‖fderiv ℝ (radialDiskCutoff a r R') z‖ ^ 2 ∂volume ≤ B := by
    refine (integral_fderiv_radialDiskCutoff_sq_le a hr hrR').trans_eq ?_
    dsimp [B]
    rw [mul_div_assoc, hratio_eq]
  obtain ⟨P, hP_adm, hP_01, hP_supp, hP_int⟩ := exists_hedberg_cutoff_competitor hq1 hq2
    ((isCompact_closedBall a r).isBounded.subset hE) (fun _ hu ↦ hu)
    (contDiff_radialDiskCutoff a r R') (hasCompactSupport_radialDiskCutoff hr hrR')
    (fun z ↦ ⟨radialDiskCutoff_nonneg a r R' z, radialDiskCutoff_le_one a r R' z⟩)
    (fun z hz ↦ radialDiskCutoff_eq_one_of_mem_closedBall hr hrR' (hE hz)) hB hξ_en hδ
  refine ⟨P, hP_adm, hP_01,
    hP_supp.trans ((tsupport_radialDiskCutoff_subset hr hrR').trans (closedBall_subset_ball hR'R)),
    hP_int.trans_eq ?_⟩
  dsimp [hedbergBallRatioConst, B]

/-- Scale-invariant Hedberg localization constant for radial disk cutoffs with gap parameter
`κ > 0` (`(1 + κ) * r ≤ R`), depending only on `q` and `κ`. -/
def hedbergBallConst (q κ : ℝ) : ℝ :=
  hedbergBallRatioConst q (1 / (1 + κ))

/-- Expanded formula for `PaperLib.Complex.hedbergBallConst` for `κ > 0`. -/
theorem hedbergBallConst_eq (q : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    hedbergBallConst q κ =
      smoothTransitionDerivBound ^ q *
        ((2 : ℝ) ^ (q - 1) *
          max 1 ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) q : ℝ) ^ q) *
          (1 + (4 * Real.pi * smoothTransitionDerivBound ^ 2 * (1 + 4 / κ)) ^ (q / 2))) := by
  dsimp [hedbergBallConst, hedbergBallRatioConst]
  have h1κ : 1 + κ ≠ 0 := by linarith
  have hfrac : (1 + 3 * (1 / (1 + κ))) / (1 - 1 / (1 + κ)) = 1 + 4 / κ := by
    field_simp [h1κ, hκ.ne']
    ring
  rw [hfrac]

/-- `PaperLib.Complex.hedbergBallConst q κ` is strictly positive for every `κ > 0`. -/
theorem hedbergBallConst_pos (q : ℝ) {κ : ℝ} (hκ : 0 < κ) : 0 < hedbergBallConst q κ :=
  hedbergBallRatioConst_pos q (by positivity) ((div_lt_one (by linarith)).mpr (by linarith))

/-- `PaperLib.Complex.hedbergBallConst q κ` is antitone in the gap parameter `κ > 0`
for `0 ≤ q`. -/
theorem hedbergBallConst_antitone_right {q : ℝ} (hq : 0 ≤ q) {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁)
    (hκ : κ₁ ≤ κ₂) : hedbergBallConst q κ₂ ≤ hedbergBallConst q κ₁ := by
  refine hedbergBallRatioConst_mono hq (div_nonneg zero_le_one (by linarith)) ?_
    ((div_lt_one (by linarith)).mpr (by linarith))
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- **Localized capacity competitor on a ball** (gap-parameter form): for `1 ≤ q < 2`, `0 ≤ r < R`,
`0 < κ` with `(1 + κ) * r ≤ R`, `E ⊆ closedBall a r`, and `δ > 0`, there exists a `[0, 1]`-valued
`E`-admissible competitor `P` supported inside `ball a R` whose `L^q` gradient energy is bounded by
`hedbergBallConst q κ * (qCapacity q E + δ)`, with `hedbergBallConst q κ` independent of `a`, `r`,
`R`, `E`, and `δ`. -/
theorem exists_localized_qCapacity_competitor_ball {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2)
    {a : ℂ} {r R κ : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hκ : 0 < κ) (hgap : (1 + κ) * r ≤ R)
    {E : Set ℂ} (hE : E ⊆ closedBall a r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : ℂ → ℝ, IsQCapacityAdmissible E P ∧ (∀ z : ℂ, 0 ≤ P z ∧ P z ≤ 1) ∧
      tsupport P ⊆ ball a R ∧
      ∫ z : ℂ, ‖fderiv ℝ P z‖ ^ q ∂volume ≤ hedbergBallConst q κ * (qCapacity q E + δ) := by
  have hR : 0 < R := hr.trans_lt hrR
  have hratio : r / R ≤ 1 / (1 + κ) := by
    rw [div_le_div_iff₀ hR (by linarith)]
    linarith
  have hlt1 : 1 / (1 + κ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hC : hedbergBallRatioConst q (r / R) ≤ hedbergBallConst q κ :=
    hedbergBallRatioConst_mono (zero_le_one.trans hq1) (div_nonneg hr hR.le) hratio hlt1
  obtain ⟨P, hP_adm, hP_01, hP_supp, hP_int⟩ :=
    exists_localized_qCapacity_competitor_ball_ratio hq1 hq2 hr hrR hE hδ
  refine ⟨P, hP_adm, hP_01, hP_supp, hP_int.trans ?_⟩
  exact mul_le_mul_of_nonneg_right hC (add_nonneg (qCapacity_nonneg q E) hδ.le)

/-! ### Smooth dyadic annulus cutoffs and annulus localization -/

private noncomputable def unitDyadicAnnulusLeft (w : ℂ) : ℝ :=
  Real.smoothTransition ((normSq w - (3 / 8 : ℝ) ^ 2) / ((1 / 2 : ℝ) ^ 2 - (3 / 8 : ℝ) ^ 2))

private noncomputable def unitDyadicAnnulusRight (w : ℂ) : ℝ :=
  Real.smoothTransition (((3 / 2 : ℝ) ^ 2 - normSq w) / ((3 / 2 : ℝ) ^ 2 - 1 ^ 2))

private noncomputable def unitDyadicAnnulusCutoff (w : ℂ) : ℝ :=
  unitDyadicAnnulusLeft w * unitDyadicAnnulusRight w

/-- Globally smooth dyadic annulus cutoff centered at `x₀` at scale `2 ^ (-m)`, equal to `1` on
`closedAnnulusAt x₀ (2 ^ (-(m + 1))) (2 ^ (-m))` and compactly supported inside
`openAnnulusAt x₀ (2 ^ (-(m + 2))) (2 ^ (-(m - 1)))`. -/
def dyadicAnnulusCutoff (x₀ : ℂ) (m : ℤ) (z : ℂ) : ℝ :=
  Real.smoothTransition ((normSq ((2 : ℝ) ^ m • (z - x₀)) - (3 / 8 : ℝ) ^ 2) /
      ((1 / 2 : ℝ) ^ 2 - (3 / 8 : ℝ) ^ 2)) *
    Real.smoothTransition (((3 / 2 : ℝ) ^ 2 - normSq ((2 : ℝ) ^ m • (z - x₀))) /
      ((3 / 2 : ℝ) ^ 2 - 1 ^ 2))

/-- Definitional formula for `PaperLib.Complex.dyadicAnnulusCutoff`. -/
theorem dyadicAnnulusCutoff_def (x₀ : ℂ) (m : ℤ) (z : ℂ) :
    dyadicAnnulusCutoff x₀ m z =
      Real.smoothTransition ((normSq ((2 : ℝ) ^ m • (z - x₀)) - (3 / 8 : ℝ) ^ 2) /
          ((1 / 2 : ℝ) ^ 2 - (3 / 8 : ℝ) ^ 2)) *
        Real.smoothTransition (((3 / 2 : ℝ) ^ 2 - normSq ((2 : ℝ) ^ m • (z - x₀))) /
          ((3 / 2 : ℝ) ^ 2 - 1 ^ 2)) := by
  rw [dyadicAnnulusCutoff]

private lemma dyadicAnnulusCutoff_eq_unit (x₀ : ℂ) (m : ℤ) (z : ℂ) :
    dyadicAnnulusCutoff x₀ m z = unitDyadicAnnulusCutoff ((2 : ℝ) ^ m • (z - x₀)) :=
  rfl

/-- Translation equivariance of `PaperLib.Complex.dyadicAnnulusCutoff`. -/
@[simp]
theorem dyadicAnnulusCutoff_add_right (x₀ c : ℂ) (m : ℤ) (z : ℂ) :
    dyadicAnnulusCutoff (x₀ + c) m (z + c) = dyadicAnnulusCutoff x₀ m z := by
  simp [dyadicAnnulusCutoff, add_sub_add_right_eq_sub]

/-- `PaperLib.Complex.dyadicAnnulusCutoff` is globally `C^∞` on `ℂ`. -/
theorem contDiff_dyadicAnnulusCutoff (x₀ : ℂ) (m : ℤ) :
    ContDiff ℝ ∞ (dyadicAnnulusCutoff x₀ m) := by
  have hnormSq : ContDiff ℝ ∞ normSq := by
    have hfun : normSq = fun w : ℂ ↦ ‖w‖ ^ 2 := funext normSq_eq_norm_sq
    rw [hfun]
    exact contDiff_norm_sq ℝ
  have hL : ContDiff ℝ ∞ unitDyadicAnnulusLeft :=
    Real.smoothTransition.contDiff.comp ((hnormSq.sub contDiff_const).div_const _)
  have hR : ContDiff ℝ ∞ unitDyadicAnnulusRight :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub hnormSq).div_const _)
  have haff : ContDiff ℝ ∞ (fun z : ℂ ↦ (2 : ℝ) ^ m • (z - x₀)) :=
    (contDiff_id.sub contDiff_const).const_smul ((2 : ℝ) ^ m)
  exact (hL.mul hR).comp haff

/-- `PaperLib.Complex.dyadicAnnulusCutoff` takes nonnegative values. -/
theorem dyadicAnnulusCutoff_nonneg (x₀ : ℂ) (m : ℤ) (z : ℂ) :
    0 ≤ dyadicAnnulusCutoff x₀ m z :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- `PaperLib.Complex.dyadicAnnulusCutoff` takes values at most `1`. -/
theorem dyadicAnnulusCutoff_le_one (x₀ : ℂ) (m : ℤ) (z : ℂ) :
    dyadicAnnulusCutoff x₀ m z ≤ 1 :=
  (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)

private lemma norm_smul_zpow_two (m : ℤ) (v : ℂ) :
    ‖(2 : ℝ) ^ m • v‖ = (2 : ℝ) ^ m * ‖v‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos two_pos m)]

/-- `PaperLib.Complex.dyadicAnnulusCutoff x₀ m` equals `1` on the closed dyadic annulus
`closedAnnulusAt x₀ (2 ^ (-(m + 1))) (2 ^ (-m))`. -/
theorem dyadicAnnulusCutoff_eq_one_of_mem_closedAnnulusAt (x₀ : ℂ) (m : ℤ) {z : ℂ}
    (hz : z ∈ closedAnnulusAt x₀ ((2 : ℝ) ^ (-(m + 1))) ((2 : ℝ) ^ (-m))) :
    dyadicAnnulusCutoff x₀ m z = 1 := by
  rw [mem_closedAnnulusAt] at hz
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := zpow_pos two_pos m
  have hw_lo : (1 / 2 : ℝ) ≤ ‖(2 : ℝ) ^ m • (z - x₀)‖ := by
    rw [norm_smul_zpow_two]
    calc (1 / 2 : ℝ) = (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m + 1)) := by
          rw [← zpow_add₀ two_ne_zero]; norm_num
      _ ≤ (2 : ℝ) ^ m * ‖z - x₀‖ := mul_le_mul_of_nonneg_left hz.1 h2m.le
  have hw_hi : ‖(2 : ℝ) ^ m • (z - x₀)‖ ≤ 1 := by
    rw [norm_smul_zpow_two]
    calc (2 : ℝ) ^ m * ‖z - x₀‖ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ (-m) :=
          mul_le_mul_of_nonneg_left hz.2 h2m.le
      _ = 1 := by rw [← zpow_add₀ two_ne_zero]; simp
  have hns_lo : (1 / 2 : ℝ) ^ 2 ≤ normSq ((2 : ℝ) ^ m • (z - x₀)) := by
    rw [normSq_eq_norm_sq]
    exact sq_le_sq' (by linarith [norm_nonneg ((2 : ℝ) ^ m • (z - x₀))]) hw_lo
  have hns_hi : normSq ((2 : ℝ) ^ m • (z - x₀)) ≤ 1 ^ 2 := by
    rw [normSq_eq_norm_sq]
    exact sq_le_sq' (by linarith [norm_nonneg ((2 : ℝ) ^ m • (z - x₀))]) hw_hi
  have h1 : unitDyadicAnnulusLeft ((2 : ℝ) ^ m • (z - x₀)) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).mpr (by linarith))
  have h2 : unitDyadicAnnulusRight ((2 : ℝ) ^ m • (z - x₀)) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).mpr (by linarith))
  rw [dyadicAnnulusCutoff_eq_unit, unitDyadicAnnulusCutoff, h1, h2, mul_one]

/-- The topological support of `PaperLib.Complex.dyadicAnnulusCutoff x₀ m` is contained in the
enlarged open dyadic annulus `openAnnulusAt x₀ (2 ^ (-(m + 2))) (2 ^ (-(m - 1)))`. -/
theorem tsupport_dyadicAnnulusCutoff_subset (x₀ : ℂ) (m : ℤ) :
    tsupport (dyadicAnnulusCutoff x₀ m) ⊆
      openAnnulusAt x₀ ((2 : ℝ) ^ (-(m + 2))) ((2 : ℝ) ^ (-(m - 1))) := by
  let K : Set ℂ := closedAnnulusAt 0 (3 / 8 : ℝ) (3 / 2 : ℝ)
  let Φ : ℂ → ℂ := fun z ↦ (2 : ℝ) ^ m • (z - x₀)
  have hK_closed : IsClosed K := (isCompact_closedAnnulusAt 0 (3 / 8) (3 / 2)).isClosed
  have hΦ_cont : Continuous Φ := by fun_prop
  have hsupp_pre : Function.support (dyadicAnnulusCutoff x₀ m) ⊆ Φ ⁻¹' K := by
    refine Function.support_subset_iff'.mpr fun z hz ↦ ?_
    rw [mem_preimage, mem_closedAnnulusAt, sub_zero, not_and_or, not_le, not_le] at hz
    rcases hz with hz | hz
    · have hle : normSq (Φ z) ≤ (3 / 8 : ℝ) ^ 2 := by
        rw [normSq_eq_norm_sq]
        exact sq_le_sq' (by linarith [norm_nonneg (Φ z)]) hz.le
      have h0 : unitDyadicAnnulusLeft (Φ z) = 0 :=
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
          (by norm_num))
      rw [dyadicAnnulusCutoff_eq_unit, unitDyadicAnnulusCutoff, h0, zero_mul]
    · have hge : (3 / 2 : ℝ) ^ 2 ≤ normSq (Φ z) := by
        rw [normSq_eq_norm_sq]
        exact sq_le_sq' (by linarith) hz.le
      have h0 : unitDyadicAnnulusRight (Φ z) = 0 :=
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
          (by norm_num))
      rw [dyadicAnnulusCutoff_eq_unit, unitDyadicAnnulusCutoff, h0, mul_zero]
  have hts : tsupport (dyadicAnnulusCutoff x₀ m) ⊆ Φ ⁻¹' K :=
    closure_minimal hsupp_pre (hK_closed.preimage hΦ_cont)
  refine hts.trans fun z hz ↦ ?_
  rw [mem_preimage, mem_closedAnnulusAt, sub_zero] at hz
  rw [mem_openAnnulusAt]
  have hw : ‖Φ z‖ = (2 : ℝ) ^ m * ‖z - x₀‖ := norm_smul_zpow_two m (z - x₀)
  refine ⟨?_, ?_⟩
  · have hlt : (2 : ℝ) ^ (-(m + 2)) < (2 : ℝ) ^ (-m : ℤ) * (3 / 8 : ℝ) := by
      have : (2 : ℝ) ^ (-(m + 2)) = (2 : ℝ) ^ (-m : ℤ) * (1 / 4 : ℝ) := by
        rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]
        congr 1; omega
      rw [this]
      exact mul_lt_mul_of_pos_left (by norm_num) (zpow_pos two_pos (-m))
    calc (2 : ℝ) ^ (-(m + 2)) < (2 : ℝ) ^ (-m : ℤ) * (3 / 8 : ℝ) := hlt
      _ ≤ (2 : ℝ) ^ (-m : ℤ) * ‖Φ z‖ := mul_le_mul_of_nonneg_left hz.1 (zpow_pos two_pos (-m)).le
      _ = ‖z - x₀‖ := by
          rw [hw, ← mul_assoc, ← zpow_add₀ two_ne_zero]; simp
  · have hlt : (2 : ℝ) ^ (-m : ℤ) * (3 / 2 : ℝ) < (2 : ℝ) ^ (-(m - 1)) := by
      have : (2 : ℝ) ^ (-(m - 1)) = (2 : ℝ) ^ (-m : ℤ) * (2 : ℝ) := by
        rw [show (2 : ℝ) ^ (-m : ℤ) * (2 : ℝ) = (2 : ℝ) ^ (-m : ℤ) * (2 : ℝ) ^ (1 : ℤ) by simp,
          ← zpow_add₀ two_ne_zero]
        congr 1; omega
      rw [this]
      exact mul_lt_mul_of_pos_left (by norm_num) (zpow_pos two_pos (-m))
    calc ‖z - x₀‖ = (2 : ℝ) ^ (-m : ℤ) * ‖Φ z‖ := by
          rw [hw, ← mul_assoc, ← zpow_add₀ two_ne_zero]; simp
      _ ≤ (2 : ℝ) ^ (-m : ℤ) * (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hz.2 (zpow_pos two_pos (-m)).le
      _ < (2 : ℝ) ^ (-(m - 1)) := hlt

/-- `PaperLib.Complex.dyadicAnnulusCutoff x₀ m` has compact support. -/
theorem hasCompactSupport_dyadicAnnulusCutoff (x₀ : ℂ) (m : ℤ) :
    HasCompactSupport (dyadicAnnulusCutoff x₀ m) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall x₀ ((2 : ℝ) ^ (-(m - 1)))) fun z hz ↦ ?_
  have hmem := (tsupport_dyadicAnnulusCutoff_subset x₀ m) (subset_tsupport _ hz)
  rw [mem_openAnnulusAt] at hmem
  simpa [mem_closedBall, dist_eq_norm] using hmem.2.le

private lemma hasCompactSupport_unitDyadicAnnulusCutoff :
    HasCompactSupport unitDyadicAnnulusCutoff := by
  have hfun : unitDyadicAnnulusCutoff = dyadicAnnulusCutoff 0 0 := funext fun w ↦ by
    simp [dyadicAnnulusCutoff_eq_unit]
  rw [hfun]
  exact hasCompactSupport_dyadicAnnulusCutoff 0 0

private lemma norm_fderiv_unitDyadicAnnulusLeft_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖fderiv ℝ unitDyadicAnnulusLeft w‖ ≤ 64 / 7 * smoothTransitionDerivBound := by
  have hns_has : HasFDerivAt normSq ((2 : ℝ) • innerSL ℝ w) w := by
    simpa only [sub_zero] using hasFDerivAt_normSq_sub 0 w
  let φ : ℂ → ℝ := fun y ↦ (normSq y - (3 / 8 : ℝ) ^ 2) / ((1 / 2 : ℝ) ^ 2 - (3 / 8 : ℝ) ^ 2)
  have hφ_has : HasFDerivAt φ
      (((1 / 2 : ℝ) ^ 2 - (3 / 8 : ℝ) ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ w)) w := by
    have h1 := (hns_has.sub_const ((3 / 8 : ℝ) ^ 2)).const_mul
      ((1 / 2 : ℝ) ^ 2 - (3 / 8 : ℝ) ^ 2)⁻¹
    have hfun : (fun y : ℂ ↦ ((1 / 2 : ℝ) ^ 2 - (3 / 8 : ℝ) ^ 2)⁻¹ *
        (normSq y - (3 / 8 : ℝ) ^ 2)) = φ :=
      funext fun y ↦ by simp [φ, div_eq_inv_mul]
    exact hfun ▸ h1
  have hfd : fderiv ℝ unitDyadicAnnulusLeft w =
      deriv Real.smoothTransition (φ w) •
        (((1 / 2 : ℝ) ^ 2 - (3 / 8 : ℝ) ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ w)) :=
    hφ_has.smoothTransition.fderiv
  rw [hfd, norm_smul, norm_smul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (by norm_num)),
    Real.norm_of_nonneg zero_le_two, innerSL_apply_norm,
    show ((1 / 2 : ℝ) ^ 2 - (3 / 8 : ℝ) ^ 2)⁻¹ = (64 / 7 : ℝ) by norm_num]
  have hM := norm_deriv_smoothTransition_le (φ w)
  have hmul1 : (64 / 7 : ℝ) * (2 * ‖w‖) ≤ (64 / 7 : ℝ) * (2 * (1 / 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw zero_le_two) (by norm_num)
  calc ‖deriv Real.smoothTransition (φ w)‖ * ((64 / 7 : ℝ) * (2 * ‖w‖))
      ≤ smoothTransitionDerivBound * ((64 / 7 : ℝ) * (2 * (1 / 2))) :=
        mul_le_mul hM hmul1 (by positivity) smoothTransitionDerivBound_pos.le
    _ = 64 / 7 * smoothTransitionDerivBound := by ring

private lemma norm_fderiv_unitDyadicAnnulusRight_le {w : ℂ} (hw : ‖w‖ ≤ 3 / 2) :
    ‖fderiv ℝ unitDyadicAnnulusRight w‖ ≤ 12 / 5 * smoothTransitionDerivBound := by
  have hns_has : HasFDerivAt normSq ((2 : ℝ) • innerSL ℝ w) w := by
    simpa only [sub_zero] using hasFDerivAt_normSq_sub 0 w
  let φ : ℂ → ℝ := fun y ↦ ((3 / 2 : ℝ) ^ 2 - normSq y) / ((3 / 2 : ℝ) ^ 2 - 1 ^ 2)
  have hφ_has : HasFDerivAt φ
      (((3 / 2 : ℝ) ^ 2 - 1 ^ 2)⁻¹ • (-((2 : ℝ) • innerSL ℝ w))) w := by
    have h1 := (hns_has.const_sub ((3 / 2 : ℝ) ^ 2)).const_mul
      ((3 / 2 : ℝ) ^ 2 - 1 ^ 2)⁻¹
    have hfun : (fun y : ℂ ↦ ((3 / 2 : ℝ) ^ 2 - 1 ^ 2)⁻¹ *
        ((3 / 2 : ℝ) ^ 2 - normSq y)) = φ :=
      funext fun y ↦ by simp [φ, div_eq_inv_mul]
    exact hfun ▸ h1
  have hfd : fderiv ℝ unitDyadicAnnulusRight w =
      deriv Real.smoothTransition (φ w) •
        (((3 / 2 : ℝ) ^ 2 - 1 ^ 2)⁻¹ • (-((2 : ℝ) • innerSL ℝ w))) :=
    hφ_has.smoothTransition.fderiv
  rw [hfd, norm_smul, norm_smul, norm_neg, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (by norm_num)),
    Real.norm_of_nonneg zero_le_two, innerSL_apply_norm,
    show ((3 / 2 : ℝ) ^ 2 - 1 ^ 2 : ℝ)⁻¹ = (4 / 5 : ℝ) by norm_num]
  have hM := norm_deriv_smoothTransition_le (φ w)
  have hmul1 : (4 / 5 : ℝ) * (2 * ‖w‖) ≤ (4 / 5 : ℝ) * (2 * (3 / 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw zero_le_two) (by norm_num)
  calc ‖deriv Real.smoothTransition (φ w)‖ * ((4 / 5 : ℝ) * (2 * ‖w‖))
      ≤ smoothTransitionDerivBound * ((4 / 5 : ℝ) * (2 * (3 / 2))) :=
        mul_le_mul hM hmul1 (by positivity) smoothTransitionDerivBound_pos.le
    _ = 12 / 5 * smoothTransitionDerivBound := by ring

private lemma integral_fderiv_unitDyadicAnnulusCutoff_sq_le :
    ∫ w : ℂ, ‖fderiv ℝ unitDyadicAnnulusCutoff w‖ ^ 2 ∂volume ≤
      572 / 35 * Real.pi * smoothTransitionDerivBound ^ 2 := by
  have hcdL : ContDiff ℝ 1 unitDyadicAnnulusLeft := by
    have hns : ContDiff ℝ 1 normSq := by
      have hfun : normSq = fun w : ℂ ↦ ‖w‖ ^ 2 := funext normSq_eq_norm_sq
      rw [hfun]; exact contDiff_norm_sq ℝ
    exact (Real.smoothTransition.contDiff (n := 1)).comp ((hns.sub contDiff_const).div_const _)
  have hcdR : ContDiff ℝ 1 unitDyadicAnnulusRight := by
    have hns : ContDiff ℝ 1 normSq := by
      have hfun : normSq = fun w : ℂ ↦ ‖w‖ ^ 2 := funext normSq_eq_norm_sq
      rw [hfun]; exact contDiff_norm_sq ℝ
    exact (Real.smoothTransition.contDiff (n := 1)).comp ((contDiff_const.sub hns).div_const _)
  have hcd : ContDiff ℝ 1 unitDyadicAnnulusCutoff := hcdL.mul hcdR
  have hsupp : HasCompactSupport unitDyadicAnnulusCutoff :=
    hasCompactSupport_unitDyadicAnnulusCutoff
  let s₁ : Set ℂ := closedBall 0 (1 / 2) \ ball 0 (3 / 8)
  let s₂ : Set ℂ := closedBall 0 (3 / 2) \ ball 0 1
  let K₁ : ℝ := (64 / 7 * smoothTransitionDerivBound) ^ 2
  let K₂ : ℝ := (12 / 5 * smoothTransitionDerivBound) ^ 2
  have hs₁_meas : MeasurableSet s₁ :=
    isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet
  have hs₂_meas : MeasurableSet s₂ :=
    isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet
  have hL_one : ∀ w : ℂ, 1 / 2 < ‖w‖ → unitDyadicAnnulusLeft w = 1 := fun w hw ↦ by
    have hns : (1 / 2 : ℝ) ^ 2 ≤ normSq w := by
      rw [normSq_eq_norm_sq]
      exact sq_le_sq' (by linarith [norm_nonneg w]) hw.le
    exact Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).mpr (by linarith))
  have hR_one : ∀ w : ℂ, ‖w‖ < 1 → unitDyadicAnnulusRight w = 1 := fun w hw ↦ by
    have hns : normSq w ≤ 1 ^ 2 := by
      rw [normSq_eq_norm_sq]
      exact sq_le_sq' (by linarith [norm_nonneg w]) hw.le
    exact Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).mpr (by linarith))
  have hL_zero : ∀ w : ℂ, ‖w‖ < 3 / 8 → unitDyadicAnnulusLeft w = 0 := fun w hw ↦ by
    have hns : normSq w ≤ (3 / 8 : ℝ) ^ 2 := by
      rw [normSq_eq_norm_sq]
      exact sq_le_sq' (by linarith [norm_nonneg w]) hw.le
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by norm_num))
  have hR_zero : ∀ w : ℂ, 3 / 2 < ‖w‖ → unitDyadicAnnulusRight w = 0 := fun w hw ↦ by
    have hns : (3 / 2 : ℝ) ^ 2 ≤ normSq w := by
      rw [normSq_eq_norm_sq]
      exact sq_le_sq' (by linarith) hw.le
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by norm_num))
  have hpt : ∀ w : ℂ, ‖fderiv ℝ unitDyadicAnnulusCutoff w‖ ^ 2 ≤
      s₁.indicator (fun _ ↦ K₁) w + s₂.indicator (fun _ ↦ K₂) w := fun w ↦ by
    by_cases hw1 : w ∈ s₁
    · have hw_ball1 : w ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball, dist_eq_norm, sub_zero]
        have hle : ‖w‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hw1.1
        linarith
      have hev : unitDyadicAnnulusCutoff =ᶠ[𝓝 w] unitDyadicAnnulusLeft := by
        filter_upwards [isOpen_ball.mem_nhds hw_ball1] with y hy
        change unitDyadicAnnulusLeft y * unitDyadicAnnulusRight y = unitDyadicAnnulusLeft y
        rw [hR_one y (by simpa [mem_ball, dist_eq_norm] using hy), mul_one]
      have hfd_eq : fderiv ℝ unitDyadicAnnulusCutoff w = fderiv ℝ unitDyadicAnnulusLeft w :=
        hev.fderiv_eq
      have hle : ‖fderiv ℝ unitDyadicAnnulusCutoff w‖ ^ 2 ≤ K₁ := by
        rw [hfd_eq]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_fderiv_unitDyadicAnnulusLeft_le
            (by simpa [mem_closedBall, dist_eq_norm] using hw1.1)) 2
      rw [Set.indicator_of_mem hw1]
      exact hle.trans (le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _))
    · by_cases hw2 : w ∈ s₂
      · have hw_out : w ∈ (closedBall (0 : ℂ) (1 / 2))ᶜ := by
          rw [mem_compl_iff, mem_closedBall, dist_eq_norm, sub_zero, not_le]
          have hge : 1 ≤ ‖w‖ := by simpa [mem_ball, dist_eq_norm] using hw2.2
          linarith
        have hev : unitDyadicAnnulusCutoff =ᶠ[𝓝 w] unitDyadicAnnulusRight := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw_out] with y hy
          change unitDyadicAnnulusLeft y * unitDyadicAnnulusRight y = unitDyadicAnnulusRight y
          rw [hL_one y (by simpa [mem_closedBall, dist_eq_norm] using hy), one_mul]
        have hfd_eq : fderiv ℝ unitDyadicAnnulusCutoff w = fderiv ℝ unitDyadicAnnulusRight w :=
          hev.fderiv_eq
        have hle : ‖fderiv ℝ unitDyadicAnnulusCutoff w‖ ^ 2 ≤ K₂ := by
          rw [hfd_eq]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (norm_fderiv_unitDyadicAnnulusRight_le
              (by simpa [mem_closedBall, dist_eq_norm] using hw2.1)) 2
        rw [Set.indicator_of_mem hw2]
        exact hle.trans (le_add_of_nonneg_left (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _))
      · have hfd0 : fderiv ℝ unitDyadicAnnulusCutoff w = 0 := by
          rcases lt_or_ge ‖w‖ (3 / 8) with hlt | hge1
          · have hmem : w ∈ ball (0 : ℂ) (3 / 8) := by
              simpa [mem_ball, dist_eq_norm, sub_zero] using hlt
            have hev : unitDyadicAnnulusCutoff =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
              filter_upwards [isOpen_ball.mem_nhds hmem] with y hy
              change unitDyadicAnnulusLeft y * unitDyadicAnnulusRight y = 0
              rw [hL_zero y (by simpa [mem_ball, dist_eq_norm] using hy), zero_mul]
            rw [hev.fderiv_eq, fderiv_const_apply]
          · rcases lt_or_ge (3 / 2) ‖w‖ with hgt | hle2
            · have hmem : w ∈ (closedBall (0 : ℂ) (3 / 2))ᶜ := by
                simpa [mem_compl_iff, mem_closedBall, dist_eq_norm, sub_zero] using hgt
              have hev : unitDyadicAnnulusCutoff =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
                filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hmem] with y hy
                change unitDyadicAnnulusLeft y * unitDyadicAnnulusRight y = 0
                rw [hR_zero y (by simpa [mem_closedBall, dist_eq_norm] using hy), mul_zero]
              rw [hev.fderiv_eq, fderiv_const_apply]
            · have hw_mid : w ∈ openAnnulusAt 0 (1 / 2) 1 := by
                rw [mem_openAnnulusAt, sub_zero]
                have hgt12 : (1 / 2 : ℝ) < ‖w‖ := by
                  by_contra! hle12
                  exact hw1 ⟨by simpa [mem_closedBall, dist_eq_norm] using hle12,
                    by simpa [mem_ball, dist_eq_norm] using hge1⟩
                have hlt1 : ‖w‖ < 1 := by
                  by_contra! hge1'
                  exact hw2 ⟨by simpa [mem_closedBall, dist_eq_norm] using hle2,
                    by simpa [mem_ball, dist_eq_norm] using hge1'⟩
                exact ⟨hgt12, hlt1⟩
              have hev : unitDyadicAnnulusCutoff =ᶠ[𝓝 w] fun _ ↦ (1 : ℝ) := by
                filter_upwards [(isOpen_openAnnulusAt 0 (1 / 2) 1).mem_nhds hw_mid] with y hy
                rw [mem_openAnnulusAt, sub_zero] at hy
                change unitDyadicAnnulusLeft y * unitDyadicAnnulusRight y = 1
                rw [hL_one y hy.1, hR_one y hy.2, mul_one]
              rw [hev.fderiv_eq, fderiv_const_apply]
        rw [hfd0, norm_zero, sq, mul_zero]
        exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
          (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
  have hint_lhs : Integrable (fun w : ℂ ↦ ‖fderiv ℝ unitDyadicAnnulusCutoff w‖ ^ 2) volume := by
    simpa only [Real.rpow_two] using integrable_norm_fderiv_rpow_local two_pos hcd hsupp
  have hs₁_vol : volume s₁ = ENNReal.ofReal (Real.pi * ((1 / 2 : ℝ) ^ 2 - (3 / 8 : ℝ) ^ 2)) :=
    volume_closedBall_sdiff_ball 0 (by norm_num) (by norm_num)
  have hs₂_vol : volume s₂ = ENNReal.ofReal (Real.pi * ((3 / 2 : ℝ) ^ 2 - 1 ^ 2)) :=
    volume_closedBall_sdiff_ball 0 zero_le_one (by norm_num)
  have hint_s₁ : Integrable (s₁.indicator fun _ ↦ K₁) volume := by
    rw [integrable_indicator_iff hs₁_meas]
    exact integrableOn_const (hs := by rw [hs₁_vol]; exact ENNReal.ofReal_lt_top.ne)
  have hint_s₂ : Integrable (s₂.indicator fun _ ↦ K₂) volume := by
    rw [integrable_indicator_iff hs₂_meas]
    exact integrableOn_const (hs := by rw [hs₂_vol]; exact ENNReal.ofReal_lt_top.ne)
  refine (integral_mono hint_lhs (hint_s₁.add hint_s₂) hpt).trans_eq ?_
  change ∫ w : ℂ, s₁.indicator (fun _ ↦ K₁) w + s₂.indicator (fun _ ↦ K₂) w ∂volume =
    572 / 35 * Real.pi * smoothTransitionDerivBound ^ 2
  rw [integral_add hint_s₁ hint_s₂, integral_indicator hs₁_meas, integral_indicator hs₂_meas,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, Measure.real_def,
    Measure.real_def, hs₁_vol, hs₂_vol, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  dsimp [K₁, K₂]
  ring

/-- Scale-invariant `L²` gradient energy bound for `PaperLib.Complex.dyadicAnnulusCutoff`:
`∫ z, ‖fderiv ℝ (dyadicAnnulusCutoff x₀ m) z‖ ^ 2 ≤ (572 / 35) * π * smoothTransitionDerivBound ^ 2`
independently of `x₀ : ℂ` and `m : ℤ`. -/
theorem integral_fderiv_dyadicAnnulusCutoff_sq_le (x₀ : ℂ) (m : ℤ) :
    ∫ z : ℂ, ‖fderiv ℝ (dyadicAnnulusCutoff x₀ m) z‖ ^ 2 ∂volume ≤
      572 / 35 * Real.pi * smoothTransitionDerivBound ^ 2 := by
  let a : ℝ := (2 : ℝ) ^ m
  have ha : 0 < a := zpow_pos two_pos m
  let g : ℂ → ℝ := fun y ↦ unitDyadicAnnulusCutoff (a • y)
  have hadd : (fun z : ℂ ↦ ‖fderiv ℝ (dyadicAnnulusCutoff x₀ m) z‖ ^ 2) =
      fun z : ℂ ↦ ‖fderiv ℝ g (z + (-x₀))‖ ^ 2 := funext fun z ↦ by
    have hfun : dyadicAnnulusCutoff x₀ m = fun w ↦ g (w + (-x₀)) := funext fun w ↦ by
      dsimp only [g]
      rw [dyadicAnnulusCutoff_eq_unit, sub_eq_add_neg]
    rw [hfun, fderiv_comp_add_right (-x₀)]
  have hscale : ∫ y : ℂ, ‖fderiv ℝ g y‖ ^ 2 ∂volume =
      ∫ w : ℂ, ‖fderiv ℝ unitDyadicAnnulusCutoff w‖ ^ 2 ∂volume := by
    have h1 : (fun y : ℂ ↦ ‖fderiv ℝ g y‖ ^ 2) =
        fun y : ℂ ↦ a ^ 2 * ‖fderiv ℝ unitDyadicAnnulusCutoff (a • y)‖ ^ 2 := funext fun y ↦ by
      dsimp only [g]
      rw [TauCeti.norm_fderiv_comp_smul a, abs_of_pos ha, mul_pow]
    rw [h1, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ)
        (fun w ↦ ‖fderiv ℝ unitDyadicAnnulusCutoff w‖ ^ 2) a (hR := ha.le),
      Complex.finrank_real_complex, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (pow_pos ha 2).ne', one_mul]
  rw [hadd, integral_add_right_eq_self (fun y ↦ ‖fderiv ℝ g y‖ ^ 2) (-x₀), hscale]
  exact integral_fderiv_unitDyadicAnnulusCutoff_sq_le

/-- Scale-invariant Hedberg localization constant for dyadic annulus cutoffs, depending only on `q`.
-/
def hedbergAnnulusConst (q : ℝ) : ℝ :=
  smoothTransitionDerivBound ^ q *
    ((2 : ℝ) ^ (q - 1) *
      max 1 ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) q : ℝ) ^ q) *
      (1 + (572 / 35 * Real.pi * smoothTransitionDerivBound ^ 2) ^ (q / 2)))

/-- Definitional formula for `PaperLib.Complex.hedbergAnnulusConst`. -/
theorem hedbergAnnulusConst_def (q : ℝ) :
    hedbergAnnulusConst q =
      smoothTransitionDerivBound ^ q *
        ((2 : ℝ) ^ (q - 1) *
          max 1 ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) q : ℝ) ^ q) *
          (1 + (572 / 35 * Real.pi * smoothTransitionDerivBound ^ 2) ^ (q / 2))) := by
  rw [hedbergAnnulusConst]

/-- `PaperLib.Complex.hedbergAnnulusConst q` is strictly positive for all `q : ℝ`. -/
theorem hedbergAnnulusConst_pos (q : ℝ) : 0 < hedbergAnnulusConst q := by
  have h1 : 0 < smoothTransitionDerivBound ^ q :=
    Real.rpow_pos_of_pos smoothTransitionDerivBound_pos q
  have h2 : 0 < (2 : ℝ) ^ (q - 1) := Real.rpow_pos_of_pos two_pos _
  have h3 : 0 < max 1 ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure ℂ) q : ℝ) ^ q) :=
    zero_lt_one.trans_le (le_max_left 1 _)
  have h4 : 0 < 1 + (572 / 35 * Real.pi * smoothTransitionDerivBound ^ 2) ^ (q / 2) :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (Real.rpow_nonneg (by positivity : 0 ≤ 572 / 35 * Real.pi *
        smoothTransitionDerivBound ^ 2) (q / 2))
  dsimp [hedbergAnnulusConst]
  exact mul_pos h1 (mul_pos (mul_pos h2 h3) h4)

/-- **Localized capacity competitor on a dyadic annulus**: for `1 ≤ q < 2`, any center `x₀ : ℂ`,
dyadic index `m : ℤ`, closed set `X ⊆ ℂ`, and `δ > 0`, there exists a `[0, 1]`-valued smooth
compactly supported function `P` supported in `openAnnulusAt x₀ (2 ^ (-(m + 2))) (2 ^ (-(m - 1)))`,
identically `1` on `closedAnnulusAt x₀ (2 ^ (-(m + 1))) (2 ^ (-m)) \ X`, and with `L^q` gradient
energy bounded by
`hedbergAnnulusConst q * (qCapacity q (openAnnulusAt x₀ (2 ^ (-(m + 1))) (2 ^ (-m)) \ X) + δ)`. -/
theorem exists_localized_qCapacity_competitor_dyadicAnnulus {q : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2)
    (x₀ : ℂ) (m : ℤ) {X : Set ℂ} (hX : IsClosed X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : ℂ → ℝ, ContDiff ℝ ∞ P ∧ HasCompactSupport P ∧ (∀ z : ℂ, 0 ≤ P z ∧ P z ≤ 1) ∧
      tsupport P ⊆ openAnnulusAt x₀ ((2 : ℝ) ^ (-(m + 2))) ((2 : ℝ) ^ (-(m - 1))) ∧
      (∀ z ∈ closedAnnulusAt x₀ ((2 : ℝ) ^ (-(m + 1))) ((2 : ℝ) ^ (-m)) \ X, P z = 1) ∧
      ∫ z : ℂ, ‖fderiv ℝ P z‖ ^ q ∂volume ≤
        hedbergAnnulusConst q *
          (qCapacity q (openAnnulusAt x₀ ((2 : ℝ) ^ (-(m + 1))) ((2 : ℝ) ^ (-m)) \ X) + δ) := by
  let O : Set ℂ := openAnnulusAt x₀ ((2 : ℝ) ^ (-(m + 1))) ((2 : ℝ) ^ (-m))
  have hO_bdd : Bornology.IsBounded (O \ X) :=
    (isBounded_ball (x := x₀) (r := (2 : ℝ) ^ (-m))).subset
      fun z hz ↦ mem_ball.mpr (by rw [dist_eq_norm]; exact (mem_openAnnulusAt.mp hz.1).2)
  have hrad_lt : (2 : ℝ) ^ (-(m + 1)) < (2 : ℝ) ^ (-m) :=
    zpow_lt_zpow_right₀ one_lt_two (by omega)
  have hcl_O : closure O = closedAnnulusAt x₀ ((2 : ℝ) ^ (-(m + 1))) ((2 : ℝ) ^ (-m)) :=
    closure_openAnnulusAt (zpow_pos two_pos _).le hrad_lt
  let B : ℝ := 572 / 35 * Real.pi * smoothTransitionDerivBound ^ 2
  obtain ⟨P, hP_adm, hP_01, hP_supp, hP_int⟩ := exists_hedberg_cutoff_competitor hq1 hq2 hO_bdd
    (F := closedAnnulusAt x₀ ((2 : ℝ) ^ (-(m + 1))) ((2 : ℝ) ^ (-m)) \ X)
    (fun _ hu ↦ hcl_O ▸ isQCapacityAdmissible_closure_sdiff hX hu)
    (contDiff_dyadicAnnulusCutoff x₀ m) (hasCompactSupport_dyadicAnnulusCutoff x₀ m)
    (fun z ↦ ⟨dyadicAnnulusCutoff_nonneg x₀ m z, dyadicAnnulusCutoff_le_one x₀ m z⟩)
    (fun z hz ↦ dyadicAnnulusCutoff_eq_one_of_mem_closedAnnulusAt x₀ m hz.1)
    (by positivity) (integral_fderiv_dyadicAnnulusCutoff_sq_le x₀ m) hδ
  obtain ⟨hP_cd, hP_supp_cpt, hP_one⟩ := (isQCapacityAdmissible_iff _ P).mp hP_adm
  refine ⟨P, hP_cd, hP_supp_cpt, hP_01, hP_supp.trans (tsupport_dyadicAnnulusCutoff_subset x₀ m),
    hP_one, hP_int.trans_eq ?_⟩
  dsimp [hedbergAnnulusConst, B]

/-! ### Wirtinger-to-gradient bound and concrete localization witness -/

/-- For any real-valued map `u : ℂ → ℝ`, the conjugate Wirtinger derivative evaluated at `1`
is bounded in norm by the real Fréchet derivative `‖fderiv ℝ u z‖`. -/
theorem norm_conjWirtingerDeriv_ofReal_le (u : ℂ → ℝ) (z : ℂ) :
    ‖TauCeti.conjWirtingerDeriv (fun w ↦ (u w : ℂ)) z 1‖ ≤ ‖fderiv ℝ u z‖ := by
  calc ‖TauCeti.conjWirtingerDeriv (fun w ↦ (u w : ℂ)) z 1‖
      ≤ ‖fderiv ℝ (fun w ↦ (u w : ℂ)) z‖ * ‖(1 : ℂ)‖ :=
        TauCeti.norm_conjWirtingerDeriv_apply_le _ _ _
    _ = ‖fderiv ℝ (fun w ↦ (u w : ℂ)) z‖ := by rw [norm_one, mul_one]
    _ ≤ ‖fderiv ℝ u z‖ := TauCeti.norm_fderiv_ofReal_comp_le u z

/- Concrete non-vacuity witness: the unit disk admits a `[0, 1]`-valued smooth competitor
supported in `ball 0 2` with `(3 / 2)`-gradient energy controlled by `hedbergBallConst (3 / 2) 1`.
-/
example :
    ∃ P : ℂ → ℝ, IsQCapacityAdmissible (ball (0 : ℂ) 1) P ∧ (∀ z : ℂ, 0 ≤ P z ∧ P z ≤ 1) ∧
      tsupport P ⊆ ball (0 : ℂ) 2 ∧
      ∫ z : ℂ, ‖fderiv ℝ P z‖ ^ (3 / 2 : ℝ) ∂volume ≤
        hedbergBallConst (3 / 2) 1 * (qCapacity (3 / 2) (ball (0 : ℂ) 1) + 1) :=
  exists_localized_qCapacity_competitor_ball (by norm_num) (by norm_num) zero_le_one one_lt_two
    one_pos (by norm_num) ball_subset_closedBall one_pos

end PaperLib.Complex
