module

public import PaperLib.Geometry.StrebelDessinModuli.StrebelPredicate.Mobius

import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Complex Conjugation and Three-Pole Uniqueness on `OnePoint ℂ` (under standard Lean axioms)

Complex conjugation on the Riemann sphere (`sphereConj`) and on quadratic differentials
(`QuadraticDifferential.conj`), preserving meromorphy and order, together with the explicit
three-pole Strebel differential (`threePoleCoeff`, `threePoleQuadDiff`) and (Lean with standard
axioms) three-pole
uniqueness (`eq_of_isStrebelRingPole_three_sphere`).

## Main declarations

* `TauCeti.RiemannSurface.sphereConj`, `TauCeti.RiemannSurface.QuadraticDifferential.conj`,
  `TauCeti.RiemannSurface.QuadraticDifferential.meromorphicAt_conj`,
  `TauCeti.RiemannSurface.QuadraticDifferential.order_conj`.
* `TauCeti.RiemannSurface.threePoleCoeff`, `TauCeti.RiemannSurface.threePoleQuadDiff`,
  `TauCeti.RiemannSurface.isStrebelRingPole_threePoleQuadDiff`,
  `TauCeti.RiemannSurface.eq_of_isStrebelRingPole_three_sphere_of_notMem`,
  `TauCeti.RiemannSurface.eq_of_isStrebelRingPole_three_sphere`.
-/

@[expose] public noncomputable section

open Filter Function OnePoint Set Topology
open scoped Manifold

namespace TauCeti.RiemannSurface

private theorem pi_ne_zero_C : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

/-! ### Complex Conjugation and standard Lean axioms Three-Pole Uniqueness -/

/-- Involutive anti-holomorphic homeomorphism `sphereConj : OnePoint ℂ ≃ₜ OnePoint ℂ` fixing `∞`
and conjugating every finite point `z ↦ starRingEnd ℂ z`. -/
def sphereConj : OnePoint ℂ ≃ₜ OnePoint ℂ := Complex.conjCLE.toHomeomorph.onePointCongr

/-- Complex conjugation fixes `∞` on `OnePoint ℂ`. -/
@[simp, grind =] theorem sphereConj_infty : sphereConj (∞ : OnePoint ℂ) = ∞ := rfl

/-- Complex conjugation acts on finite points `z : ℂ` by `starRingEnd ℂ`. -/
@[simp, grind =] theorem sphereConj_coe (z : ℂ) :
    sphereConj (z : OnePoint ℂ) = ((starRingEnd ℂ z : ℂ) : OnePoint ℂ) := rfl

/-- `sphereConj` is its own inverse homeomorphism. -/
@[simp, grind =] theorem sphereConj_symm : sphereConj.symm = sphereConj := by
  ext x; induction x using OnePoint.rec <;> rfl

/-- `sphereConj` is involutive on `OnePoint ℂ`. -/
@[simp, grind =] theorem sphereConj_sphereConj (x : OnePoint ℂ) :
    sphereConj (sphereConj x) = x := by induction x using OnePoint.rec <;> simp

/-- Complex-conjugate quadratic differential `q.conj` on `OnePoint ℂ`, satisfying
`(q.conj).coeff affineChart z = starRingEnd ℂ (q.coeff affineChart (starRingEnd ℂ z))`. -/
def QuadraticDifferential.conj (q : QuadraticDifferential (OnePoint ℂ)) :
    QuadraticDifferential (OnePoint ℂ) :=
  fun x ↦ OnePoint.rec
    (starRingEnd ℂ (q.coeff invChart 0) • OneForm.sq (mvfderiv 𝓘(ℂ) invChart) ∞)
    (fun z : ℂ ↦ starRingEnd ℂ (q.coeff affineChart (starRingEnd ℂ z)) •
      OneForm.sq (mvfderiv 𝓘(ℂ) affineChart) (z : OnePoint ℂ)) x

/-- Affine-chart coefficient formula for the complex-conjugate quadratic differential `q.conj`. -/
@[simp, grind =]
theorem QuadraticDifferential.coeff_conj_affineChart (q : QuadraticDifferential (OnePoint ℂ))
    (z : ℂ) :
    q.conj.coeff affineChart z = starRingEnd ℂ (q.coeff affineChart (starRingEnd ℂ z)) := by
  simpa using (q.conj.coeff_eq_iff affineChart_mem_maxAtlas (y := (z : OnePoint ℂ)) (by simp)).mpr
    rfl

/-- Inverted-chart coefficient formula for the complex-conjugate quadratic differential `q.conj`. -/
@[simp, grind =]
theorem QuadraticDifferential.coeff_conj_invChart (q : QuadraticDifferential (OnePoint ℂ))
    (w : ℂ) : q.conj.coeff invChart w = starRingEnd ℂ (q.coeff invChart (starRingEnd ℂ w)) := by
  by_cases hw : w = 0
  · subst hw
    simpa using (q.conj.coeff_eq_iff invChart_mem_maxAtlas (y := (∞ : OnePoint ℂ)) (by simp)).mpr
      rfl
  · have hcw : starRingEnd ℂ w ≠ 0 := by simpa using hw
    rw [coeff_invChart_of_affineChart _ hw, coeff_conj_affineChart,
      coeff_invChart_of_affineChart _ hcw]; simp [map_div₀, map_pow, map_inv₀]

/-- Complex conjugation on quadratic differentials over `OnePoint ℂ` is involutive. -/
@[simp, grind =]
theorem QuadraticDifferential.conj_conj (q : QuadraticDifferential (OnePoint ℂ)) :
    q.conj.conj = q := by
  funext x; induction x using OnePoint.rec with
  | infty =>
    have h := q.coeff_smul_mvfderiv_sq invChart_mem_maxAtlas (z := 0) (by simp)
    rw [OnePoint.invChart_symm_zero] at h
    change starRingEnd ℂ (q.conj.coeff invChart 0) • OneForm.sq (mvfderiv 𝓘(ℂ) invChart) ∞ = q ∞
    simpa [coeff_conj_invChart] using h
  | coe z =>
    have h := q.coeff_smul_mvfderiv_sq affineChart_mem_maxAtlas (z := z) (by simp)
    rw [OnePoint.affineChart_symm_apply] at h
    change starRingEnd ℂ (q.conj.coeff affineChart (starRingEnd ℂ z)) •
      OneForm.sq (mvfderiv 𝓘(ℂ) affineChart) (z : OnePoint ℂ) = q (z : OnePoint ℂ)
    simpa [coeff_conj_affineChart] using h

private theorem tendsto_conj_nhdsNE (w₀ : ℂ) :
    Tendsto (starRingEnd ℂ) (𝓝[≠] w₀) (𝓝[≠] (starRingEnd ℂ w₀)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hz ↦ by
      simpa [mem_compl_iff, mem_singleton_iff] using (starRingEnd ℂ).injective.ne hz)

private theorem analyticAt_conj_comp_conj {f : ℂ → ℂ} {w₀ : ℂ}
    (hf : AnalyticAt ℂ f (starRingEnd ℂ w₀)) :
    AnalyticAt ℂ (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) w₀ := by
  obtain ⟨U, hU, hUo, hwU⟩ := mem_nhds_iff.mp hf.eventually_analyticAt
  refine DifferentiableOn.analyticAt (s := (starRingEnd ℂ) ⁻¹' U) (fun w hw ↦ ?_)
    ((hUo.preimage Complex.continuous_conj).mem_nhds hwU)
  exact (hasDerivAt_iff_tendsto_slope.mpr ((Complex.continuous_conj.continuousAt.tendsto.comp
    ((hasDerivAt_iff_tendsto_slope.mp (hU hw).differentiableAt.hasDerivAt).comp
      (tendsto_conj_nhdsNE w))).congr fun _ ↦ by
        simp [slope_def_field, map_div₀, map_sub])).differentiableAt.differentiableWithinAt

private theorem meromorphicAt_conj_comp_conj {f : ℂ → ℂ} {w₀ : ℂ}
    (hf : _root_.MeromorphicAt f (starRingEnd ℂ w₀)) :
    _root_.MeromorphicAt (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) w₀ :=
  let ⟨n, hn⟩ := hf
  ⟨n, (analyticAt_conj_comp_conj hn).congr (Eventually.of_forall fun _ ↦ by
    simp [smul_eq_mul, map_mul, map_pow, map_sub])⟩

private theorem meromorphicOrderAt_conj_comp_conj (f : ℂ → ℂ) (w₀ : ℂ) :
    _root_.meromorphicOrderAt (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) w₀ =
      _root_.meromorphicOrderAt f (starRingEnd ℂ w₀) := by
  by_cases hf : _root_.MeromorphicAt f (starRingEnd ℂ w₀)
  · have hg := meromorphicAt_conj_comp_conj hf
    rcases eq_or_ne (_root_.meromorphicOrderAt f (starRingEnd ℂ w₀)) ⊤ with htop | hnt
    · rw [htop, _root_.meromorphicOrderAt_eq_top_iff]
      filter_upwards [(tendsto_conj_nhdsNE w₀).eventually
        (_root_.meromorphicOrderAt_eq_top_iff.mp htop)] with z hz; simp [hz]
    · lift _root_.meromorphicOrderAt f (starRingEnd ℂ w₀) to ℤ using hnt with k hk
      obtain ⟨h, h_an, h_ne, hev⟩ := (_root_.meromorphicOrderAt_eq_int_iff hf).mp hk.symm
      refine (_root_.meromorphicOrderAt_eq_int_iff hg).mpr
        ⟨fun z ↦ starRingEnd ℂ (h (starRingEnd ℂ z)), analyticAt_conj_comp_conj h_an,
          by simpa using h_ne, ?_⟩
      filter_upwards [(tendsto_conj_nhdsNE w₀).eventually hev] with z hz
      simpa [smul_eq_mul, map_mul, map_zpow₀, map_sub] using congrArg (starRingEnd ℂ) hz
  · have hg : ¬ _root_.MeromorphicAt (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) w₀ := fun h ↦
      hf ((meromorphicAt_conj_comp_conj (w₀ := starRingEnd ℂ w₀) (by simpa using h)).congr
        (Eventually.of_forall fun _ ↦ by simp))
    rw [_root_.meromorphicOrderAt_of_not_meromorphicAt hf,
      _root_.meromorphicOrderAt_of_not_meromorphicAt hg]

/-- Complex conjugation preserves meromorphy of quadratic differentials on `OnePoint ℂ`. -/
theorem QuadraticDifferential.meromorphicAt_conj {q : QuadraticDifferential (OnePoint ℂ)}
    {x : OnePoint ℂ} (hq : q.MeromorphicAt (sphereConj x)) : q.conj.MeromorphicAt x := by
  induction x using OnePoint.rec with
  | infty =>
    rw [meromorphicAt_def, OnePoint.chartAt_infty, OnePoint.invChart_infty,
      show q.conj.coeff invChart = fun w ↦ starRingEnd ℂ (q.coeff invChart (starRingEnd ℂ w)) from
        funext q.coeff_conj_invChart]
    exact meromorphicAt_conj_comp_conj (by simpa [meromorphicAt_def] using hq)
  | coe z =>
    rw [meromorphicAt_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe,
      show q.conj.coeff affineChart =
        fun w ↦ starRingEnd ℂ (q.coeff affineChart (starRingEnd ℂ w)) from
        funext q.coeff_conj_affineChart]
    exact meromorphicAt_conj_comp_conj (by simpa [meromorphicAt_def] using hq)

/-- Complex conjugation preserves meromorphic order at conjugated points of `OnePoint ℂ`. -/
@[simp, grind =]
theorem QuadraticDifferential.order_conj (q : QuadraticDifferential (OnePoint ℂ))
    (x : OnePoint ℂ) : q.conj.order x = q.order (sphereConj x) := by
  induction x using OnePoint.rec with
  | infty =>
    rw [order_def, order_def, sphereConj_infty, OnePoint.chartAt_infty, OnePoint.invChart_infty,
      show q.conj.coeff invChart = fun w ↦ starRingEnd ℂ (q.coeff invChart (starRingEnd ℂ w)) from
        funext q.coeff_conj_invChart]
    simpa using meromorphicOrderAt_conj_comp_conj (q.coeff invChart) 0
  | coe z =>
    rw [order_def, order_def, sphereConj_coe, OnePoint.chartAt_coe, OnePoint.affineChart_coe,
      OnePoint.chartAt_coe, OnePoint.affineChart_coe,
      show q.conj.coeff affineChart =
        fun w ↦ starRingEnd ℂ (q.coeff affineChart (starRingEnd ℂ w)) from
        funext q.coeff_conj_affineChart]
    exact meromorphicOrderAt_conj_comp_conj (q.coeff affineChart) z

/-- Rational coefficient function of `threePoleQuadDiff L₀ L₁ L₂` on `OnePoint ℂ`. -/
def threePoleCoeff (L₀ L₁ L₂ : ℝ) : OnePoint ℂ → ℂ :=
  fun x ↦ OnePoint.rec 0 (fun z : ℂ ↦ -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
    ((L₀ : ℂ) ^ 2 * (z - 1) ^ 2 + (L₁ : ℂ) ^ 2 * z ^ 2 +
      ((L₂ : ℂ) ^ 2 - (L₀ : ℂ) ^ 2 - (L₁ : ℂ) ^ 2) * z * (z - 1)) / (z ^ 2 * (z - 1) ^ 2)) x

/-- The explicit three-pole quadratic differential on `OnePoint ℂ` with double poles at `0, 1, ∞`
and quadratic residues `-(L₀ / (2 π))²`, `-(L₁ / (2 π))²`, `-(L₂ / (2 π))²`. -/
def threePoleQuadDiff (L₀ L₁ L₂ : ℝ) : QuadraticDifferential (OnePoint ℂ) :=
  threePoleCoeff L₀ L₁ L₂ • sphereCoordinateDifferential.sq

/-- Affine-chart rational coefficient formula for `threePoleQuadDiff L₀ L₁ L₂`. -/
@[simp, grind =]
theorem coeff_threePoleQuadDiff_affineChart (L₀ L₁ L₂ : ℝ) (z : ℂ) :
    (threePoleQuadDiff L₀ L₁ L₂).coeff affineChart z = -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
      ((L₀ : ℂ) ^ 2 * (z - 1) ^ 2 + (L₁ : ℂ) ^ 2 * z ^ 2 +
        ((L₂ : ℂ) ^ 2 - (L₀ : ℂ) ^ 2 - (L₁ : ℂ) ^ 2) * z * (z - 1)) / (z ^ 2 * (z - 1) ^ 2) := by
  rw [threePoleQuadDiff, QuadraticDifferential.coeff_smul, QuadraticDifferential.coeff_sq,
    coeff_sphereCoordinateDifferential_affineChart]
  simp only [Pi.mul_apply, comp_apply, OnePoint.affineChart_symm_apply, Pi.pow_apply, one_pow,
    mul_one]; rfl

/-- `threePoleQuadDiff L₀ L₁ L₂` takes the canonical zero value at its poles `0, 1, ∞`. -/
theorem threePoleQuadDiff_apply_eq_zero (L₀ L₁ L₂ : ℝ) {x : OnePoint ℂ}
    (hx : x ∈ ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ))) :
    threePoleQuadDiff L₀ L₁ L₂ x = 0 := by
  have hc : threePoleCoeff L₀ L₁ L₂ x = 0 := by
    rcases hx with rfl | rfl | rfl
    · change -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
        ((L₀ : ℂ) ^ 2 * ((0 : ℂ) - 1) ^ 2 + (L₁ : ℂ) ^ 2 * (0 : ℂ) ^ 2 +
          ((L₂ : ℂ) ^ 2 - (L₀ : ℂ) ^ 2 - (L₁ : ℂ) ^ 2) * 0 * (0 - 1)) /
          ((0 : ℂ) ^ 2 * ((0 : ℂ) - 1) ^ 2) = 0
      simp
    · change -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
        ((L₀ : ℂ) ^ 2 * ((1 : ℂ) - 1) ^ 2 + (L₁ : ℂ) ^ 2 * (1 : ℂ) ^ 2 +
          ((L₂ : ℂ) ^ 2 - (L₀ : ℂ) ^ 2 - (L₁ : ℂ) ^ 2) * 1 * (1 - 1)) /
          ((1 : ℂ) ^ 2 * ((1 : ℂ) - 1) ^ 2) = 0
      simp
    · rfl
  change threePoleCoeff L₀ L₁ L₂ x • sphereCoordinateDifferential.sq x = 0
  rw [hc, zero_smul]

private theorem coeff_threePoleQuadDiff_invChart {L₀ L₁ L₂ : ℝ} {w : ℂ} (hw : w ≠ 0) (hw1 : w ≠ 1) :
    (threePoleQuadDiff L₀ L₁ L₂).coeff invChart w = -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
      ((L₀ : ℂ) ^ 2 / w ^ 2 + (L₁ : ℂ) ^ 2 / (w ^ 2 * (1 - w) ^ 2) +
        ((L₂ : ℂ) ^ 2 - (L₀ : ℂ) ^ 2 - (L₁ : ℂ) ^ 2) / (w ^ 2 * (1 - w))) := by
  rw [coeff_invChart_of_affineChart _ hw, coeff_threePoleQuadDiff_affineChart]
  have hinv1 : w⁻¹ - 1 ≠ 0 := fun h ↦ hw1 (inv_eq_one.mp (sub_eq_zero.mp h))
  field_simp [hw, sub_ne_zero.mpr (Ne.symm hw1), hinv1, pi_ne_zero_C]

/-- `threePoleQuadDiff L₀ L₁ L₂` is meromorphic at every point of `OnePoint ℂ`. -/
theorem meromorphicAt_threePoleQuadDiff (L₀ L₁ L₂ : ℝ) (x : OnePoint ℂ) :
    (threePoleQuadDiff L₀ L₁ L₂).MeromorphicAt x := by
  induction x using OnePoint.rec with
  | infty =>
    rw [QuadraticDifferential.meromorphicAt_def, OnePoint.chartAt_infty, OnePoint.invChart_infty]
    refine _root_.MeromorphicAt.congr (f := fun w : ℂ ↦ -(1 / (4 * (Real.pi : ℂ) ^ 2)) *
        ((L₀ : ℂ) ^ 2 / w ^ 2 + (L₁ : ℂ) ^ 2 / (w ^ 2 * (1 - w) ^ 2) +
          ((L₂ : ℂ) ^ 2 - (L₀ : ℂ) ^ 2 - (L₁ : ℂ) ^ 2) / (w ^ 2 * (1 - w))))
      (by fun_prop) ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (0 : ℂ) ≠ 1)),
      self_mem_nhdsWithin] with w hw1 hw0
    exact (coeff_threePoleQuadDiff_invChart hw0 hw1).symm
  | coe z =>
    rw [QuadraticDifferential.meromorphicAt_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe,
      show (threePoleQuadDiff L₀ L₁ L₂).coeff affineChart = fun w : ℂ ↦
        -(1 / (4 * (Real.pi : ℂ) ^ 2)) * ((L₀ : ℂ) ^ 2 * (w - 1) ^ 2 + (L₁ : ℂ) ^ 2 * w ^ 2 +
          ((L₂ : ℂ) ^ 2 - (L₀ : ℂ) ^ 2 - (L₁ : ℂ) ^ 2) * w * (w - 1)) /
          (w ^ 2 * (w - 1) ^ 2) from
        funext (coeff_threePoleQuadDiff_affineChart L₀ L₁ L₂)]
    fun_prop

/-- `threePoleQuadDiff L₀ L₁ L₂` is holomorphic away from `{0, 1, ∞}`. -/
theorem holomorphicAt_threePoleQuadDiff_of_notMem (L₀ L₁ L₂ : ℝ) {x : OnePoint ℂ}
    (hx : x ∉ ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ))) :
    (threePoleQuadDiff L₀ L₁ L₂).HolomorphicAt x := by
  induction x using OnePoint.rec with
  | infty => exact (hx (by simp)).elim
  | coe z =>
    have hz0 : z ≠ 0 := fun h ↦ hx (by simp [h])
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (by simp [h])
    rw [QuadraticDifferential.holomorphicAt_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe,
      show (threePoleQuadDiff L₀ L₁ L₂).coeff affineChart = fun w : ℂ ↦
        -(1 / (4 * (Real.pi : ℂ) ^ 2)) * ((L₀ : ℂ) ^ 2 * (w - 1) ^ 2 + (L₁ : ℂ) ^ 2 * w ^ 2 +
          ((L₂ : ℂ) ^ 2 - (L₀ : ℂ) ^ 2 - (L₁ : ℂ) ^ 2) * w * (w - 1)) /
          (w ^ 2 * (w - 1) ^ 2) from
        funext (coeff_threePoleQuadDiff_affineChart L₀ L₁ L₂)]
    fun_prop (disch := simp [hz0, hz1'])

/-- For `L₀, L₁, L₂ > 0`, `threePoleQuadDiff L₀ L₁ L₂` has Jenkins--Strebel ring poles of
circumferences `L₀`, `L₁`, `L₂` at `0`, `1`, and `∞`. -/
theorem isStrebelRingPole_threePoleQuadDiff {L₀ L₁ L₂ : ℝ}
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    (threePoleQuadDiff L₀ L₁ L₂).IsStrebelRingPole ((0 : ℂ) : OnePoint ℂ) L₀ ∧
    (threePoleQuadDiff L₀ L₁ L₂).IsStrebelRingPole ((1 : ℂ) : OnePoint ℂ) L₁ ∧
    (threePoleQuadDiff L₀ L₁ L₂).IsStrebelRingPole (∞ : OnePoint ℂ) L₂ := by
  refine ⟨?_, ?_, ?_⟩
  · refine isStrebelRingPole_of_coeff_eventuallyEq hL₀ (meromorphicAt_threePoleQuadDiff L₀ L₁ L₂ _)
      (g := fun z ↦ -(1 / (4 * (Real.pi : ℂ) ^ 2)) * ((L₀ : ℂ) ^ 2 +
        (L₁ : ℂ) ^ 2 * z ^ 2 / (z - 1) ^ 2 + ((L₂ : ℂ) ^ 2 - (L₀ : ℂ) ^ 2 - (L₁ : ℂ) ^ 2) *
        z / (z - 1)))
      (by rw [OnePoint.chartAt_coe, OnePoint.affineChart_coe]; fun_prop (disch := norm_num))
      (by simp only [OnePoint.chartAt_coe, OnePoint.affineChart_coe]; ring) ?_
    rw [OnePoint.chartAt_coe, OnePoint.affineChart_coe]
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (0 : ℂ) ≠ 1)),
      self_mem_nhdsWithin] with z hz1 hz0
    rw [coeff_threePoleQuadDiff_affineChart]
    simp only [sub_zero, zpow_neg, zpow_ofNat, smul_eq_mul]
    have hz0' : z ≠ 0 := hz0; field_simp [hz0', sub_ne_zero.mpr hz1, pi_ne_zero_C]
  · refine isStrebelRingPole_of_coeff_eventuallyEq hL₁ (meromorphicAt_threePoleQuadDiff L₀ L₁ L₂ _)
      (g := fun z ↦ -(1 / (4 * (Real.pi : ℂ) ^ 2)) * ((L₀ : ℂ) ^ 2 * (z - 1) ^ 2 / z ^ 2 +
        (L₁ : ℂ) ^ 2 + ((L₂ : ℂ) ^ 2 - (L₀ : ℂ) ^ 2 - (L₁ : ℂ) ^ 2) * (z - 1) / z))
      (by rw [OnePoint.chartAt_coe, OnePoint.affineChart_coe]; fun_prop (disch := norm_num))
      (by simp only [OnePoint.chartAt_coe, OnePoint.affineChart_coe]; ring) ?_
    rw [OnePoint.chartAt_coe, OnePoint.affineChart_coe]
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (1 : ℂ) ≠ 0)),
      self_mem_nhdsWithin] with z hz0 hz1
    rw [coeff_threePoleQuadDiff_affineChart]; simp only [zpow_neg, zpow_ofNat, smul_eq_mul]
    have hz1' : z ≠ 1 := hz1; field_simp [hz0, sub_ne_zero.mpr hz1', pi_ne_zero_C]
  · refine isStrebelRingPole_of_coeff_eventuallyEq hL₂ (meromorphicAt_threePoleQuadDiff L₀ L₁ L₂ _)
      (g := fun w ↦ -(1 / (4 * (Real.pi : ℂ) ^ 2)) * ((L₀ : ℂ) ^ 2 +
        (L₁ : ℂ) ^ 2 / (1 - w) ^ 2 + ((L₂ : ℂ) ^ 2 - (L₀ : ℂ) ^ 2 - (L₁ : ℂ) ^ 2) / (1 - w)))
      (by rw [OnePoint.chartAt_infty, OnePoint.invChart_infty]; fun_prop (disch := norm_num))
      (by simp only [OnePoint.chartAt_infty, OnePoint.invChart_infty]; ring) ?_
    rw [OnePoint.chartAt_infty, OnePoint.invChart_infty]
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (0 : ℂ) ≠ 1)),
      self_mem_nhdsWithin] with w hw1 hw0
    rw [coeff_threePoleQuadDiff_invChart hw0 hw1]
    simp only [sub_zero, zpow_neg, zpow_ofNat, smul_eq_mul]
    have hw0' : w ≠ 0 := hw0; field_simp [hw0', sub_ne_zero.mpr (Ne.symm hw1), pi_ne_zero_C]

/-- **Under standard Lean axioms, three-pole uniqueness away from poles**: two
everywhere-meromorphic quadratic
differentials on `OnePoint ℂ` holomorphic outside `{p₁, p₂, p₃}` with identical Jenkins--Strebel
ring poles at `p₁, p₂, p₃` agree at every point outside `{p₁, p₂, p₃}`. -/
theorem eq_of_isStrebelRingPole_three_sphere_of_notMem
    {q₁ q₂ : QuadraticDifferential (OnePoint ℂ)} {p₁ p₂ p₃ : OnePoint ℂ} {L₁ L₂ L₃ : ℝ}
    (hm₁ : ∀ x, q₁.MeromorphicAt x) (hm₂ : ∀ x, q₂.MeromorphicAt x)
    (hh₁ : ∀ x, x ∉ ({p₁, p₂, p₃} : Set (OnePoint ℂ)) → q₁.HolomorphicAt x)
    (hh₂ : ∀ x, x ∉ ({p₁, p₂, p₃} : Set (OnePoint ℂ)) → q₂.HolomorphicAt x)
    (hp₁ : q₁.IsStrebelRingPole p₁ L₁ ∧ q₂.IsStrebelRingPole p₁ L₁)
    (hp₂ : q₁.IsStrebelRingPole p₂ L₂ ∧ q₂.IsStrebelRingPole p₂ L₂)
    (hp₃ : q₁.IsStrebelRingPole p₃ L₃ ∧ q₂.IsStrebelRingPole p₃ L₃)
    {x : OnePoint ℂ} (hx : x ∉ ({p₁, p₂, p₃} : Set (OnePoint ℂ))) : q₁ x = q₂ x := by
  classical
  let S : Finset (OnePoint ℂ) := {p₁, p₂, p₃}
  have hS : S.card ≤ 3 := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_insert_le _ _).trans (by simp)) 1)
  have hpt : ∀ {p L}, q₁.IsStrebelRingPole p L ∧ q₂.IsStrebelRingPole p L →
      ((-1 : ℤ) : WithTop ℤ) ≤ (q₁ - q₂).order p := fun h ↦
    neg_one_le_order_sub_of_quadResidue_eq (hm₁ _) (hm₂ _) (by rw [h.1.2.2.1]; exact le_rfl)
      (by rw [h.2.2.2.1]; exact le_rfl) (h.1.2.2.2.trans h.2.2.2.2.symm)
  exact sub_eq_zero.mp <| apply_eq_zero_of_holomorphicAt_of_order_eq_top' (q := q₁ - q₂)
    ((hh₁ x hx).sub (hh₂ x hx)) <| order_eq_top_of_divisor_lower_bound (S := S) (c := fun _ ↦ -1)
      (fun y ↦ (hm₁ y).sub (hm₂ y))
      (fun y hy ↦ ((hh₁ y (by simpa [S] using hy)).sub
        (hh₂ y (by simpa [S] using hy))).order_nonneg)
      (fun p hp ↦ by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> [exact hpt hp₁; exact hpt hp₂; exact hpt hp₃])
      (by simp only [Finset.sum_const, nsmul_eq_mul, mul_neg_one]; omega) x

/-- **Under standard Lean axioms, three-pole uniqueness on `OnePoint ℂ`**: two
everywhere-meromorphic quadratic
differentials on `OnePoint ℂ` holomorphic outside `{p₁, p₂, p₃}` with identical Jenkins--Strebel
ring poles at `p₁, p₂, p₃` and equal values at `p₁, p₂, p₃` are equal. -/
theorem eq_of_isStrebelRingPole_three_sphere
    {q₁ q₂ : QuadraticDifferential (OnePoint ℂ)} {p₁ p₂ p₃ : OnePoint ℂ} {L₁ L₂ L₃ : ℝ}
    (hm₁ : ∀ x, q₁.MeromorphicAt x) (hm₂ : ∀ x, q₂.MeromorphicAt x)
    (hh₁ : ∀ x, x ∉ ({p₁, p₂, p₃} : Set (OnePoint ℂ)) → q₁.HolomorphicAt x)
    (hh₂ : ∀ x, x ∉ ({p₁, p₂, p₃} : Set (OnePoint ℂ)) → q₂.HolomorphicAt x)
    (hp₁ : q₁.IsStrebelRingPole p₁ L₁ ∧ q₂.IsStrebelRingPole p₁ L₁)
    (hp₂ : q₁.IsStrebelRingPole p₂ L₂ ∧ q₂.IsStrebelRingPole p₂ L₂)
    (hp₃ : q₁.IsStrebelRingPole p₃ L₃ ∧ q₂.IsStrebelRingPole p₃ L₃)
    (hpoles : ∀ p ∈ ({p₁, p₂, p₃} : Set (OnePoint ℂ)), q₁ p = q₂ p) : q₁ = q₂ := by
  classical
  funext x
  exact if hx : x ∈ ({p₁, p₂, p₃} : Set (OnePoint ℂ)) then hpoles x hx
    else eq_of_isStrebelRingPole_three_sphere_of_notMem hm₁ hm₂ hh₁ hh₂ hp₁ hp₂ hp₃ hx

end TauCeti.RiemannSurface
