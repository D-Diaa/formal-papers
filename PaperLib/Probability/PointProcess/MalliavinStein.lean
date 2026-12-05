module

public import PaperLib.Probability.PointProcess.DifferenceCalculus
public import PaperLib.Probability.SteinMethod.NormalEquation.LipschitzRemainder
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import TauCeti.Probability.PointProcess.Poisson.Construction
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Covariance
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Malliavin–Stein Calculus on Poisson Configuration Space

Canonical Malliavin–Stein operator calculus on the law `Λ.poissonLaw` of a Poisson random measure
with sigma-finite intensity `Λ : Measure X`: the first-order Poisson Sobolev space
`ProbabilityTheory.InPoissonSobolev`, `L²`-closedness of `MeasureTheory.addOneDiff`, the centered
Fréchet–Riesz pseudo-inverse Ornstein–Uhlenbeck operator `ProbabilityTheory.poissonPseudoInvOU`,
the Malliavin–Stein weight `ProbabilityTheory.poissonSteinWeight`, the Skorokhod divergence
`ProbabilityTheory.poissonSkorokhodDiv`, and the Lachièze-Rey–Peccati–Yang Kolmogorov-distance
Stein decomposition and uniform Berry–Esseen bound under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.InPoissonSobolev` (`_def`, `_iff`),
  `ProbabilityTheory.variance_le_integral_addOneDiff_sq_poissonLaw`,
  `ProbabilityTheory.inPoissonSobolev_of_tendsto_Lp`: first-order Poisson Sobolev space, Poincaré
  inequality, Lipschitz stability, and `L²`-graph closedness.
* `ProbabilityTheory.HasPoissonPseudoInvOU` (`_def`, `_iff`),
  `ProbabilityTheory.poissonPseudoInvOU` (`_def`), `ProbabilityTheory.poissonSteinWeight` (`_def`,
  `_apply`): centered pseudo-inverse Ornstein–Uhlenbeck operator and Malliavin–Stein weight.
* `ProbabilityTheory.HasPoissonSkorokhodDiv` (`_def`, `_iff`),
  `ProbabilityTheory.InPoissonDivDomain` (`_def`, `_iff`),
  `ProbabilityTheory.poissonSkorokhodDiv` (`_def`): adjoint Skorokhod divergence on `Λ × P_Λ`.
* `ProbabilityTheory.abs_measureReal_le_sub_cdf_le_poisson_stein_decomp`,
  `ProbabilityTheory.abs_measureReal_le_sub_cdf_le_poisson_uniform`,
  `ProbabilityTheory.exists_poisson_malliavin_stein_witness_real`: exact indicator Stein
  decomposition, uniform Berry–Esseen bound, and unit-rate `[0, 1]` witness.
-/

public section
noncomputable section

open Filter MeasureTheory Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. First-Order Poisson Sobolev Space, Lipschitz Composition, and Closedness -/

section Sobolev
variable {X : Type*} [MeasurableSpace X]

/-- First-order Poisson Sobolev predicate `F ∈ D^{1,2}(Λ.poissonLaw)`. -/
def InPoissonSobolev (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) : Prop :=
  Measurable F ∧ MemLp F 2 Λ.poissonLaw ∧
    MemLp (fun p : X × Measure X ↦ addOneDiff F p.1 p.2) 2 (Λ.prod Λ.poissonLaw)

/-- Definitional expansion of `ProbabilityTheory.InPoissonSobolev`. -/
lemma inPoissonSobolev_def (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) :
    InPoissonSobolev Λ F = (Measurable F ∧ MemLp F 2 Λ.poissonLaw ∧
      MemLp (fun p : X × Measure X ↦ addOneDiff F p.1 p.2) 2 (Λ.prod Λ.poissonLaw)) := by rfl

/-- Logical characterization of `ProbabilityTheory.InPoissonSobolev`. -/
@[grind =]
theorem inPoissonSobolev_iff {Λ : Measure X} [SigmaFinite Λ] {F : Measure X → ℝ} :
    InPoissonSobolev Λ F ↔ Measurable F ∧ MemLp F 2 Λ.poissonLaw ∧
      MemLp (fun p : X × Measure X ↦ addOneDiff F p.1 p.2) 2 (Λ.prod Λ.poissonLaw) := by rfl

namespace InPoissonSobolev
variable {Λ : Measure X} [SigmaFinite Λ] {F G : Measure X → ℝ}
/-- Measurability of `F ∈ InPoissonSobolev Λ`. -/
theorem measurable (hF : InPoissonSobolev Λ F) : Measurable F := hF.1

/-- `L²(Λ.poissonLaw)` membership of `F ∈ InPoissonSobolev Λ`. -/
theorem memLp (hF : InPoissonSobolev Λ F) : MemLp F 2 Λ.poissonLaw := hF.2.1

/-- `L²(Λ.prod Λ.poissonLaw)` membership of `addOneDiff F`. -/
theorem memLp_addOneDiff (hF : InPoissonSobolev Λ F) :
    MemLp (fun p : X × Measure X ↦ addOneDiff F p.1 p.2) 2 (Λ.prod Λ.poissonLaw) := hF.2.2

/-- `L¹(Λ.poissonLaw)` integrability of `F ∈ InPoissonSobolev Λ`. -/
theorem integrable (hF : InPoissonSobolev Λ F) : Integrable F Λ.poissonLaw :=
  hF.memLp.integrable one_le_two

/-- Product integrability of `(addOneDiff F)²`. -/
theorem integrable_addOneDiff_sq (hF : InPoissonSobolev Λ F) :
    Integrable (fun p : X × Measure X ↦ addOneDiff F p.1 p.2 ^ 2) (Λ.prod Λ.poissonLaw) :=
  hF.memLp_addOneDiff.integrable_sq

/-- Zero belongs to `InPoissonSobolev`. -/
theorem zero : InPoissonSobolev Λ 0 := ⟨measurable_const, MemLp.zero, by simp⟩

/-- Every constant functional belongs to `InPoissonSobolev`. -/
theorem const (c : ℝ) : InPoissonSobolev Λ (fun _ ↦ c) :=
  ⟨measurable_const, memLp_const c, by simp⟩

/-- Closure of `InPoissonSobolev` under addition. -/
theorem add (hF : InPoissonSobolev Λ F) (hG : InPoissonSobolev Λ G) :
    InPoissonSobolev Λ (fun μ ↦ F μ + G μ) :=
  ⟨hF.1.add hG.1, hF.2.1.add hG.2.1, (hF.2.2.add hG.2.2).ae_eq
    (Filter.Eventually.of_forall fun p ↦ (addOneDiff_add F G p.1 p.2).symm)⟩

/-- Closure of `InPoissonSobolev` under negation. -/
theorem neg (hF : InPoissonSobolev Λ F) : InPoissonSobolev Λ (fun μ ↦ -F μ) :=
  ⟨hF.1.neg, hF.2.1.neg, hF.2.2.neg.ae_eq
    (Filter.Eventually.of_forall fun p ↦ (addOneDiff_neg F p.1 p.2).symm)⟩

/-- Closure of `InPoissonSobolev` under subtraction. -/
theorem sub (hF : InPoissonSobolev Λ F) (hG : InPoissonSobolev Λ G) :
    InPoissonSobolev Λ (fun μ ↦ F μ - G μ) :=
  ⟨hF.1.sub hG.1, hF.2.1.sub hG.2.1, (hF.2.2.sub hG.2.2).ae_eq
    (Filter.Eventually.of_forall fun p ↦ (addOneDiff_sub F G p.1 p.2).symm)⟩

/-- Closure of `InPoissonSobolev` under scalar multiplication. -/
theorem smul (hF : InPoissonSobolev Λ F) (c : ℝ) : InPoissonSobolev Λ (c • F) :=
  ⟨hF.1.const_smul c, hF.2.1.const_smul c, (hF.2.2.const_smul c).ae_eq
    (Filter.Eventually.of_forall fun p ↦ (addOneDiff_smul c F p.1 p.2).symm)⟩

/-- Closure of `InPoissonSobolev` under constant left multiplication. -/
theorem const_mul (hF : InPoissonSobolev Λ F) (c : ℝ) : InPoissonSobolev Λ (fun μ ↦ c * F μ) :=
  hF.smul c

/-- Closure of `InPoissonSobolev` under post-composition with any Lipschitz map `φ : ℝ → ℝ`. -/
theorem comp_lipschitzWith (hF : InPoissonSobolev Λ F) {K : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith K φ) : InPoissonSobolev Λ (fun μ ↦ φ (F μ)) := by
  have hm : Measurable (fun μ ↦ φ (F μ)) := hφ.continuous.measurable.comp hF.1
  refine ⟨hm, ((memLp_const |φ 0|).add (hF.2.1.norm.const_mul K)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun μ ↦ ?_), (hF.2.2.norm.const_mul K).mono'
    (Measurable.addOneDiff hm).aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)⟩
  · have hlip := hφ.dist_le_mul (F μ) 0; rw [Real.dist_eq, Real.dist_eq, sub_zero] at hlip
    simp only [Pi.add_apply, Real.norm_eq_abs]; linarith [abs_sub_abs_le_abs_sub (φ (F μ)) (φ 0)]
  · simpa only [Real.dist_eq, Real.norm_eq_abs, addOneDiff_apply] using
      hφ.dist_le_mul (F (p.2 + Measure.dirac p.1)) (F p.2)
end InPoissonSobolev

/-- The indicator Stein solution `steinIndicatorSol z` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_steinIndicatorSol (z : ℝ) : LipschitzWith 1 (steinIndicatorSol z) := by
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (f := steinIndicatorDeriv z)
    (a := b) (b := a) (C := 1) fun t _ ↦ by
      rw [Real.norm_eq_abs]; exact abs_steinIndicatorDeriv_le_one z t
  rw [intervalIntegral_steinIndicatorDeriv, Real.norm_eq_abs, one_mul] at hb
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using hb

private lemma mul_steinIndicatorSol_deriv_le (z w : ℝ) :
    steinIndicatorSol z w + w * steinIndicatorDeriv z w ≤ Real.sqrt (Real.pi / 2) + |z| := by
  rcases le_or_gt |w| |z| with hwz | hwz
  · have hmul := mul_le_mul hwz (abs_steinIndicatorDeriv_le_one z w) (abs_nonneg _) (abs_nonneg _)
    linarith [steinIndicatorSol_le_sqrt_pi_div_two z w,
      le_abs_self (w * steinIndicatorDeriv z w), abs_mul w (steinIndicatorDeriv z w)]
  · rcases lt_trichotomy w 0 with hw0 | rfl | hw0
    · have hwz' : w ≤ z := by rw [abs_of_neg hw0] at hwz; linarith [neg_abs_le z]
      rw [steinIndicatorSol_eq_one_sub_cdf_mul_millsRatio hwz', steinIndicatorDeriv_of_le hwz',
        show (1 - cdf (gaussianReal 0 1) z) * millsRatio (-w) +
          w * ((1 - cdf (gaussianReal 0 1) z) * (1 + w * millsRatio (-w))) =
          (1 - cdf (gaussianReal 0 1) z) *
            (millsRatio (-w) - (-w) * (1 - (-w) * millsRatio (-w))) by ring]
      have h1 := sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z)
      have h1_le : 1 - cdf (gaussianReal 0 1) z ≤ 1 := by
        linarith [TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z]
      have hsub := mul_pos (neg_pos.mpr hw0) (sub_pos.mpr (mul_millsRatio_lt_one (-w)))
      have hm : millsRatio (-w) ≤ Real.sqrt (Real.pi / 2) := by
        simpa [millsRatio_zero] using antitone_millsRatio (neg_nonneg.mpr hw0.le)
      nlinarith [abs_nonneg z, millsRatio_nonneg (-w)]
    · exfalso; simp at hwz; linarith [abs_nonneg z]
    · have hwz' : z < w := by rw [abs_of_pos hw0] at hwz; linarith [le_abs_self z]
      rw [steinIndicatorSol_eq_cdf_mul_millsRatio hwz'.le, steinIndicatorDeriv_of_gt hwz',
        show cdf (gaussianReal 0 1) z * millsRatio w +
          w * (cdf (gaussianReal 0 1) z * (w * millsRatio w - 1)) =
          cdf (gaussianReal 0 1) z * (millsRatio w - w * (1 - w * millsRatio w)) by ring]
      have hc0 := TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z
      have hc1 := (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z).le
      have hsub := mul_pos hw0 (sub_pos.mpr (mul_millsRatio_lt_one w))
      have hm : millsRatio w ≤ Real.sqrt (Real.pi / 2) := by
        simpa [millsRatio_zero] using antitone_millsRatio hw0.le
      nlinarith [abs_nonneg z, millsRatio_nonneg w]

/-- For every fixed `z : ℝ`, `w ↦ w * steinIndicatorSol z w` is `(√(π / 2) + |z|)`-Lipschitz. -/
theorem lipschitzWith_mul_steinIndicatorSol (z : ℝ) :
    LipschitzWith ⟨Real.sqrt (Real.pi / 2) + |z|, by positivity⟩
      (fun w ↦ w * steinIndicatorSol z w) := by
  set C : ℝ := Real.sqrt (Real.pi / 2) + |z|
  let g : ℝ → ℝ := fun w ↦ w * steinIndicatorSol z w
  have hg_cont : Continuous g := continuous_id.mul (continuous_steinIndicatorSol z)
  have hpiece (a b : ℝ) (hab : a ≤ b) (hnoz : ∀ t ∈ Ioo a b, t ≠ z) : g b - g a ≤ C * (b - a) :=
    (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hg_cont.continuousOn
      (fun t ht ↦ (hasDerivAt_mul_steinIndicatorSol_of_ne
        (hnoz t (by rwa [interior_Icc] at ht))).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hasDerivAt_mul_steinIndicatorSol_of_ne (hnoz t (by rwa [interior_Icc] at ht))).deriv]
        exact mul_steinIndicatorSol_deriv_le z t)
      a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab
  have hseg (a b : ℝ) (hab : a ≤ b) : |g b - g a| ≤ C * (b - a) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (monotone_mul_steinIndicatorSol z hab))]
    rcases le_or_gt b z with hbz | hzb
    · exact hpiece a b hab fun t ht ↦ (ht.2.trans_le hbz).ne
    · rcases le_or_gt z a with hza | haz
      · exact hpiece a b hab fun t ht ↦ (hza.trans_lt ht.1).ne'
      · linarith [hpiece z b hzb.le fun t ht ↦ ht.1.ne', hpiece a z haz.le fun t ht ↦ ht.2.ne]
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_; change |g a - g b| ≤ C * dist a b
  rcases le_total a b with hab | hba
  · rw [Real.dist_eq, abs_sub_comm (g a) (g b), abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr hab)]; exact hseg a b hab
  · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hba)]; exact hseg b a hba

namespace InPoissonSobolev
variable {Λ : Measure X} [SigmaFinite Λ] {F : Measure X → ℝ}
/-- Post-composing `F ∈ InPoissonSobolev Λ` with `steinIndicatorSol z` preserves membership. -/
theorem steinIndicatorSol (hF : InPoissonSobolev Λ F) (z : ℝ) :
    InPoissonSobolev Λ (fun μ ↦ ProbabilityTheory.steinIndicatorSol z (F μ)) :=
  hF.comp_lipschitzWith (lipschitzWith_steinIndicatorSol z)

/-- `μ ↦ F μ * steinIndicatorSol z (F μ)` belongs to `InPoissonSobolev Λ`. -/
theorem mul_steinIndicatorSol (hF : InPoissonSobolev Λ F) (z : ℝ) :
    InPoissonSobolev Λ (fun μ ↦ F μ * ProbabilityTheory.steinIndicatorSol z (F μ)) :=
  hF.comp_lipschitzWith (lipschitzWith_mul_steinIndicatorSol z)
end InPoissonSobolev

/-- Canonical `L²`-Poincaré inequality on `Λ.poissonLaw` for `F ∈ InPoissonSobolev Λ`. -/
theorem variance_le_integral_addOneDiff_sq_poissonLaw {Λ : Measure X} [SigmaFinite Λ]
    {F : Measure X → ℝ} (hF : InPoissonSobolev Λ F) :
    Var[F; Λ.poissonLaw] ≤
      ∫ p : X × Measure X, addOneDiff F p.1 p.2 ^ 2 ∂(Λ.prod Λ.poissonLaw) := by
  simpa only [id_eq, integral_prod _ hF.integrable_addOneDiff_sq] using
    (isPoissonRandomMeasure_poissonLaw Λ).variance_le_integral_addOneDiff_sq
      hF.1 hF.2.1 hF.integrable_addOneDiff_sq

private lemma lintegral_shift_restrict_le {Λ : Measure X} [SigmaFinite Λ]
    {A : Set X} (hA : MeasurableSet A) {g : Measure X → ℝ} (hg : Measurable g) :
    ∫⁻ p : X × Measure X, ‖g (p.2 + Measure.dirac p.1)‖ₑ ∂((Λ.restrict A).prod Λ.poissonLaw) ≤
      (Λ A + Λ A ^ 2) ^ (1 / 2 : ℝ) * eLpNorm g 2 Λ.poissonLaw := by
  have hp := isPoissonRandomMeasure_poissonLaw Λ
  let oneA : X → ℝ≥0∞ := A.indicator fun _ ↦ 1
  have honeA : Measurable oneA := measurable_const.indicator hA
  let u : X × Measure X → ℝ≥0∞ := fun q ↦ oneA q.1 * ‖g q.2‖ₑ
  have hu_m : Measurable u := (honeA.comp measurable_fst).mul (hg.eNorm.comp measurable_snd)
  have hm := hp.lintegral_mecke hu_m; simp only [id_eq] at hm
  have hshift_m : Measurable (fun p : X × Measure X ↦ ‖g (p.2 + Measure.dirac p.1)‖ₑ) :=
    hg.eNorm.comp Measure.measurable_add_dirac
  have hlhs : ∫⁻ p, ‖g (p.2 + Measure.dirac p.1)‖ₑ ∂((Λ.restrict A).prod Λ.poissonLaw) =
      ∫⁻ μ, μ A * ‖g μ‖ₑ ∂Λ.poissonLaw := by
    rw [lintegral_prod _ hshift_m.aemeasurable, ← lintegral_indicator hA,
      show (fun x ↦ A.indicator (fun x ↦ ∫⁻ μ, ‖g (μ + Measure.dirac x)‖ₑ ∂Λ.poissonLaw) x) =
        fun x ↦ ∫⁻ μ, u (x, μ + Measure.dirac x) ∂Λ.poissonLaw by
          ext x; by_cases hx : x ∈ A <;> simp [u, oneA, hx], ← hm]
    refine lintegral_congr fun μ ↦ ?_
    simp only [u]; rw [lintegral_mul_const _ honeA]; simp [oneA, lintegral_indicator hA]
  have hsq : ∫⁻ μ, μ A ^ 2 ∂Λ.poissonLaw = Λ A + Λ A ^ 2 := by
    have hind_sq : (fun x : X ↦ oneA x ^ 2) = oneA := by
      ext x; by_cases hx : x ∈ A <;> simp [oneA, hx]
    rw [show (fun μ : Measure X ↦ μ A ^ 2) = fun μ ↦ (∫⁻ x, oneA x ∂μ) ^ 2 by
      ext μ; simp [oneA, lintegral_indicator hA]]
    simpa only [id_eq, hind_sq, oneA, lintegral_indicator hA, setLIntegral_one] using
      hp.lintegral_sq_lintegral honeA
  rw [hlhs, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hg.aestronglyMeasurable]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq Λ.poissonLaw Real.HolderConjugate.two_two
    (Measure.measurable_coe hA).aemeasurable hg.eNorm.aemeasurable).trans_eq ?_
  simp [ENNReal.rpow_ofNat, hsq]

/-- **`L²`-closedness of `addOneDiff` on `Λ.poissonLaw`.** -/
theorem addOneDiff_ae_eq_of_tendsto_Lp {Λ : Measure X} [SigmaFinite Λ]
    {F : ℕ → Measure X → ℝ} (hF_meas : ∀ n, Measurable (F n)) {F_lim : Measure X → ℝ}
    (hF_lim : Measurable F_lim) {G : X × Measure X → ℝ}
    (hG : AEStronglyMeasurable G (Λ.prod Λ.poissonLaw))
    (htF : Tendsto (fun n ↦ eLpNorm (F n - F_lim) 2 Λ.poissonLaw) atTop (nhds 0))
    (htD : Tendsto (fun n ↦ eLpNorm ((fun p : X × Measure X ↦ addOneDiff (F n) p.1 p.2) - G) 2
      (Λ.prod Λ.poissonLaw)) atTop (nhds 0)) :
    (fun p : X × Measure X ↦ addOneDiff F_lim p.1 p.2) =ᵐ[Λ.prod Λ.poissonLaw] G := by
  suffices hall : ∀ m : ℕ, (fun p : X × Measure X ↦ addOneDiff F_lim p.1 p.2)
      =ᵐ[(Λ.prod Λ.poissonLaw).restrict (spanningSets Λ m ×ˢ univ)] G by
    have hae := (ae_restrict_iUnion_iff (fun m ↦ spanningSets Λ m ×ˢ univ)
      (fun p ↦ addOneDiff F_lim p.1 p.2 = G p)).mpr hall
    rwa [← iUnion_prod_const, iUnion_spanningSets, univ_prod_univ, Measure.restrict_univ] at hae
  intro m; let A := spanningSets Λ m
  have hA : MeasurableSet A := measurableSet_spanningSets Λ m
  have hA_fin : Λ A < ∞ := measure_spanningSets_lt_top Λ m
  let νm := (Λ.restrict A).prod Λ.poissonLaw
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  change (fun p : X × Measure X ↦ addOneDiff F_lim p.1 p.2) =ᵐ[νm] G
  have : Fact (Λ A < ∞) := ⟨hA_fin⟩
  let C1 : ℝ≥0∞ := (Λ A + Λ A ^ 2) ^ (1 / 2 : ℝ)
  have hC1_ne : C1 ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.add_ne_top.mpr ⟨hA_fin.ne, ENNReal.pow_ne_top hA_fin.ne⟩)
  let DF : ℕ → X × Measure X → ℝ := fun n p ↦ addOneDiff (F n) p.1 p.2
  let Dlim : X × Measure X → ℝ := fun p ↦ addOneDiff F_lim p.1 p.2
  have hbnd1 (n : ℕ) : eLpNorm (Dlim - DF n) 1 νm ≤
      (C1 + Λ A) * eLpNorm (F n - F_lim) 2 Λ.poissonLaw := by
    rw [eLpNorm_one_eq_lintegral_eNorm ((Measurable.addOneDiff hF_lim).aestronglyMeasurable.sub
      (Measurable.addOneDiff (hF_meas n)).aestronglyMeasurable)]
    have hle_pt (p : X × Measure X) : ‖(Dlim - DF n) p‖ₑ ≤
        ‖(F n - F_lim) (p.2 + Measure.dirac p.1)‖ₑ + ‖(F n - F_lim) p.2‖ₑ := by
      rw [show (Dlim - DF n) p = -((F n - F_lim) (p.2 + Measure.dirac p.1)) + (F n - F_lim) p.2 by
        simp only [Dlim, DF, Pi.sub_apply, addOneDiff_apply]; ring]
      exact (eNorm_add_le _ _).trans (by rw [eNorm_neg])
    have hsnd_m : Measurable (fun p : X × Measure X ↦ ‖(F n - F_lim) p.2‖ₑ) :=
      ((hF_meas n).sub hF_lim).eNorm.comp measurable_snd
    have h2_snd : ∫⁻ p, ‖(F n - F_lim) p.2‖ₑ ∂νm ≤ Λ A * eLpNorm (F n - F_lim) 2 Λ.poissonLaw := by
      rw [lintegral_prod _ hsnd_m.aemeasurable]
      simp only [lintegral_const, Measure.restrict_apply_univ]
      rw [mul_comm, ← eLpNorm_one_eq_lintegral_eNorm ((hF_meas n).sub hF_lim).aestronglyMeasurable]
      exact mul_le_mul_right (eLpNorm_le_eLpNorm_of_exponent_le one_le_two) (Λ A)
    exact (lintegral_mono hle_pt).trans ((lintegral_add_left
      (((hF_meas n).sub hF_lim).eNorm.comp Measure.measurable_add_dirac) _).trans_le
      ((add_le_add (lintegral_shift_restrict_le hA ((hF_meas n).sub hF_lim)) h2_snd).trans_eq
        (add_mul _ _ _).symm))
  have hbnd2 (n : ℕ) : eLpNorm (DF n - G) 1 νm ≤
      νm univ ^ (1 / 2 : ℝ) * eLpNorm (DF n - G) 2 (Λ.prod Λ.poissonLaw) := by
    have hDF_m : AEStronglyMeasurable (DF n) νm :=
      (Measurable.addOneDiff (hF_meas n)).aestronglyMeasurable
    have hG_m : AEStronglyMeasurable G νm :=
      hG.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
    have hle1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two
      (hDF_m.sub hG_m)
    rw [show (1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 by norm_num,
      mul_comm] at hle1
    exact hle1.trans (mul_le_mul_right (eLpNorm_mono_measure _
      (Measure.prod_mono Measure.restrict_le_self le_rfl)) _)
  have ht_sum : Tendsto (fun n ↦ (C1 + Λ A) * eLpNorm (F n - F_lim) 2 Λ.poissonLaw +
      νm univ ^ (1 / 2 : ℝ) * eLpNorm (DF n - G) 2 (Λ.prod Λ.poissonLaw)) atTop (nhds 0) := by
    simpa only [add_zero, mul_zero] using (ENNReal.Tendsto.const_mul htF
      (Or.inr (ENNReal.add_ne_top.mpr ⟨hC1_ne, hA_fin.ne⟩))).add
      (ENNReal.Tendsto.const_mul htD
        (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top νm univ))))
  have heq0 : eLpNorm (Dlim - G) 1 νm = 0 := le_antisymm (ge_of_tendsto' ht_sum fun n ↦ by
    rw [show Dlim - G = (Dlim - DF n) + (DF n - G) by ext p; simp]
    exact (eLpNorm_add_le le_rfl).trans (add_le_add (hbnd1 n) (hbnd2 n))) zero_le
  exact ((eLpNorm_eq_zero_iff one_ne_zero).mp heq0).mono fun _ hp ↦ sub_eq_zero.mp hp

/-- Almost-everywhere invariance of `addOneDiff` under `Λ.poissonLaw`. -/
theorem addOneDiff_ae_eq_of_ae_eq {Λ : Measure X} [SigmaFinite Λ]
    {F₁ F₂ : Measure X → ℝ} (hF₁ : Measurable F₁) (hF₂ : Measurable F₂)
    (hae : F₁ =ᵐ[Λ.poissonLaw] F₂) :
    (fun p : X × Measure X ↦ addOneDiff F₁ p.1 p.2) =ᵐ[Λ.prod Λ.poissonLaw]
      fun p : X × Measure X ↦ addOneDiff F₂ p.1 p.2 := by
  have he0 : eLpNorm (F₁ - F₂) 2 Λ.poissonLaw = 0 :=
    (eLpNorm_eq_zero_iff two_ne_zero).mpr (hae.mono fun _ h ↦ sub_eq_zero.mpr h)
  exact (addOneDiff_ae_eq_of_tendsto_Lp (fun _ : ℕ ↦ hF₁) hF₂
    (Measurable.addOneDiff hF₁).aestronglyMeasurable
    (by simpa only [he0] using tendsto_const_nhds) (by simp)).symm

/-- Graph-limit closure of `InPoissonSobolev`. -/
theorem inPoissonSobolev_of_tendsto_Lp {Λ : Measure X} [SigmaFinite Λ]
    {F : ℕ → Measure X → ℝ} (hF_meas : ∀ n, Measurable (F n))
    {F_lim : Measure X → ℝ} (hF_lim : Measurable F_lim) (hL2 : MemLp F_lim 2 Λ.poissonLaw)
    {G : X × Measure X → ℝ} (hG : MemLp G 2 (Λ.prod Λ.poissonLaw))
    (htF : Tendsto (fun n ↦ eLpNorm (F n - F_lim) 2 Λ.poissonLaw) atTop (nhds 0))
    (htD : Tendsto (fun n ↦ eLpNorm ((fun p : X × Measure X ↦ addOneDiff (F n) p.1 p.2) - G) 2
      (Λ.prod Λ.poissonLaw)) atTop (nhds 0)) : InPoissonSobolev Λ F_lim :=
  ⟨hF_lim, hL2, hG.ae_eq
    (addOneDiff_ae_eq_of_tendsto_Lp hF_meas hF_lim hG.aestronglyMeasurable htF htD).symm⟩

/-- Measurability of the Bochner integral evaluation `μ ↦ ∫ x, g x ∂μ` on `Measure X`. -/
theorem measurable_integral_measure {g : X → ℝ} (hg : Measurable g) :
    Measurable fun μ : Measure X ↦ ∫ x, g x ∂μ := by
  let S : Set (Measure X) := {μ | ∫⁻ x, ‖g x‖ₑ ∂μ < ∞}
  have heq : (fun μ : Measure X ↦ ∫ x, g x ∂μ) = S.indicator (fun μ ↦
      (∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal - (∫⁻ x, ENNReal.ofReal (-g x) ∂μ).toReal) := by
    ext μ; by_cases hμ : μ ∈ S
    · rw [indicator_of_mem hμ]
      exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part ⟨hg.aestronglyMeasurable, hμ⟩
    · rw [indicator_of_notMem hμ, integral_undef (fun hi ↦ hμ hi.2)]
  rw [heq]; exact (((Measure.measurable_lintegral hg.ennreal_ofReal).ennreal_toReal).sub
    ((Measure.measurable_lintegral hg.neg.ennreal_ofReal).ennreal_toReal)).indicator
    (measurableSet_lt (Measure.measurable_lintegral hg.eNorm) measurable_const)

/-- Centered linear Poisson functionals with `g ∈ L¹(Λ) ∩ L²(Λ)` belong to `InPoissonSobolev Λ`. -/
theorem inPoissonSobolev_integral_sub {Λ : Measure X} [SigmaFinite Λ]
    {g : X → ℝ} (hg : Measurable g) (hgi : Integrable g Λ) (hg2 : MemLp g 2 Λ) :
    InPoissonSobolev Λ (fun μ ↦ (∫ x, g x ∂μ) - ∫ x, g x ∂Λ) ∧
      (fun p : X × Measure X ↦ addOneDiff (fun μ ↦ (∫ x, g x ∂μ) - ∫ x, g x ∂Λ) p.1 p.2)
        =ᵐ[Λ.prod Λ.poissonLaw] fun p ↦ g p.1 := by
  have hp := isPoissonRandomMeasure_poissonLaw Λ
  let F : Measure X → ℝ := fun μ ↦ (∫ x, g x ∂μ) - ∫ x, g x ∂Λ
  have hFm : Measurable F := (measurable_integral_measure hg).sub measurable_const
  have hg_fst : Measurable (fun p : X × Measure X ↦ g p.1) := hg.comp measurable_fst
  have hae_D : (fun p : X × Measure X ↦ addOneDiff F p.1 p.2) =ᵐ[Λ.prod Λ.poissonLaw]
      fun p ↦ g p.1 := by
    rw [Filter.EventuallyEq, Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (Measurable.addOneDiff hFm) hg_fst)]
    refine Filter.Eventually.of_forall fun x ↦ (hp.ae_integrable hg hgi).mono fun μ hμ ↦ ?_
    have hμ' : Integrable g μ := hμ
    change addOneDiff (fun ν ↦ (∫ z, g z ∂ν) + (-(∫ z, g z ∂Λ))) x μ = g x
    rw [addOneDiff_add, addOneDiff_const, add_zero, addOneDiff_integral hg x hμ']
  exact ⟨⟨hFm, (hp.memLp_two_integral hg hgi hg2.integrable_sq).sub (memLp_const _),
    (hg2.comp_measurePreserving
      (measurePreserving_fst (μ := Λ) (ν := Λ.poissonLaw))).ae_eq hae_D.symm⟩, hae_D⟩

end Sobolev

/-! ### 2. Pseudo-Inverse Ornstein–Uhlenbeck Operator and Malliavin–Stein Weight -/

section PseudoInverseOU
variable {X : Type*} [MeasurableSpace X]

/-- Centered Malliavin–Stein duality characterization `H = L⁻¹ F` on `Λ.poissonLaw`. -/
def HasPoissonPseudoInvOU (Λ : Measure X) [SigmaFinite Λ] (F H : Measure X → ℝ) : Prop :=
  InPoissonSobolev Λ H ∧ ∫ μ, H μ ∂Λ.poissonLaw = 0 ∧
    ∀ G : Measure X → ℝ, InPoissonSobolev Λ G →
      ∫ p : X × Measure X, addOneDiff G p.1 p.2 * (-addOneDiff H p.1 p.2) ∂(Λ.prod Λ.poissonLaw) =
        ∫ μ, (G μ - ∫ ν, G ν ∂Λ.poissonLaw) * F μ ∂Λ.poissonLaw

/-- Definitional expansion of `ProbabilityTheory.HasPoissonPseudoInvOU`. -/
lemma hasPoissonPseudoInvOU_def (Λ : Measure X) [SigmaFinite Λ] (F H : Measure X → ℝ) :
    HasPoissonPseudoInvOU Λ F H = (InPoissonSobolev Λ H ∧ ∫ μ, H μ ∂Λ.poissonLaw = 0 ∧
      ∀ G : Measure X → ℝ, InPoissonSobolev Λ G →
        ∫ p : X × Measure X, addOneDiff G p.1 p.2 * (-addOneDiff H p.1 p.2)
          ∂(Λ.prod Λ.poissonLaw) =
          ∫ μ, (G μ - ∫ ν, G ν ∂Λ.poissonLaw) * F μ ∂Λ.poissonLaw) := by rfl

/-- Logical characterization of `ProbabilityTheory.HasPoissonPseudoInvOU`. -/
@[grind =]
theorem hasPoissonPseudoInvOU_iff {Λ : Measure X} [SigmaFinite Λ] {F H : Measure X → ℝ} :
    HasPoissonPseudoInvOU Λ F H ↔ InPoissonSobolev Λ H ∧ ∫ μ, H μ ∂Λ.poissonLaw = 0 ∧
      ∀ G : Measure X → ℝ, InPoissonSobolev Λ G →
        ∫ p : X × Measure X, addOneDiff G p.1 p.2 * (-addOneDiff H p.1 p.2)
          ∂(Λ.prod Λ.poissonLaw) =
          ∫ μ, (G μ - ∫ ν, G ν ∂Λ.poissonLaw) * F μ ∂Λ.poissonLaw := by rfl

private def centeredGradSubmodule (Λ : Measure X) [SigmaFinite Λ] :
    Submodule ℝ (Lp ℝ 2 (Λ.prod Λ.poissonLaw)) where
  carrier := {g | ∃ F : Measure X → ℝ, InPoissonSobolev Λ F ∧ ∫ μ, F μ ∂Λ.poissonLaw = 0 ∧
    (fun p : X × Measure X ↦ addOneDiff F p.1 p.2) =ᵐ[Λ.prod Λ.poissonLaw] g}
  zero_mem' := ⟨0, InPoissonSobolev.zero, by simp,
    (Lp.coeFn_zero ℝ 2 (Λ.prod Λ.poissonLaw)).symm.mono fun p hp ↦ by
      rw [Pi.zero_apply] at hp; simp [hp]⟩
  add_mem' := by
    rintro g₁ g₂ ⟨F₁, hF₁, h0₁, hae₁⟩ ⟨F₂, hF₂, h0₂, hae₂⟩
    refine ⟨fun μ ↦ F₁ μ + F₂ μ, hF₁.add hF₂,
      by rw [integral_add hF₁.integrable hF₂.integrable, h0₁, h0₂, add_zero], ?_⟩
    filter_upwards [hae₁, hae₂, Lp.coeFn_add g₁ g₂] with p hp₁ hp₂ hp_add
    simp only [Pi.add_apply] at hp_add; rw [addOneDiff_add, hp₁, hp₂, hp_add]
  smul_mem' := by
    rintro c g ⟨F, hF, h0, hae⟩
    refine ⟨c • F, hF.smul c,
      by simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, h0, mul_zero], ?_⟩
    filter_upwards [hae, Lp.coeFn_smul c g] with p hp hp_smul
    simp only [Pi.smul_apply] at hp_smul; rw [addOneDiff_smul, hp, hp_smul]

private lemma norm_toLp_le_of_centeredGrad {Λ : Measure X} [SigmaFinite Λ]
    {F : Measure X → ℝ} (hF : InPoissonSobolev Λ F) (h0 : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    {g : Lp ℝ 2 (Λ.prod Λ.poissonLaw)}
    (hae : (fun p : X × Measure X ↦ addOneDiff F p.1 p.2) =ᵐ[Λ.prod Λ.poissonLaw] g) :
    ‖hF.2.1.toLp F‖ ≤ ‖g‖ := by
  have hF_sq : ‖hF.2.1.toLp F‖ ^ 2 = Var[F; Λ.poissonLaw] := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, variance_eq_sub hF.2.1, h0]
    have hcongr : ∫ μ, ⟪(hF.2.1.toLp F : Measure X → ℝ) μ, (hF.2.1.toLp F : Measure X → ℝ) μ⟫
        ∂Λ.poissonLaw = ∫ μ, (F ^ 2) μ ∂Λ.poissonLaw :=
      integral_congr_ae (hF.2.1.coeFn_toLp.mono fun μ hμ ↦ by
        change (hF.2.1.toLp F : Measure X → ℝ) μ * (hF.2.1.toLp F : Measure X → ℝ) μ = F μ ^ 2
        rw [hμ, sq])
    rw [hcongr]; ring
  have hg_sq : ‖g‖ ^ 2 = ∫ p : X × Measure X, addOneDiff F p.1 p.2 ^ 2 ∂(Λ.prod Λ.poissonLaw) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hae.mono fun p hp ↦ by
      change (g : X × Measure X → ℝ) p * (g : X × Measure X → ℝ) p = addOneDiff F p.1 p.2 ^ 2
      rw [← hp, sq])
  exact (abs_le_of_sq_le_sq' (by rw [hF_sq, hg_sq]; exact
    variance_le_integral_addOneDiff_sq_poissonLaw hF) (norm_nonneg g)).2

private lemma toLp_unique_of_centeredGrad {Λ : Measure X} [SigmaFinite Λ]
    {F₁ F₂ : Measure X → ℝ} (hF₁ : InPoissonSobolev Λ F₁) (h0₁ : ∫ μ, F₁ μ ∂Λ.poissonLaw = 0)
    (hF₂ : InPoissonSobolev Λ F₂) (h0₂ : ∫ μ, F₂ μ ∂Λ.poissonLaw = 0)
    {g : Lp ℝ 2 (Λ.prod Λ.poissonLaw)}
    (hae₁ : (fun p : X × Measure X ↦ addOneDiff F₁ p.1 p.2) =ᵐ[Λ.prod Λ.poissonLaw] g)
    (hae₂ : (fun p : X × Measure X ↦ addOneDiff F₂ p.1 p.2) =ᵐ[Λ.prod Λ.poissonLaw] g) :
    hF₁.2.1.toLp F₁ = hF₂.2.1.toLp F₂ := by
  have hn := norm_toLp_le_of_centeredGrad (hF₁.sub hF₂)
    (by rw [integral_sub hF₁.integrable hF₂.integrable, h0₁, h0₂, sub_self]) (g := 0) (by
      filter_upwards [hae₁, hae₂, Lp.coeFn_zero ℝ 2 (Λ.prod Λ.poissonLaw)] with p hp₁ hp₂ hp0
      rw [addOneDiff_sub, hp₁, hp₂, sub_self, hp0]; rfl)
  rw [norm_zero] at hn
  have heq0 : (hF₁.2.1.sub hF₂.2.1).toLp (F₁ - F₂) = 0 := norm_le_zero_iff.mp hn
  rwa [MemLp.toLp_sub, sub_eq_zero] at heq0

private lemma completeSpace_centeredGradSubmodule (Λ : Measure X) [SigmaFinite Λ] :
    CompleteSpace (centeredGradSubmodule Λ) := by
  refine completeSpace_coe_iff_isComplete.mpr
    (IsSeqClosed.isClosed fun g g_lim hg ht ↦ ?_).isComplete
  choose F hF h0 hae using hg
  let u : ℕ → Lp ℝ 2 Λ.poissonLaw := fun n ↦ (hF n).2.1.toLp (F n)
  have hdist (n k : ℕ) : dist (u n) (u k) ≤ dist (g n) (g k) := by
    rw [dist_eq_norm, dist_eq_norm, ← MemLp.toLp_sub (hF n).2.1 (hF k).2.1]
    refine norm_toLp_le_of_centeredGrad ((hF n).sub (hF k))
      (by rw [integral_sub (hF n).integrable (hF k).integrable, h0 n, h0 k, sub_self]) ?_
    filter_upwards [hae n, hae k, Lp.coeFn_sub (g n) (g k)] with p hpn hpk hsub
    simp only [Pi.sub_apply] at hsub; rw [addOneDiff_sub, hpn, hpk, hsub]
  obtain ⟨u_lim, hu_lim⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq ε hε
    exact ⟨N, fun n hn k hk ↦ (hdist n k).trans_lt (hN n hn k hk)⟩)
  let Flim : Measure X → ℝ := (Lp.aestronglyMeasurable u_lim).aemeasurable.mk u_lim
  have hFlim_m : Measurable Flim := (Lp.aestronglyMeasurable u_lim).aemeasurable.measurable_mk
  have hFlim_ae : (u_lim : Measure X → ℝ) =ᵐ[Λ.poissonLaw] Flim :=
    (Lp.aestronglyMeasurable u_lim).aemeasurable.ae_eq_mk
  have htF : Tendsto (fun n ↦ eLpNorm (F n - Flim) 2 Λ.poissonLaw) atTop (nhds 0) :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' u u_lim).mp hu_lim).congr fun n ↦ eLpNorm_congr_ae <| by
      filter_upwards [(hF n).2.1.coeFn_toLp, hFlim_ae] with μ hμ1 hμ2
      dsimp only [u, Pi.sub_apply] at hμ1 ⊢; rw [hμ1, hμ2]
  have htD : Tendsto (fun n ↦ eLpNorm ((fun p : X × Measure X ↦ addOneDiff (F n) p.1 p.2) -
      (g_lim : X × Measure X → ℝ)) 2 (Λ.prod Λ.poissonLaw)) atTop (nhds 0) :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' g g_lim).mp ht).congr fun n ↦ eLpNorm_congr_ae <| by
      filter_upwards [hae n] with p hp; dsimp only [Pi.sub_apply]; rw [hp]
  have hae_lim := addOneDiff_ae_eq_of_tendsto_Lp (fun n ↦ (hF n).1) hFlim_m
    (Lp.aestronglyMeasurable g_lim) htF htD
  let oneLp : Lp ℝ 2 Λ.poissonLaw := (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1)
  have hint_u (v : Lp ℝ 2 Λ.poissonLaw) :
      ⟪oneLp, v⟫ = ∫ μ, (v : Measure X → ℝ) μ ∂Λ.poissonLaw := by
    rw [L2.inner_def]; exact integral_congr_ae ((memLp_const (1 : ℝ)).coeFn_toLp.mono fun μ hμ ↦ by
      change (v : Measure X → ℝ) μ * (oneLp : Measure X → ℝ) μ = (v : Measure X → ℝ) μ
      dsimp only [oneLp]; rw [hμ, mul_one])
  have ht_mean : Tendsto (fun n ↦ ⟪oneLp, u n⟫) atTop (nhds ⟪oneLp, u_lim⟫) :=
    ((innerSL ℝ oneLp).continuous.tendsto u_lim).comp hu_lim
  have hn0 (n : ℕ) : ⟪oneLp, u n⟫ = 0 :=
    (hint_u (u n)).trans ((integral_congr_ae (hF n).2.1.coeFn_toLp).trans (h0 n))
  have hlim0 : ∫ μ, Flim μ ∂Λ.poissonLaw = 0 := by
    rw [← integral_congr_ae hFlim_ae, ← hint_u]
    exact tendsto_nhds_unique ht_mean (by simpa only [hn0] using tendsto_const_nhds)
  exact ⟨Flim, ⟨hFlim_m, (Lp.memLp u_lim).ae_eq hFlim_ae, (Lp.memLp g_lim).ae_eq hae_lim.symm⟩,
    hlim0, hae_lim⟩

private def centeredGradEmbed (Λ : Measure X) [SigmaFinite Λ] :
    centeredGradSubmodule Λ →L[ℝ] Lp ℝ 2 Λ.poissonLaw :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ (v.2.choose_spec.1.memLp).toLp v.2.choose
      map_add' := fun v₁ v₂ ↦ by
        have h1 := v₁.2.choose_spec; have h2 := v₂.2.choose_spec
        have h12 := (v₁ + v₂).2.choose_spec
        rw [← MemLp.toLp_add h1.1.memLp h2.1.memLp]
        refine toLp_unique_of_centeredGrad h12.1 h12.2.1 (h1.1.add h2.1)
          (by rw [integral_add h1.1.integrable h2.1.integrable, h1.2.1, h2.2.1, add_zero])
          h12.2.2 ?_
        filter_upwards [h1.2.2, h2.2.2, Lp.coeFn_add v₁.1 v₂.1] with p hp₁ hp₂ hp_add
        simp only [Pi.add_apply] at hp_add; rw [addOneDiff_add, hp₁, hp₂, Submodule.coe_add, hp_add]
      map_smul' := fun c v ↦ by
        have hv := v.2.choose_spec; have hcv := (c • v).2.choose_spec
        simp only [RingHom.id_apply]; rw [← MemLp.toLp_const_smul c hv.1.memLp]
        refine toLp_unique_of_centeredGrad hcv.1 hcv.2.1 (hv.1.smul c)
          (by simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, hv.2.1, mul_zero])
          hcv.2.2 ?_
        filter_upwards [hv.2.2, Lp.coeFn_smul c v.1] with p hp hp_smul
        simp only [Pi.smul_apply] at hp_smul
        rw [addOneDiff_smul, hp, Submodule.coe_smul, hp_smul] }
    1 fun v ↦ by
      have hv := v.2.choose_spec
      rw [one_mul]; exact norm_toLp_le_of_centeredGrad hv.1 hv.2.1 hv.2.2

/-- **Fréchet–Riesz existence of `L⁻¹ F`** for every `F ∈ L²(Λ.poissonLaw)`. -/
theorem exists_hasPoissonPseudoInvOU {Λ : Measure X} [SigmaFinite Λ] {F : Measure X → ℝ}
    (hF : MemLp F 2 Λ.poissonLaw) : ∃ H : Measure X → ℝ, HasPoissonPseudoInvOU Λ F H := by
  let _ : CompleteSpace (centeredGradSubmodule Λ) := completeSpace_centeredGradSubmodule Λ
  let ℓ : StrongDual ℝ (centeredGradSubmodule Λ) :=
    -((innerSL ℝ (hF.toLp F)).comp (centeredGradEmbed Λ))
  let w : centeredGradSubmodule Λ := (InnerProductSpace.toDual ℝ (centeredGradSubmodule Λ)).symm ℓ
  refine ⟨w.2.choose, w.2.choose_spec.1, w.2.choose_spec.2.1, fun G hG ↦ ?_⟩
  let G₀ : Measure X → ℝ := fun μ ↦ G μ - ∫ ν, G ν ∂Λ.poissonLaw
  have hG₀ : InPoissonSobolev Λ G₀ := hG.sub (InPoissonSobolev.const _)
  have hG₀_mean : ∫ μ, G₀ μ ∂Λ.poissonLaw = 0 := by
    simp [G₀, integral_sub hG.integrable (integrable_const _)]
  let gG : Lp ℝ 2 (Λ.prod Λ.poissonLaw) := hG.2.2.toLp (fun p ↦ addOneDiff G p.1 p.2)
  have hae_G₀ : (fun p : X × Measure X ↦ addOneDiff G₀ p.1 p.2) =ᵐ[Λ.prod Λ.poissonLaw] gG := by
    filter_upwards [hG.2.2.coeFn_toLp] with p hp
    dsimp only [G₀]; rw [addOneDiff_sub, addOneDiff_const, sub_zero, hp]
  let vG : centeredGradSubmodule Λ := ⟨gG, ⟨G₀, hG₀, hG₀_mean, hae_G₀⟩⟩
  have hinner_lhs : ⟪w, vG⟫ = ∫ p : X × Measure X,
      addOneDiff w.2.choose p.1 p.2 * addOneDiff G p.1 p.2 ∂(Λ.prod Λ.poissonLaw) := by
    rw [Submodule.coe_inner, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [w.2.choose_spec.2.2, hG.2.2.coeFn_toLp] with p hp1 hp2
    change (gG : X × Measure X → ℝ) p * (w.1 : X × Measure X → ℝ) p =
      addOneDiff w.2.choose p.1 p.2 * addOneDiff G p.1 p.2
    dsimp only [gG]; rw [← hp1, hp2, mul_comm]
  have hembed : centeredGradEmbed Λ vG = hG₀.2.1.toLp G₀ :=
    toLp_unique_of_centeredGrad vG.2.choose_spec.1 vG.2.choose_spec.2.1 hG₀ hG₀_mean
      vG.2.choose_spec.2.2 hae_G₀
  have hinner_rhs : ℓ vG = -∫ μ, (G μ - ∫ ν, G ν ∂Λ.poissonLaw) * F μ ∂Λ.poissonLaw := by
    simp only [ℓ, neg_apply, ContinuousLinearMap.comp_apply, hembed, innerSL_apply_apply,
      L2.inner_def]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp, hG₀.2.1.coeFn_toLp] with μ hμF hμG₀
    change (hG₀.2.1.toLp G₀ : Measure X → ℝ) μ * (hF.toLp F : Measure X → ℝ) μ =
      (G μ - ∫ ν, G ν ∂Λ.poissonLaw) * F μ
    rw [hμG₀, hμF]
  have hneg : ∫ p : X × Measure X, addOneDiff G p.1 p.2 * (-addOneDiff w.2.choose p.1 p.2)
      ∂(Λ.prod Λ.poissonLaw) = -⟪w, vG⟫ := by
    rw [hinner_lhs, ← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  rw [hneg, InnerProductSpace.toDual_symm_apply, hinner_rhs, neg_neg]

/-- **Canonical pseudo-inverse Ornstein–Uhlenbeck operator `L⁻¹ F`** on `Λ.poissonLaw`. -/
def poissonPseudoInvOU (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) : Measure X → ℝ := by
  classical exact if hF : MemLp F 2 Λ.poissonLaw then
    Exists.choose (exists_hasPoissonPseudoInvOU hF) else 0

/-- Definitional expansion of `ProbabilityTheory.poissonPseudoInvOU`. -/
lemma poissonPseudoInvOU_def (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) :
    poissonPseudoInvOU Λ F = (by
      classical exact if hF : MemLp F 2 Λ.poissonLaw then
        Exists.choose (exists_hasPoissonPseudoInvOU hF) else 0) := by rfl

/-- `poissonPseudoInvOU Λ F` satisfies `HasPoissonPseudoInvOU` whenever `F ∈ L²(Λ.poissonLaw)`. -/
theorem hasPoissonPseudoInvOU_poissonPseudoInvOU {Λ : Measure X} [SigmaFinite Λ]
    {F : Measure X → ℝ} (hF : MemLp F 2 Λ.poissonLaw) :
    HasPoissonPseudoInvOU Λ F (poissonPseudoInvOU Λ F) := by
  classical rw [poissonPseudoInvOU_def, dite_eq_left_of_eq_true (eq_true hF)]
  exact Exists.choose_spec (exists_hasPoissonPseudoInvOU hF)

/-- `poissonPseudoInvOU Λ F` always belongs to `InPoissonSobolev Λ`. -/
theorem inPoissonSobolev_poissonPseudoInvOU (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) :
    InPoissonSobolev Λ (poissonPseudoInvOU Λ F) := by
  classical by_cases hF : MemLp F 2 Λ.poissonLaw
  · exact (hasPoissonPseudoInvOU_poissonPseudoInvOU hF).1
  · rw [poissonPseudoInvOU_def, dite_eq_right_of_eq_false (eq_false hF)]
    exact InPoissonSobolev.zero

/-- `poissonPseudoInvOU Λ F` is measurable for every `F : Measure X → ℝ`. -/
theorem measurable_poissonPseudoInvOU (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) :
    Measurable (poissonPseudoInvOU Λ F) := (inPoissonSobolev_poissonPseudoInvOU Λ F).1

/-- `poissonPseudoInvOU Λ F` is centered under `Λ.poissonLaw`. -/
theorem integral_poissonPseudoInvOU_eq_zero (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) :
    ∫ μ, poissonPseudoInvOU Λ F μ ∂Λ.poissonLaw = 0 := by
  classical by_cases hF : MemLp F 2 Λ.poissonLaw
  · exact (hasPoissonPseudoInvOU_poissonPseudoInvOU hF).2.1
  · rw [poissonPseudoInvOU_def, dite_eq_right_of_eq_false (eq_false hF)]; simp

/-- **Fundamental Malliavin–Stein duality for `poissonPseudoInvOU`.** -/
theorem integral_addOneDiff_mul_neg_addOneDiff_poissonPseudoInvOU
    {Λ : Measure X} [SigmaFinite Λ] {F G : Measure X → ℝ}
    (hF : MemLp F 2 Λ.poissonLaw) (hF0 : ∫ μ, F μ ∂Λ.poissonLaw = 0) (hG : InPoissonSobolev Λ G) :
    ∫ p : X × Measure X, addOneDiff G p.1 p.2 * (-addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2)
        ∂(Λ.prod Λ.poissonLaw) = ∫ μ, G μ * F μ ∂Λ.poissonLaw := by
  have hGF : Integrable (fun μ ↦ G μ * F μ) Λ.poissonLaw := hG.2.1.integrable_mul hF
  have hcF : Integrable (fun μ ↦ (∫ ν, G ν ∂Λ.poissonLaw) * F μ) Λ.poissonLaw :=
    (hF.integrable one_le_two).const_mul _
  rw [(hasPoissonPseudoInvOU_poissonPseudoInvOU hF).2.2 G hG,
    show (fun μ ↦ (G μ - ∫ ν, G ν ∂Λ.poissonLaw) * F μ) =
      fun μ ↦ G μ * F μ - (∫ ν, G ν ∂Λ.poissonLaw) * F μ from funext fun _ ↦ sub_mul _ _ _,
    integral_sub hGF hcF, integral_const_mul, hF0, mul_zero, sub_zero]

/-- **Uniqueness of `poissonPseudoInvOU`** up to a.e. equality. -/
theorem poissonPseudoInvOU_ae_eq_of_duality {Λ : Measure X} [SigmaFinite Λ]
    {F H : Measure X → ℝ} (hF : MemLp F 2 Λ.poissonLaw) (hF0 : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    (hH : InPoissonSobolev Λ H) (hH0 : ∫ μ, H μ ∂Λ.poissonLaw = 0)
    (hdual : ∀ G : Measure X → ℝ, InPoissonSobolev Λ G →
      ∫ p : X × Measure X, addOneDiff G p.1 p.2 * (-addOneDiff H p.1 p.2)
        ∂(Λ.prod Λ.poissonLaw) = ∫ μ, G μ * F μ ∂Λ.poissonLaw) :
    H =ᵐ[Λ.poissonLaw] poissonPseudoInvOU Λ F ∧
      (fun p : X × Measure X ↦ addOneDiff H p.1 p.2) =ᵐ[Λ.prod Λ.poissonLaw]
        fun p ↦ addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2 := by
  let L := poissonPseudoInvOU Λ F
  have hL : InPoissonSobolev Λ L := inPoissonSobolev_poissonPseudoInvOU Λ F
  let Δ : Measure X → ℝ := fun μ ↦ H μ - L μ; have hΔ : InPoissonSobolev Λ Δ := hH.sub hL
  have hΔ0 : ∫ μ, Δ μ ∂Λ.poissonLaw = 0 := by
    rw [integral_sub hH.integrable hL.integrable, hH0,
      integral_poissonPseudoInvOU_eq_zero, sub_self]
  have hi1 : Integrable (fun p : X × Measure X ↦ addOneDiff Δ p.1 p.2 * (-addOneDiff L p.1 p.2))
      (Λ.prod Λ.poissonLaw) := hΔ.2.2.integrable_mul hL.2.2.neg
  have hi2 : Integrable (fun p : X × Measure X ↦ addOneDiff Δ p.1 p.2 * (-addOneDiff H p.1 p.2))
      (Λ.prod Λ.poissonLaw) := hΔ.2.2.integrable_mul hH.2.2.neg
  have hsq0 : ∫ p : X × Measure X, addOneDiff Δ p.1 p.2 ^ 2 ∂(Λ.prod Λ.poissonLaw) = 0 := by
    rw [show (fun p : X × Measure X ↦ addOneDiff Δ p.1 p.2 ^ 2) = fun p ↦
        addOneDiff Δ p.1 p.2 * (-addOneDiff L p.1 p.2) -
          addOneDiff Δ p.1 p.2 * (-addOneDiff H p.1 p.2) by
          ext p; simp only [Δ, L, addOneDiff_sub]; ring,
      integral_sub hi1 hi2, integral_addOneDiff_mul_neg_addOneDiff_poissonPseudoInvOU hF hF0 hΔ,
      hdual Δ hΔ, sub_self]
  have hae_D0 : (fun p : X × Measure X ↦ addOneDiff Δ p.1 p.2) =ᵐ[Λ.prod Λ.poissonLaw] 0 :=
    ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      hΔ.integrable_addOneDiff_sq).mp hsq0).mono fun _ hp ↦ sq_eq_zero_iff.mp hp
  have hto0 : hΔ.2.1.toLp Δ = 0 := norm_le_zero_iff.mp (by
    simpa using norm_toLp_le_of_centeredGrad hΔ hΔ0 (g := 0)
      (hae_D0.trans (Lp.coeFn_zero ℝ 2 (Λ.prod Λ.poissonLaw)).symm))
  refine ⟨?_, hae_D0.mono fun p hp ↦ sub_eq_zero.mp ((addOneDiff_sub H L p.1 p.2).symm.trans hp)⟩
  filter_upwards [hΔ.2.1.coeFn_toLp, Lp.coeFn_zero ℝ 2 Λ.poissonLaw] with μ hμ1 hμ2
  rw [hto0] at hμ1; exact sub_eq_zero.mp (hμ1.symm.trans hμ2)

/-- **Poisson Malliavin–Stein weight** `⟨DF, -D L⁻¹ F⟩_{L²(Λ)}(μ)`. -/
def poissonSteinWeight (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) (μ : Measure X) : ℝ :=
  ∫ x, addOneDiff F x μ * (-addOneDiff (poissonPseudoInvOU Λ F) x μ) ∂Λ

/-- Definitional expansion of `ProbabilityTheory.poissonSteinWeight`. -/
lemma poissonSteinWeight_def (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) :
    poissonSteinWeight Λ F = fun μ ↦
      ∫ x, addOneDiff F x μ * (-addOneDiff (poissonPseudoInvOU Λ F) x μ) ∂Λ := by rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.poissonSteinWeight`. -/
@[simp, grind =]
theorem poissonSteinWeight_apply (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ)
    (μ : Measure X) : poissonSteinWeight Λ F μ =
      ∫ x, addOneDiff F x μ * (-addOneDiff (poissonPseudoInvOU Λ F) x μ) ∂Λ := by rfl

/-- Measurability of `poissonSteinWeight Λ F` when `F` is measurable. -/
theorem measurable_poissonSteinWeight {Λ : Measure X} [SigmaFinite Λ] {F : Measure X → ℝ}
    (hF : Measurable F) : Measurable (poissonSteinWeight Λ F) :=
  (((Measurable.addOneDiff hF).mul
    (Measurable.addOneDiff (measurable_poissonPseudoInvOU Λ F)).neg).stronglyMeasurable
    |>.integral_prod_left').measurable

/-- `L¹(Λ.poissonLaw)` integrability of `poissonSteinWeight Λ F` for `F ∈ InPoissonSobolev Λ`. -/
theorem integrable_poissonSteinWeight {Λ : Measure X} [SigmaFinite Λ] {F : Measure X → ℝ}
    (hF : InPoissonSobolev Λ F) : Integrable (poissonSteinWeight Λ F) Λ.poissonLaw :=
  (hF.2.2.integrable_mul (inPoissonSobolev_poissonPseudoInvOU Λ F).2.2.neg).integral_prod_right

/-- Expectation of `poissonSteinWeight Λ F` equals `Var[F; Λ.poissonLaw]`. -/
theorem integral_poissonSteinWeight_eq_variance {Λ : Measure X} [SigmaFinite Λ]
    {F : Measure X → ℝ} (hF : InPoissonSobolev Λ F) :
    ∫ μ, poissonSteinWeight Λ F μ ∂Λ.poissonLaw = Var[F; Λ.poissonLaw] := by
  have hint : Integrable (fun p : X × Measure X ↦
      addOneDiff F p.1 p.2 * (-addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2))
      (Λ.prod Λ.poissonLaw) :=
    hF.2.2.integrable_mul (inPoissonSobolev_poissonPseudoInvOU Λ F).2.2.neg
  simp_rw [poissonSteinWeight_apply]
  rw [← integral_prod_symm _ hint, (hasPoissonPseudoInvOU_poissonPseudoInvOU hF.2.1).2.2 F hF,
    variance_eq_sub hF.2.1, show (fun μ ↦ (F μ - ∫ ν, F ν ∂Λ.poissonLaw) * F μ) =
      fun μ ↦ F μ ^ 2 - (∫ ν, F ν ∂Λ.poissonLaw) * F μ from funext fun _ ↦ by ring,
    integral_sub hF.2.1.integrable_sq (hF.integrable.const_mul _), integral_const_mul, ← sq,
    show (fun a ↦ F a ^ 2) = F ^ 2 from funext fun a ↦ (Pi.pow_apply F 2 a).symm]

private lemma integral_mul_integral_sub {Λ : Measure X} [SigmaFinite Λ]
    {g : X → ℝ} (hg : Measurable g) (hgi : Integrable g Λ) (hg2 : MemLp g 2 Λ)
    {G : Measure X → ℝ} (hG : InPoissonSobolev Λ G) :
    ∫ p : X × Measure X, addOneDiff G p.1 p.2 * g p.1 ∂(Λ.prod Λ.poissonLaw) =
      ∫ μ, G μ * ((∫ x, g x ∂μ) - ∫ x, g x ∂Λ) ∂Λ.poissonLaw := by
  have hp := isPoissonRandomMeasure_poissonLaw Λ
  have hgp_L1 : Integrable (fun p : X × Measure X ↦ g p.1) (Λ.prod Λ.poissonLaw) :=
    (hgi.mul_prod (integrable_const (1 : ℝ))).congr
      (Filter.Eventually.of_forall fun p ↦ mul_one (g p.1))
  have hGg : Integrable (fun p : X × Measure X ↦ G p.2 * g p.1) (Λ.prod Λ.poissonLaw) :=
    (hgi.mul_prod hG.integrable).congr (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hDGg : Integrable (fun p : X × Measure X ↦ addOneDiff G p.1 p.2 * g p.1)
      (Λ.prod Λ.poissonLaw) := hG.2.2.integrable_mul
    (hg2.comp_measurePreserving (measurePreserving_fst (μ := Λ) (ν := Λ.poissonLaw)))
  have hGadd : Integrable (fun p : X × Measure X ↦ G (p.2 + Measure.dirac p.1) * g p.1)
      (Λ.prod Λ.poissonLaw) := (hGg.add hDGg).congr
    (Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.add_apply, addOneDiff_apply]; ring)
  have hkab := (hp.integral_mul_poissonKabanovInt hG.1 (hg.comp measurable_fst) hgp_L1 hGadd hGg).2
  simp only [id_eq, poissonKabanovInt_apply, Function.comp_apply] at hkab
  exact (integral_prod _ hDGg).trans hkab.symm

/-- On centered linear Poisson functionals `F_g`, `poissonPseudoInvOU Λ F_g = -F_g` a.e. -/
theorem poissonPseudoInvOU_integral_sub_ae_eq {Λ : Measure X} [SigmaFinite Λ]
    {g : X → ℝ} (hg : Measurable g) (hgi : Integrable g Λ) (hg2 : MemLp g 2 Λ) :
    let F : Measure X → ℝ := fun μ ↦ (∫ x, g x ∂μ) - ∫ x, g x ∂Λ
    poissonPseudoInvOU Λ F =ᵐ[Λ.poissonLaw] (fun μ ↦ -F μ) ∧
      (fun p : X × Measure X ↦ addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2)
        =ᵐ[Λ.prod Λ.poissonLaw] fun p ↦ -g p.1 := by
  intro F; have hp := isPoissonRandomMeasure_poissonLaw Λ
  obtain ⟨hF, hae_D⟩ := inPoissonSobolev_integral_sub hg hgi hg2
  have hint_g : Integrable (fun μ : Measure X ↦ ∫ x, g x ∂μ) Λ.poissonLaw :=
    hp.integrable_integral hg hgi
  have hmean : ∫ μ, (∫ x, g x ∂μ) ∂Λ.poissonLaw = ∫ x, g x ∂Λ := hp.integral_integral_eq hg hgi
  have hF0 : ∫ μ, F μ ∂Λ.poissonLaw = 0 := by
    dsimp only [F]; rw [integral_sub hint_g (integrable_const _), hmean,
      integral_const, probReal_univ, one_smul, sub_self]
  have hH0 : ∫ μ, -F μ ∂Λ.poissonLaw = 0 := by simp [integral_neg, hF0]
  have hdual (G : Measure X → ℝ) (hG : InPoissonSobolev Λ G) :
      ∫ p : X × Measure X, addOneDiff G p.1 p.2 * (-addOneDiff (fun μ ↦ -F μ) p.1 p.2)
        ∂(Λ.prod Λ.poissonLaw) = ∫ μ, G μ * F μ ∂Λ.poissonLaw := by
    have hae_mul : (fun p : X × Measure X ↦
        addOneDiff G p.1 p.2 * (-addOneDiff (fun μ ↦ -F μ) p.1 p.2))
        =ᵐ[Λ.prod Λ.poissonLaw] fun p ↦ addOneDiff G p.1 p.2 * g p.1 :=
      hae_D.mono fun p hp ↦ by dsimp only; rw [addOneDiff_neg, neg_neg]; exact congrArg _ hp
    rw [integral_congr_ae hae_mul]; exact integral_mul_integral_sub hg hgi hg2 hG
  obtain ⟨h1, h2⟩ := poissonPseudoInvOU_ae_eq_of_duality hF.2.1 hF0 hF.neg hH0 hdual
  refine ⟨h1.symm, h2.symm.trans ?_⟩
  filter_upwards [hae_D] with p hp; rw [addOneDiff_neg]; exact congrArg Neg.neg hp

/-- On centered linear Poisson functionals `F_g`, `poissonSteinWeight Λ F_g = ∫ g² ∂Λ` a.e. -/
theorem poissonSteinWeight_integral_sub_ae_eq {Λ : Measure X} [SigmaFinite Λ]
    {g : X → ℝ} (hg : Measurable g) (hgi : Integrable g Λ) (hg2 : MemLp g 2 Λ) :
    poissonSteinWeight Λ (fun μ ↦ (∫ x, g x ∂μ) - ∫ x, g x ∂Λ)
      =ᵐ[Λ.poissonLaw] fun _ ↦ ∫ x, g x ^ 2 ∂Λ := by
  let F : Measure X → ℝ := fun μ ↦ (∫ x, g x ∂μ) - ∫ x, g x ∂Λ
  have hae_prod : (fun p : X × Measure X ↦
      addOneDiff F p.1 p.2 * (-addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2))
      =ᵐ[Λ.prod Λ.poissonLaw] fun p ↦ g p.1 ^ 2 := by
    filter_upwards [(inPoissonSobolev_integral_sub hg hgi hg2).2,
      (poissonPseudoInvOU_integral_sub_ae_eq hg hgi hg2).2] with p hp1 hp2
    rw [hp1, hp2]; ring
  have hae_swap := (Measure.measurePreserving_swap (μ := Λ.poissonLaw) (ν := Λ)
    |>.quasiMeasurePreserving).ae_eq_comp hae_prod
  filter_upwards [Measure.ae_ae_eq_curry_of_prod hae_swap] with μ hμ
  exact integral_congr_ae hμ

end PseudoInverseOU

/-! ### 3. Poisson Skorokhod Divergence -/

section SkorokhodDivergence
variable {X : Type*} [MeasurableSpace X]

/-- Adjoint Skorokhod divergence relation `K = δ(u)` on `Λ.prod Λ.poissonLaw`. -/
def HasPoissonSkorokhodDiv (Λ : Measure X) [SigmaFinite Λ]
    (u : X × Measure X → ℝ) (K : Measure X → ℝ) : Prop :=
  Measurable u ∧ MemLp u 2 (Λ.prod Λ.poissonLaw) ∧ Measurable K ∧ MemLp K 2 Λ.poissonLaw ∧
    ∀ G : Measure X → ℝ, InPoissonSobolev Λ G →
      ∫ p : X × Measure X, addOneDiff G p.1 p.2 * u p ∂(Λ.prod Λ.poissonLaw) =
        ∫ μ, G μ * K μ ∂Λ.poissonLaw

/-- Definitional expansion of `ProbabilityTheory.HasPoissonSkorokhodDiv`. -/
lemma hasPoissonSkorokhodDiv_def (Λ : Measure X) [SigmaFinite Λ]
    (u : X × Measure X → ℝ) (K : Measure X → ℝ) :
    HasPoissonSkorokhodDiv Λ u K = (Measurable u ∧ MemLp u 2 (Λ.prod Λ.poissonLaw) ∧
      Measurable K ∧ MemLp K 2 Λ.poissonLaw ∧
      ∀ G : Measure X → ℝ, InPoissonSobolev Λ G →
        ∫ p : X × Measure X, addOneDiff G p.1 p.2 * u p ∂(Λ.prod Λ.poissonLaw) =
          ∫ μ, G μ * K μ ∂Λ.poissonLaw) := by rfl

/-- Logical characterization of `ProbabilityTheory.HasPoissonSkorokhodDiv`. -/
@[grind =]
theorem hasPoissonSkorokhodDiv_iff {Λ : Measure X} [SigmaFinite Λ]
    {u : X × Measure X → ℝ} {K : Measure X → ℝ} :
    HasPoissonSkorokhodDiv Λ u K ↔ Measurable u ∧ MemLp u 2 (Λ.prod Λ.poissonLaw) ∧
      Measurable K ∧ MemLp K 2 Λ.poissonLaw ∧
      ∀ G : Measure X → ℝ, InPoissonSobolev Λ G →
        ∫ p : X × Measure X, addOneDiff G p.1 p.2 * u p ∂(Λ.prod Λ.poissonLaw) =
          ∫ μ, G μ * K μ ∂Λ.poissonLaw := by rfl

namespace HasPoissonSkorokhodDiv
variable {Λ : Measure X} [SigmaFinite Λ] {u u' : X × Measure X → ℝ} {K K' : Measure X → ℝ}
/-- Every Skorokhod divergence has zero expectation under `Λ.poissonLaw`. -/
theorem integral_eq_zero (h : HasPoissonSkorokhodDiv Λ u K) : ∫ μ, K μ ∂Λ.poissonLaw = 0 := by
  simpa [addOneDiff_const] using (h.2.2.2.2 (fun _ ↦ 1) (InPoissonSobolev.const 1)).symm

/-- Almost-everywhere congruence in `u` for `HasPoissonSkorokhodDiv`. -/
theorem congr_u (h : HasPoissonSkorokhodDiv Λ u K) (hu' : Measurable u')
    (hae : u =ᵐ[Λ.prod Λ.poissonLaw] u') : HasPoissonSkorokhodDiv Λ u' K :=
  ⟨hu', h.2.1.ae_eq hae, h.2.2.1, h.2.2.2.1, fun G hG ↦ by
    rw [← h.2.2.2.2 G hG]
    exact integral_congr_ae (hae.symm.mono fun p hp ↦ by dsimp only; rw [hp])⟩

/-- Almost-everywhere congruence in `K` for `HasPoissonSkorokhodDiv`. -/
theorem congr_K (h : HasPoissonSkorokhodDiv Λ u K) (hK' : Measurable K')
    (hae : K =ᵐ[Λ.poissonLaw] K') : HasPoissonSkorokhodDiv Λ u K' :=
  ⟨h.1, h.2.1, hK', h.2.2.2.1.ae_eq hae, fun G hG ↦ by
    rw [h.2.2.2.2 G hG]; exact integral_congr_ae (hae.mono fun μ hμ ↦ by dsimp only; rw [hμ])⟩
end HasPoissonSkorokhodDiv

/-- Domain predicate `u ∈ Dom(δ)` of the Poisson Skorokhod divergence. -/
def InPoissonDivDomain (Λ : Measure X) [SigmaFinite Λ] (u : X × Measure X → ℝ) : Prop :=
  ∃ K : Measure X → ℝ, HasPoissonSkorokhodDiv Λ u K

/-- Definitional expansion of `ProbabilityTheory.InPoissonDivDomain`. -/
lemma inPoissonDivDomain_def (Λ : Measure X) [SigmaFinite Λ] (u : X × Measure X → ℝ) :
    InPoissonDivDomain Λ u = ∃ K : Measure X → ℝ, HasPoissonSkorokhodDiv Λ u K := by rfl

/-- Logical characterization of `ProbabilityTheory.InPoissonDivDomain`. -/
@[grind =]
theorem inPoissonDivDomain_iff {Λ : Measure X} [SigmaFinite Λ] {u : X × Measure X → ℝ} :
    InPoissonDivDomain Λ u ↔ ∃ K : Measure X → ℝ, HasPoissonSkorokhodDiv Λ u K := by rfl

/-- **Poisson Skorokhod divergence `δ(u)`** on `Λ.prod Λ.poissonLaw`. -/
def poissonSkorokhodDiv (Λ : Measure X) [SigmaFinite Λ]
    (u : X × Measure X → ℝ) : Measure X → ℝ := by
  classical exact if h : InPoissonDivDomain Λ u then Exists.choose (inPoissonDivDomain_iff.mp h)
    else 0

/-- Definitional expansion of `ProbabilityTheory.poissonSkorokhodDiv`. -/
lemma poissonSkorokhodDiv_def (Λ : Measure X) [SigmaFinite Λ] (u : X × Measure X → ℝ) :
    poissonSkorokhodDiv Λ u = (by
      classical exact if h : InPoissonDivDomain Λ u then
        Exists.choose (inPoissonDivDomain_iff.mp h) else 0) := by rfl

/-- `poissonSkorokhodDiv Λ u` satisfies `HasPoissonSkorokhodDiv` when `InPoissonDivDomain Λ u`. -/
theorem InPoissonDivDomain.hasPoissonSkorokhodDiv {Λ : Measure X} [SigmaFinite Λ]
    {u : X × Measure X → ℝ} (h : InPoissonDivDomain Λ u) :
    HasPoissonSkorokhodDiv Λ u (poissonSkorokhodDiv Λ u) := by
  classical rw [poissonSkorokhodDiv_def, dite_eq_left_of_eq_true (eq_true h)]
  exact Exists.choose_spec (inPoissonDivDomain_iff.mp h)

/-- Fundamental identity `δ(-D L⁻¹ F) = F` for every centered measurable `F ∈ L²(Λ.poissonLaw)`. -/
theorem hasPoissonSkorokhodDiv_neg_addOneDiff_poissonPseudoInvOU
    {Λ : Measure X} [SigmaFinite Λ] {F : Measure X → ℝ}
    (hFm : Measurable F) (hF : MemLp F 2 Λ.poissonLaw) (hF0 : ∫ μ, F μ ∂Λ.poissonLaw = 0) :
    HasPoissonSkorokhodDiv Λ
      (fun p : X × Measure X ↦ -addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2) F :=
  ⟨(Measurable.addOneDiff (measurable_poissonPseudoInvOU Λ F)).neg,
    (inPoissonSobolev_poissonPseudoInvOU Λ F).2.2.neg, hFm, hF,
    fun _ hG ↦ integral_addOneDiff_mul_neg_addOneDiff_poissonPseudoInvOU hF hF0 hG⟩

/-- Every deterministic integrand `(x, μ) ↦ g x` with `g ∈ L¹(Λ) ∩ L²(Λ)` has divergence `F_g`. -/
theorem hasPoissonSkorokhodDiv_fst {Λ : Measure X} [SigmaFinite Λ]
    {g : X → ℝ} (hg : Measurable g) (hgi : Integrable g Λ) (hg2 : MemLp g 2 Λ) :
    HasPoissonSkorokhodDiv Λ (fun p ↦ g p.1) (fun μ ↦ (∫ x, g x ∂μ) - ∫ x, g x ∂Λ) := by
  have hF := (inPoissonSobolev_integral_sub hg hgi hg2).1
  exact ⟨hg.comp measurable_fst,
    hg2.comp_measurePreserving (measurePreserving_fst (μ := Λ) (ν := Λ.poissonLaw)),
    hF.1, hF.2.1, fun _ hG ↦ integral_mul_integral_sub hg hgi hg2 hG⟩

end SkorokhodDivergence

/-! ### 4. Lachièze-Rey–Peccati–Yang Decomposition and Uniform Berry–Esseen Bound -/

section SteinDecomposition
variable {X : Type*} [MeasurableSpace X]

private lemma lipschitzWith_ramp (z : ℝ) (n : ℕ) :
    LipschitzWith (max 0 (max 0 ⟨(n : ℝ) + 1, by positivity⟩))
      (fun w : ℝ ↦ max 0 (min 1 (((n : ℝ) + 1) * (w - z)))) := by
  refine (LipschitzWith.const 0).max ((LipschitzWith.const 1).min ?_)
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  change |((n : ℝ) + 1) * (a - z) - ((n : ℝ) + 1) * (b - z)| ≤ ((n : ℝ) + 1) * |a - b|
  rw [show ((n : ℝ) + 1) * (a - z) - ((n : ℝ) + 1) * (b - z) = ((n : ℝ) + 1) * (a - b) by ring,
    abs_mul, abs_of_pos (by positivity)]

private lemma monotone_ramp (z : ℝ) (n : ℕ) :
    Monotone (fun w : ℝ ↦ max 0 (min 1 (((n : ℝ) + 1) * (w - z)))) := fun _ _ hab ↦
  max_le_max_left 0 (min_le_min_left 1
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hab z) (by positivity)))

private lemma eventually_ramp_eq_indicator_Ioi (z w : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      max (0 : ℝ) (min 1 (((n : ℝ) + 1) * (w - z))) = (Ioi z).indicator (1 : ℝ → ℝ) w := by
  rcases le_or_gt w z with hw | hw
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    have hnp : ((n : ℝ) + 1) * (w - z) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hw)
    rw [indicator_of_notMem (by simp [hw]), min_eq_right (hnp.trans zero_le_one), max_eq_left hnp]
  · have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (w - z)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const (sub_pos.mpr hw)
    filter_upwards [ht.eventually_ge_atTop 1] with n hn
    rw [indicator_of_mem (mem_Ioi.mpr hw), Pi.one_apply, min_eq_left hn, max_eq_right zero_le_one]

private lemma addOneDiff_comp_monotone_mul_nonneg {ψ : ℝ → ℝ} (hψ : Monotone ψ)
    (F : Measure X → ℝ) (W : X × Measure X → ℝ) (p : X × Measure X) :
    0 ≤ addOneDiff (fun ρ ↦ ψ (F ρ)) p.1 p.2 * (addOneDiff F p.1 p.2 * |W p|) := by
  simp only [addOneDiff_apply]
  have hm : 0 ≤ (ψ (F (p.2 + Measure.dirac p.1)) - ψ (F p.2)) *
      (F (p.2 + Measure.dirac p.1) - F p.2) := by
    rcases le_total (F p.2) (F (p.2 + Measure.dirac p.1)) with h | h
    · exact mul_nonneg (sub_nonneg.mpr (hψ h)) (sub_nonneg.mpr h)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hψ h)) (sub_nonpos.mpr h)
  exact (mul_nonneg hm (abs_nonneg _)).trans_eq (by ring)

private lemma integral_abs_steinRemainder_le {Λ : Measure X} [SigmaFinite Λ]
    {F K : Measure X → ℝ} (hF : InPoissonSobolev Λ F)
    (hdiv : HasPoissonSkorokhodDiv Λ
      (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) K) (z : ℝ) :
    ∫ p : X × Measure X, |(steinIndicatorDeriv z (F p.2) * addOneDiff F p.1 p.2 -
        addOneDiff (fun ρ ↦ steinIndicatorSol z (F ρ)) p.1 p.2) *
        (-addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2)| ∂(Λ.prod Λ.poissonLaw) ≤
      ∫ μ, steinUpperFactor z (F μ) * K μ ∂Λ.poissonLaw := by
  let ν := Λ.prod Λ.poissonLaw
  let W : X × Measure X → ℝ := fun p ↦ addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2
  let u : X × Measure X → ℝ := fun p ↦ addOneDiff F p.1 p.2 * |W p|
  let R : X × Measure X → ℝ := fun p ↦
    |(steinIndicatorDeriv z (F p.2) * addOneDiff F p.1 p.2 -
        addOneDiff (fun ρ ↦ steinIndicatorSol z (F ρ)) p.1 p.2) * (-W p)|
  let A : X × Measure X → ℝ := fun p ↦
    addOneDiff (fun ρ ↦ F ρ * steinIndicatorSol z (F ρ)) p.1 p.2 * u p
  let B : X × Measure X → ℝ := fun p ↦
    addOneDiff (fun ρ ↦ (Ioi z).indicator (1 : ℝ → ℝ) (F ρ)) p.1 p.2 * u p
  have hFz_sob := hF.mul_steinIndicatorSol z
  have hA_int : Integrable A ν := hFz_sob.2.2.integrable_mul hdiv.2.1
  have hR_m : Measurable R := continuous_abs.measurable.comp <|
    ((((measurable_steinIndicatorDeriv z).comp (hF.1.comp measurable_snd)).mul
      (Measurable.addOneDiff hF.1)).sub
      (Measurable.addOneDiff (hF.steinIndicatorSol z).1)).mul
      (Measurable.addOneDiff (measurable_poissonPseudoInvOU Λ F)).neg
  have hB_m : Measurable B := (Measurable.addOneDiff
    ((measurable_const.indicator measurableSet_Ioi).comp hF.1)).mul hdiv.1
  have hmono_Ioi : Monotone ((Ioi z).indicator (1 : ℝ → ℝ)) := fun a b hab ↦ by
    by_cases ha : z < a
    · simp [mem_Ioi.mpr ha, mem_Ioi.mpr (ha.trans_le hab)]
    · by_cases hb : z < b <;> simp [ha, hb]
  have hB_nonneg (p : X × Measure X) : 0 ≤ B p :=
    addOneDiff_comp_monotone_mul_nonneg hmono_Ioi F W p
  have hR_le_AB (p : X × Measure X) : R p ≤ A p + B p := by
    have hmul := mul_le_mul_of_nonneg_right
      (abs_steinIndicatorSol_sub_steinIndicatorDeriv_mul_le z (F (p.2 + Measure.dirac p.1)) (F p.2))
      (abs_nonneg (W p))
    have hlhs_eq : R p = |steinIndicatorSol z (F (p.2 + Measure.dirac p.1)) -
        steinIndicatorSol z (F p.2) - steinIndicatorDeriv z (F p.2) * addOneDiff F p.1 p.2| *
        |W p| := by
      simp only [R, W, addOneDiff_apply]; rw [abs_mul, abs_neg, ← abs_neg]; congr 2; ring
    have hrhs_eq : (steinUpperFactor z (F (p.2 + Measure.dirac p.1)) - steinUpperFactor z (F p.2)) *
        addOneDiff F p.1 p.2 * |W p| = A p + B p := by
      simp only [A, B, u, W, steinUpperFactor_apply, addOneDiff_apply]; ring
    rw [hlhs_eq, ← hrhs_eq]; simpa only [addOneDiff_apply] using hmul
  let φ : ℕ → ℝ → ℝ := fun n w ↦ max 0 (min 1 (((n : ℝ) + 1) * (w - z)))
  let Bn : ℕ → X × Measure X → ℝ := fun n p ↦ addOneDiff (fun ρ ↦ φ n (F ρ)) p.1 p.2 * u p
  have hφ_sob (n : ℕ) : InPoissonSobolev Λ (fun ρ ↦ φ n (F ρ)) :=
    hF.comp_lipschitzWith (lipschitzWith_ramp z n)
  have hBn_nonneg (n : ℕ) (p : X × Measure X) : 0 ≤ Bn n p :=
    addOneDiff_comp_monotone_mul_nonneg (monotone_ramp z n) F W p
  have hliminf_pt (p : X × Measure X) :
      ENNReal.ofReal (B p) = liminf (fun n ↦ ENNReal.ofReal (Bn n p)) atTop := by
    have hev : ∀ᶠ n in atTop, ENNReal.ofReal (Bn n p) = ENNReal.ofReal (B p) := by
      filter_upwards [eventually_ramp_eq_indicator_Ioi z (F (p.2 + Measure.dirac p.1)),
        eventually_ramp_eq_indicator_Ioi z (F p.2)] with n hn1 hn2
      simp only [Bn, B, φ, addOneDiff_apply, hn1, hn2]
    exact ((Filter.liminf_congr hev).trans (liminf_const _)).symm
  have hK_int : Integrable K Λ.poissonLaw := hdiv.2.2.2.1.integrable one_le_two
  have hdct : Tendsto (fun n ↦ ∫ μ, φ n (F μ) * K μ ∂Λ.poissonLaw) atTop
      (nhds (∫ μ, (Ioi z).indicator (1 : ℝ → ℝ) (F μ) * K μ ∂Λ.poissonLaw)) := by
    refine tendsto_integral_of_dominated_convergence (fun μ ↦ |K μ|)
      (fun n ↦ ((hφ_sob n).1.mul hdiv.2.2.1).aestronglyMeasurable) hK_int.abs
      (fun n ↦ Filter.Eventually.of_forall fun μ ↦ ?_) (Filter.Eventually.of_forall fun μ ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_left _ _)]
      exact (mul_le_mul_of_nonneg_right (max_le zero_le_one (min_le_left _ _))
        (abs_nonneg _)).trans_eq (one_mul _)
    · obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (eventually_ramp_eq_indicator_Ioi z (F μ))
      exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by dsimp only [φ]; rw [hN n hn]
  have hBn_int (n : ℕ) : Integrable (Bn n) ν := (hφ_sob n).2.2.integrable_mul hdiv.2.1
  have hBn_m (n : ℕ) : Measurable (fun p ↦ ENNReal.ofReal (Bn n p)) :=
    ((Measurable.addOneDiff (hφ_sob n).1).mul hdiv.1).ennreal_ofReal
  have hl_fatou : ∫⁻ p, ENNReal.ofReal (B p) ∂ν ≤
      ENNReal.ofReal (∫ μ, (Ioi z).indicator (1 : ℝ → ℝ) (F μ) * K μ ∂Λ.poissonLaw) := by
    simp_rw [hliminf_pt]; refine (lintegral_liminf_le hBn_m).trans ?_
    have heq_n (n : ℕ) : ∫⁻ p, ENNReal.ofReal (Bn n p) ∂ν =
        ENNReal.ofReal (∫ μ, φ n (F μ) * K μ ∂Λ.poissonLaw) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hBn_int n)
        (Filter.Eventually.of_forall (hBn_nonneg n)), hdiv.2.2.2.2 _ (hφ_sob n)]
    simp_rw [heq_n]; exact ((ENNReal.continuous_ofReal.tendsto _).comp hdct).liminf_eq.le
  have hB_int : Integrable B ν := ⟨hB_m.aestronglyMeasurable, (lintegral_congr fun p ↦ by
    rw [← ofReal_norm, Real.norm_of_nonneg (hB_nonneg p)]).trans_lt
      (hl_fatou.trans_lt ENNReal.ofReal_lt_top)⟩
  have hB_le : ∫ p, B p ∂ν ≤ ∫ μ, (Ioi z).indicator (1 : ℝ → ℝ) (F μ) * K μ ∂Λ.poissonLaw := by
    have hnn : 0 ≤ ∫ μ, (Ioi z).indicator (1 : ℝ → ℝ) (F μ) * K μ ∂Λ.poissonLaw :=
      ge_of_tendsto' hdct fun n ↦ by
        rw [← hdiv.2.2.2.2 _ (hφ_sob n)]; exact integral_nonneg (hBn_nonneg n)
    rw [← ofReal_integral_eq_lintegral_ofReal hB_int
      (Filter.Eventually.of_forall hB_nonneg)] at hl_fatou
    exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hl_fatou
  have hR_int : Integrable R ν := (hA_int.add hB_int).mono' hR_m.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; exact hR_le_AB p)
  have hFK1 : Integrable (fun μ ↦ (F μ * steinIndicatorSol z (F μ)) * K μ) Λ.poissonLaw :=
    hFz_sob.2.1.integrable_mul hdiv.2.2.2.1
  have hFK2 : Integrable (fun μ ↦ (Ioi z).indicator (1 : ℝ → ℝ) (F μ) * K μ) Λ.poissonLaw :=
    hK_int.abs.mono' (((measurable_const.indicator measurableSet_Ioi).comp hF.1).mul
      hdiv.2.2.1).aestronglyMeasurable (Filter.Eventually.of_forall fun μ ↦ by
        rw [Real.norm_eq_abs, abs_mul]; by_cases hμ : z < F μ <;> simp [mem_Ioi, hμ])
  calc ∫ p, R p ∂ν ≤ ∫ p, (A p + B p) ∂ν := integral_mono hR_int (hA_int.add hB_int) hR_le_AB
    _ = (∫ p, A p ∂ν) + ∫ p, B p ∂ν := integral_add hA_int hB_int
    _ ≤ (∫ μ, (F μ * steinIndicatorSol z (F μ)) * K μ ∂Λ.poissonLaw) +
          ∫ μ, (Ioi z).indicator (1 : ℝ → ℝ) (F μ) * K μ ∂Λ.poissonLaw :=
        add_le_add (hdiv.2.2.2.2 _ hFz_sob).le hB_le
    _ = ∫ μ, steinUpperFactor z (F μ) * K μ ∂Λ.poissonLaw := by
        rw [← integral_add hFK1 hFK2]
        exact integral_congr_ae (Filter.Eventually.of_forall fun μ ↦ by
          simp only [steinUpperFactor_apply]; ring)

private lemma integrable_steinUpperFactor_mul {Λ : Measure X} [SigmaFinite Λ]
    {F K : Measure X → ℝ} (hFm : Measurable F) (hKm : Measurable K)
    (hK : MemLp K 2 Λ.poissonLaw) (z : ℝ) :
    Integrable (fun μ ↦ steinUpperFactor z (F μ) * K μ) Λ.poissonLaw :=
  ((hK.integrable one_le_two).abs.const_mul 2).mono'
    (((measurable_steinUpperFactor z).comp hFm).mul hKm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun μ ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_steinUpperFactor_le_two z (F μ)) (abs_nonneg _))

/-- **Exact Lachièze-Rey–Peccati–Yang Poisson Malliavin–Stein decomposition.** -/
theorem abs_measureReal_le_sub_cdf_le_poisson_stein_decomp
    {Λ : Measure X} [SigmaFinite Λ] {F K : Measure X → ℝ}
    (hF : InPoissonSobolev Λ F) (hF0 : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    (hdiv : HasPoissonSkorokhodDiv Λ
      (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) K) (z : ℝ) :
    |(Λ.poissonLaw).real {μ | F μ ≤ z} - cdf (gaussianReal 0 1) z| ≤
        (∫ μ, |steinIndicatorDeriv z (F μ) * (1 - poissonSteinWeight Λ F μ)| ∂Λ.poissonLaw) +
          ∫ μ, steinUpperFactor z (F μ) * K μ ∂Λ.poissonLaw ∧
      |(Λ.poissonLaw).real {μ | F μ ≤ z} - cdf (gaussianReal 0 1) z| ≤
        (∫ μ, |steinIndicatorDeriv z (F μ) * (1 - poissonSteinWeight Λ F μ)| ∂Λ.poissonLaw) +
          ∫ μ, (F μ * steinIndicatorSol z (F μ) - (Iic z).indicator (1 : ℝ → ℝ) (F μ)) * K μ
            ∂Λ.poissonLaw := by
  let P := Λ.poissonLaw; let ν := Λ.prod P
  have hstein := integral_steinIndicatorDeriv_sub_mul_steinIndicatorSol (P := P) hF.1.aemeasurable z
  have hFf_eq : ∫ μ, F μ * steinIndicatorSol z (F μ) ∂P =
      ∫ p : X × Measure X, addOneDiff (fun ρ ↦ steinIndicatorSol z (F ρ)) p.1 p.2 *
        (-addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2) ∂ν := by
    rw [show (fun μ ↦ F μ * steinIndicatorSol z (F μ)) =
      fun μ ↦ steinIndicatorSol z (F μ) * F μ from funext fun _ ↦ mul_comm _ _]
    exact (integral_addOneDiff_mul_neg_addOneDiff_poissonPseudoInvOU
      hF.2.1 hF0 (hF.steinIndicatorSol z)).symm
  have hL := inPoissonSobolev_poissonPseudoInvOU Λ F
  have hprod_deriv : Integrable (fun p : X × Measure X ↦ steinIndicatorDeriv z (F p.2) *
      (addOneDiff F p.1 p.2 * (-addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2))) ν :=
    (hF.2.2.integrable_mul hL.2.2.neg).norm.mono'
      (((measurable_steinIndicatorDeriv z).comp (hF.1.comp measurable_snd)).mul
        ((Measurable.addOneDiff hF.1).mul (Measurable.addOneDiff hL.1).neg)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right (abs_steinIndicatorDeriv_le_one z (F p.2))
          (abs_nonneg _)).trans_eq (one_mul _))
  have hw_eq : ∫ μ, steinIndicatorDeriv z (F μ) * poissonSteinWeight Λ F μ ∂P =
      ∫ p : X × Measure X, steinIndicatorDeriv z (F p.2) *
        (addOneDiff F p.1 p.2 * (-addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2)) ∂ν := by
    rw [integral_prod_symm _ hprod_deriv]
    exact integral_congr_ae (Filter.Eventually.of_forall fun μ ↦ by
      dsimp only; rw [poissonSteinWeight_apply, integral_const_mul])
  have hd_int : Integrable (fun μ ↦ steinIndicatorDeriv z (F μ)) P :=
    Integrable.of_bound ((measurable_steinIndicatorDeriv z).comp hF.1).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun μ ↦ by
        rw [Real.norm_eq_abs]; exact abs_steinIndicatorDeriv_le_one z (F μ))
  have hdw_int : Integrable (fun μ ↦ steinIndicatorDeriv z (F μ) * poissonSteinWeight Λ F μ) P :=
    hprod_deriv.integral_prod_right.congr (Filter.Eventually.of_forall fun μ ↦ by
      dsimp only; rw [poissonSteinWeight_apply, integral_const_mul])
  have hrem_int : Integrable (fun p : X × Measure X ↦
      addOneDiff (fun ρ ↦ steinIndicatorSol z (F ρ)) p.1 p.2 *
        (-addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2)) ν :=
    (hF.steinIndicatorSol z).2.2.integrable_mul hL.2.2.neg
  have hid : P.real {μ | F μ ≤ z} - cdf (gaussianReal 0 1) z =
      (∫ μ, steinIndicatorDeriv z (F μ) * (1 - poissonSteinWeight Λ F μ) ∂P) +
      ∫ p : X × Measure X, (steinIndicatorDeriv z (F p.2) * addOneDiff F p.1 p.2 -
          addOneDiff (fun ρ ↦ steinIndicatorSol z (F ρ)) p.1 p.2) *
        (-addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2) ∂ν := by
    have h1 := (integral_congr_ae (Filter.Eventually.of_forall fun μ ↦ by ring) :
      ∫ μ, steinIndicatorDeriv z (F μ) * (1 - poissonSteinWeight Λ F μ) ∂P =
        ∫ μ, (steinIndicatorDeriv z (F μ) -
          steinIndicatorDeriv z (F μ) * poissonSteinWeight Λ F μ) ∂P).trans
      (integral_sub hd_int hdw_int)
    have h2 := (integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by ring) :
      ∫ p : X × Measure X, (steinIndicatorDeriv z (F p.2) * addOneDiff F p.1 p.2 -
          addOneDiff (fun ρ ↦ steinIndicatorSol z (F ρ)) p.1 p.2) *
        (-addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2) ∂ν =
      ∫ p : X × Measure X, (steinIndicatorDeriv z (F p.2) *
          (addOneDiff F p.1 p.2 * (-addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2)) -
        addOneDiff (fun ρ ↦ steinIndicatorSol z (F ρ)) p.1 p.2 *
          (-addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2)) ∂ν).trans
      (integral_sub hprod_deriv hrem_int)
    rw [hstein, hFf_eq, h1, h2, hw_eq]; ring
  have hb1 : |P.real {μ | F μ ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (∫ μ, |steinIndicatorDeriv z (F μ) * (1 - poissonSteinWeight Λ F μ)| ∂P) +
        ∫ μ, steinUpperFactor z (F μ) * K μ ∂P := by
    rw [hid]; exact (abs_add_le _ _).trans (add_le_add abs_integral_le_integral_abs
      (abs_integral_le_integral_abs.trans (integral_abs_steinRemainder_le hF hdiv z)))
  have hshift_K : ∫ μ, steinUpperFactor z (F μ) * K μ ∂P =
      ∫ μ, (F μ * steinIndicatorSol z (F μ) - (Iic z).indicator (1 : ℝ → ℝ) (F μ)) * K μ ∂P := by
    rw [show (fun μ ↦
        (F μ * steinIndicatorSol z (F μ) - (Iic z).indicator (1 : ℝ → ℝ) (F μ)) * K μ) =
        fun μ ↦ steinUpperFactor z (F μ) * K μ - K μ by
          ext μ; rw [steinUpperFactor_eq_sub_indicator_Iic]; ring,
      integral_sub (integrable_steinUpperFactor_mul hF.1 hdiv.2.2.1 hdiv.2.2.2.1 z)
        (hdiv.2.2.2.1.integrable one_le_two), hdiv.integral_eq_zero, sub_zero]
  exact ⟨hb1, hshift_K ▸ hb1⟩

/-- **Uniform Poisson Malliavin–Stein Berry–Esseen bound.** -/
theorem abs_measureReal_le_sub_cdf_le_poisson_uniform
    {Λ : Measure X} [SigmaFinite Λ] {F K : Measure X → ℝ}
    (hF : InPoissonSobolev Λ F) (hF0 : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    (hdiv : HasPoissonSkorokhodDiv Λ
      (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) K) (z : ℝ) :
    |(Λ.poissonLaw).real {μ | F μ ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (∫ μ, |1 - poissonSteinWeight Λ F μ| ∂Λ.poissonLaw) + 2 * ∫ μ, |K μ| ∂Λ.poissonLaw := by
  have hb := (abs_measureReal_le_sub_cdf_le_poisson_stein_decomp hF hF0 hdiv z).1
  have h1w : Integrable (fun μ ↦ |1 - poissonSteinWeight Λ F μ|) Λ.poissonLaw :=
    ((integrable_const 1).sub (integrable_poissonSteinWeight hF)).abs
  have hm_lhs : Measurable
      (fun μ ↦ |steinIndicatorDeriv z (F μ) * (1 - poissonSteinWeight Λ F μ)|) :=
    continuous_abs.measurable.comp (((measurable_steinIndicatorDeriv z).comp hF.1).mul
      (measurable_const.sub (measurable_poissonSteinWeight hF.1)))
  have hd1 : ∫ μ, |steinIndicatorDeriv z (F μ) * (1 - poissonSteinWeight Λ F μ)| ∂Λ.poissonLaw ≤
      ∫ μ, |1 - poissonSteinWeight Λ F μ| ∂Λ.poissonLaw := by
    refine integral_mono (h1w.mono' hm_lhs.aestronglyMeasurable (Filter.Eventually.of_forall
      fun μ ↦ ?_)) h1w fun μ ↦ ?_
    · rw [Real.norm_eq_abs, abs_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_right (abs_steinIndicatorDeriv_le_one z (F μ))
        (abs_nonneg _)).trans_eq (one_mul _)
    · rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (abs_steinIndicatorDeriv_le_one z (F μ))
        (abs_nonneg _)).trans_eq (one_mul _)
  have hK_abs : Integrable (fun μ ↦ |K μ|) Λ.poissonLaw := (hdiv.2.2.2.1.integrable one_le_two).abs
  have hd2 : ∫ μ, steinUpperFactor z (F μ) * K μ ∂Λ.poissonLaw ≤ 2 * ∫ μ, |K μ| ∂Λ.poissonLaw :=
    (integral_mono (integrable_steinUpperFactor_mul hF.1 hdiv.2.2.1 hdiv.2.2.2.1 z)
      (hK_abs.const_mul 2) fun μ ↦ (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_steinUpperFactor_le_two z (F μ))
          (abs_nonneg _))).trans_eq (integral_const_mul 2 _)
  exact hb.trans (add_le_add hd1 hd2)

/-- Law-transfer uniform Berry–Esseen bound for any Poisson random measure `N` on `(Ω, P)`. -/
theorem abs_measureReal_comp_le_sub_cdf_le_poisson_uniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Measure X}
    {Λ : Measure X} [SigmaFinite Λ] (hp : IsPoissonRandomMeasure P N Λ) {F K : Measure X → ℝ}
    (hF : InPoissonSobolev Λ F) (hF0 : ∫ μ, F μ ∂Λ.poissonLaw = 0)
    (hdiv : HasPoissonSkorokhodDiv Λ
      (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) K) (z : ℝ) :
    |P.real {ω | F (N ω) ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (∫ μ, |1 - poissonSteinWeight Λ F μ| ∂Λ.poissonLaw) + 2 * ∫ μ, |K μ| ∂Λ.poissonLaw := by
  have hlaw : P.real {ω | F (N ω) ≤ z} = (Λ.poissonLaw).real {μ | F μ ≤ z} := by
    rw [← hp.map_eq_poissonLaw, show {μ : Measure X | F μ ≤ z} = F ⁻¹' Iic z from rfl,
      map_measureReal_apply hp.measurable (hF.1 measurableSet_Iic)]; rfl
  rw [hlaw]; exact abs_measureReal_le_sub_cdf_le_poisson_uniform hF hF0 hdiv z

end SteinDecomposition

/-! ### 5. Unit-Rate Non-Vacuity Witness on `[0, 1]` -/

section Witness

/-- Concrete unit-variance Malliavin–Stein witness on `Λ = volume.restrict (Icc 0 1)` with
`F μ = (∫ x, (Icc 0 1).indicator 1 x ∂μ) - 1`. -/
theorem exists_poisson_malliavin_stein_witness_real :
    let Λ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let g : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator 1
    let F : Measure ℝ → ℝ := fun μ ↦ (∫ x, g x ∂μ) - 1
    InPoissonSobolev Λ F ∧ ∫ μ, F μ ∂Λ.poissonLaw = 0 ∧ Var[F; Λ.poissonLaw] = 1 ∧
      poissonPseudoInvOU Λ F =ᵐ[Λ.poissonLaw] (fun μ ↦ -F μ) ∧
      poissonSteinWeight Λ F =ᵐ[Λ.poissonLaw] (fun _ ↦ 1) ∧
      HasPoissonSkorokhodDiv Λ
        (fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) F ∧
      (∀ z : ℝ, InPoissonSobolev Λ (fun μ ↦ F μ * steinIndicatorSol z (F μ))) ∧
      (∀ z : ℝ, |(Λ.poissonLaw).real {μ | F μ ≤ z} - cdf (gaussianReal 0 1) z| ≤
        2 * ∫ μ, |F μ| ∂Λ.poissonLaw) := by
  intro Λ g F
  have hA : MeasurableSet (Icc (0 : ℝ) 1) := measurableSet_Icc
  have hvol : volume (Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  have : Fact (volume (Icc (0 : ℝ) 1) < ∞) := ⟨hvol ▸ ENNReal.one_lt_top⟩
  have hg : Measurable g := measurable_const.indicator hA
  have hg_sq_eq : (fun x ↦ g x ^ 2) = g := by
    ext x; by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [g, hx]
  have hg_int : ∫ x, g x ∂Λ = 1 := by
    simp [Λ, g, integral_indicator hA, Measure.restrict_restrict hA, Measure.real, hvol]
  have hg_L2 : MemLp g 2 Λ := MemLp.of_bound hg.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; by_cases hx : x ∈ Icc (0 : ℝ) 1 <;> simp [g, hx])
  have hg_L1 : Integrable g Λ := hg_L2.integrable one_le_two
  have hF_eq : F = fun μ ↦ (∫ x, g x ∂μ) - ∫ x, g x ∂Λ := by simp [F, hg_int]
  have hsob_pair := inPoissonSobolev_integral_sub (Λ := Λ) hg hg_L1 hg_L2
  rw [← hF_eq] at hsob_pair
  have hp := isPoissonRandomMeasure_poissonLaw Λ
  have hint_eval : Integrable (fun μ : Measure ℝ ↦ ∫ x, g x ∂μ) Λ.poissonLaw :=
    hp.integrable_integral hg hg_L1
  have hmean_eval : ∫ μ : Measure ℝ, (∫ x, g x ∂μ) ∂Λ.poissonLaw = ∫ x, g x ∂Λ :=
    hp.integral_integral_eq hg hg_L1
  have hF0 : ∫ μ, F μ ∂Λ.poissonLaw = 0 := by
    dsimp only [F]; rw [integral_sub hint_eval (integrable_const _), hmean_eval, hg_int]; simp
  have hVar : Var[F; Λ.poissonLaw] = 1 := by
    dsimp only [F]
    rw [variance_sub_const (measurable_integral_measure hg).aestronglyMeasurable,
      show Var[fun μ : Measure ℝ ↦ ∫ x, g x ∂μ; Λ.poissonLaw] = ∫ x, g x ^ 2 ∂Λ from
        hp.variance_integral hg hg_L1 hg_L2.integrable_sq, hg_sq_eq, hg_int]
  have hOU1 : poissonPseudoInvOU Λ F =ᵐ[Λ.poissonLaw] (fun μ ↦ -F μ) := by
    rw [hF_eq]; exact (poissonPseudoInvOU_integral_sub_ae_eq (Λ := Λ) hg hg_L1 hg_L2).1
  have hOU2 : (fun p : ℝ × Measure ℝ ↦ addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2)
      =ᵐ[Λ.prod Λ.poissonLaw] fun p ↦ -g p.1 := by
    rw [hF_eq]; exact (poissonPseudoInvOU_integral_sub_ae_eq (Λ := Λ) hg hg_L1 hg_L2).2
  have hw_ae : poissonSteinWeight Λ F =ᵐ[Λ.poissonLaw] (fun _ ↦ 1) := by
    have hw := poissonSteinWeight_integral_sub_ae_eq (Λ := Λ) hg hg_L1 hg_L2
    rwa [← hF_eq, hg_sq_eq, hg_int] at hw
  have hdiv_fst : HasPoissonSkorokhodDiv Λ (fun p ↦ g p.1) F := by
    rw [hF_eq]; exact hasPoissonSkorokhodDiv_fst hg hg_L1 hg_L2
  have hu_ae : (fun p : ℝ × Measure ℝ ↦ g p.1) =ᵐ[Λ.prod Λ.poissonLaw]
      fun p ↦ addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2| := by
    filter_upwards [hsob_pair.2, hOU2] with p hp1 hp2
    rw [hp1, hp2, abs_neg]; by_cases hx : p.1 ∈ Icc (0 : ℝ) 1 <;> simp [g, hx]
  have hu_meas : Measurable (fun p : ℝ × Measure ℝ ↦
      addOneDiff F p.1 p.2 * |addOneDiff (poissonPseudoInvOU Λ F) p.1 p.2|) :=
    (Measurable.addOneDiff hsob_pair.1.1).mul (continuous_abs.measurable.comp
      (Measurable.addOneDiff (measurable_poissonPseudoInvOU Λ F)))
  have hdiv := hdiv_fst.congr_u hu_meas hu_ae
  refine ⟨hsob_pair.1, hF0, hVar, hOU1, hw_ae, hdiv, fun z ↦ hsob_pair.1.mul_steinIndicatorSol z,
    fun z ↦ ?_⟩
  have hunif := abs_measureReal_le_sub_cdf_le_poisson_uniform hsob_pair.1 hF0 hdiv z
  have hw0 : ∫ μ, |1 - poissonSteinWeight Λ F μ| ∂Λ.poissonLaw = 0 := by
    rw [integral_congr_ae (hw_ae.mono fun μ hμ ↦ show |1 - poissonSteinWeight Λ F μ| = 0 by
      rw [hμ]; simp), integral_zero]
  linarith

end Witness

end ProbabilityTheory
