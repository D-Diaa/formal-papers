module

public import PaperLib.Probability.Concentration.FourthMomentRatio
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import PaperLib.Analysis.Matrix.FractionalPower
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.Probability.Concentration.Bennett
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Sharp Lower-Tail Concentration for Empirical Second-Moment Quadratic Forms

Uniform lower-tail bounds for `n⁻¹ ∑ i, ⟪v, Z_i⟫²` in `EuclideanSpace ℝ ι` under finite fourth
moments and directional nondegeneracy (Oliveira, *Probab. Theory Relat. Fields* 166, 2016),
sharpening the universal constant from `7` to `7 / 2` under standard Lean axioms.
-/

public section
noncomputable section

open Finset InformationTheory MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability (integral_mul_mul_mul_multivariateGaussian
  integral_sq_inner_stdGaussian map_add_smul_multivariateGaussian memLp_inner_stdGaussian)
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

omit [Fintype ι] in
private lemma intCont {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure Ω} {g : Ω → E} (hg : AEMeasurable g μ) (φ : E → ℝ)
    (hφ : Continuous φ) {b : Ω → ℝ} (hb : Integrable b μ) (hle : ∀ ω, ‖φ (g ω)‖ ≤ b ω) :
    Integrable (fun ω ↦ φ (g ω)) μ :=
  hb.mono' (hφ.measurable.comp_aemeasurable hg).aestronglyMeasurable (.of_forall hle)

omit [Fintype ι] in
private lemma intNonneg {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure Ω} {g : Ω → E} (hg : AEMeasurable g μ) (φ : E → ℝ)
    (hφ : Continuous φ) {b : Ω → ℝ} (hb : Integrable b μ) (h0 : ∀ x, 0 ≤ φ x)
    (hle : ∀ ω, φ (g ω) ≤ b ω) : Integrable (fun ω ↦ φ (g ω)) μ :=
  intCont hg φ hφ hb fun ω ↦ (Real.norm_of_nonneg (h0 _)).trans_le (hle ω)

private lemma innerSqLe (u x : EuclideanSpace ℝ ι) : ⟪u, x⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
  simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u x) 2

private lemma expNegLeQuad {y : ℝ} (hy : 0 ≤ y) : Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  have hg x : HasDerivAt (fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)) (-1 + x + Real.exp (-x))
      x := ((((hasDerivAt_id x).const_sub 1).add (by simpa using (hasDerivAt_pow 2 x).div_const 2
        )).sub (by simpa using (hasDerivAt_id x).neg.exp)).congr_deriv (by ring)
  have h0 := (monotone_of_deriv_nonneg (fun x ↦ (hg x).differentiableAt) fun x ↦ by
    rw [(hg x).deriv]; linarith [Real.add_one_le_exp (-x)]) hy
  norm_num at h0; linarith

private lemma combRateLe {d σ t n_r R_sq ε_B lam : ℝ} (hd : 1 ≤ d) (hσ : 0 < σ) (ht : 0 < t)
    (hn : 0 < n_r) (hR : R_sq = d * σ * √(6 * n_r / t))
    (hε : ε_B = d * σ * √(2 * t * n_r) + (2 / 3 : ℝ) * R_sq * t)
    (hl : lam = √((5 / 6 : ℝ) * (d + 2 * t) / (n_r * (43 / 32 : ℝ) * σ ^ 2))) :
    d * σ ^ 2 / R_sq + (4 * d)⁻¹ * (n_r⁻¹ * ε_B) + ((5 / 6 : ℝ) * (d + 2 * t) / (n_r * lam) +
      (lam / 2) * (43 / 16 : ℝ) * σ ^ 2) ≤ (7 / 2 : ℝ) * σ * √((d + 2 * t) / n_r) := by
  subst hR hε hl; set L := d + 2 * t; have hd0 : 0 < d := by linarith
  set l := √((5 / 6 : ℝ) * L / (n_r * (43 / 32 : ℝ) * σ ^ 2))
  have hl0 : 0 < l := Real.sqrt_pos.mpr (by positivity)
  have hl2 : l ^ 2 = (5 / 6 : ℝ) * L / (n_r * (43 / 32 : ℝ) * σ ^ 2) :=
    Real.sq_sqrt (by positivity)
  have h_pac : (5 / 6 : ℝ) * L / (n_r * l) + (l / 2) * (43 / 16 : ℝ) * σ ^ 2 ≤
      (9 / 4 : ℝ) * σ * √(L / n_r) := by
    rw [show (5 / 6 : ℝ) * L / (n_r * l) + (l / 2) * (43 / 16 : ℝ) * σ ^ 2 = l * ((43 / 16 : ℝ) *
      σ ^ 2) by rw [show (5 / 6 : ℝ) * L = l ^ 2 * (n_r * (43 / 32 : ℝ) * σ ^ 2) by
        rw [hl2, div_mul_cancel₀ _ (by positivity)]]; field_simp [hn.ne', hl0.ne']; ring]
    refine le_of_sq_le_sq ?_ (by positivity)
    simp_rw [mul_pow]; rw [hl2, Real.sq_sqrt (by positivity)]
    nlinarith [show 0 ≤ σ ^ 2 * (L / n_r) by positivity, show (5 / 6 : ℝ) * L / (n_r *
      (43 / 32 : ℝ) * σ ^ 2) * ((43 / 16 : ℝ) ^ 2 * (σ ^ 2) ^ 2) = (215 / 48 : ℝ) * (σ ^ 2 *
      (L / n_r)) by field_simp [hn.ne', hσ.ne']; ring]
  have sqr {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) := (sq_eq_sq₀ ha hb).mp h
  have h1 := sqr (by positivity) (by positivity) (show (d * σ ^ 2 / (d * σ * √(6 * n_r / t))) ^ 2 =
    (σ * √(t / (6 * n_r))) ^ 2 by rw [div_pow]; simp only [mul_pow]; rw [Real.sq_sqrt
      (by positivity), Real.sq_sqrt (by positivity)]; field_simp [hd0.ne', hσ.ne', ht.ne', hn.ne'])
  have h2a := sqr (by positivity) (by positivity) (show (√(2 * t * n_r) / n_r) ^ 2 =
    (√(2 * t / n_r)) ^ 2 by rw [div_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]; field_simp [hn.ne'])
  have h2b := sqr (by positivity) (by positivity) (show (√(6 * n_r / t) * t / (6 * n_r)) ^ 2 =
    (√(t / (6 * n_r))) ^ 2 by rw [div_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]; field_simp [ht.ne', hn.ne'])
  have h_six : 2 * √(t / (6 * n_r)) ≤ (2 / 3 : ℝ) * √(2 * t / n_r) := le_of_sq_le_sq (by
    simp only [mul_pow]; rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    linarith [show t / (6 * n_r) = (t / n_r) / 6 by ring,
      show 2 * t / n_r = 2 * (t / n_r) by ring, div_pos ht hn]) (by positivity)
  have h_comb : (4 * d)⁻¹ * (n_r⁻¹ * (d * σ * √(2 * t * n_r) + (2 / 3 : ℝ) * (d * σ *
      √(6 * n_r / t)) * t)) = (1 / 4 : ℝ) * σ * √(2 * t / n_r) + σ * √(t / (6 * n_r)) := by
    rw [← h2a, ← h2b]; field_simp [hd0.ne', hn.ne']; ring
  have := mul_le_mul_of_nonneg_left h_six hσ.le
  have := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (show 2 * t ≤ L by dsimp only [L]; linarith) hn.le)) hσ.le
  linarith [show 0 ≤ σ * √(L / n_r) by positivity]

private lemma normSqEq (x : EuclideanSpace ℝ ι) : ‖x‖ ^ 2 = ∑ j : ι, (x j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [sq]

private lemma norm4LeCard (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 4 ≤ (Fintype.card ι : ℝ) * ∑ j : ι, (x j) ^ 4 := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset ι) (fun _ ↦ (1 : ℝ)) fun j ↦ (x j) ^ 2
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  simpa [show ‖x‖ ^ 4 = (∑ j : ι, (x j) ^ 2) ^ 2 by rw [← normSqEq]; ring,
    show ∀ j : ι, ((x j) ^ 2) ^ 2 = (x j) ^ 4 from fun _ ↦ by ring] using h

private lemma intNorm4 {μ : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι} (hZm : AEMeasurable Z μ)
    (hZ4 : ∀ j : ι, Integrable (fun ω ↦ (Z ω j) ^ 4) μ) : Integrable (fun ω ↦ ‖Z ω‖ ^ 4) μ :=
  intNonneg hZm (fun x ↦ ‖x‖ ^ 4) (by fun_prop) ((integrable_finsetSum univ fun j _ ↦
    hZ4 j).const_mul (Fintype.card ι : ℝ)) (fun _ ↦ by positivity) fun ω ↦ norm4LeCard (Z ω)

private lemma intInner4 {μ : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι} (hZm : AEMeasurable Z μ)
    (hZ4 : ∀ j : ι, Integrable (fun ω ↦ (Z ω j) ^ 4) μ) (v : EuclideanSpace ℝ ι) :
    Integrable (fun ω ↦ ⟪v, Z ω⟫_ℝ ^ 4) μ :=
  intNonneg hZm (fun x ↦ ⟪v, x⟫_ℝ ^ 4) (by fun_prop) ((intNorm4 hZm hZ4).const_mul (‖v‖ ^ 4))
    (fun _ ↦ by positivity) fun ω ↦ by
      simpa only [← pow_mul, mul_pow] using pow_le_pow_left₀ (sq_nonneg _) (innerSqLe v (Z ω)) 2

private lemma intInner2 {μ : Measure Ω} [IsFiniteMeasure μ] {Z : Ω → EuclideanSpace ℝ ι}
    (hZm : AEMeasurable Z μ) (hZ4 : ∀ j : ι, Integrable (fun ω ↦ (Z ω j) ^ 4) μ)
    (v : EuclideanSpace ℝ ι) : Integrable (fun ω ↦ ⟪v, Z ω⟫_ℝ ^ 2) μ :=
  intNonneg hZm (fun x ↦ ⟪v, x⟫_ℝ ^ 2) (by fun_prop) ((integrable_const (1 : ℝ)).add
    (intInner4 hZm hZ4 v)) (fun _ ↦ sq_nonneg _) fun ω ↦ by
      dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (⟪v, Z ω⟫_ℝ ^ 2 - 1)]

private lemma innerSymm [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ ι) : ⟪u, A.toEuclideanLin v⟫_ℝ = ⟪A.toEuclideanLin u, v⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, hA]

private def secMom (μ : Measure Ω) (Z : Ω → EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun j k ↦ ∫ ω, Z ω j * Z ω k ∂μ

private lemma intInner2Eq [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → EuclideanSpace ℝ ι} (hZm : AEMeasurable Z μ)
    (hZ4 : ∀ j : ι, Integrable (fun ω ↦ (Z ω j) ^ 4) μ) (v : EuclideanSpace ℝ ι) :
    ∫ ω, ⟪v, Z ω⟫_ℝ ^ 2 ∂μ = ⟪v, (secMom μ Z).toEuclideanLin v⟫_ℝ := by
  have hc j k : Integrable (fun ω ↦ Z ω j * Z ω k) μ := intCont hZm (fun x ↦ x j * x k)
    (by fun_prop) ((integrable_const (1 : ℝ)).add ((hZ4 j).add (hZ4 k))) fun ω ↦ by
      dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]; nlinarith
        [sq_nonneg (|Z ω j| - |Z ω k|), sq_abs (Z ω j), sq_abs (Z ω k),
          sq_nonneg ((Z ω j) ^ 2 - 1), sq_nonneg ((Z ω k) ^ 2 - 1)]
  have hsq : (fun ω ↦ ⟪v, Z ω⟫_ℝ ^ 2) = fun ω ↦ ∑ j : ι, ∑ k : ι, v j * v k * (Z ω j * Z ω k) :=
    funext fun ω ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq, sum_mul, mul_sum]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [hsq, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ (hc j k).const_mul _,
    PiLp.inner_apply]; refine sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ (hc j k).const_mul _]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    WithLp.ofLp_toLp, secMom, Matrix.of_apply, RCLike.inner_apply, conj_trivial, sum_mul]
  exact sum_congr rfl fun k _ ↦ by rw [integral_const_mul]; ring

private lemma posDefSecMom {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → EuclideanSpace ℝ ι}
    (hZm : AEMeasurable Z μ) (hZ4 : ∀ j : ι, Integrable (fun ω ↦ (Z ω j) ^ 4) μ)
    (hnondeg : ∀ v : EuclideanSpace ℝ ι, μ.real {ω | ⟪v, Z ω⟫_ℝ = 0} = 1 → v = 0) :
    (secMom μ Z).PosDef := by
  classical
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by ext j k; simp [secMom, mul_comm]) fun x hx ↦ ?_
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hdot : star x ⬝ᵥ ((secMom μ Z).mulVec x) = ⟪v, (secMom μ Z).toEuclideanLin v⟫_ℝ := by
    simp only [v, PiLp.inner_apply, dotProduct, star_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, RCLike.inner_apply, conj_trivial]
    exact sum_congr rfl fun i _ ↦ by simp [mul_comm]
  rw [hdot, ← intInner2Eq hZm hZ4 v]
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun heq ↦ ?_
  have hc : μ {ω | ⟪v, Z ω⟫_ℝ = 0}ᶜ = 0 := ae_iff.mp <| ((integral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun _ ↦ sq_nonneg _) (intInner2 hZm hZ4 v)).mp heq.symm).mono fun _ hω ↦
    sq_eq_zero_iff.mp hω
  have hu := measure_union_le (μ := μ) {ω | ⟪v, Z ω⟫_ℝ = 0} {ω | ⟪v, Z ω⟫_ℝ = 0}ᶜ
  rw [union_compl_self, measure_univ, hc, add_zero] at hu
  exact hx (by ext i; exact congr_fun (congr_arg WithLp.ofLp
    (hnondeg v (by simp [Measure.real, le_antisymm prob_le_one hu]))) i)

private def tVec (R_sq : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  if ‖x‖ ^ 2 ≤ R_sq then x else 0

private lemma measTVec (R_sq : ℝ) :
    Measurable (tVec R_sq : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :=
  Measurable.ite (measurableSet_le (continuous_norm.pow 2).measurable measurable_const)
    measurable_id measurable_const

private lemma normTVecLe {R_sq : ℝ} (hR : 0 ≤ R_sq) (x : EuclideanSpace ℝ ι) :
    ‖tVec R_sq x‖ ^ 2 ≤ R_sq := by
  dsimp only [tVec]; split_ifs with h <;> [exact h; simpa]

private lemma innerTVecMono (R_sq : ℝ) (θ x : EuclideanSpace ℝ ι) :
    ⟪θ, tVec R_sq x⟫_ℝ ^ 2 ≤ ⟪θ, x⟫_ℝ ^ 2 := by
  dsimp only [tVec]; split_ifs <;> simp [sq_nonneg]

private lemma intTVec2 {μ : Measure Ω} [IsFiniteMeasure μ] {W : Ω → EuclideanSpace ℝ ι}
    (hWm : AEMeasurable W μ) {R_sq : ℝ} (hR : 0 ≤ R_sq) (u : EuclideanSpace ℝ ι) :
    Integrable (fun ω ↦ ⟪u, tVec R_sq (W ω)⟫_ℝ ^ 2) μ :=
  intNonneg (g := fun ω ↦ tVec R_sq (W ω)) ((measTVec R_sq).comp_aemeasurable hWm)
    (fun x ↦ ⟪u, x⟫_ℝ ^ 2) (by fun_prop) (integrable_const (‖u‖ ^ 2 * R_sq)) (fun _ ↦ sq_nonneg _)
    fun ω ↦ (innerSqLe u _).trans (mul_le_mul_of_nonneg_left (normTVecLe hR _) (sq_nonneg _))

private lemma contIntTVec2 {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → EuclideanSpace ℝ ι}
    (hWm : AEMeasurable W μ) {R_sq : ℝ} (hR : 0 < R_sq) :
    Continuous (fun θ : EuclideanSpace ℝ ι ↦ ∫ ω', ⟪θ, tVec R_sq (W ω')⟫_ℝ ^ 2 ∂μ) := by
  classical
  have hWtm : AEMeasurable (fun ω ↦ tVec R_sq (W ω)) μ := (measTVec R_sq).comp_aemeasurable hWm
  have hWt4 j : Integrable (fun ω ↦ (tVec R_sq (W ω) j) ^ 4) μ := intNonneg hWtm
    (fun x ↦ (x j) ^ 4) (by fun_prop) (integrable_const (R_sq ^ 2)) (fun _ ↦ by positivity)
    fun ω ↦ by
      have hj : (tVec R_sq (W ω) j) ^ 2 ≤ ‖tVec R_sq (W ω)‖ ^ 2 :=
        (normSqEq (tVec R_sq (W ω))).symm ▸ single_le_sum (fun _ _ ↦ sq_nonneg _) (mem_univ j)
      rw [show (tVec R_sq (W ω) j) ^ 4 = ((tVec R_sq (W ω) j) ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg _) (hj.trans (normTVecLe hR.le (W ω))) 2
  rw [show (fun θ : EuclideanSpace ℝ ι ↦ ∫ ω', ⟪θ, tVec R_sq (W ω')⟫_ℝ ^ 2 ∂μ) =
      fun θ ↦ ⟪θ, (secMom μ (fun ω ↦ tVec R_sq (W ω))).toEuclideanLin θ⟫_ℝ from
    funext fun θ ↦ intInner2Eq hWtm hWt4 θ]; fun_prop

private lemma truncBiasLe {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → EuclideanSpace ℝ ι}
    (hWm : AEMeasurable W μ) (hW4 : Integrable (fun ω ↦ ‖W ω‖ ^ 4) μ)
    (hW4u : ∀ u, Integrable (fun ω ↦ ⟪u, W ω⟫_ℝ ^ 4) μ)
    (hW2u : ∀ u, Integrable (fun ω ↦ ⟪u, W ω⟫_ℝ ^ 2) μ)
    (hWvar : ∀ u, ∫ ω, ⟪u, W ω⟫_ℝ ^ 2 ∂μ = ‖u‖ ^ 2) {σ R_sq d_r : ℝ} (hσ : 0 ≤ σ) (hR : 0 < R_sq)
    (hd : 0 ≤ d_r) (hW4th : ∀ u, ∫ ω, ⟪u, W ω⟫_ℝ ^ 4 ∂μ ≤ σ ^ 2 * ‖u‖ ^ 4)
    (hWn4 : ∫ ω, ‖W ω‖ ^ 4 ∂μ ≤ d_r ^ 2 * σ ^ 2) {u : EuclideanSpace ℝ ι} (hu : ‖u‖ = 1) :
    1 - ∫ ω, ⟪u, tVec R_sq (W ω)⟫_ℝ ^ 2 ∂μ ≤ d_r * σ ^ 2 / R_sq := by
  have ht := intTVec2 hWm hR.le u
  have hf2 : Integrable (fun ω ↦ (⟪u, W ω⟫_ℝ ^ 2) ^ 2) μ := by simpa [← pow_mul] using hW4u u
  have hg2 : Integrable (fun ω ↦ (‖W ω‖ ^ 2) ^ 2) μ := by simpa [← pow_mul] using hW4
  have hprod := intNonneg hWm (fun x ↦ R_sq⁻¹ * (⟪u, x⟫_ℝ ^ 2 * ‖x‖ ^ 2)) (by fun_prop)
    ((hf2.add hg2).const_mul R_sq⁻¹) (fun _ ↦ by positivity) fun ω ↦ mul_le_mul_of_nonneg_left
      (by dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (⟪u, W ω⟫_ℝ ^ 2 - ‖W ω‖ ^ 2)])
      (inv_nonneg.mpr hR.le)
  have hdiff : ∫ ω, (⟪u, W ω⟫_ℝ ^ 2 - ⟪u, tVec R_sq (W ω)⟫_ℝ ^ 2) ∂μ ≤
      R_sq⁻¹ * ∫ ω, ⟪u, W ω⟫_ℝ ^ 2 * ‖W ω‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]; refine integral_mono ((hW2u u).sub ht) hprod fun ω ↦ ?_
    dsimp only [tVec]; split_ifs with hle; · simp only [sub_self]; positivity
    · push Not at hle; simp only [inner_zero_right, zero_pow two_ne_zero, sub_zero]
      nlinarith [sq_nonneg ⟪u, W ω⟫_ℝ,
        show 1 ≤ R_sq⁻¹ * ‖W ω‖ ^ 2 by rw [inv_mul_eq_div, one_le_div hR]; exact hle.le]
  have hcs : ∫ ω, ⟪u, W ω⟫_ℝ ^ 2 * ‖W ω‖ ^ 2 ∂μ ≤
      √(∫ ω, ⟪u, W ω⟫_ℝ ^ 4 ∂μ) * √(∫ ω, ‖W ω‖ ^ 4 ∂μ) := by
    simpa only [← pow_mul, show 2 * 2 = 4 from rfl, rpow_two, one_div, sqrt_eq_rpow] using
      integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (.of_forall fun _ ↦ sq_nonneg _) (.of_forall fun _ ↦ sq_nonneg _)
        (by rw [ENNReal.ofReal_ofNat]; exact (memLp_two_iff_integrable_sq
          (((continuous_const.inner continuous_id).pow 2).measurable.comp_aemeasurable
            hWm).aestronglyMeasurable).mpr hf2)
        (by rw [ENNReal.ofReal_ofNat]; exact (memLp_two_iff_integrable_sq ((continuous_norm.pow
          2).measurable.comp_aemeasurable hWm).aestronglyMeasurable).mpr hg2)
  rw [show (1 : ℝ) - ∫ ω, ⟪u, tVec R_sq (W ω)⟫_ℝ ^ 2 ∂μ = ∫ ω, (⟪u, W ω⟫_ℝ ^ 2 -
      ⟪u, tVec R_sq (W ω)⟫_ℝ ^ 2) ∂μ by
    rw [integral_sub (hW2u u) ht, hWvar u, hu]; ring]
  have hs1 := (Real.sqrt_le_sqrt (by simpa [hu] using hW4th u)).trans_eq (Real.sqrt_sq hσ)
  have hs2 : √(∫ ω, ‖W ω‖ ^ 4 ∂μ) ≤ d_r * σ := (Real.sqrt_le_sqrt hWn4).trans_eq
    (by rw [← mul_pow, Real.sqrt_sq (mul_nonneg hd hσ)])
  exact hdiff.trans ((mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul hs1 hs2
    (Real.sqrt_nonneg _) hσ)) (inv_nonneg.mpr hR.le)).trans_eq (by ring))

section
variable [DecidableEq ι]

private lemma mapStdGauss (u : EuclideanSpace ℝ ι) {τ_sq : ℝ} (hτ : 0 ≤ τ_sq) :
    multivariateGaussian u (τ_sq • (1 : Matrix ι ι ℝ)) =
      (stdGaussian (EuclideanSpace ℝ ι)).map (fun g ↦ u + √τ_sq • g) := by
  rw [← multivariateGaussian_zero_one, map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one u
    √τ_sq, smul_zero, add_zero, Real.sq_sqrt hτ]

private lemma intInner2Gauss {u : EuclideanSpace ℝ ι} {τ_sq : ℝ} (v : EuclideanSpace ℝ ι) :
    Integrable (fun θ : EuclideanSpace ℝ ι ↦ ⟪θ, v⟫_ℝ ^ 2)
      (multivariateGaussian u (τ_sq • (1 : Matrix ι ι ℝ))) := ((IsGaussian.memLp_dual _
  (innerSL ℝ v) 2 (by simp)).integrable_norm_pow (by norm_num)).congr (.of_forall fun _ ↦ by
    dsimp only; rw [Real.norm_eq_abs, sq_abs, innerSL_apply_apply, real_inner_comm])

private lemma intInner2GaussEq {u : EuclideanSpace ℝ ι} {τ_sq : ℝ} (hτ : 0 < τ_sq)
    (v : EuclideanSpace ℝ ι) : ∫ θ, ⟪θ, v⟫_ℝ ^ 2 ∂multivariateGaussian u
      (τ_sq • (1 : Matrix ι ι ℝ)) = ⟪u, v⟫_ℝ ^ 2 + τ_sq * ‖v‖ ^ 2 := by
  let τ := √τ_sq; let γ := stdGaussian (EuclideanSpace ℝ ι)
  rw [mapStdGauss u hτ.le, integral_map (by fun_prop) (by fun_prop)]
  have hg2 : Integrable (fun g ↦ 2 * τ * ⟪u, v⟫_ℝ * ⟪g, v⟫_ℝ) γ := ((IsGaussian.integrable_dual γ
    (innerSL ℝ v)).congr (.of_forall fun _ ↦ by simp [real_inner_comm])).const_mul _
  have hg3 : Integrable (fun g ↦ τ ^ 2 * ⟪g, v⟫_ℝ ^ 2) γ := (((memLp_inner_stdGaussian v 2
    (by simp)).integrable_norm_pow (by norm_num)).congr (.of_forall fun _ ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs, real_inner_comm])).const_mul _
  have h12 := integral_add ((integrable_const (⟪u, v⟫_ℝ ^ 2)).add hg2) hg3
  dsimp only [Pi.add_apply] at h12
  rw [show (fun g ↦ ⟪u + τ • g, v⟫_ℝ ^ 2) = fun g ↦ (⟪u, v⟫_ℝ ^ 2 + 2 * τ * ⟪u, v⟫_ℝ * ⟪g, v⟫_ℝ) +
      τ ^ 2 * ⟪g, v⟫_ℝ ^ 2 from funext fun g ↦ by rw [inner_add_left, real_inner_smul_left]; ring,
    h12, integral_add (integrable_const _) hg2, integral_const, probReal_univ, smul_eq_mul,
    one_mul, integral_const_mul, integral_const_mul, show ∫ g, ⟪g, v⟫_ℝ ∂γ = 0 from by
      simpa [γ, real_inner_comm] using integral_strongDual_stdGaussian (innerSL ℝ v),
    show ∫ g, ⟪g, v⟫_ℝ ^ 2 ∂γ = ‖v‖ ^ 2 from by
      simpa only [γ, real_inner_comm] using integral_sq_inner_stdGaussian v, Real.sq_sqrt hτ.le]
  ring

private lemma intNorm4GaussLe [Nonempty ι] {u : EuclideanSpace ℝ ι} (hu : ‖u‖ = 1) :
    let d : ℝ := Fintype.card ι; let τ_sq : ℝ := (4 * d)⁻¹
    ∫ θ, ‖θ‖ ^ 4 ∂multivariateGaussian u (τ_sq • (1 : Matrix ι ι ℝ)) ≤ 43 / 16 := by
  intro d τ_sq; have hd_ge : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr Fintype.card_pos
  have hd_pos := zero_lt_one.trans_le hd_ge
  have hτ_pos : 0 < τ_sq := by dsimp only [τ_sq]; positivity
  let τ := √τ_sq; have hτ_sq : τ ^ 2 = τ_sq := Real.sq_sqrt hτ_pos.le
  let γ := stdGaussian (EuclideanSpace ℝ ι)
  rw [mapStdGauss u hτ_pos.le, integral_map (by fun_prop) (by fun_prop)]
  have hni (p : ℕ) (hp : p ≠ 0) : Integrable (fun g : EuclideanSpace ℝ ι ↦ ‖g‖ ^ p) γ := by
    simpa using (IsGaussian.memLp_id γ (p : ℝ≥0∞) (by simp)).integrable_norm_pow
      (Nat.cast_ne_zero.mpr hp)
  have h_g_norm2 : ∫ g, ‖g‖ ^ 2 ∂γ = d := by
    have hint j : Integrable (fun g ↦ (g j) ^ 2) γ := intNonneg aemeasurable_id
      (fun g : EuclideanSpace ℝ ι ↦ (g j) ^ 2) (by fun_prop) (hni 2 (by norm_num))
      (fun _ ↦ sq_nonneg _) fun g ↦ (normSqEq g).symm ▸ single_le_sum (fun _ _ ↦ sq_nonneg _)
        (mem_univ j)
    rw [show (fun g : EuclideanSpace ℝ ι ↦ ‖g‖ ^ 2) = fun g ↦ ∑ j : ι, (g j) ^ 2 from
      funext normSqEq, integral_finsetSum _ fun j _ ↦ hint j]
    simp [show ∀ j : ι, ∫ g, (g j) ^ 2 ∂γ = 1 from fun j ↦ by
      simpa [EuclideanSpace.inner_single_left] using
        integral_sq_inner_stdGaussian (EuclideanSpace.single j (1 : ℝ)), d]
  have h_g_norm4 : ∫ g, ‖g‖ ^ 4 ∂γ = d ^ 2 + 2 * d := by
    have h_jk j k : Integrable (fun g ↦ (g j) ^ 2 * (g k) ^ 2) γ := intNonneg aemeasurable_id
      (fun g : EuclideanSpace ℝ ι ↦ (g j) ^ 2 * (g k) ^ 2) (by fun_prop) (hni 4 (by norm_num))
      (fun _ ↦ by positivity) fun g ↦ by
        have hle i : (g i) ^ 2 ≤ ‖g‖ ^ 2 := (normSqEq g).symm ▸ single_le_sum (fun _ _ ↦
          sq_nonneg _) (mem_univ i)
        rw [show ‖g‖ ^ 4 = ‖g‖ ^ 2 * ‖g‖ ^ 2 by ring]
        exact mul_le_mul (hle j) (hle k) (sq_nonneg _) (sq_nonneg _)
    have h_pair j k : ∫ g, (g j) ^ 2 * (g k) ^ 2 ∂γ = (1 : ℝ) + if j = k then 2 else 0 := by
      have hcov := integral_mul_mul_mul_multivariateGaussian (S := (1 : Matrix ι ι ℝ))
        Matrix.PosSemidef.one j j k k
      rw [multivariateGaussian_zero_one] at hcov; rw [show (fun g : EuclideanSpace ℝ ι ↦
        (g j) ^ 2 * (g k) ^ 2) = fun g ↦ g j * g j * g k * g k by ext g; ring, hcov]
      by_cases hjk : j = k <;> [subst hjk; skip] <;> simp [*, Matrix.one_apply_eq]; ring
    rw [show (fun g : EuclideanSpace ℝ ι ↦ ‖g‖ ^ 4) = fun g ↦ ∑ j : ι, ∑ k : ι,
        (g j) ^ 2 * (g k) ^ 2 from funext fun g ↦ by
      rw [show ‖g‖ ^ 4 = (‖g‖ ^ 2) ^ 2 by ring, normSqEq, sq, sum_mul]
      exact sum_congr rfl fun j _ ↦ by rw [mul_sum],
      integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ h_jk j k]
    simp_rw [integral_finsetSum _ fun k _ ↦ h_jk _ k, h_pair, sum_add_distrib]; simp [d]; ring
  have hu_int2 : Integrable (fun g ↦ ⟪u, g⟫_ℝ ^ 2) γ := by
    simpa [Real.norm_eq_abs, sq_abs] using (memLp_inner_stdGaussian u 2
      (by simp)).integrable_norm_pow (by norm_num)
  let odd : EuclideanSpace ℝ ι → ℝ := fun g ↦ 4 * τ * ⟪u, g⟫_ℝ * (1 + τ ^ 2 * ‖g‖ ^ 2)
  have h_odd_int : Integrable odd γ := (((hni 1 one_ne_zero).const_mul (4 * τ)).add
    ((hni 3 (by norm_num)).const_mul (4 * τ ^ 3))).mono' (by fun_prop) (.of_forall fun g ↦ by
      have h1 := mul_le_mul_of_nonneg_left (by simpa [hu] using abs_real_inner_le_norm u g)
        (by positivity : 0 ≤ 4 * τ * (1 + τ ^ 2 * ‖g‖ ^ 2))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * τ),
        abs_of_nonneg (by positivity : 0 ≤ 1 + τ ^ 2 * ‖g‖ ^ 2)]
      dsimp only [Pi.add_apply]; rw [pow_one]; nlinarith [show 0 ≤ τ by positivity])
  have h_odd : ∫ g, odd g ∂γ = 0 := by
    simpa [γ, integral_id_stdGaussian] using IsGaussian.integral_comp_sub_eq_zero_of_odd γ
      (f := odd) fun g ↦ by simp [odd, inner_neg_right, norm_neg]
  have h_exp : (fun g ↦ ‖u + τ • g‖ ^ 4) = fun g ↦ (((1 : ℝ) + (2 * τ ^ 2) * ‖g‖ ^ 2) +
      τ ^ 4 * ‖g‖ ^ 4) + (4 * τ ^ 2) * ⟪u, g⟫_ℝ ^ 2 + odd g := funext fun g ↦ by
    have hsq : ‖u + τ • g‖ ^ 2 = (1 + τ ^ 2 * ‖g‖ ^ 2) + 2 * τ * ⟪u, g⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, hu, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_comm g u]; ring
    rw [show ‖u + τ • g‖ ^ 4 = (‖u + τ • g‖ ^ 2) ^ 2 by ring, hsq]; dsimp only [odd]; ring
  have i1 := integrable_const (1 : ℝ) (μ := γ)
  have i2 := (hni 2 (by norm_num)).const_mul (2 * τ ^ 2)
  have i3 := (hni 4 (by norm_num)).const_mul (τ ^ 4); have i4 := hu_int2.const_mul (4 * τ ^ 2)
  have ha4 := integral_add ((i1.add i2).add i3 |>.add i4) h_odd_int
  have ha3 := integral_add ((i1.add i2).add i3) i4; have ha2 := integral_add (i1.add i2) i3
  have ha1 := integral_add i1 i2; dsimp only [Pi.add_apply] at ha4 ha3 ha2
  rw [h_exp, ha4, ha3, ha2, ha1, integral_const, probReal_univ, smul_eq_mul, mul_one,
    integral_const_mul, integral_const_mul, integral_const_mul, h_odd, h_g_norm2,
    integral_sq_inner_stdGaussian u, hu, one_pow, h_g_norm4]
  have h_val : 1 + 2 * τ ^ 2 * d + τ ^ 4 * (d ^ 2 + 2 * d) + 4 * τ ^ 2 * 1 + 0 =
      25 / 16 + 9 / (8 * d) := by
    rw [show τ ^ 4 = (τ ^ 2) ^ 2 by ring, hτ_sq]; dsimp only [τ_sq]; field_simp [hd_pos.ne']; ring
  linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 9) (by positivity)
    (by linarith : 8 * (1 : ℝ) ≤ 8 * d)]

private lemma klGaussLe [Nonempty ι] {u : EuclideanSpace ℝ ι} (hu : ‖u‖ = 1) :
    let d : ℝ := Fintype.card ι; let τ_sq : ℝ := (4 * d)⁻¹; let γ_sq : ℝ := 5 * τ_sq
    klDiv (multivariateGaussian u (τ_sq • (1 : Matrix ι ι ℝ)))
      (multivariateGaussian 0 (γ_sq • (1 : Matrix ι ι ℝ))) ≠ ∞ ∧
    (klDiv (multivariateGaussian u (τ_sq • (1 : Matrix ι ι ℝ)))
      (multivariateGaussian 0 (γ_sq • (1 : Matrix ι ι ℝ)))).toReal ≤ (5 / 6 : ℝ) * d := by
  intro d τ_sq γ_sq; let I : Matrix ι ι ℝ := 1
  have hd_pos : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hτ_pos : 0 < τ_sq := by dsimp only [τ_sq]; positivity
  have hγ_pos : 0 < γ_sq := by dsimp only [γ_sq]; positivity
  have hP := (Matrix.PosDef.one : I.PosDef).smul hτ_pos
  have hπ := (Matrix.PosDef.one : I.PosDef).smul hγ_pos
  have hinv : (γ_sq • I)⁻¹ = γ_sq⁻¹ • I := Matrix.inv_eq_right_inv <| by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, mul_inv_cancel₀ hγ_pos.ne',
      one_smul]
  have hdet : (γ_sq • I).det / (τ_sq • I).det = 5 ^ Fintype.card ι := by
    rw [Matrix.det_smul, Matrix.det_smul, Matrix.det_one, mul_one, mul_one, ← div_pow]
    congr 1; dsimp only [γ_sq]; field_simp [hτ_pos.ne']
  have htr : ((γ_sq • I)⁻¹ * (τ_sq • I)).trace = (1 / 5 : ℝ) * d := by
    rw [hinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.trace_smul,
      Matrix.trace_one, smul_eq_mul]; dsimp only [γ_sq, d]; field_simp [hτ_pos.ne']
  have hquad : ⟪0 - u, (γ_sq • I)⁻¹.toEuclideanLin (0 - u)⟫_ℝ = (4 / 5 : ℝ) * d := by
    rw [hinv, zero_sub, map_neg, map_smul, LinearMap.smul_apply, show I.toEuclideanLin u = u by
        simp [I, Matrix.toEuclideanLin, Matrix.toLpLin_one], inner_neg_left, inner_neg_right,
      neg_neg, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    dsimp only [γ_sq, τ_sq, d]; field_simp [hd_pos.ne']
  have hlog5 : Real.log 5 ≤ 5 / 3 := by
    have hp : (5 : ℝ) ^ 3 < Real.exp 5 := (by norm_num : (5 : ℝ) ^ 3 < (27 / 10 : ℝ) ^ 5).trans
      ((by rw [← Real.exp_nat_mul]; norm_num : (Real.exp 1) ^ 5 = Real.exp 5) ▸
        pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num))
    have h := (Real.log_lt_log (by positivity) hp).trans_eq (Real.log_exp 5)
    rw [Real.log_pow] at h; norm_num at h; linarith
  refine ⟨klDiv_multivariateGaussian_ne_top hP hπ, ?_⟩
  rw [toReal_klDiv_multivariateGaussian u 0 hP hπ, hdet, htr, hquad, Real.log_pow,
    show 2⁻¹ * ((Fintype.card ι : ℝ) * Real.log 5 - d + (1 / 5 : ℝ) * d + (4 / 5 : ℝ) * d) =
      (2⁻¹ * Real.log 5) * d by change 2⁻¹ * (d * _ - _ + _ + _) = _; ring]
  nlinarith [hlog5]

end

private lemma pacBayesEventLe [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    (hn : 0 < n) {Wt : Ω → EuclideanSpace ℝ ι} {Wts : Fin n → Ω → EuclideanSpace ℝ ι}
    (hWtm : AEMeasurable Wt μ) (hWtsm : ∀ i, AEMeasurable (Wts i) μ)
    (hWt_id : ∀ i, IdentDistrib (Wts i) Wt μ μ) (hWt_ind : iIndepFun Wts μ)
    {σ R_sq lam t δ : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (hδ0 : 0 < δ) (ht : 0 ≤ t)
    (ht_exp : Real.exp (-t) = δ / 2) (hWt_bd : ∀ ω, ‖Wt ω‖ ^ 2 ≤ R_sq)
    (hWt2 : ∀ θ, Integrable (fun ω ↦ ⟪θ, Wt ω⟫_ℝ ^ 2) μ)
    (hWt_var_le : ∀ θ, ∫ ω, ⟪θ, Wt ω⟫_ℝ ^ 2 ∂μ ≤ ‖θ‖ ^ 2)
    (hWt4th : ∀ θ, Integrable (fun ω ↦ ⟪θ, Wt ω⟫_ℝ ^ 4) μ ∧
      ∫ ω, ⟪θ, Wt ω⟫_ℝ ^ 4 ∂μ ≤ σ ^ 2 * ‖θ‖ ^ 4)
    (hm2_cont : Continuous fun θ ↦ ∫ ω', ⟪θ, Wt ω'⟫_ℝ ^ 2 ∂μ) :
    let d_r : ℝ := Fintype.card ι; let τ_sq : ℝ := (4 * d_r)⁻¹
    let X : Fin n → Ω → ℝ := fun i ω ↦ ‖Wts i ω‖ ^ 2 - ∫ ω', ‖Wt ω'‖ ^ 2 ∂μ
    ∃ E₂ : Set Ω, NullMeasurableSet E₂ μ ∧ μ.real E₂ ≤ δ / 2 ∧
      ∀ ω ∉ E₂, ∀ u : EuclideanSpace ℝ ι, ‖u‖ = 1 →
        ∫ ω', ⟪u, Wt ω'⟫_ℝ ^ 2 ∂μ - (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪u, Wts i ω⟫_ℝ ^ 2 ≤
          τ_sq * ((n : ℝ)⁻¹ * ∑ i : Fin n, X i ω) + ((5 / 6 : ℝ) * (d_r + 2 * t) /
            ((n : ℝ) * lam) + (lam / 2) * (43 / 16 : ℝ) * σ ^ 2) := by
  intro d_r τ_sq X; classical
  let prior := multivariateGaussian 0 ((5 * τ_sq) • (1 : Matrix ι ι ℝ))
  let f ω θ := -lam * (∑ i : Fin n, ⟪θ, Wts i ω⟫_ℝ ^ 2) +
    (n : ℝ) * lam * (∫ ω', ⟪θ, Wt ω'⟫_ℝ ^ 2 ∂μ) - (n : ℝ) * (lam ^ 2 / 2) * σ ^ 2 * ‖θ‖ ^ 4
  have hτ_pos : 0 < τ_sq := by
    have : 0 < d_r := Nat.cast_pos.mpr Fintype.card_pos; dsimp only [τ_sq]; positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hWt_sq_int := intNonneg hWtm (fun x ↦ ‖x‖ ^ 2) (by fun_prop) (integrable_const R_sq)
    (fun _ ↦ sq_nonneg _) hWt_bd
  have h_inner_bd θ ω : ⟪θ, Wt ω⟫_ℝ ^ 2 ≤ R_sq * ‖θ‖ ^ 2 := (innerSqLe θ (Wt ω)).trans
    ((mul_le_mul_of_nonneg_left (hWt_bd ω) (sq_nonneg _)).trans_eq (mul_comm _ _))
  have hf_le ω θ : f ω θ ≤ (n : ℝ) / (2 * σ ^ 2) := by
    have : -lam * ∑ i : Fin n, ⟪θ, Wts i ω⟫_ℝ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hlam.le) (sum_nonneg fun _ _ ↦ sq_nonneg _)
    have := mul_le_mul_of_nonneg_left (hWt_var_le θ) (by positivity : 0 ≤ (n : ℝ) * lam)
    have : 0 ≤ (lam * σ * ‖θ‖ ^ 2 - σ⁻¹) ^ 2 / 2 := by positivity
    have hsq : lam * ‖θ‖ ^ 2 - (lam ^ 2 / 2) * σ ^ 2 * ‖θ‖ ^ 4 ≤ (2 * σ ^ 2)⁻¹ := by
      linarith [show (lam * σ * ‖θ‖ ^ 2 - σ⁻¹) ^ 2 / 2 = (2 * σ ^ 2)⁻¹ -
        (lam * ‖θ‖ ^ 2 - (lam ^ 2 / 2) * σ ^ 2 * ‖θ‖ ^ 4) by field_simp [hσ.ne']; ring]
    dsimp only [f]; nlinarith [show (n : ℝ) * (2 * σ ^ 2)⁻¹ = (n : ℝ) / (2 * σ ^ 2) by ring]
  have haes_f : AEStronglyMeasurable (fun p : Ω × EuclideanSpace ℝ ι ↦ Real.exp (f p.1 p.2))
      (μ.prod prior) := (continuous_exp.measurable.comp_aemeasurable ((((aemeasurable_fun_sum
    univ fun i _ ↦ (((continuous_fst.inner continuous_snd).pow 2).measurable.comp_aemeasurable
      (measurable_snd.aemeasurable.prodMk ((hWtsm i).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst)))).const_mul (-lam)).add ((continuous_const.mul
    hm2_cont).measurable.comp_aemeasurable measurable_snd.aemeasurable)).sub ((continuous_const.mul
    (continuous_norm.pow 4)).measurable.comp_aemeasurable measurable_snd.aemeasurable))
    ).aestronglyMeasurable
  have hexp_int_μ θ : ∫ ω, Real.exp (f ω θ) ∂μ ≤ 1 := by
    let c := lam * (∫ ω', ⟪θ, Wt ω'⟫_ℝ ^ 2 ∂μ) - (lam ^ 2 / 2) * σ ^ 2 * ‖θ‖ ^ 4
    have hcont : Continuous fun x : EuclideanSpace ℝ ι ↦ Real.exp (-lam * ⟪θ, x⟫_ℝ ^ 2) := by
      fun_prop
    have hexp := intNonneg hWtm _ hcont (integrable_const 1) (fun _ ↦ (Real.exp_pos _).le)
      fun ω ↦ Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le)
        (sq_nonneg _))
    have h1 := (integrable_const (1 : ℝ)).sub ((hWt2 θ).const_mul lam)
    have h2 := (hWt4th θ).1.const_mul (lam ^ 2 / 2)
    have hint_le : ∫ ω, Real.exp (-lam * ⟪θ, Wt ω⟫_ℝ ^ 2) ∂μ ≤ 1 - c := by
      refine (integral_mono hexp (h1.add h2) fun ω ↦ ?_).trans ?_
      · dsimp only [Pi.add_apply, Pi.sub_apply]
        have hq := expNegLeQuad (mul_nonneg hlam.le (sq_nonneg ⟪θ, Wt ω⟫_ℝ))
        rw [← neg_mul] at hq
        nlinarith [show (lam * ⟪θ, Wt ω⟫_ℝ ^ 2) ^ 2 / 2 = (lam ^ 2 / 2) * ⟪θ, Wt ω⟫_ℝ ^ 4 by ring]
      · have ha := integral_add h1 h2; dsimp only [Pi.add_apply, Pi.sub_apply] at ha ⊢
        rw [ha, integral_sub (integrable_const _) ((hWt2 θ).const_mul lam), integral_const,
          probReal_univ, smul_eq_mul, mul_one, integral_const_mul, integral_const_mul]
        have := mul_le_mul_of_nonneg_left (hWt4th θ).2 (by positivity : 0 ≤ lam ^ 2 / 2)
        dsimp only [c]; linarith
    have hterm i : ∫ ω, Real.exp (-lam * ⟪θ, Wts i ω⟫_ℝ ^ 2) ∂μ ≤ Real.exp (-c) := by
      have hme : ∫ ω, Real.exp (-lam * ⟪θ, Wts i ω⟫_ℝ ^ 2) ∂μ =
          ∫ ω, Real.exp (-lam * ⟪θ, Wt ω⟫_ℝ ^ 2) ∂μ :=
        ((hWt_id i).comp hcont.measurable).integral_eq
      rw [hme]; exact hint_le.trans (by linarith [Real.add_one_le_exp (-c)])
    have hprod := (hWt_ind.comp (fun _ x ↦ Real.exp (-lam * ⟪θ, x⟫_ℝ ^ 2)) fun _ ↦
      hcont.measurable).integral_fun_prod_eq_prod_integral fun i ↦
        (hcont.measurable.comp_aemeasurable (hWtsm i)).aestronglyMeasurable
    simp only [Function.comp_apply] at hprod
    rw [show (fun ω ↦ Real.exp (f ω θ)) = fun ω ↦ Real.exp ((n : ℝ) * c) *
          ∏ i : Fin n, Real.exp (-lam * ⟪θ, Wts i ω⟫_ℝ ^ 2) from funext fun ω ↦ by
        rw [← Real.exp_sum, ← Real.exp_add]; congr 1; dsimp only [f, c]; rw [mul_sum]; ring,
      integral_const_mul, hprod]
    exact (mul_le_mul_of_nonneg_left ((prod_le_prod₀ (fun _ _ ↦ integral_nonneg fun _ ↦
      (Real.exp_pos _).le) fun i _ ↦ hterm i).trans_eq <| by
      rw [prod_const, card_fin, ← Real.exp_nat_mul]) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; simp)
  have hexp_prod : Integrable (fun p : Ω × EuclideanSpace ℝ ι ↦ Real.exp (f p.1 p.2))
      (μ.prod prior) := (integrable_const (Real.exp ((n : ℝ) / (2 * σ ^ 2)))).mono' haes_f
    (.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.mpr (hf_le p.1 p.2))
  refine ⟨{ω | 2 / δ ≤ ∫ θ, Real.exp (f ω θ) ∂prior},
    haes_f.integral_prod_right'.aemeasurable.nullMeasurableSet_preimage measurableSet_Ici,
    ((le_div_iff₀' (by positivity)).mpr ((mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun ω ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      hexp_prod.integral_prod_left (2 / δ)).trans <| by
        rw [← integral_prod _ hexp_prod, integral_prod_symm _ hexp_prod]
        exact (integral_mono hexp_prod.integral_prod_right (integrable_const 1) hexp_int_μ).trans_eq
          (by simp))).trans_eq (one_div_div _ _), ?_⟩
  intro ω hω u hu; have hω2 : ∫ θ, Real.exp (f ω θ) ∂prior < 2 / δ := not_le.mp hω
  let P_u := multivariateGaussian u (τ_sq • (1 : Matrix ι ι ℝ)); have hKL := klGaussLe hu
  have hP2 := (IsGaussian.memLp_id P_u 2 (by simp)).integrable_norm_pow (by norm_num)
  have h_emp_int : Integrable (fun θ ↦ -lam * ∑ i : Fin n, ⟪θ, Wts i ω⟫_ℝ ^ 2) P_u :=
    (integrable_finsetSum _ fun i _ ↦ intInner2Gauss (Wts i ω)).const_mul _
  have h_pop_int : Integrable (fun θ ↦ (n : ℝ) * lam * ∫ ω', ⟪θ, Wt ω'⟫_ℝ ^ 2 ∂μ) P_u :=
    ((hP2.const_mul R_sq).const_mul ((n : ℝ) * lam)).mono' (continuous_const.mul
      hm2_cont).aestronglyMeasurable (.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left ((integral_mono (hWt2 θ) (integrable_const _)
          (h_inner_bd θ)).trans_eq (by simp)) (by positivity))
  have h_quart_int : Integrable (fun θ ↦ (n : ℝ) * (lam ^ 2 / 2) * σ ^ 2 * ‖θ‖ ^ 4) P_u :=
    (((IsGaussian.memLp_id P_u 4 (by simp)).integrable_norm_pow (by norm_num)).congr
      (.of_forall fun _ ↦ by simp)).const_mul _
  have hexp_prior_int : Integrable (fun θ ↦ Real.exp (f ω θ)) prior := (integrable_const
    (Real.exp ((n : ℝ) / (2 * σ ^ 2)))).mono' (by dsimp only [f]; fun_prop) (.of_forall fun θ ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.mpr (hf_le ω θ))
  have hvar : ∫ θ, f ω θ ∂P_u - Real.log (∫ θ, Real.exp (f ω θ) ∂prior) ≤
      (klDiv P_u prior).toReal := ENNReal.ofReal_le_iff_le_toReal hKL.1 |>.mp
    (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
      ((h_emp_int.add h_pop_int).sub h_quart_int) hexp_prior_int)
  have hlog_le : Real.log (∫ θ, Real.exp (f ω θ) ∂prior) ≤ t := by
    rw [← inv_div δ 2, ← ht_exp, Real.exp_neg, inv_inv] at hω2
    exact (Real.log_lt_log (integral_exp_pos hexp_prior_int) hω2).le.trans_eq (Real.log_exp t)
  have h2_eval : ∫ θ, (n : ℝ) * lam * ∫ ω', ⟪θ, Wt ω'⟫_ℝ ^ 2 ∂μ ∂P_u =
      (n : ℝ) * lam * ∫ ω', (⟪u, Wt ω'⟫_ℝ ^ 2 + τ_sq * ‖Wt ω'‖ ^ 2) ∂μ := by
    have hprod : Integrable (fun p : Ω × EuclideanSpace ℝ ι ↦ ⟪p.2, Wt p.1⟫_ℝ ^ 2) (μ.prod P_u) :=
      ((hP2.const_mul R_sq).comp_snd μ).mono' ((((continuous_fst.inner continuous_snd).pow
        2).measurable.comp_aemeasurable (measurable_snd.aemeasurable.prodMk
          (hWtm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)))
        ).aestronglyMeasurable (.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h_inner_bd p.2 p.1)
    rw [integral_const_mul, ← integral_prod_symm _ hprod, integral_prod _ hprod]
    exact congrArg _ (integral_congr_ae (.of_forall fun ω' ↦ intInner2GaussEq hτ_pos (Wt ω')))
  have hsplit : ∫ θ, f ω θ ∂P_u = -lam * ∑ i : Fin n, (⟪u, Wts i ω⟫_ℝ ^ 2 +
      τ_sq * ‖Wts i ω‖ ^ 2) + (n : ℝ) * lam * ((∫ ω', ⟪u, Wt ω'⟫_ℝ ^ 2 ∂μ) +
      τ_sq * ∫ ω', ‖Wt ω'‖ ^ 2 ∂μ) - (n : ℝ) * (lam ^ 2 / 2) * σ ^ 2 * ∫ θ, ‖θ‖ ^ 4 ∂P_u := by
    have hsub := integral_sub (h_emp_int.add h_pop_int) h_quart_int
    dsimp only [Pi.add_apply] at hsub; dsimp only [f]
    rw [hsub, integral_add h_emp_int h_pop_int, integral_const_mul,
      integral_finsetSum _ fun i _ ↦ intInner2Gauss _,
      sum_congr rfl fun i _ ↦ intInner2GaussEq hτ_pos (Wts i ω), h2_eval, integral_const_mul,
      integral_add (hWt2 u) (hWt_sq_int.const_mul τ_sq), integral_const_mul]
  have h4_mul := mul_le_mul_of_nonneg_left (intNorm4GaussLe hu)
    (by positivity : 0 ≤ (n : ℝ) * (lam ^ 2 / 2) * σ ^ 2)
  have hnum : ((∫ ω', ⟪u, Wt ω'⟫_ℝ ^ 2 ∂μ - (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪u, Wts i ω⟫_ℝ ^ 2) -
      τ_sq * ((n : ℝ)⁻¹ * ∑ i : Fin n, X i ω)) * ((n : ℝ) * lam) ≤
      ((5 / 6 : ℝ) * (d_r + 2 * t) / ((n : ℝ) * lam) + (lam / 2) * (43 / 16 : ℝ) * σ ^ 2) *
        ((n : ℝ) * lam) := by
    have hid : ((∫ ω', ⟪u, Wt ω'⟫_ℝ ^ 2 ∂μ - (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪u, Wts i ω⟫_ℝ ^ 2) -
        τ_sq * ((n : ℝ)⁻¹ * ∑ i : Fin n, X i ω)) * ((n : ℝ) * lam) = -lam * ∑ i : Fin n,
        (⟪u, Wts i ω⟫_ℝ ^ 2 + τ_sq * ‖Wts i ω‖ ^ 2) + (n : ℝ) * lam *
        ((∫ ω', ⟪u, Wt ω'⟫_ℝ ^ 2 ∂μ) + τ_sq * ∫ ω', ‖Wt ω'‖ ^ 2 ∂μ) := by
      dsimp only [X]; rw [sum_add_distrib, sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul,
        ← mul_sum]; field_simp [hn_pos.ne']; ring
    rw [add_mul, div_mul_cancel₀ _ (by positivity), hid]; linarith [hKL.2, ht]
  have := le_of_mul_le_mul_right hnum (by positivity : 0 < (n : ℝ) * lam); linarith

/-- **Sharp uniform lower-tail concentration for empirical second-moment quadratic forms**. -/
theorem measureReal_forall_mean_sq_ge_sharp [Nonempty ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {Z : Ω → EuclideanSpace ℝ ι}
    {Zs : Fin n → Ω → EuclideanSpace ℝ ι} (hZ_meas : AEMeasurable Z μ)
    (hZ4 : ∀ j : ι, Integrable (fun ω ↦ (Z ω j) ^ 4) μ)
    (hnondeg : ∀ v : EuclideanSpace ℝ ι, μ.real {ω | ⟪v, Z ω⟫_ℝ = 0} = 1 → v = 0)
    (hindep : iIndepFun Zs μ) (hident : ∀ i : Fin n, IdentDistrib (Zs i) Z μ μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ μ.real {ω | ∀ v : EuclideanSpace ℝ ι,
      (1 - (7 / 2 : ℝ) * quadFormFourthMomentRatio μ Z *
        √(((Fintype.card ι : ℝ) + 2 * Real.log (2 / δ)) / n)) *
        (quadFormL2Norm μ Z v) ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪v, Zs i ω⟫_ℝ ^ 2} := by
  classical
  set d_r : ℝ := (Fintype.card ι : ℝ); set σ := quadFormFourthMomentRatio μ Z
  set t := Real.log (2 / δ); set L := d_r + 2 * t; set n_r : ℝ := (n : ℝ)
  have hd_ge : (1 : ℝ) ≤ d_r := Nat.one_le_cast.mpr Fintype.card_pos
  have hd_pos := zero_lt_one.trans_le hd_ge; have hn_pos : 0 < n_r := Nat.cast_pos.mpr hn
  have hσ_pos := zero_lt_one.trans_le (quadFormFourthMomentRatio_ge_one hZ_meas hZ4 hnondeg)
  have ht_pos : 0 < t := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  by_cases htriv : 1 ≤ (7 / 2 : ℝ) * σ * √(L / n_r)
  · have huniv : {ω | ∀ v : EuclideanSpace ℝ ι, (1 - (7 / 2 : ℝ) * σ * √(L / n_r)) *
        (quadFormL2Norm μ Z v) ^ 2 ≤ n_r⁻¹ * ∑ i : Fin n, ⟪v, Zs i ω⟫_ℝ ^ 2} = univ :=
      eq_univ_iff_forall.mpr fun _ _ ↦ (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htriv)
        (sq_nonneg _)).trans (by positivity)
    change 1 - δ ≤ μ.real _; rw [huniv, probReal_univ]; linarith
  · push Not at htriv; let covM := secMom μ Z
    have hcov_pd : covM.PosDef := posDefSecMom hZ_meas hZ4 hnondeg
    let S_inv := Matrix.posSemidefRpow (-1 / 2 : ℝ) covM
    let S_half := Matrix.posSemidefRpow (1 / 2 : ℝ) covM
    have hS_inv_symm := Matrix.isSymm_posSemidefRpow (-1 / 2 : ℝ) covM
    have hS_half_symm := Matrix.isSymm_posSemidefRpow (1 / 2 : ℝ) covM
    have hlin_mul (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
        (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]; rfl
    have hpow := Matrix.posSemidefRpow_mul_posSemidefRpow hcov_pd.posSemidef
    have hS_prod : S_inv * S_half = 1 := by
      dsimp only [S_inv, S_half]; rw [hpow, show (-1 / 2 + 1 / 2 : ℝ) = 0 by norm_num]
      exact Matrix.posSemidefRpow_zero_of_posDef hcov_pd
    have hS_sand : S_inv * covM * S_inv = 1 := by
      conv_lhs => arg 1; arg 2; rw [← Matrix.posSemidefRpow_one hcov_pd.isHermitian]
      dsimp only [S_inv]; rw [hpow, hpow, show (-1 / 2 + 1 + -1 / 2 : ℝ) = 0 by norm_num]
      exact Matrix.posSemidefRpow_zero_of_posDef hcov_pd
    have hS_half_sq : S_half * S_half = covM := by
      dsimp only [S_half]; rw [hpow, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num]
      exact Matrix.posSemidefRpow_one hcov_pd.isHermitian
    let W ω := S_inv.toEuclideanLin (Z ω); let Ws i ω := S_inv.toEuclideanLin (Zs i ω)
    have hS_cont : Continuous S_inv.toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
    have hW_meas : AEMeasurable W μ := hS_cont.measurable.comp_aemeasurable hZ_meas
    have hW_ident i : IdentDistrib (Ws i) W μ μ := (hident i).comp hS_cont.measurable
    have hW_indep : iIndepFun Ws μ :=
      hindep.comp (fun _ ↦ S_inv.toEuclideanLin) fun _ ↦ hS_cont.measurable
    have hW_inner u ω : ⟪u, W ω⟫_ℝ = ⟪S_inv.toEuclideanLin u, Z ω⟫_ℝ :=
      innerSymm hS_inv_symm u (Z ω)
    have hW4_u u : Integrable (fun ω ↦ ⟪u, W ω⟫_ℝ ^ 4) μ := by
      simpa only [hW_inner] using intInner4 hZ_meas hZ4 (S_inv.toEuclideanLin u)
    have hW2_u u : Integrable (fun ω ↦ ⟪u, W ω⟫_ℝ ^ 2) μ := by
      simpa only [hW_inner] using intInner2 hZ_meas hZ4 (S_inv.toEuclideanLin u)
    have hW_var u : ∫ ω, ⟪u, W ω⟫_ℝ ^ 2 ∂μ = ‖u‖ ^ 2 := by
      rw [show (fun ω ↦ ⟪u, W ω⟫_ℝ ^ 2) = fun ω ↦ ⟪S_inv.toEuclideanLin u, Z ω⟫_ℝ ^ 2 from
          funext fun ω ↦ congrArg (· ^ 2) (hW_inner u ω), intInner2Eq hZ_meas hZ4 _,
        ← innerSymm hS_inv_symm, ← hlin_mul, ← hlin_mul, hS_sand]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    have hW_fourth u : ∫ ω, ⟪u, W ω⟫_ℝ ^ 4 ∂μ ≤ σ ^ 2 * ‖u‖ ^ 4 := by
      have h := integral_inner_pow_four_le_sq_mul_sq hZ_meas hZ4 hnondeg (S_inv.toEuclideanLin u)
      simp only [← hW_inner, hW_var, ← pow_mul] at h; exact h
    have hW4_coord j : Integrable (fun ω ↦ (W ω j) ^ 4) μ := by
      simpa [EuclideanSpace.inner_single_left] using hW4_u (EuclideanSpace.single j 1)
    have hW4 := intNorm4 hW_meas hW4_coord
    have hW_norm4 : ∫ ω, ‖W ω‖ ^ 4 ∂μ ≤ d_r ^ 2 * σ ^ 2 := by
      refine (integral_mono hW4 ((integrable_finsetSum _ fun j _ ↦ hW4_coord j).const_mul d_r)
        fun ω ↦ norm4LeCard (W ω)).trans ?_
      rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hW4_coord j]
      have hs := sum_le_sum (s := univ) fun j _ ↦ by
        simpa [EuclideanSpace.inner_single_left, PiLp.norm_single] using
          hW_fourth (EuclideanSpace.single j 1)
      rw [sum_const, card_univ, nsmul_eq_mul] at hs; nlinarith
    let R_sq := d_r * σ * √(6 * n_r / t); have hR : 0 < R_sq := by positivity
    let ε_B := d_r * σ * √(2 * t * n_r) + (2 / 3 : ℝ) * R_sq * t; let τ_sq := (4 * d_r)⁻¹
    let lam := √((5 / 6 : ℝ) * L / (n_r * (43 / 32 : ℝ) * σ ^ 2))
    have hlam_pos : 0 < lam := by positivity
    let Wt ω := tVec R_sq (W ω); let Wts i ω := tVec R_sq (Ws i ω)
    let X i ω := ‖Wts i ω‖ ^ 2 - ∫ ω', ‖Wt ω'‖ ^ 2 ∂μ; let E₁ : Set Ω := {ω | ε_B ≤ ∑ i, X i ω}
    have ht_exp : Real.exp (-t) = δ / 2 := by
      dsimp only [t]; rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have hWt_meas : AEMeasurable Wt μ := (measTVec R_sq).comp_aemeasurable hW_meas
    have hWts_meas i : AEMeasurable (Wts i) μ :=
      (measTVec R_sq).comp_aemeasurable (hW_ident i).aemeasurable_fst
    have hWt_ident i : IdentDistrib (Wts i) Wt μ μ := (hW_ident i).comp (measTVec R_sq)
    have hWt_indep : iIndepFun Wts μ := hW_indep.comp (fun _ ↦ tVec R_sq) fun _ ↦ measTVec R_sq
    have hWt_pt ω : ‖Wt ω‖ ^ 4 ≤ ‖W ω‖ ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) (by dsimp only [Wt, tVec]; split_ifs <;> simp) 4
    have hWt4 := intNonneg hWt_meas (fun x ↦ ‖x‖ ^ 4) (by fun_prop) hW4 (fun _ ↦ by positivity)
      hWt_pt
    have hWt2 θ := intTVec2 hW_meas hR.le θ
    have hWt_fourth θ : Integrable (fun ω ↦ ⟪θ, Wt ω⟫_ℝ ^ 4) μ ∧
        ∫ ω, ⟪θ, Wt ω⟫_ℝ ^ 4 ∂μ ≤ σ ^ 2 * ‖θ‖ ^ 4 :=
      have hpt ω : ⟪θ, Wt ω⟫_ℝ ^ 4 ≤ ⟪θ, W ω⟫_ℝ ^ 4 := by
        simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg _) (innerTVecMono _ _ _) 2
      have hi := intNonneg hWt_meas (fun x ↦ ⟪θ, x⟫_ℝ ^ 4) (by fun_prop) (hW4_u θ)
        (fun _ ↦ by positivity) hpt
      ⟨hi, (integral_mono hi (hW4_u θ) hpt).trans (hW_fourth θ)⟩
    have hWtn4 : ∫ ω, ‖Wt ω‖ ^ 4 ∂μ ≤ d_r ^ 2 * σ ^ 2 :=
      (integral_mono hWt4 hW4 hWt_pt).trans hW_norm4
    have hE₁ : μ.real E₁ ≤ δ / 2 := by
      let m0 : ℝ := ∫ ω', ‖Wt ω'‖ ^ 2 ∂μ; have hWt_bd ω := normTVecLe hR.le (W ω)
      have hWt_sq := intNonneg hWt_meas (fun x ↦ ‖x‖ ^ 2) (by fun_prop) (integrable_const R_sq)
        (fun _ ↦ sq_nonneg _) hWt_bd
      have hX_id i : IdentDistrib (X i) (fun ω ↦ ‖Wt ω‖ ^ 2 - m0) μ μ :=
        (hWt_ident i).comp ((continuous_norm.pow 2).sub continuous_const).measurable
      have hX_bd i ω : |X i ω| ≤ R_sq := by
        have : 0 ≤ m0 := integral_nonneg fun _ ↦ sq_nonneg _
        have : m0 ≤ R_sq := (integral_mono hWt_sq (integrable_const R_sq) hWt_bd).trans_eq (by simp)
        dsimp only [X]; rw [abs_le]
        constructor <;> linarith [sq_nonneg ‖Wts i ω‖, normTVecLe hR.le (Ws i ω)]
      have hX_Lp i (_ : i ∈ (univ : Finset (Fin n))) : MemLp (X i) 2 μ := MemLp.of_bound
        (hX_id i).aemeasurable_fst.aestronglyMeasurable R_sq (.of_forall (hX_bd i))
      have hX_ind : iIndepFun X μ := hWt_indep.comp (fun _ x ↦ ‖x‖ ^ 2 - m0) fun _ ↦
        ((continuous_norm.pow 2).sub continuous_const).measurable
      have hX_var i : ∫ ω, X i ω ^ 2 ∂μ ≤ d_r ^ 2 * σ ^ 2 := by
        have heq : ∫ ω, X i ω ^ 2 ∂μ = ∫ ω, (‖Wt ω‖ ^ 2 - m0) ^ 2 ∂μ :=
          ((hX_id i).comp (continuous_pow 2).measurable).integral_eq
        have ha := integral_add (hWt4.sub (hWt_sq.const_mul (2 * m0))) (integrable_const (m0 ^ 2))
        dsimp only [Pi.add_apply, Pi.sub_apply] at ha
        rw [heq, show (fun ω ↦ (‖Wt ω‖ ^ 2 - m0) ^ 2) = fun ω ↦ (‖Wt ω‖ ^ 4 - 2 * m0 * ‖Wt ω‖ ^ 2)
            + m0 ^ 2 by ext ω; ring, ha, integral_sub hWt4 (hWt_sq.const_mul (2 * m0)),
          integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
        change ∫ ω, ‖Wt ω‖ ^ 4 ∂μ - 2 * m0 * m0 + m0 ^ 2 ≤ _; linarith [sq_nonneg m0]
      set v : ℝ := ∑ i : Fin n, ∫ ω, X i ω ^ 2 ∂μ
      rcases (sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _ : 0 ≤ v).eq_or_lt with
        h0 | hv_pos
      · rw [show E₁ = {ω | ε_B ≤ ∑ i, X i ω} from rfl, hX_ind
          |>.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hX_Lp h0.symm (by positivity)]
        positivity
      · refine ((hX_ind.measureReal_sum_ge_le_exp_bennettRate hX_Lp (fun i _ ↦ by
            rw [(hX_id i).integral_eq, integral_sub hWt_sq (integrable_const m0)]; simp [m0])
          (fun i _ ↦ .of_forall fun ω ↦ (abs_le.mp (hX_bd i ω)).2) hR hv_pos
          (by positivity)).trans ((exp_neg_bennettRate_le_exp_neg_bernstein hR hv_pos
          (by positivity)).trans (Real.exp_le_exp.mpr ?_))).trans_eq ht_exp
        rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
        let A := d_r * σ * √(2 * t * n_r); let B := (2 / 3 : ℝ) * R_sq * t
        have hA : A ^ 2 = 2 * t * (n_r * d_r ^ 2 * σ ^ 2) := by
          dsimp only [A]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
        have hvn : v ≤ n_r * d_r ^ 2 * σ ^ 2 :=
          (sum_le_sum fun i _ ↦ hX_var i).trans_eq
            (by rw [sum_const, card_fin, nsmul_eq_mul]; ring)
        have := hA ▸ mul_le_mul_of_nonneg_left hvn (by positivity : 0 ≤ 2 * t)
        have h2 : t * (2 * (v + R_sq * (A + B) / 3)) = 2 * t * v + (B * A + B ^ 2) := by
          dsimp only [B, v]; ring
        rw [show ε_B = A + B from rfl, h2]; nlinarith [show 0 ≤ B * A by positivity]
    obtain ⟨E₂, hE2_null, hE₂, hPB_all⟩ := pacBayesEventLe hn hWt_meas hWts_meas hWt_ident
      hWt_indep hσ_pos hlam_pos hδ0 ht_pos.le ht_exp (fun ω ↦ normTVecLe hR.le (W ω)) hWt2
      (fun θ ↦ (hW_var θ) ▸ integral_mono (hWt2 θ) (hW2_u θ) fun _ ↦ innerTVecMono _ _ _)
      hWt_fourth (contIntTVec2 hW_meas hR)
    have hsub : (E₁ ∪ E₂)ᶜ ⊆ {ω | ∀ v : EuclideanSpace ℝ ι, (1 - (7 / 2 : ℝ) * σ * √(L / n_r)) *
        (quadFormL2Norm μ Z v) ^ 2 ≤ n_r⁻¹ * ∑ i : Fin n, ⟪v, Zs i ω⟫_ℝ ^ 2} := by
      intro ω hω v; simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hω
      by_cases hv0 : v = 0; · subst hv0; simp
      let y := S_half.toEuclideanLin v
      have hSv : S_inv.toEuclideanLin y = v := by
        dsimp only [y]; rw [← hlin_mul, hS_prod]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
      have hy_sq : ‖y‖ ^ 2 = (quadFormL2Norm μ Z v) ^ 2 := by
        rw [quadFormL2Norm_sq, intInner2Eq hZ_meas hZ4 v]
        change ‖y‖ ^ 2 = ⟪v, covM.toEuclideanLin v⟫_ℝ
        rw [← hS_half_sq, hlin_mul, innerSymm hS_half_symm, real_inner_self_eq_norm_sq]
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr fun hy0 ↦ hv0 (by rw [← hSv, hy0, map_zero])
      let u := ‖y‖⁻¹ • y; have hu : ‖u‖ = 1 := by simp [u, norm_smul, hy_pos.ne']
      have hPB : ∫ ω', ⟪u, Wt ω'⟫_ℝ ^ 2 ∂μ - n_r⁻¹ * ∑ i : Fin n, ⟪u, Wts i ω⟫_ℝ ^ 2 ≤
          τ_sq * (n_r⁻¹ * ∑ i : Fin n, X i ω) + ((5 / 6 : ℝ) * L / (n_r * lam) +
            (lam / 2) * (43 / 16 : ℝ) * σ ^ 2) := hPB_all ω hω.2 u hu
      have hbias := truncBiasLe hW_meas hW4 hW4_u hW2_u hW_var hσ_pos.le hR hd_pos.le
        hW_fourth hW_norm4 hu
      have hE1_le : τ_sq * (n_r⁻¹ * ∑ i : Fin n, X i ω) ≤ τ_sq * (n_r⁻¹ * ε_B) := by
        gcongr; exact (not_le.mp hω.1).le
      have hcomb : d_r * σ ^ 2 / R_sq + τ_sq * (n_r⁻¹ * ε_B) + ((5 / 6 : ℝ) * L / (n_r * lam) +
          (lam / 2) * (43 / 16 : ℝ) * σ ^ 2) ≤ (7 / 2 : ℝ) * σ * √(L / n_r) :=
        combRateLe hd_ge hσ_pos ht_pos hn_pos rfl rfl rfl
      have hu_lower : 1 - (7 / 2 : ℝ) * σ * √(L / n_r) ≤
          n_r⁻¹ * ∑ i : Fin n, ⟪u, Ws i ω⟫_ℝ ^ 2 := by
        have := mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun i _ ↦
          innerTVecMono R_sq u (Ws i ω)) (by positivity : 0 ≤ n_r⁻¹); linarith
      refine (mul_le_mul_of_nonneg_right hu_lower (sq_nonneg _)).trans_eq ?_
      rw [← hy_sq, mul_assoc, sum_mul]; congr 1; refine sum_congr rfl fun i _ ↦ ?_
      rw [← mul_pow, show ⟪u, Ws i ω⟫_ℝ * ‖y‖ = ⟪v, Zs i ω⟫_ℝ by
        have h2 : ⟪y, Ws i ω⟫_ℝ = ⟪v, Zs i ω⟫_ℝ := by
          dsimp only [Ws]; rw [innerSymm hS_inv_symm, hSv]
        simp only [u, real_inner_smul_left, h2]; field_simp [hy_pos.ne']]
    have hE1_null : NullMeasurableSet E₁ μ := (aemeasurable_fun_sum univ fun i _ ↦
      ((continuous_norm.pow 2).sub continuous_const).measurable.comp_aemeasurable
        (hWts_meas i)).nullMeasurableSet_preimage measurableSet_Ici
    have h_union : μ.real (E₁ ∪ E₂) ≤ δ := (measureReal_union_le E₁ E₂).trans (by linarith)
    exact (by rw [probReal_compl_eq_one_sub₀ (hE1_null.union hE2_null)]; linarith :
      1 - δ ≤ μ.real (E₁ ∪ E₂)ᶜ).trans (measureReal_mono hsub)

/-- **Oliveira's uniform lower-tail concentration inequality** (universal constant `7`). -/
theorem measureReal_forall_mean_sq_ge_oliveira [Nonempty ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {Z : Ω → EuclideanSpace ℝ ι}
    {Zs : Fin n → Ω → EuclideanSpace ℝ ι} (hZ_meas : AEMeasurable Z μ)
    (hZ4 : ∀ j : ι, Integrable (fun ω ↦ (Z ω j) ^ 4) μ)
    (hnondeg : ∀ v : EuclideanSpace ℝ ι, μ.real {ω | ⟪v, Z ω⟫_ℝ = 0} = 1 → v = 0)
    (hindep : iIndepFun Zs μ) (hident : ∀ i : Fin n, IdentDistrib (Zs i) Z μ μ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : 1 - δ ≤ μ.real {ω | ∀ v : EuclideanSpace ℝ ι,
      (1 - (7 : ℝ) * quadFormFourthMomentRatio μ Z *
        √(((Fintype.card ι : ℝ) + 2 * Real.log (2 / δ)) / n)) *
        (quadFormL2Norm μ Z v) ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪v, Zs i ω⟫_ℝ ^ 2} :=
  (measureReal_forall_mean_sq_ge_sharp hn hZ_meas hZ4 hnondeg hindep hident hδ0 hδ1).trans <|
    measureReal_mono fun _ hω v ↦ (mul_le_mul_of_nonneg_right (sub_le_sub_left (by
      have := zero_le_one.trans (quadFormFourthMomentRatio_ge_one hZ_meas hZ4 hnondeg)
      gcongr; norm_num) 1) (sq_nonneg _)).trans (hω v)

/-- **Relative-error lower-tail guarantee** for `n ≥ ((7/2)σ/ε)² (d + 2 log(2/δ))`. -/
theorem measureReal_forall_mean_sq_ge_one_sub_of_sample_size [Nonempty ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {Z : Ω → EuclideanSpace ℝ ι}
    {Zs : Fin n → Ω → EuclideanSpace ℝ ι} (hZ_meas : AEMeasurable Z μ)
    (hZ4 : ∀ j : ι, Integrable (fun ω ↦ (Z ω j) ^ 4) μ)
    (hnondeg : ∀ v : EuclideanSpace ℝ ι, μ.real {ω | ⟪v, Z ω⟫_ℝ = 0} = 1 → v = 0)
    (hindep : iIndepFun Zs μ) (hident : ∀ i : Fin n, IdentDistrib (Zs i) Z μ μ)
    {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε0 : 0 < ε)
    (hn_large : ((7 / 2 : ℝ) * quadFormFourthMomentRatio μ Z / ε) ^ 2 *
      ((Fintype.card ι : ℝ) + 2 * Real.log (2 / δ)) ≤ n) :
    1 - δ ≤ μ.real {ω | ∀ v : EuclideanSpace ℝ ι, (1 - ε) * (quadFormL2Norm μ Z v) ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪v, Zs i ω⟫_ℝ ^ 2} := by
  have hσ := zero_lt_one.trans_le (quadFormFourthMomentRatio_ge_one hZ_meas hZ4 hnondeg)
  have ht : 0 < Real.log (2 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn_large
  have h_err : (7 / 2 : ℝ) * quadFormFourthMomentRatio μ Z *
      √(((Fintype.card ι : ℝ) + 2 * Real.log (2 / δ)) / n) ≤ ε := le_of_sq_le_sq (by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_div_assoc', div_le_iff₀ hn_pos]
    have hmul := mul_le_mul_of_nonneg_right hn_large (sq_nonneg ε)
    rw [show ((7 / 2 : ℝ) * quadFormFourthMomentRatio μ Z / ε) ^ 2 * ((Fintype.card ι : ℝ) +
      2 * Real.log (2 / δ)) * ε ^ 2 = ((7 / 2 : ℝ) * quadFormFourthMomentRatio μ Z) ^ 2 *
      ((Fintype.card ι : ℝ) + 2 * Real.log (2 / δ)) by field_simp [hε0.ne']] at hmul
    linarith) hε0.le
  exact (measureReal_forall_mean_sq_ge_sharp (Nat.cast_pos.mp hn_pos) hZ_meas hZ4 hnondeg hindep
    hident hδ0 hδ1).trans (measureReal_mono fun _ hω v ↦
      (mul_le_mul_of_nonneg_right (sub_le_sub_left h_err 1) (sq_nonneg _)).trans (hω v))

/-- **Sharp `1 / 2`-factor lower-tail guarantee** at `49 σ² (d + 2 log(2/δ)) ≤ n`. -/
theorem measureReal_forall_mean_sq_ge_half_of_sample_size_sharp [Nonempty ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {Z : Ω → EuclideanSpace ℝ ι}
    {Zs : Fin n → Ω → EuclideanSpace ℝ ι} (hZ_meas : AEMeasurable Z μ)
    (hZ4 : ∀ j : ι, Integrable (fun ω ↦ (Z ω j) ^ 4) μ)
    (hnondeg : ∀ v : EuclideanSpace ℝ ι, μ.real {ω | ⟪v, Z ω⟫_ℝ = 0} = 1 → v = 0)
    (hindep : iIndepFun Zs μ) (hident : ∀ i : Fin n, IdentDistrib (Zs i) Z μ μ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hn_large : (49 : ℝ) * (quadFormFourthMomentRatio μ Z) ^ 2 *
      ((Fintype.card ι : ℝ) + 2 * Real.log (2 / δ)) ≤ n) :
    1 - δ ≤ μ.real {ω | ∀ v : EuclideanSpace ℝ ι, (1 / 2 : ℝ) * (quadFormL2Norm μ Z v) ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪v, Zs i ω⟫_ℝ ^ 2} :=
  by simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
    measureReal_forall_mean_sq_ge_one_sub_of_sample_size (ε := 1 / 2) hZ_meas hZ4 hnondeg hindep
      hident hδ0 hδ1 (by norm_num) (by rwa [show ((7 / 2 : ℝ) *
        quadFormFourthMomentRatio μ Z / (1 / 2)) ^ 2 = 49 * (quadFormFourthMomentRatio μ Z) ^ 2
        by ring])

/-- **Oliveira's `1 / 2`-factor lower-tail guarantee** at `196 σ² (d + 2 log(2/δ)) ≤ n`. -/
theorem measureReal_forall_mean_sq_ge_half_of_sample_size [Nonempty ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {Z : Ω → EuclideanSpace ℝ ι}
    {Zs : Fin n → Ω → EuclideanSpace ℝ ι} (hZ_meas : AEMeasurable Z μ)
    (hZ4 : ∀ j : ι, Integrable (fun ω ↦ (Z ω j) ^ 4) μ)
    (hnondeg : ∀ v : EuclideanSpace ℝ ι, μ.real {ω | ⟪v, Z ω⟫_ℝ = 0} = 1 → v = 0)
    (hindep : iIndepFun Zs μ) (hident : ∀ i : Fin n, IdentDistrib (Zs i) Z μ μ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hn_large : (196 : ℝ) * (quadFormFourthMomentRatio μ Z) ^ 2 *
      ((Fintype.card ι : ℝ) + 2 * Real.log (2 / δ)) ≤ n) :
    1 - δ ≤ μ.real {ω | ∀ v : EuclideanSpace ℝ ι, (1 / 2 : ℝ) * (quadFormL2Norm μ Z v) ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪v, Zs i ω⟫_ℝ ^ 2} :=
  measureReal_forall_mean_sq_ge_half_of_sample_size_sharp hZ_meas hZ4 hnondeg hindep hident hδ0
    hδ1 (by
      have ht : 0 < Real.log (2 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι),
        sq_nonneg (quadFormFourthMomentRatio μ Z)])

/-- **Concrete nontrivial two-dimensional Gaussian witness** (`n = 1000`, `δ = 1 / 2`, `σ = √3`).
-/
theorem exists_nontrivial_quadLowerTail_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (n : ℕ) (Z : Ω → EuclideanSpace ℝ (Fin 2)) (Zs : Fin n → Ω → EuclideanSpace ℝ (Fin 2)),
      0 < n ∧ AEMeasurable Z μ ∧
      (∀ j : Fin 2, Integrable (fun ω ↦ (Z ω j) ^ 4) μ) ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), μ.real {ω | ⟪v, Z ω⟫_ℝ = 0} = 1 → v = 0) ∧
      iIndepFun Zs μ ∧ (∀ i : Fin n, IdentDistrib (Zs i) Z μ μ) ∧
      quadFormFourthMomentRatio μ Z = √3 ∧
      0 < 1 - (7 / 2 : ℝ) * quadFormFourthMomentRatio μ Z *
        √(((Fintype.card (Fin 2) : ℝ) + 2 * Real.log (2 / (1 / 2 : ℝ))) / n) ∧
      (1 / 2 : ℝ) ≤ μ.real {ω | ∀ v : EuclideanSpace ℝ (Fin 2),
        (1 - (7 / 2 : ℝ) * quadFormFourthMomentRatio μ Z *
          √(((Fintype.card (Fin 2) : ℝ) + 2 * Real.log (2 / (1 / 2 : ℝ))) / n)) *
          (quadFormL2Norm μ Z v) ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪v, Zs i ω⟫_ℝ ^ 2} := by
  let E := EuclideanSpace ℝ (Fin 2); let γ := stdGaussian E; let n : ℕ := 1000
  let Ω := Fin n → E; let μ : Measure Ω := Measure.pi fun _ ↦ γ
  let Z : Ω → E := fun ω ↦ ω 0; let Zs : Fin n → Ω → E := fun i ω ↦ ω i
  have hZm : AEMeasurable Z μ := (measurable_pi_apply (0 : Fin n)).aemeasurable
  have hmp : MeasurePreserving Z μ γ := measurePreserving_eval _ 0
  have hid i : IdentDistrib (Zs i) Z μ μ := ⟨(measurable_pi_apply i).aemeasurable, hZm,
    by rw [(measurePreserving_eval _ i).map_eq, hmp.map_eq]⟩
  have hZ4 (j : Fin 2) : Integrable (fun ω ↦ (Z ω j) ^ 4) μ := hmp.integrable_comp_of_integrable
    (g := fun x : E ↦ (x j) ^ 4) (((memLp_inner_stdGaussian (EuclideanSpace.single j (1 : ℝ)) 4
      (by simp)).integrable_norm_pow (by norm_num)).congr (.of_forall fun x ↦ by
        simp only [Real.norm_eq_abs, EuclideanSpace.inner_single_left, map_one, one_mul]
        rw [show |x j| ^ 4 = (|x j| ^ 2) ^ 2 by ring, sq_abs]; ring))
  have hint (p : ℕ) (v : E) : ∫ ω, ⟪v, Z ω⟫_ℝ ^ p ∂μ = ∫ x : E, ⟪v, x⟫_ℝ ^ p ∂γ := by
    symm; rw [← hmp.map_eq, integral_map hZm
      (by fun_prop : Continuous fun x : E ↦ ⟪v, x⟫_ℝ ^ p).aestronglyMeasurable]
  have hnd v (hv : μ.real {ω | ⟪v, Z ω⟫_ℝ = 0} = 1) : v = 0 := by
    by_contra hne
    have hc : μ {ω | ⟪v, Z ω⟫_ℝ = 0}ᶜ = 0 := by
      rw [measure_compl (measurableSet_eq_fun (by fun_prop) measurable_const)
        (measure_ne_top μ _), (ENNReal.toReal_eq_one_iff _).mp hv, measure_univ, tsub_self]
    have h0 : ∫ ω, ⟪v, Z ω⟫_ℝ ^ 2 ∂μ = 0 :=
      integral_eq_zero_of_ae ((ae_iff.mpr hc).mono fun _ (h : ⟪v, Z _⟫_ℝ = 0) ↦ by simp [h])
    exact hne (norm_eq_zero.mp (sq_eq_zero_iff.mp (((hint 2 v).trans
      (integral_sq_inner_stdGaussian v)).symm.trans h0)))
  have hσ : quadFormFourthMomentRatio μ Z = √3 := by
    simpa only [quadFormFourthMomentRatio_def, quadFormL2Norm_def, quadFormL4Norm_def, id_eq,
      hint] using quadFormFourthMomentRatio_stdGaussian_id
  have hlog4 : Real.log (2 / (1 / 2 : ℝ)) < 2 := (Real.log_lt_log (by norm_num) (show
    (2 / (1 / 2 : ℝ) : ℝ) < Real.exp 2 by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      nlinarith [Real.add_one_lt_exp one_ne_zero])).trans_eq (Real.log_exp 2)
  have hsq : ((7 / 2 : ℝ) * quadFormFourthMomentRatio μ Z * √(((Fintype.card (Fin 2) : ℝ) +
      2 * Real.log (2 / (1 / 2 : ℝ))) / n)) ^ 2 < 1 ^ 2 := by
    rw [hσ, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    simp only [Fintype.card_fin, n]; norm_num; nlinarith
  have hind : iIndepFun Zs μ := iIndepFun_pi fun _ ↦ aemeasurable_id
  have htail := measureReal_forall_mean_sq_ge_sharp (Zs := Zs) (by norm_num : 0 < n) hZm hZ4 hnd
    hind hid (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  exact ⟨Ω, inferInstance, μ, inferInstance, n, Z, Zs, by norm_num, hZm, hZ4, hnd, hind, hid, hσ,
    by linarith [lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq], by linarith [htail]⟩

end ProbabilityTheory
