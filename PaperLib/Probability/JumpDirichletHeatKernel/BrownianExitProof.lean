module

public import PaperLib.Probability.JumpDirichletHeatKernel.ExitSkeleton

import PaperLib.Probability.JumpDirichletHeatKernel.BrownianBallMoments
import PaperLib.Probability.JumpDirichletHeatKernel.BrownianPathContinuity
import PaperLib.Probability.JumpDirichletHeatKernel.BrownianPathMarkov
import PaperLib.Probability.JumpDirichletHeatKernel.BrownianStoppingBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.PDE.HeatKernel.Basic

/-!
# DeBlassie Brownian Cone Exit-Time Moment Bounds

Pure-proof under standard Lean axioms of the uniform Brownian ($\alpha = 2$) exit-time $L^q$ ($q
\ge 1$) perturbation
moment bounds on Henrot–Pierre uniform-cone domain classes $\mathcal{O}_{\varepsilon, B}$ for
`ProbabilityTheory.IsIsotropicStableExitProcess` on $\mathbb{R}^d$ ($d \ge 1$):

* Euclidean exterior-cone ball inclusion and nearest-frontier-point attainment on bounded open sets,
* 30-step killed Gaussian tube escape lower bound inside $B(Q, 2 R)$ into an exterior cone ball,
  yielding a uniform shell contraction
  $\mathbb{P}_z(\tau_{B(Q, 2 R)} < \tau_D) \le \theta(d, \varepsilon) < 1$ across
  $z \in B(Q, \frac{5}{4} R)$,
* dyadic concentric-shell iteration via `prob_exitTime_gt_ball_mul_le`, Cauchy–Schwarz moment
  summation with `lintegral_exitTime_ball_rpow_le`, and perturbation reduction via
  `lintegral_ennrealAbsDiff_rpow_le_of_exitTime_bound`.

## Main declarations

* `ProbabilityTheory.IsIsotropicStableExitProcess.exists_brownian_cone_exitMomentBound`: uniform
  $L^1$ and $L^q$ ($q \ge 1$) Brownian exit-time perturbation moment bounds on
  `ProbabilityTheory.coneBoundedOpenClass`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Exterior-Cone Geometry, Frontier Attainment, and Elementary Bounds -/

section ConeGeometryHelpers

private lemma ball_subset_puncturedConeSet {d : ℕ} {ε R ρ : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ Real.pi / 2) (hR : 0 < R) (h2R : 2 * R ≤ ε)
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ (1 - Real.cos ε) / (2 * (1 + Real.cos ε)))
    {Q ξ : EuclideanSpace ℝ (Fin d)} (hξ : ‖ξ‖ = 1) :
    Metric.ball (Q + R • ξ) (ρ * R) ⊆ puncturedConeSet Q ξ ε := by
  have hcos_nn : 0 ≤ Real.cos ε :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hε_le⟩
  have hcos_lt : Real.cos ε < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hε.le, hε_le.trans (by linarith [Real.pi_pos])⟩ hε
  have hρ_half : ρ ≤ 1 / 2 := by
    have hden : (0 : ℝ) < 1 + Real.cos ε := by linarith
    refine hρ_le.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  rw [mem_puncturedConeSet_iff]
  let w₀ : EuclideanSpace ℝ (Fin d) := Q + R • ξ
  have hzw : ‖z - w₀‖ < ρ * R := hz
  have hdecomp : z - Q = R • ξ + (z - w₀) := by simp only [w₀]; abel
  have hRξ : ‖R • ξ‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg hR.le, hξ, mul_one]
  have hnorm_hi : ‖z - Q‖ < (1 + ρ) * R := by
    calc ‖z - Q‖ = ‖R • ξ + (z - w₀)‖ := by rw [hdecomp]
      _ ≤ ‖R • ξ‖ + ‖z - w₀‖ := norm_add_le _ _
      _ < R + ρ * R := by rw [hRξ]; linarith
      _ = (1 + ρ) * R := by ring
  have hnorm_lo : (1 - ρ) * R < ‖z - Q‖ := by
    have htri : R ≤ ‖z - Q‖ + ‖z - w₀‖ := by
      calc R = ‖R • ξ‖ := hRξ.symm
        _ = ‖(z - Q) - (z - w₀)‖ := by rw [hdecomp, add_sub_cancel_right]
        _ ≤ ‖z - Q‖ + ‖z - w₀‖ := norm_sub_le _ _
    linarith
  have hinner_lo : (1 - ρ) * R ≤ ⟪z - Q, ξ⟫ := by
    have h1 : ⟪z - Q, ξ⟫ = R + ⟪z - w₀, ξ⟫ := by
      rw [hdecomp, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hξ]
      simp
    have h2 : -‖z - w₀‖ ≤ ⟪z - w₀, ξ⟫ := by
      have hcs := real_inner_le_norm (-(z - w₀)) ξ
      rw [inner_neg_left, norm_neg, hξ, mul_one] at hcs
      linarith
    linarith
  have hcos_ineq : Real.cos ε * (1 + ρ) ≤ 1 - ρ := by
    have hmul : ρ * (2 * (1 + Real.cos ε)) ≤ 1 - Real.cos ε :=
      (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (1 + Real.cos ε))).mp hρ_le
    nlinarith
  refine ⟨?_, by nlinarith, by nlinarith⟩
  calc Real.cos ε * ‖z - Q‖
      ≤ Real.cos ε * ((1 + ρ) * R) := mul_le_mul_of_nonneg_left hnorm_hi.le hcos_nn
    _ = (Real.cos ε * (1 + ρ)) * R := by ring
    _ ≤ (1 - ρ) * R := mul_le_mul_of_nonneg_right hcos_ineq hR.le
    _ ≤ ⟪z - Q, ξ⟫ := hinner_lo

private lemma exists_mem_frontier_dist_eq_boundaryDist {d : ℕ} (hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ D) :
    ∃ Q ∈ frontier D, dist y Q = boundaryDist D y := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  have hDc : Dᶜ.Nonempty := by
    obtain ⟨R, hR⟩ := hD_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
    obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin d))
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    refine ⟨((max R 0 + 1) / ‖v‖) • v, fun hwD ↦ ?_⟩
    have hle : dist (((max R 0 + 1) / ‖v‖) • v) 0 ≤ R := hR hwD
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hvpos.ne'] at hle
    linarith [le_max_left R 0]
  obtain ⟨Q, hQc, hQdist⟩ := hD_open.isClosed_compl.exists_infDist_eq_dist hDc y
  have hdist_eq : dist y Q = boundaryDist D y := by rw [boundaryDist_def, hQdist]
  have hbd_pos : 0 < boundaryDist D y := boundaryDist_pos_of_isOpen hD_open hDc hy
  refine ⟨Q, ⟨?_, fun hQint ↦ hQc (hD_open.interior_eq ▸ hQint)⟩, hdist_eq⟩
  let seq : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ y + (1 - ((n : ℝ) + 1)⁻¹) • (Q - y)
  have hseq_mem : ∀ n : ℕ, seq n ∈ D := fun n ↦ by
    refine ball_subset_of_le_boundaryDist (x := y) le_rfl ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : seq n - y = (1 - ((n : ℝ) + 1)⁻¹) • (Q - y) := by simp [seq]
    have hinv_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ 1 := by rw [inv_le_one₀ (by positivity)]; linarith
    rw [h1, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hinv_le), norm_sub_rev,
      ← dist_eq_norm, hdist_eq]
    nlinarith
  have hseq_lim : Tendsto seq atTop (nhds Q) := by
    have h1 : Tendsto (fun n : ℕ ↦ y + (1 - ((n : ℝ) + 1)⁻¹) • (Q - y)) atTop
        (nhds (y + (1 - (0 : ℝ)) • (Q - y))) :=
      tendsto_const_nhds.add ((tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).smul tendsto_const_nhds)
    simpa [seq] using h1
  exact mem_closure_of_tendsto hseq_lim (Eventually.of_forall hseq_mem)

private lemma geom_sum_le_pow_of_two_le {ρ : ℝ} (hρ : 2 ≤ ρ) (N : ℕ) :
    ∑ k ∈ Finset.range N, ρ ^ k ≤ ρ ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hpos : 0 ≤ ρ ^ N := pow_nonneg (by linarith) N
    nlinarith

private lemma lintegral_indicator_rpow_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : Set Ω} (hE : MeasurableSet E) {τ : Ω → ℝ≥0∞} (hτ : Measurable τ)
    {q a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hμE : μ E ≤ ENNReal.ofReal a)
    (hτ_int : ∫⁻ ω, τ ω ^ (2 * q) ∂μ ≤ ENNReal.ofReal b) :
    ∫⁻ ω, E.indicator (fun ω' ↦ τ ω' ^ q) ω ∂μ ≤
      ENNReal.ofReal (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) := by
  have hprod : E.indicator (fun ω' ↦ τ ω' ^ q) =
      (E.indicator (fun _ ↦ (1 : ℝ≥0∞))) * (fun ω' ↦ τ ω' ^ q) := by
    ext ω; by_cases hω : ω ∈ E <;> simp [hω]
  rw [hprod]
  have hf : AEMeasurable (E.indicator (fun _ ↦ (1 : ℝ≥0∞))) μ :=
    (measurable_const.indicator hE).aemeasurable
  have hg : AEMeasurable (fun ω' ↦ τ ω' ^ q) μ := (hτ.pow_const q).aemeasurable
  have h1 : ∫⁻ ω, (E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) ^ (2 : ℝ) ∂μ = μ E := by
    have hsq : (fun ω ↦ (E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) ^ (2 : ℝ)) =
        E.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext ω; by_cases hω : ω ∈ E <;> simp [hω]
    rw [hsq, lintegral_indicator hE, setLIntegral_const, one_mul]
  have h2 : ∫⁻ ω, (τ ω ^ q) ^ (2 : ℝ) ∂μ = ∫⁻ ω, τ ω ^ (2 * q) ∂μ := by
    congr 1; ext ω; rw [← ENNReal.rpow_mul, mul_comm]
  calc ∫⁻ ω, ((E.indicator (fun _ ↦ (1 : ℝ≥0∞))) * (fun ω' ↦ τ ω' ^ q)) ω ∂μ
      ≤ (∫⁻ ω, (E.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
          (∫⁻ ω, (τ ω ^ q) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
    _ = (μ E) ^ (1 / 2 : ℝ) * (∫⁻ ω, τ ω ^ (2 * q) ∂μ) ^ (1 / 2 : ℝ) := by rw [h1, h2]
    _ ≤ ENNReal.ofReal a ^ (1 / 2 : ℝ) * ENNReal.ofReal b ^ (1 / 2 : ℝ) :=
        mul_le_mul' (ENNReal.rpow_le_rpow hμE (by positivity))
          (ENNReal.rpow_le_rpow hτ_int (by positivity))
    _ = ENNReal.ofReal (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg ha (by positivity),
          ENNReal.ofReal_rpow_of_nonneg hb (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]

end ConeGeometryHelpers

/-! ### 2. 30-Step Killed Gaussian Tube Escape and Shell Contraction -/

section ConeEscapeAndMoments

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
variable {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
variable {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}

private lemma exists_cone_shell_contraction
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime) (hα : α = 2)
    {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ Real.pi / 2) :
    ∃ θ : ℝ, 1 / 2 ≤ θ ∧ θ < 1 ∧
      ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, IsOpen D → HasExteriorConeCondition D ε →
        ∀ {Q : EuclideanSpace ℝ (Fin d)}, Q ∈ frontier D →
          ∀ {R : ℝ}, 0 < R → 2 * R ≤ ε →
            ∀ z ∈ Metric.ball Q ((5 / 4 : ℝ) * R),
              (prob z) {ω | exitTime (Metric.ball Q (2 * R)) ω < exitTime D ω} ≤
                ENNReal.ofReal θ := by
  have hp_eq : p = gaussianWholeSpaceKernel (d := d) := by
    rcases hsys.bochner_or_brownian with ⟨_, hp, _⟩ | ⟨hlt, _⟩
    · exact hp
    · linarith
  have hcos_nn : 0 ≤ Real.cos ε :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hε_le⟩
  have hcos_lt : Real.cos ε < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hε.le, hε_le.trans (by linarith [Real.pi_pos])⟩ hε
  let ρ₀ : ℝ := (1 - Real.cos ε) / (2 * (1 + Real.cos ε))
  have hρ₀_pos : 0 < ρ₀ := div_pos (by linarith) (by linarith)
  let ρ : ℝ := min ρ₀ (1 / 40)
  have hρ_pos : 0 < ρ := lt_min hρ₀_pos (by norm_num)
  have hρ_le_ρ₀ : ρ ≤ ρ₀ := min_le_left _ _
  have hρ_le_40 : ρ ≤ 1 / 40 := min_le_right _ _
  let Vd : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hVd : 0 < Vd := volume_real_unitBall_pos d
  let A₀ : ℝ := ρ ^ d * Vd * (2 * Real.pi) ^ (-(d : ℝ) / 2)
  have hA₀ : 0 < A₀ := by positivity
  let B₀ : ℝ := 2 * (2 : ℝ) ^ ((d : ℝ) / 2)
  have hB₀ : 0 < B₀ := by positivity
  let L₀ : ℝ := max 0 (Real.log (2 * B₀ / A₀)) + 1
  have hL₀ : 0 < L₀ := by positivity
  let c : ℝ := min 1 ((23 / 800 : ℝ) / L₀)
  have hc_pos : 0 < c := lt_min one_pos (div_pos (by norm_num) hL₀)
  have hc_le1 : c ≤ 1 := min_le_left _ _
  have h23_ge : Real.log (2 * B₀ / A₀) ≤ 23 / (800 * c) := by
    have hc_le : c ≤ (23 / 800 : ℝ) / L₀ := min_le_right _ _
    have h1 : L₀ ≤ 23 / (800 * c) := by
      have hmul : c * L₀ ≤ 23 / 800 := (le_div_iff₀ hL₀).mp hc_le
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 800 * c)]
      linarith
    have h2 : Real.log (2 * B₀ / A₀) ≤ L₀ := by
      dsimp only [L₀]; linarith [le_max_right (0 : ℝ) (Real.log (2 * B₀ / A₀))]
    exact h2.trans h1
  let q₀ : ℝ := (A₀ / 2) * Real.exp (-(9 / (800 * c)))
  have hq₀_pos : 0 < q₀ := by positivity
  have hB₀_tail : B₀ * Real.exp (-(32 / (800 * c))) ≤ q₀ := by
    have hexp_le : Real.exp (-(23 / (800 * c))) ≤ A₀ / (2 * B₀) := by
      have hrhs : Real.exp (-Real.log (2 * B₀ / A₀)) = A₀ / (2 * B₀) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      exact (Real.exp_le_exp.mpr (neg_le_neg h23_ge)).trans_eq hrhs
    have hsplit : -(32 / (800 * c)) = -(23 / (800 * c)) + -(9 / (800 * c)) := by ring
    rw [hsplit, Real.exp_add]
    calc B₀ * (Real.exp (-(23 / (800 * c))) * Real.exp (-(9 / (800 * c))))
        = (B₀ * Real.exp (-(23 / (800 * c)))) * Real.exp (-(9 / (800 * c))) := by ring
      _ ≤ (B₀ * (A₀ / (2 * B₀))) * Real.exp (-(9 / (800 * c))) := by gcongr
      _ = q₀ := by
          dsimp only [q₀]; field_simp [hB₀.ne']
  let θ : ℝ := max (1 / 2 : ℝ) (1 - q₀ ^ 30)
  refine ⟨θ, le_max_left _ _, max_lt (by norm_num) (by linarith [pow_pos hq₀_pos 30]), ?_⟩
  intro D hD_open hD_ext Q hQ R hR h2R z hz
  obtain ⟨ξ, hξ, hcone_sub⟩ := hD_ext.2.2 Q hQ
  let w₀ : EuclideanSpace ℝ (Fin d) := Q + R • ξ
  let zj : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦ z + ((j : ℝ) / 30) • (w₀ - z)
  let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun j ↦ Metric.ball (zj j) (ρ * R)
  let W : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball Q (2 * R)
  have hW_open : IsOpen W := Metric.isOpen_ball
  have hpW := hsys.killedFamily.isSymmetricSubMarkovDensity hW_open
  have hzQ : ‖z - Q‖ < (5 / 4 : ℝ) * R := by rwa [Metric.mem_ball, dist_eq_norm] at hz
  have hw₀Q : ‖w₀ - Q‖ = R := by
    simp only [w₀, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le, hξ, mul_one]
  have hw₀z : ‖w₀ - z‖ < (9 / 4 : ℝ) * R := by
    calc ‖w₀ - z‖ = ‖(w₀ - Q) - (z - Q)‖ := by congr 1; abel
      _ ≤ ‖w₀ - Q‖ + ‖z - Q‖ := norm_sub_le _ _
      _ < R + (5 / 4 : ℝ) * R := by rw [hw₀Q]; linarith
      _ = (9 / 4 : ℝ) * R := by ring
  have hzjQ : ∀ j ≤ 30, ‖zj j - Q‖ < (5 / 4 : ℝ) * R := fun j hj ↦ by
    let t : ℝ := (j : ℝ) / 30
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by
      dsimp only [t]; rw [div_le_one (by norm_num)]; exact_mod_cast hj
    have heq : zj j - Q = (1 - t) • (z - Q) + t • (w₀ - Q) := by
      dsimp only [zj, t]; module
    calc ‖zj j - Q‖
        ≤ ‖(1 - t) • (z - Q)‖ + ‖t • (w₀ - Q)‖ := by rw [heq]; exact norm_add_le _ _
      _ = (1 - t) * ‖z - Q‖ + t * ‖w₀ - Q‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
            Real.norm_of_nonneg ht0]
      _ < (1 - t) * ((5 / 4 : ℝ) * R) + t * ((5 / 4 : ℝ) * R) := by
          rw [hw₀Q]
          rcases eq_or_lt_of_le ht1 with h1 | hlt1
          · rw [h1]; linarith
          · have hsub : 0 < 1 - t := sub_pos.mpr hlt1
            nlinarith
      _ = (5 / 4 : ℝ) * R := by ring
  have hB_in_32 : ∀ j ≤ 30, ∀ x ∈ B j, ‖x - Q‖ < (3 / 2 : ℝ) * R := fun j hj x hx ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    calc ‖x - Q‖ = ‖(x - zj j) + (zj j - Q)‖ := by congr 1; abel
      _ ≤ ‖x - zj j‖ + ‖zj j - Q‖ := norm_add_le _ _
      _ < ρ * R + (5 / 4 : ℝ) * R := add_lt_add hx (hzjQ j hj)
      _ ≤ (1 / 40 : ℝ) * R + (5 / 4 : ℝ) * R := by gcongr
      _ < (3 / 2 : ℝ) * R := by linarith
  have hB_sub_W : ∀ j ≤ 30, B j ⊆ W := fun j hj x hx ↦ by
    rw [Metric.mem_ball, dist_eq_norm]; linarith [hB_in_32 j hj x hx]
  have hB_ball_W : ∀ j ≤ 30, ∀ x ∈ B j, Metric.ball x (R / 2) ⊆ W := fun j hj x hx y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    calc ‖y - Q‖ = ‖(y - x) + (x - Q)‖ := by congr 1; abel
      _ ≤ ‖y - x‖ + ‖x - Q‖ := norm_add_le _ _
      _ < R / 2 + (3 / 2 : ℝ) * R := add_lt_add hy (hB_in_32 j hj x hx)
      _ = 2 * R := by ring
  have hB30_compl : B 30 ⊆ Dᶜ := by
    have hz30 : zj 30 = w₀ := by
      dsimp only [zj]; norm_num
    change Metric.ball (zj 30) (ρ * R) ⊆ Dᶜ
    rw [hz30]
    exact (ball_subset_puncturedConeSet hε hε_le hR h2R hρ_pos hρ_le_ρ₀ hξ).trans hcone_sub
  let h : ℝ := c * R ^ 2
  have hh : 0 < h := by positivity
  have hstep_lb : ∀ j < 30, ∀ x ∈ B j,
      ENNReal.ofReal q₀ ≤ ∫⁻ y in B (j + 1), ENNReal.ofReal (pD W h x y) := by
    intro j hj x hx
    have : IsProbabilityMeasure (prob x) := hsys.isProbabilityMeasure x
    have hdist_xy : ∀ y ∈ B (j + 1), ‖x - y‖ < (3 / 20 : ℝ) * R := fun y hy ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hx hy
      have hstep_z : zj (j + 1) - zj j = (1 / 30 : ℝ) • (w₀ - z) := by
        dsimp only [zj]; push_cast; module
      have hnz : ‖zj (j + 1) - zj j‖ < (3 / 40 : ℝ) * R := by
        rw [hstep_z, norm_smul, Real.norm_of_nonneg (by norm_num)]
        nlinarith
      calc ‖x - y‖ = ‖(x - zj j) - (zj (j + 1) - zj j) - (y - zj (j + 1))‖ := by congr 1; abel
        _ ≤ ‖(x - zj j) - (zj (j + 1) - zj j)‖ + ‖y - zj (j + 1)‖ := norm_sub_le _ _
        _ ≤ ‖x - zj j‖ + ‖zj (j + 1) - zj j‖ + ‖y - zj (j + 1)‖ := by
            gcongr; exact norm_sub_le _ _
        _ < ρ * R + (3 / 40 : ℝ) * R + ρ * R := add_lt_add (add_lt_add hx hnz) hy
        _ ≤ (1 / 40 : ℝ) * R + (3 / 40 : ℝ) * R + (1 / 40 : ℝ) * R := by gcongr
        _ < (3 / 20 : ℝ) * R := by linarith
    have hp_lb : ∀ y ∈ B (j + 1),
        (2 * Real.pi) ^ (-(d : ℝ) / 2) * (R ^ d)⁻¹ * Real.exp (-(9 / (800 * c))) ≤ p h x y := by
      intro y hy
      rw [hp_eq, gaussianWholeSpaceKernel_of_pos hh, TauCeti.heatKernel_apply,
        finrank_euclideanSpace_fin]
      have h4h : 4 * Real.pi * (h / 2) = (2 * Real.pi) * (c * R ^ 2) := by
        dsimp only [h]; ring
      have h4h2 : 4 * (h / 2) = 2 * h := by ring
      have hc_pow : (1 : ℝ) ≤ c ^ (-(d : ℝ) / 2) := by
        rw [neg_div, Real.rpow_neg hc_pos.le, ← Real.inv_rpow hc_pos.le]
        exact Real.one_le_rpow ((one_le_inv₀ hc_pos).mpr hc_le1) (by positivity)
      have hR_pow : (R ^ 2) ^ (-(d : ℝ) / 2) = (R ^ d)⁻¹ := by
        rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le,
          show ((2 : ℕ) : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) by push_cast; ring,
          Real.rpow_neg hR.le, Real.rpow_natCast]
      have hbase : (4 * Real.pi * (h / 2)) ^ (-(d : ℝ) / 2) =
          (2 * Real.pi) ^ (-(d : ℝ) / 2) * (c ^ (-(d : ℝ) / 2) * (R ^ d)⁻¹) := by
        rw [h4h, Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow hc_pos.le (sq_nonneg R), hR_pow]
      have hexp_ge : Real.exp (-(9 / (800 * c))) ≤ Real.exp (-‖x - y‖ ^ 2 / (2 * h)) := by
        refine Real.exp_le_exp.mpr ?_
        have hsq : ‖x - y‖ ^ 2 ≤ ((3 / 20 : ℝ) * R) ^ 2 := by
          exact pow_le_pow_left₀ (norm_nonneg _) (hdist_xy y hy).le 2
        have hdiv : ‖x - y‖ ^ 2 / (2 * h) ≤ 9 / (800 * c) := by
          calc ‖x - y‖ ^ 2 / (2 * h)
              ≤ ((3 / 20 : ℝ) * R) ^ 2 / (2 * (c * R ^ 2)) :=
                div_le_div_of_nonneg_right hsq (by positivity)
            _ = 9 / (800 * c) := by field_simp [hR.ne', hc_pos.ne']; ring
        rw [neg_div]
        exact neg_le_neg hdiv
      rw [hbase, h4h2]
      calc (2 * Real.pi) ^ (-(d : ℝ) / 2) * (R ^ d)⁻¹ * Real.exp (-(9 / (800 * c)))
          = (2 * Real.pi) ^ (-(d : ℝ) / 2) * (1 * (R ^ d)⁻¹) * Real.exp (-(9 / (800 * c))) := by
            ring
        _ ≤ (2 * Real.pi) ^ (-(d : ℝ) / 2) * (c ^ (-(d : ℝ) / 2) * (R ^ d)⁻¹) *
              Real.exp (-‖x - y‖ ^ 2 / (2 * h)) := by gcongr
    have hwhole_lb : 2 * q₀ ≤ ∫ y in B (j + 1), p h x y := by
      have hp_int : IntegrableOn (fun y ↦ p h x y) (B (j + 1)) volume :=
        (hsys.killedFamily.isSymmetricSubMarkovDensity_ambient.integrableOn_set hh x (B (j + 1)))
      have hvol_fin : volume (B (j + 1)) ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
      have hint := setIntegral_mono_on (integrableOn_const hvol_fin) hp_int
        Metric.isOpen_ball.measurableSet hp_lb
      rw [setIntegral_const, smul_eq_mul,
        volume_real_ball_eq d (zj (j + 1)) (mul_pos hρ_pos hR)] at hint
      have hRd_ne : R ^ d ≠ 0 := (pow_pos hR d).ne'
      have hcalc : (ρ * R) ^ d * Vd *
          ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (R ^ d)⁻¹ * Real.exp (-(9 / (800 * c)))) =
          2 * q₀ := by
        dsimp only [q₀, A₀, Vd]
        rw [mul_pow]
        field_simp [hRd_ne]
      linarith
    have hwhole_prob : (prob x) {ω | X h ω ∈ B (j + 1)} =
        ENNReal.ofReal (∫ y in B (j + 1), p h x y) := by
      have hmk := hsys.markov_pathPastSigma le_rfl hh
        (MeasurableSet.univ : MeasurableSet[pathPastSigma X 0] Set.univ)
        (Metric.isOpen_ball.measurableSet : MeasurableSet (B (j + 1))) x
      rw [univ_inter, zero_add, Measure.restrict_univ] at hmk
      have hae : (fun ω ↦ ENNReal.ofReal (∫ y in B (j + 1), p h (X 0 ω) y)) =ᵐ[prob x]
          fun _ ↦ ENNReal.ofReal (∫ y in B (j + 1), p h x y) := by
        filter_upwards [hsys.ae_start_rightCont x] with ω hω
        rw [hω.1]
      rw [hmk, lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
    have hexit_le : (prob x) {ω | exitTime W ω ≤ ENNReal.ofReal h} ≤ ENNReal.ofReal q₀ := by
      have hsub_ae : ({ω | exitTime W ω ≤ ENNReal.ofReal h} : Set Ω) ≤ᵐ[prob x]
          {ω | ∃ s ∈ Icc (0 : ℝ) h, (2 / 5 : ℝ) * R < ‖X s ω - x‖} := by
        filter_upwards [hsys.ae_start_rightCont x, hsys.ae_exitTime_eq_sInf hW_open x]
          with ω ⟨_, hrc⟩ hτW hle
        by_contra hnot
        push Not at hnot
        have hIcc : ∀ s ∈ Icc (0 : ℝ) h, X s ω ∈ W := fun s hs ↦
          hB_ball_W j hj.le x hx (by
            rw [Metric.mem_ball, dist_eq_norm]; linarith [hnot s hs])
        have hnhds : {u | X u ω ∈ W} ∈ nhdsWithin h (Ici h) :=
          (hrc h hh.le).preimage_mem_nhdsWithin (hW_open.mem_nhds (hIcc h ⟨hh.le, le_rfl⟩))
        rw [Metric.mem_nhdsWithin_iff] at hnhds
        obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
        have hge : ENNReal.ofReal (h + δ / 2) ≤ exitTime W ω := by
          rw [hτW]
          refine le_sInf ?_
          rintro r ⟨u, hu0, rfl, huW⟩
          refine ENNReal.ofReal_le_ofReal ?_
          by_contra hult
          push Not at hult
          rcases le_or_gt u h with huh | hhu
          · exact huW (hIcc u ⟨hu0, huh⟩)
          · refine huW (hδ ⟨?_, hhu.le⟩)
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hhu)]
            linarith
        have hlt : ENNReal.ofReal h < ENNReal.ofReal (h + δ / 2) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
        exact not_lt_of_ge hle (lt_of_lt_of_le hlt hge)
      have hexp_eq : ((2 / 5 : ℝ) * R) ^ 2 / (4 * h) = 32 / (800 * c) := by
        dsimp only [h]; field_simp [hR.ne', hc_pos.ne']; ring
      calc (prob x) {ω | exitTime W ω ≤ ENNReal.ofReal h}
          ≤ (prob x) {ω | ∃ s ∈ Icc (0 : ℝ) h, (2 / 5 : ℝ) * R < ‖X s ω - x‖} :=
            measure_mono_ae hsub_ae
        _ ≤ ENNReal.ofReal (B₀ * Real.exp (-(((2 / 5 : ℝ) * R) ^ 2 / (4 * h)))) :=
            hsys.prob_exists_norm_sub_gt_le hα hh (by positivity) x
        _ = ENNReal.ofReal (B₀ * Real.exp (-(32 / (800 * c)))) := by rw [hexp_eq]
        _ ≤ ENNReal.ofReal q₀ := ENNReal.ofReal_le_ofReal hB₀_tail
    have hkilled_prob : (prob x) {ω | ENNReal.ofReal h < exitTime W ω ∧ X h ω ∈ B (j + 1)} =
        ENNReal.ofReal (∫ y in B (j + 1), pD W h x y) := by
      rw [← hsys.killed_transition_law hW_open Metric.isOpen_ball.measurableSet
        (hB_sub_W (j + 1) (Nat.succ_le_of_lt hj)) hh x,
        measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hunion : {ω | X h ω ∈ B (j + 1)} ⊆
        {ω | ENNReal.ofReal h < exitTime W ω ∧ X h ω ∈ B (j + 1)} ∪
          {ω | exitTime W ω ≤ ENNReal.ofReal h} := fun ω hω ↦ by
      rcases lt_or_ge (ENNReal.ofReal h) (exitTime W ω) with hlt | hge
      · exact Or.inl ⟨hlt, hω⟩
      · exact Or.inr hge
    have hsum_le : ENNReal.ofReal (2 * q₀) ≤
        ENNReal.ofReal ((∫ y in B (j + 1), pD W h x y) + q₀) := by
      have hint_nn : 0 ≤ ∫ y in B (j + 1), pD W h x y :=
        integral_nonneg fun y ↦ hpW.nonneg hh x y
      rw [ENNReal.ofReal_add hint_nn hq₀_pos.le]
      calc ENNReal.ofReal (2 * q₀)
          ≤ ENNReal.ofReal (∫ y in B (j + 1), p h x y) := ENNReal.ofReal_le_ofReal hwhole_lb
        _ = (prob x) {ω | X h ω ∈ B (j + 1)} := hwhole_prob.symm
        _ ≤ (prob x) ({ω | ENNReal.ofReal h < exitTime W ω ∧ X h ω ∈ B (j + 1)} ∪
              {ω | exitTime W ω ≤ ENNReal.ofReal h}) := measure_mono hunion
        _ ≤ (prob x) {ω | ENNReal.ofReal h < exitTime W ω ∧ X h ω ∈ B (j + 1)} +
              (prob x) {ω | exitTime W ω ≤ ENNReal.ofReal h} := measure_union_le _ _
        _ ≤ ENNReal.ofReal (∫ y in B (j + 1), pD W h x y) + ENNReal.ofReal q₀ := by
            rw [hkilled_prob]; exact add_le_add_right hexit_le _
    have hreal_lb : q₀ ≤ ∫ y in B (j + 1), pD W h x y := by
      have hint_nn : 0 ≤ ∫ y in B (j + 1), pD W h x y :=
        integral_nonneg fun y ↦ hpW.nonneg hh x y
      have h1 := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hint_nn hq₀_pos.le)).mp hsum_le
      linarith
    rw [← ofReal_integral_eq_lintegral_ofReal (hpW.integrableOn_set hh x (B (j + 1)))
      (ae_of_all _ fun y ↦ hpW.nonneg hh x y)]
    exact ENNReal.ofReal_le_ofReal hreal_lb
  have hchain : ∀ m ≤ 29,
      ENNReal.ofReal (q₀ ^ (m + 1)) ≤
        ∫⁻ y in B (m + 1), ENNReal.ofReal (pD W (((m + 1 : ℕ) : ℝ) * h) z y) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hzB0 : z ∈ B 0 := by
        dsimp only [B, zj]; rw [Metric.mem_ball]; simp [mul_pos hρ_pos hR]
      simpa using hstep_lb 0 (by norm_num) z hzB0
    | succ m ih =>
      intro hm
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * h := by positivity
      have htime : (((m + 2 : ℕ) : ℝ) * h) = ((m + 1 : ℕ) : ℝ) * h + h := by
        push_cast; ring
      have hck : ∀ y,
          ∫⁻ u in B (m + 1),
              ENNReal.ofReal (pD W (((m + 1 : ℕ) : ℝ) * h) z u) * ENNReal.ofReal (pD W h u y) ≤
            ENNReal.ofReal (pD W (((m + 2 : ℕ) : ℝ) * h) z y) := fun y ↦ by
        rw [htime, hpW.chapmanKolmogorov hm1_pos hh z y,
          ofReal_integral_eq_lintegral_ofReal (hpW.integrableOn_mul hm1_pos hh z y)
            (ae_of_all _ fun u ↦ mul_nonneg (hpW.nonneg hm1_pos z u) (hpW.nonneg hh u y))]
        have hmul_eq : (fun u ↦ ENNReal.ofReal (pD W (((m + 1 : ℕ) : ℝ) * h) z u) *
            ENNReal.ofReal (pD W h u y)) =
            fun u ↦ ENNReal.ofReal (pD W (((m + 1 : ℕ) : ℝ) * h) z u * pD W h u y) := by
          ext u; rw [ENNReal.ofReal_mul (hpW.nonneg hm1_pos z u)]
        rw [hmul_eq]
        exact lintegral_mono_set (hB_sub_W (m + 1) (by omega))
      have hmeas_prod : AEMeasurable
          (Function.uncurry fun (y : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) ↦
            ENNReal.ofReal (pD W (((m + 1 : ℕ) : ℝ) * h) z u) * ENNReal.ofReal (pD W h u y))
          ((volume.restrict (B (m + 2))).prod (volume.restrict (B (m + 1)))) := by
        have h1 : Measurable (fun yu : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            ENNReal.ofReal (pD W (((m + 1 : ℕ) : ℝ) * h) z yu.2)) :=
          ENNReal.measurable_ofReal.comp <| hpW.measurable.comp <|
            measurable_const.prodMk (measurable_const.prodMk measurable_snd)
        have h2 : Measurable (fun yu : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            ENNReal.ofReal (pD W h yu.2 yu.1)) :=
          ENNReal.measurable_ofReal.comp <| hpW.measurable.comp <|
            measurable_const.prodMk (measurable_snd.prodMk measurable_fst)
        exact (h1.mul h2).aemeasurable
      calc ENNReal.ofReal (q₀ ^ (m + 2))
          = ENNReal.ofReal (q₀ ^ (m + 1)) * ENNReal.ofReal q₀ := by
            rw [pow_succ, ENNReal.ofReal_mul (pow_nonneg hq₀_pos.le _)]
        _ ≤ (∫⁻ u in B (m + 1), ENNReal.ofReal (pD W (((m + 1 : ℕ) : ℝ) * h) z u)) *
              ENNReal.ofReal q₀ := mul_le_mul_left (ih (by omega)) _
        _ = ∫⁻ u in B (m + 1),
              ENNReal.ofReal (pD W (((m + 1 : ℕ) : ℝ) * h) z u) * ENNReal.ofReal q₀ :=
            (lintegral_mul_const _ (ENNReal.measurable_ofReal.comp <| hpW.measurable.comp <|
              measurable_const.prodMk (measurable_const.prodMk measurable_id))).symm
        _ ≤ ∫⁻ u in B (m + 1),
              ENNReal.ofReal (pD W (((m + 1 : ℕ) : ℝ) * h) z u) *
                (∫⁻ y in B (m + 2), ENNReal.ofReal (pD W h u y)) :=
            lintegral_mono_ae (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet
              fun u hu ↦ mul_le_mul_right (hstep_lb (m + 1) (by omega) u hu) _)
        _ = ∫⁻ u in B (m + 1), ∫⁻ y in B (m + 2),
              ENNReal.ofReal (pD W (((m + 1 : ℕ) : ℝ) * h) z u) *
                ENNReal.ofReal (pD W h u y) := by
            congr 1; ext u
            exact (lintegral_const_mul _ (ENNReal.measurable_ofReal.comp <| hpW.measurable.comp <|
              measurable_const.prodMk (measurable_const.prodMk measurable_id))).symm
        _ = ∫⁻ y in B (m + 2), ∫⁻ u in B (m + 1),
              ENNReal.ofReal (pD W (((m + 1 : ℕ) : ℝ) * h) z u) *
                ENNReal.ofReal (pD W h u y) :=
            (lintegral_lintegral_swap hmeas_prod).symm
        _ ≤ ∫⁻ y in B (m + 2), ENNReal.ofReal (pD W (((m + 2 : ℕ) : ℝ) * h) z y) :=
            lintegral_mono hck
  let T : ℝ := ((30 : ℕ) : ℝ) * h
  have hT : 0 < T := by positivity
  have h30 : ENNReal.ofReal (q₀ ^ 30) ≤ ENNReal.ofReal (∫ y in B 30, pD W T z y) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hpW.integrableOn_set hT z (B 30))
      (ae_of_all _ fun y ↦ hpW.nonneg hT z y)]
    exact hchain 29 le_rfl
  let E : Set Ω := {ω | ENNReal.ofReal T < exitTime W ω ∧ X T ω ∈ B 30}
  have hE_meas : MeasurableSet E :=
    (measurableSet_lt measurable_const (hsys.measurable_exitTime hW_open)).inter
      (hsys.measurable_X hT.le Metric.isOpen_ball.measurableSet)
  have : IsProbabilityMeasure (prob z) := hsys.isProbabilityMeasure z
  have hprobE : (prob z) E = ENNReal.ofReal (∫ y in B 30, pD W T z y) := by
    rw [← hsys.killed_transition_law hW_open Metric.isOpen_ball.measurableSet
      (hB_sub_W 30 le_rfl) hT z, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hsub_compl : ({ω | exitTime W ω < exitTime D ω} : Set Ω) ≤ᵐ[prob z] Eᶜ := by
    filter_upwards [hsys.ae_exitTime_eq_sInf hD_open z] with ω hτD hWD hE
    have hDle : exitTime D ω ≤ ENNReal.ofReal T := by
      rw [hτD]; exact sInf_le ⟨T, hT.le, rfl, hB30_compl hE.2⟩
    exact not_lt_of_ge hDle (hE.1.trans hWD)
  calc (prob z) {ω | exitTime W ω < exitTime D ω}
      ≤ (prob z) Eᶜ := measure_mono_ae hsub_compl
    _ = 1 - (prob z) E := prob_compl_eq_one_sub hE_meas
    _ ≤ 1 - ENNReal.ofReal (q₀ ^ 30) := by
        rw [hprobE]; exact tsub_le_tsub_left h30 1
    _ = ENNReal.ofReal (1 - q₀ ^ 30) := by
        rw [ENNReal.ofReal_sub 1 (pow_nonneg hq₀_pos.le 30), ENNReal.ofReal_one]
    _ ≤ ENNReal.ofReal θ := ENNReal.ofReal_le_ofReal (le_max_right _ _)

private lemma exists_exitTime_rpow_bound_of_shell_contraction
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime) (hα : α = 2)
    {ε B θ q : ℝ} (hε : 0 < ε) (hB : 0 < B) (hθ_lo : 1 / 2 ≤ θ) (hθ_hi : θ < 1) (hq : 1 ≤ q)
    (hstep : ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, IsOpen D → HasExteriorConeCondition D ε →
      ∀ {Q : EuclideanSpace ℝ (Fin d)}, Q ∈ frontier D →
        ∀ {R : ℝ}, 0 < R → 2 * R ≤ ε →
          ∀ z ∈ Metric.ball Q ((5 / 4 : ℝ) * R),
            (prob z) {ω | exitTime (Metric.ball Q (2 * R)) ω < exitTime D ω} ≤
              ENNReal.ofReal θ) :
    let β : ℝ := Real.log θ⁻¹ / (2 * Real.log 2)
    ∃ M > 0, ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, D ∈ coneBoundedOpenClass ε B →
      ∀ y ∈ D, ∫⁻ ω, exitTime D ω ^ q ∂(prob y) ≤
        ENNReal.ofReal (M * boundaryDist D y ^ β) := by
  intro β
  have hθ_pos : 0 < θ := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hβ_pos : 0 < β :=
    div_pos (Real.log_pos ((one_lt_inv₀ hθ_pos).mpr hθ_hi)) (by positivity)
  have hβ_le_half : β ≤ 1 / 2 := by
    have hinv_le : θ⁻¹ ≤ 2 := (inv_le_comm₀ hθ_pos two_pos).mpr (by linarith)
    have hlog_le : Real.log θ⁻¹ ≤ Real.log 2 := Real.log_le_log (inv_pos.mpr hθ_pos) hinv_le
    dsimp only [β]
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hθ_rpow : θ ^ (1 / 2 : ℝ) = (2 : ℝ) ^ (-β) := by
    have hlog : Real.log (θ ^ (1 / 2 : ℝ)) = Real.log ((2 : ℝ) ^ (-β)) := by
      rw [Real.log_rpow hθ_pos, Real.log_rpow two_pos]
      dsimp only [β]
      rw [Real.log_inv]
      field_simp [hlog2_pos.ne']
    exact Real.log_injOn_pos (Real.rpow_pos_of_pos hθ_pos _) (Real.rpow_pos_of_pos two_pos _) hlog
  obtain ⟨C2q, hC2q_pos, hball2q⟩ :=
    hsys.lintegral_exitTime_ball_rpow_le hα (by linarith : 1 ≤ 2 * q)
  obtain ⟨Cq_b, hCq_b_pos, hballq⟩ := hsys.lintegral_exitTime_ball_rpow_le hα hq
  let M₁ : ℝ := Cq_b * B ^ (2 * q) / (ε / 4) ^ β
  let M₂ : ℝ := C2q ^ (1 / 2 : ℝ) *
    ((2 : ℝ) ^ (2 * q) * (ε / 2) ^ (2 * q) + B ^ (2 * q)) * (4 / ε) ^ β
  let M : ℝ := max M₁ M₂
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity : 0 < M₁) (le_max_left _ _)
  refine ⟨M, hM_pos, fun {D} hD y hy ↦ ?_⟩
  rcases hD with ⟨hD_open, hD_sub, hD_ucone⟩
  have hD_bdd : Bornology.IsBounded D := Metric.isBounded_ball.subset hD_sub
  have hD_ext : HasExteriorConeCondition D ε := hD_ucone.hasExteriorConeCondition hD_open
  have hD_le_B : exitTime D ≤ᵐ[prob y] exitTime (Metric.ball 0 B) :=
    hsys.exitTime_mono_ae hD_open Metric.isOpen_ball hD_sub y
  let r : ℝ := boundaryDist D y
  by_cases hr_ge : ε / 4 ≤ r
  · have hr_pow : (ε / 4) ^ β ≤ r ^ β := Real.rpow_le_rpow (by positivity) hr_ge hβ_pos.le
    calc ∫⁻ ω, exitTime D ω ^ q ∂(prob y)
        ≤ ∫⁻ ω, exitTime (Metric.ball 0 B) ω ^ q ∂(prob y) :=
          lintegral_mono_ae (hD_le_B.mono fun ω hω ↦ ENNReal.rpow_le_rpow hω (by linarith))
      _ ≤ ENNReal.ofReal (Cq_b * B ^ (2 * q)) := hballq 0 hB y
      _ ≤ ENNReal.ofReal (M * r ^ β) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : Cq_b * B ^ (2 * q) = M₁ * (ε / 4) ^ β := by
            dsimp only [M₁]; rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by positivity) β).ne']
          calc Cq_b * B ^ (2 * q) = M₁ * (ε / 4) ^ β := h1
            _ ≤ M₁ * r ^ β := mul_le_mul_of_nonneg_left hr_pow (by positivity)
            _ ≤ M * r ^ β :=
                mul_le_mul_of_nonneg_right (le_max_left _ _)
                  (Real.rpow_nonneg (boundaryDist_nonneg D y) β)
  · push Not at hr_ge
    obtain ⟨Q, hQ, hdistQ⟩ := exists_mem_frontier_dist_eq_boundaryDist hsys.one_le_dim
      hD_open hD_bdd hy
    have hDc : Dᶜ.Nonempty := ⟨Q, fun hQD ↦ hQ.2 (hD_open.interior_eq.symm ▸ hQD)⟩
    have hr_pos : 0 < r := boundaryDist_pos_of_isOpen hD_open hDc hy
    let K : ℕ := ⌊ε / (2 * r)⌋₊
    have hK_ge2 : 2 ≤ K := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * r)]
      push_cast; linarith
    let N : ℕ := Nat.log 2 K
    have h2N_le : (2 : ℝ) ^ N * r ≤ ε / 2 := by
      have h1 : (2 ^ N : ℕ) ≤ K := Nat.pow_log_le_self 2 (by omega)
      have h2 : ((2 ^ N : ℕ) : ℝ) ≤ ε / (2 * r) :=
        (Nat.cast_le.mpr h1).trans (Nat.floor_le (by positivity))
      push_cast at h2
      have h3 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * r)).mp h2
      linarith
    have h2N_gt : ε / 4 < (2 : ℝ) ^ N * r := by
      have h1 : K < 2 ^ (N + 1) := Nat.lt_pow_succ_log_self (by norm_num) K
      have h2 : ε / (2 * r) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : (K : ℝ) + 1 ≤ ((2 ^ (N + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      have h4 : ε / (2 * r) < (2 : ℝ) ^ (N + 1) := h2.trans_le (by simpa using h3)
      have h5 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * r)).mp h4
      rw [pow_succ'] at h5
      linarith
    have h2N_neg_β : (2 : ℝ) ^ (-(N : ℝ) * β) ≤ (4 / ε) ^ β * r ^ β := by
      have hinv : ((2 : ℝ) ^ N)⁻¹ ≤ (4 / ε) * r := by
        rw [inv_le_iff_one_le_mul₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)]
        have : 1 ≤ (4 / ε) * ((2 : ℝ) ^ N * r) := by
          rw [div_mul_eq_mul_div, one_le_div hε]; linarith
        linarith
      calc (2 : ℝ) ^ (-(N : ℝ) * β)
          = (((2 : ℝ) ^ N)⁻¹) ^ β := by
            rw [← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_neg two_pos.le,
              ← Real.rpow_mul two_pos.le]
        _ ≤ ((4 / ε) * r) ^ β := Real.rpow_le_rpow (by positivity) hinv hβ_pos.le
        _ = (4 / ε) ^ β * r ^ β := Real.mul_rpow (by positivity) hr_pos.le
    let σ : ℕ → Ω → ℝ≥0∞ := fun k ↦ exitTime (Metric.ball Q ((2 : ℝ) ^ k * r))
    let E : ℕ → Set Ω := fun k ↦ {ω | σ k ω < exitTime D ω}
    have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
      measurableSet_lt (hsys.measurable_exitTime Metric.isOpen_ball)
        (hsys.measurable_exitTime hD_open)
    have hE_prob : ∀ k ≤ N, (prob y) (E k) ≤ ENNReal.ofReal (θ ^ k) := by
      intro k
      induction k with
      | zero =>
        intro _
        have : IsProbabilityMeasure (prob y) := hsys.isProbabilityMeasure y
        rw [pow_zero, ENNReal.ofReal_one]
        exact prob_le_one
      | succ k ih =>
        intro hk
        let Rk : ℝ := (2 : ℝ) ^ k * r
        have hRk : 0 < Rk := by positivity
        have h2Rk_eq : 2 * Rk = (2 : ℝ) ^ (k + 1) * r := by
          dsimp only [Rk]; rw [pow_succ']; ring
        have h2Rk_le : 2 * Rk ≤ ε := by
          rw [h2Rk_eq]
          have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ N :=
            pow_le_pow_right₀ (by norm_num) hk
          have h1 : (2 : ℝ) ^ (k + 1) * r ≤ (2 : ℝ) ^ N * r :=
            mul_le_mul_of_nonneg_right hpow hr_pos.le
          linarith
        have hy_cl : y ∈ Metric.closedBall Q Rk := by
          rw [Metric.mem_closedBall, hdistQ]
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          nlinarith
        have hstep_k := hsys.prob_exitTime_gt_ball_mul_le hα hD_open hD_bdd Q hRk
          (fun z hz ↦ hstep hD_open hD_ext hQ hRk h2Rk_le z hz) hy_cl
        calc (prob y) (E (k + 1))
            = (prob y) {ω | exitTime (Metric.ball Q (2 * Rk)) ω < exitTime D ω} := by
              simp only [E, σ, h2Rk_eq]
          _ ≤ ENNReal.ofReal θ * (prob y) (E k) := hstep_k
          _ ≤ ENNReal.ofReal θ * ENNReal.ofReal (θ ^ k) :=
              mul_le_mul_right (ih (Nat.le_of_succ_le hk)) _
          _ = ENNReal.ofReal (θ ^ (k + 1)) := by
              rw [← ENNReal.ofReal_mul hθ_pos.le, pow_succ']
    have hσ0 : σ 0 =ᵐ[prob y] 0 := by
      have hnot : y ∉ Metric.ball Q ((2 : ℝ) ^ 0 * r) := by
        rw [Metric.mem_ball, pow_zero, one_mul, hdistQ]; exact lt_irrefl _
      exact hsys.exitTime_eq_zero_of_notMem_ae Metric.isOpen_ball hnot
    have hpw : ∀ᵐ ω ∂(prob y), exitTime D ω ^ q ≤
        (∑ k ∈ Finset.range N, (E k).indicator (fun ω' ↦ σ (k + 1) ω' ^ q) ω) +
          (E N).indicator (fun ω' ↦ exitTime (Metric.ball 0 B) ω' ^ q) ω := by
      classical
      filter_upwards [hσ0, hD_le_B] with ω hσ0ω hDBω
      change σ 0 ω = 0 at hσ0ω
      rcases eq_or_ne (exitTime D ω) 0 with hD0 | hDpos
      · rw [hD0, ENNReal.zero_rpow_of_pos (by linarith)]; exact zero_le
      · have h0E : ω ∈ E 0 := by
          change σ 0 ω < exitTime D ω
          rw [hσ0ω]; exact pos_iff_ne_zero.mpr hDpos
        by_cases hNE : ω ∈ E N
        · calc exitTime D ω ^ q
              ≤ exitTime (Metric.ball 0 B) ω ^ q := ENNReal.rpow_le_rpow hDBω (by linarith)
            _ = (E N).indicator (fun ω' ↦ exitTime (Metric.ball 0 B) ω' ^ q) ω := by
                rw [Set.indicator_of_mem hNE]
            _ ≤ _ := le_add_self
        · let S : Finset ℕ := (Finset.range (N + 1)).filter (fun k ↦ ω ∉ E k)
          have hSN : N ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self N), hNE⟩
          let m : ℕ := S.min' ⟨N, hSN⟩
          have hmS : m ∈ S := Finset.min'_mem S ⟨N, hSN⟩
          have hm_notE : ω ∉ E m := (Finset.mem_filter.mp hmS).2
          have hm_ne0 : m ≠ 0 := fun h0 ↦ hm_notE (h0 ▸ h0E)
          obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne0
          have hk_ltN : k < N := by
            have hm_le : m ≤ N := Finset.min'_le S N hSN
            omega
          have hk_E : ω ∈ E k := by
            by_contra hk_notE
            have hkS : k ∈ S := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), hk_notE⟩
            have := Finset.min'_le S k hkS
            omega
          have hDk1 : exitTime D ω ≤ σ (k + 1) ω := by
            rw [hk_eq] at hm_notE; exact not_lt.mp hm_notE
          have hterm : exitTime D ω ^ q ≤
              (E k).indicator (fun ω' ↦ σ (k + 1) ω' ^ q) ω := by
            rw [Set.indicator_of_mem hk_E]
            exact ENNReal.rpow_le_rpow hDk1 (by linarith)
          have hsum_ge : (E k).indicator (fun ω' ↦ σ (k + 1) ω' ^ q) ω ≤
              ∑ j ∈ Finset.range N, (E j).indicator (fun ω' ↦ σ (j + 1) ω' ^ q) ω :=
            Finset.single_le_sum (f := fun j ↦ (E j).indicator (fun ω' ↦ σ (j + 1) ω' ^ q) ω)
              (fun _ _ ↦ zero_le) (Finset.mem_range.mpr hk_ltN)
          exact (hterm.trans hsum_ge).trans le_self_add
    have hθ_pow_half : ∀ k : ℕ, (θ ^ k) ^ (1 / 2 : ℝ) = ((2 : ℝ) ^ (-β)) ^ k := fun k ↦ by
      rw [← Real.rpow_natCast θ k, ← Real.rpow_mul hθ_pos.le, mul_comm,
        Real.rpow_mul hθ_pos.le, hθ_rpow, Real.rpow_natCast]
    have hterm_le : ∀ k ∈ Finset.range N,
        ∫⁻ ω, (E k).indicator (fun ω' ↦ σ (k + 1) ω' ^ q) ω ∂(prob y) ≤
          ENNReal.ofReal (C2q ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * q) * r ^ (2 * q) *
            ((2 : ℝ) ^ (2 * q - β)) ^ k) := fun k hk ↦ by
      have hk_le : k ≤ N := (Finset.mem_range.mp hk).le
      let Rk1 : ℝ := (2 : ℝ) ^ (k + 1) * r
      have hRk1 : 0 < Rk1 := by positivity
      have hcs := lintegral_indicator_rpow_le (prob y) (hE_meas k)
        (hsys.measurable_exitTime Metric.isOpen_ball) (pow_nonneg hθ_pos.le k)
        (by positivity : 0 ≤ C2q * Rk1 ^ (2 * (2 * q)))
        (hE_prob k hk_le) (hball2q Q hRk1 y)
      refine hcs.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hθ_pow_half k, Real.mul_rpow hC2q_pos.le (by positivity),
        ← Real.rpow_mul hRk1.le,
        show 2 * (2 * q) * (1 / 2 : ℝ) = 2 * q by ring]
      have hk_pow : ((2 : ℝ) ^ k) ^ (2 * q) = ((2 : ℝ) ^ (2 * q)) ^ k := by
        rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul two_pos.le,
          mul_comm (k : ℝ) (2 * q), Real.rpow_mul two_pos.le, Real.rpow_natCast]
      have hRk1_pow : Rk1 ^ (2 * q) =
          (2 : ℝ) ^ (2 * q) * r ^ (2 * q) * ((2 : ℝ) ^ (2 * q)) ^ k := by
        dsimp only [Rk1]
        rw [pow_succ', mul_assoc, Real.mul_rpow two_pos.le (by positivity),
          Real.mul_rpow (by positivity) hr_pos.le, hk_pow]
        ring
      have hcomb : ((2 : ℝ) ^ (-β)) ^ k * ((2 : ℝ) ^ (2 * q)) ^ k =
          ((2 : ℝ) ^ (2 * q - β)) ^ k := by
        rw [← mul_pow, ← Real.rpow_add two_pos, neg_add_eq_sub]
      rw [hRk1_pow]
      exact le_of_eq <| by
        calc ((2 : ℝ) ^ (-β)) ^ k *
              (C2q ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 * q) * r ^ (2 * q) * ((2 : ℝ) ^ (2 * q)) ^ k))
            = C2q ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * q) * r ^ (2 * q) *
                (((2 : ℝ) ^ (-β)) ^ k * ((2 : ℝ) ^ (2 * q)) ^ k) := by ring
          _ = C2q ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * q) * r ^ (2 * q) *
                ((2 : ℝ) ^ (2 * q - β)) ^ k := by rw [hcomb]
    have htail_le :
        ∫⁻ ω, (E N).indicator (fun ω' ↦ exitTime (Metric.ball 0 B) ω' ^ q) ω ∂(prob y) ≤
          ENNReal.ofReal (C2q ^ (1 / 2 : ℝ) * B ^ (2 * q) * (4 / ε) ^ β * r ^ β) := by
      have hcs := lintegral_indicator_rpow_le (prob y) (hE_meas N)
        (hsys.measurable_exitTime Metric.isOpen_ball) (pow_nonneg hθ_pos.le N)
        (by positivity : 0 ≤ C2q * B ^ (2 * (2 * q))) (hE_prob N le_rfl) (hball2q 0 hB y)
      refine hcs.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hθ_pow_half N, Real.mul_rpow hC2q_pos.le (by positivity),
        ← Real.rpow_mul hB.le, show 2 * (2 * q) * (1 / 2 : ℝ) = 2 * q by ring,
        ← Real.rpow_natCast ((2 : ℝ) ^ (-β)) N, ← Real.rpow_mul two_pos.le,
        show -β * (N : ℝ) = -(N : ℝ) * β by ring]
      calc (2 : ℝ) ^ (-(N : ℝ) * β) * (C2q ^ (1 / 2 : ℝ) * B ^ (2 * q))
          ≤ ((4 / ε) ^ β * r ^ β) * (C2q ^ (1 / 2 : ℝ) * B ^ (2 * q)) :=
            mul_le_mul_of_nonneg_right h2N_neg_β (by positivity)
        _ = C2q ^ (1 / 2 : ℝ) * B ^ (2 * q) * (4 / ε) ^ β * r ^ β := by ring
    have hsum_meas : ∀ k ∈ Finset.range N,
        Measurable ((E k).indicator (fun ω' ↦ σ (k + 1) ω' ^ q)) := fun k _ ↦
      ((hsys.measurable_exitTime Metric.isOpen_ball).pow_const q).indicator (hE_meas k)
    have hgeom_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * q - β) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ (2 * q - β) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hsum_real_le :
        (∑ k ∈ Finset.range N, C2q ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * q) * r ^ (2 * q) *
          ((2 : ℝ) ^ (2 * q - β)) ^ k) ≤
        C2q ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * q) * (ε / 2) ^ (2 * q) * (4 / ε) ^ β * r ^ β := by
      rw [← Finset.mul_sum]
      have hpow_split : r ^ (2 * q) * ((2 : ℝ) ^ (2 * q - β)) ^ N =
          ((2 : ℝ) ^ N * r) ^ (2 * q) * (2 : ℝ) ^ (-(N : ℝ) * β) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 * q - β)) N, ← Real.rpow_mul two_pos.le,
          show (2 * q - β) * (N : ℝ) = (N : ℝ) * (2 * q) + -(N : ℝ) * β by ring,
          Real.rpow_add two_pos, Real.mul_rpow (by positivity) hr_pos.le,
          ← Real.rpow_natCast (2 : ℝ) N, ← Real.rpow_mul two_pos.le]
        ring
      calc C2q ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * q) * r ^ (2 * q) *
            ∑ k ∈ Finset.range N, ((2 : ℝ) ^ (2 * q - β)) ^ k
          ≤ C2q ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * q) * r ^ (2 * q) *
              ((2 : ℝ) ^ (2 * q - β)) ^ N :=
            mul_le_mul_of_nonneg_left (geom_sum_le_pow_of_two_le hgeom_ge2 N) (by positivity)
        _ = C2q ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * q) *
              (r ^ (2 * q) * ((2 : ℝ) ^ (2 * q - β)) ^ N) := by ring
        _ = C2q ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * q) *
              (((2 : ℝ) ^ N * r) ^ (2 * q) * (2 : ℝ) ^ (-(N : ℝ) * β)) := by rw [hpow_split]
        _ ≤ C2q ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * q) *
              ((ε / 2) ^ (2 * q) * ((4 / ε) ^ β * r ^ β)) := by
            gcongr
        _ = C2q ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * q) * (ε / 2) ^ (2 * q) * (4 / ε) ^ β * r ^ β := by
            ring
    calc ∫⁻ ω, exitTime D ω ^ q ∂(prob y)
        ≤ ∫⁻ ω, ((∑ k ∈ Finset.range N, (E k).indicator (fun ω' ↦ σ (k + 1) ω' ^ q) ω) +
            (E N).indicator (fun ω' ↦ exitTime (Metric.ball 0 B) ω' ^ q) ω) ∂(prob y) :=
          lintegral_mono_ae hpw
      _ = (∑ k ∈ Finset.range N, ∫⁻ ω, (E k).indicator (fun ω' ↦ σ (k + 1) ω' ^ q) ω ∂(prob y)) +
            ∫⁻ ω, (E N).indicator (fun ω' ↦ exitTime (Metric.ball 0 B) ω' ^ q) ω ∂(prob y) := by
          rw [lintegral_add_left (Finset.measurable_sum _ hsum_meas),
            lintegral_finsetSum _ hsum_meas]
      _ ≤ (∑ k ∈ Finset.range N, ENNReal.ofReal (C2q ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * q) *
            r ^ (2 * q) * ((2 : ℝ) ^ (2 * q - β)) ^ k)) +
            ENNReal.ofReal (C2q ^ (1 / 2 : ℝ) * B ^ (2 * q) * (4 / ε) ^ β * r ^ β) :=
          add_le_add (Finset.sum_le_sum hterm_le) htail_le
      _ = ENNReal.ofReal ((∑ k ∈ Finset.range N, C2q ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * q) *
            r ^ (2 * q) * ((2 : ℝ) ^ (2 * q - β)) ^ k) +
            C2q ^ (1 / 2 : ℝ) * B ^ (2 * q) * (4 / ε) ^ β * r ^ β) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
            ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (M * r ^ β) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hM2_eq : C2q ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * q) * (ε / 2) ^ (2 * q) *
              (4 / ε) ^ β * r ^ β +
              C2q ^ (1 / 2 : ℝ) * B ^ (2 * q) * (4 / ε) ^ β * r ^ β = M₂ * r ^ β := by
            dsimp only [M₂]; ring
          calc (∑ k ∈ Finset.range N, C2q ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * q) *
                r ^ (2 * q) * ((2 : ℝ) ^ (2 * q - β)) ^ k) +
                C2q ^ (1 / 2 : ℝ) * B ^ (2 * q) * (4 / ε) ^ β * r ^ β
              ≤ M₂ * r ^ β := by linarith
            _ ≤ M * r ^ β := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Uniform Brownian ($\alpha = 2$) exit-time $L^1$ and $L^q$ ($q \ge 1$) perturbation moment
bounds across the Henrot–Pierre uniform-cone domain class
`ProbabilityTheory.coneBoundedOpenClass`. -/
theorem IsIsotropicStableExitProcess.exists_brownian_cone_exitMomentBound
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime) (hα : α = 2)
    {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B) :
    ∃ β C₁ : ℝ, 0 < β ∧ β ≤ 2 ∧ 0 < C₁ ∧
      (∀ {D : Set (EuclideanSpace ℝ (Fin d))}, D ∈ coneBoundedOpenClass ε B →
        ∀ {G : Set (EuclideanSpace ℝ (Fin d))}, IsOpen G → ∀ x ∈ D,
          ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime (D ∩ G) ω) ∂(prob x) ≤
            ENNReal.ofReal (C₁ * boundaryDistSup D (D \ G) ^ β)) ∧
      (∀ {q : ℝ}, 1 ≤ q → ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
        D ∈ coneBoundedOpenClass ε B →
        ∃ Cq > 0, ∀ {G : Set (EuclideanSpace ℝ (Fin d))}, IsOpen G → ∀ x ∈ D,
          ∫⁻ ω, ennrealAbsDiff (exitTime D ω) (exitTime (D ∩ G) ω) ^ q ∂(prob x) ≤
            ENNReal.ofReal (Cq * boundaryDistSup D (D \ G) ^ β)) := by
  by_cases hε_le : ε ≤ Real.pi / 2
  · obtain ⟨θ, hθ_lo, hθ_hi, hstep⟩ := exists_cone_shell_contraction hsys hα hε hε_le
    let β : ℝ := Real.log θ⁻¹ / (2 * Real.log 2)
    have hθ_pos : 0 < θ := by linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hβ_pos : 0 < β :=
      div_pos (Real.log_pos ((one_lt_inv₀ hθ_pos).mpr hθ_hi)) (by positivity)
    have hβ_le2 : β ≤ 2 := by
      have hinv_le : θ⁻¹ ≤ 2 := (inv_le_comm₀ hθ_pos two_pos).mpr (by linarith)
      have hlog_le : Real.log θ⁻¹ ≤ Real.log 2 := Real.log_le_log (inv_pos.mpr hθ_pos) hinv_le
      have hhalf : β ≤ 1 / 2 := by
        dsimp only [β]
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        linarith
      linarith
    obtain ⟨C₁, hC₁_pos, hbound1⟩ :=
      exists_exitTime_rpow_bound_of_shell_contraction hsys hα hε hB hθ_lo hθ_hi le_rfl hstep
    refine ⟨β, C₁, hβ_pos, hβ_le2, hC₁_pos, ?_, ?_⟩
    · intro D hD G hG x _
      have h1 := hsys.lintegral_ennrealAbsDiff_rpow_le_of_exitTime_bound hα hD.1
        (Metric.isBounded_ball.subset hD.2.1) hG hC₁_pos.le hβ_pos le_rfl (hbound1 hD) x
      simpa only [ENNReal.rpow_one] using h1
    · intro q hq D hD
      obtain ⟨Cq, hCq_pos, hboundq⟩ :=
        exists_exitTime_rpow_bound_of_shell_contraction hsys hα hε hB hθ_lo hθ_hi hq hstep
      exact ⟨Cq, hCq_pos, fun {G} hG x _ ↦
        hsys.lintegral_ennrealAbsDiff_rpow_le_of_exitTime_bound hα hD.1
          (Metric.isBounded_ball.subset hD.2.1) hG hCq_pos.le hβ_pos hq (hboundq hD) x⟩
  · refine ⟨1, 1, one_pos, by norm_num, one_pos, ?_, ?_⟩
    · intro D hD
      exact absurd hD.2.2.2.1 hε_le
    · intro _ _ D hD
      exact absurd hD.2.2.2.1 hε_le

end ConeEscapeAndMoments

end ProbabilityTheory
