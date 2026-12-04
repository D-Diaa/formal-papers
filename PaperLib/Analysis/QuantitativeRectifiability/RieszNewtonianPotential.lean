module

public import PaperLib.Analysis.QuantitativeRectifiability.RieszNewtonianKernel

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Canonical Newtonian Potential and Distributional Divergence

This module builds on `RieszNewtonianKernel` to define the renormalized Newtonian potential
`rieszPotential` of an $n$-dimensional upper-growth measure $\mu$ on $\mathbb{R}^{n+1}$ ($n \ge 1$),
proving:
1. Global continuity `continuous_rieszPotential` everywhere on $\mathbb{R}^{n+1}$.
2. Off-set Fréchet differentiability `hasFDerivAt_rieszPotential`:
   $\nabla \Psi = \mathrm{rieszDiff}$.
3. Affineness `rieszPotential_affine_on_component` on every open connected off-set component where
   `rieszFieldGrad` vanishes.
4. Uniform distributional divergence `integral_fderiv_rieszDiff_eq` for all $n \ge 1$ via
   `TauCeti.integral_norm_rpow_neg_finrank_mul_fderiv_apply_self`.
-/

@[expose] public section

open Set Filter Metric MeasureTheory Measure TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace MeasureTheory

section CanonicalNewtonianPotential

variable {n : ℕ}

/-- Renormalized integrand for the canonical Newtonian potential based at `z₀`:
$G_n(x - y) - G_n(z_0 - y) - \langle K_n(z_0 - y), x - z_0 \rangle$. -/
noncomputable def rieszPotentialIntegrand (n : ℕ)
    (z₀ x y : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  newtonKernel n (x - y) - newtonKernel n (z₀ - y) - ⟪rieszLayerKernel n (z₀ - y), x - z₀⟫

/-- Renormalized Newtonian potential of $\mu$ normalized at $z_0 \notin \mathrm{spt} \mu$:
$\Psi(x) = \int (G_n(x - y) - G_n(z_0 - y) - \langle K_n(z_0 - y), x - z_0 \rangle)\, d\mu(y)$. -/
noncomputable def rieszPotential (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (z₀ x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∫ y, rieszPotentialIntegrand n z₀ x y ∂μ

@[simp] lemma rieszPotentialIntegrand_self (z₀ y : EuclideanSpace ℝ (Fin (n + 1))) :
    rieszPotentialIntegrand n z₀ z₀ y = 0 := by
  simp [rieszPotentialIntegrand]

@[simp] lemma rieszPotential_self (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (z₀ : EuclideanSpace ℝ (Fin (n + 1))) : rieszPotential n μ z₀ z₀ = 0 := by
  simp [rieszPotential]

/-- Uniform bound on `|newtonKernel n z|` for `δ ≤ ‖z‖ ≤ R`. -/
private lemma abs_newtonKernel_le_on_annulus (hn : 1 ≤ n)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {δ R : ℝ} (hδ : 0 < δ) (_hR : δ ≤ R)
    (hlo : δ ≤ ‖z‖) (hhi : ‖z‖ ≤ R) :
    |newtonKernel n z| ≤ max (|Real.log δ| + |Real.log R|) (δ ^ (1 - (n : ℝ))) := by
  by_cases hn1 : n = 1
  · subst hn1
    rw [newtonKernel_one]
    refine le_trans ?_ (le_max_left _ _)
    have h1 : Real.log δ ≤ Real.log ‖z‖ := Real.log_le_log hδ hlo
    have h2 : Real.log ‖z‖ ≤ Real.log R := Real.log_le_log (hδ.trans_le hlo) hhi
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (Real.log δ), le_abs_self (Real.log R),
      abs_nonneg (Real.log δ), abs_nonneg (Real.log R)]
  · refine le_trans ?_ (le_max_right _ _)
    have hn2 : 2 ≤ n := by omega
    have hcoeff : |(-(((n : ℝ) - 1)⁻¹))| ≤ 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr (by linarith))]
      exact inv_le_one_of_one_le₀ this
    rw [newtonKernel_of_ne_one hn1, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
    calc |(-(((n : ℝ) - 1)⁻¹))| * ‖z‖ ^ (1 - (n : ℝ))
        ≤ 1 * ‖z‖ ^ (1 - (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (norm_nonneg z) _)
      _ = ‖z‖ ^ (1 - (n : ℝ)) := one_mul _
      _ ≤ δ ^ (1 - (n : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hδ hlo (by
            have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
            linarith)

private lemma measurable_rieszLayerKernel :
    Measurable (fun u : EuclideanSpace ℝ (Fin (n + 1)) ↦ rieszLayerKernel n u) := by
  have hf : (fun u : EuclideanSpace ℝ (Fin (n + 1)) ↦ rieszLayerKernel n u) =
      fun u ↦ ‖u‖ ^ (-(n : ℝ) - 1) • u := funext fun u ↦ rieszLayerKernel_def u
  rw [hf]
  exact (continuous_norm.measurable.pow_const _).smul measurable_id

lemma integrable_rieszPotentialIntegrand {A : ℝ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n A μ)
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} {δ : ℝ} (hδ : 0 < δ)
    (hz₀ : μ (Metric.ball z₀ δ) = 0) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    Integrable (rieszPotentialIntegrand n z₀ x) μ := by
  have hmeas : Measurable (rieszPotentialIntegrand n z₀ x) :=
    ((measurable_newtonKernel.comp (measurable_const.sub measurable_id)).sub
      (measurable_newtonKernel.comp (measurable_const.sub measurable_id))).sub
      (continuous_inner.measurable.comp
        ((measurable_rieszLayerKernel.comp (measurable_const.sub measurable_id)).prodMk
          measurable_const))
  set R : ℝ := max (2 * ‖x - z₀‖ + 2) (δ + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hR_ge : 2 * ‖x - z₀‖ + 2 ≤ R := le_max_left _ _
  have hR_ge_δ : δ ≤ R := (by linarith : δ ≤ δ + 1).trans (le_max_right _ _)
  have hfar : IntegrableOn (rieszPotentialIntegrand n z₀ x) (Metric.ball z₀ R)ᶜ μ := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hpt : ∀ y ∈ (Metric.ball z₀ R)ᶜ,
        ‖rieszPotentialIntegrand n z₀ x y‖ₑ ≤
          ENNReal.ofReal (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ‖x - z₀‖ ^ 2) *
            ENNReal.ofReal (‖z₀ - y‖ ^ (-(n : ℝ) - 1)) := fun y hy ↦ by
      have hyR : R ≤ ‖z₀ - y‖ := by
        rw [mem_compl_iff, Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hy; exact hy
      have hne : z₀ - y ≠ 0 := norm_pos_iff.mp (hR_pos.trans_le hyR)
      have h2 : 2 * ‖x - z₀‖ ≤ ‖z₀ - y‖ := by linarith
      have ht := abs_newtonKernel_sub_taylor_le hn (z := z₀ - y) (h := x - z₀) hne h2
      have hadd : (z₀ - y) + (x - z₀) = x - y := by abel
      rw [hadd] at ht
      rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal ht
    calc ∫⁻ y in (Metric.ball z₀ R)ᶜ, ‖rieszPotentialIntegrand n z₀ x y‖ₑ ∂μ
        ≤ ∫⁻ y in (Metric.ball z₀ R)ᶜ,
            ENNReal.ofReal (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ‖x - z₀‖ ^ 2) *
              ENNReal.ofReal (‖z₀ - y‖ ^ (-(n : ℝ) - 1)) ∂μ :=
          setLIntegral_mono' measurableSet_ball.compl hpt
      _ = ENNReal.ofReal (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ‖x - z₀‖ ^ 2) *
            ∫⁻ y in (Metric.ball z₀ R)ᶜ, ENNReal.ofReal (‖z₀ - y‖ ^ (-(n : ℝ) - 1)) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((setLIntegral_rpow_neg_succ_le hμ z₀ hR_pos).trans_lt ENNReal.ofReal_lt_top)
  have hnear : IntegrableOn (rieszPotentialIntegrand n z₀ x) (Metric.ball z₀ R) μ := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hae : Metric.ball z₀ R =ᵐ[μ] Metric.ball z₀ R \ Metric.ball z₀ δ := by
      rw [ae_eq_set]
      exact ⟨measure_mono_null (fun y hy ↦ by
        have h1 : y ∈ Metric.ball z₀ R := hy.1
        have h2 : ¬ (y ∈ Metric.ball z₀ R ∧ y ∉ Metric.ball z₀ δ) := hy.2
        tauto) hz₀, by simp⟩
    rw [setLIntegral_congr hae]
    set M₁ : ℝ := max (|Real.log δ| + |Real.log R|) (δ ^ (1 - (n : ℝ))) +
      δ ^ (-(n : ℝ)) * ‖x - z₀‖
    have hM₁ : 0 ≤ M₁ := by
      have h1 : 0 ≤ max (|Real.log δ| + |Real.log R|) (δ ^ (1 - (n : ℝ))) :=
        le_trans (by positivity) (le_max_left _ _)
      have h2 : 0 ≤ δ ^ (-(n : ℝ)) * ‖x - z₀‖ := by positivity
      linarith
    have hpt1 : ∀ y ∈ Metric.ball z₀ R \ Metric.ball z₀ δ,
        ‖rieszPotentialIntegrand n z₀ x y‖ₑ ≤
          ENNReal.ofReal |newtonKernel n (x - y)| + ENNReal.ofReal M₁ := fun y ⟨hyR, hyδ⟩ ↦ by
      have hlo : δ ≤ ‖z₀ - y‖ := by
        rw [Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hyδ; exact hyδ
      have hhi : ‖z₀ - y‖ ≤ R := by
        rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hyR; exact hyR.le
      have hG := abs_newtonKernel_le_on_annulus hn hδ hR_ge_δ hlo hhi
      have hK : |⟪rieszLayerKernel n (z₀ - y), x - z₀⟫| ≤ δ ^ (-(n : ℝ)) * ‖x - z₀‖ := by
        calc |⟪rieszLayerKernel n (z₀ - y), x - z₀⟫|
            ≤ ‖rieszLayerKernel n (z₀ - y)‖ * ‖x - z₀‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖z₀ - y‖ ^ (-(n : ℝ)) * ‖x - z₀‖ :=
              mul_le_mul_of_nonneg_right (norm_rieszLayerKernel_le _) (norm_nonneg _)
          _ ≤ δ ^ (-(n : ℝ)) * ‖x - z₀‖ :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_nonpos hδ hlo (neg_nonpos.mpr (Nat.cast_nonneg n)))
                (norm_nonneg _)
      rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_add (abs_nonneg _) hM₁]
      refine ENNReal.ofReal_le_ofReal ?_
      have htri : |rieszPotentialIntegrand n z₀ x y| ≤
          |newtonKernel n (x - y)| + |newtonKernel n (z₀ - y)| +
            |⟪rieszLayerKernel n (z₀ - y), x - z₀⟫| := by
        unfold rieszPotentialIntegrand
        calc |newtonKernel n (x - y) - newtonKernel n (z₀ - y) -
              ⟪rieszLayerKernel n (z₀ - y), x - z₀⟫|
            ≤ |newtonKernel n (x - y) - newtonKernel n (z₀ - y)| +
                |⟪rieszLayerKernel n (z₀ - y), x - z₀⟫| := abs_sub _ _
          _ ≤ |newtonKernel n (x - y)| + |newtonKernel n (z₀ - y)| +
                |⟪rieszLayerKernel n (z₀ - y), x - z₀⟫| := by
              linarith [abs_sub (newtonKernel n (x - y)) (newtonKernel n (z₀ - y))]
      linarith
    have hball_lt : μ (Metric.ball z₀ R) < ⊤ :=
      (hμ.2 z₀ R hR_pos).trans_lt ENNReal.ofReal_lt_top
    have hG_int : ∫⁻ y in Metric.ball z₀ R, ENNReal.ofReal |newtonKernel n (x - y)| ∂μ < ⊤ := by
      have hsplit : Metric.ball z₀ R ⊆ Metric.ball x 1 ∪ (Metric.ball z₀ R \ Metric.ball x 1) :=
        fun y hy ↦ by
          by_cases h1 : y ∈ Metric.ball x 1 <;> [exact Or.inl h1; exact Or.inr ⟨hy, h1⟩]
      refine (lintegral_mono_set hsplit).trans_lt ((lintegral_union_le _ _ _).trans_lt ?_)
      refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
      · exact (setLIntegral_abs_newtonKernel_ball_le hn hμ x one_pos le_rfl).trans_lt
          ENNReal.ofReal_lt_top
      · set R' : ℝ := R + ‖x - z₀‖ + 1
        have h1R' : (1 : ℝ) ≤ R' := by linarith [norm_nonneg (x - z₀)]
        set M₂ : ℝ := max (|Real.log 1| + |Real.log R'|) ((1 : ℝ) ^ (1 - (n : ℝ)))
        have hpt2 : ∀ y ∈ Metric.ball z₀ R \ Metric.ball x 1,
            ENNReal.ofReal |newtonKernel n (x - y)| ≤ ENNReal.ofReal M₂ := fun y ⟨hyR, hy1⟩ ↦ by
          have hlo : (1 : ℝ) ≤ ‖x - y‖ := by
            rw [Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hy1; exact hy1
          have hhi : ‖x - y‖ ≤ R' := by
            rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hyR
            have htri : ‖x - y‖ ≤ ‖x - z₀‖ + ‖z₀ - y‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (x - z₀) (z₀ - y)
            linarith
          exact ENNReal.ofReal_le_ofReal (abs_newtonKernel_le_on_annulus hn one_pos h1R' hlo hhi)
        calc ∫⁻ y in Metric.ball z₀ R \ Metric.ball x 1,
              ENNReal.ofReal |newtonKernel n (x - y)| ∂μ
            ≤ ∫⁻ _y in Metric.ball z₀ R \ Metric.ball x 1, ENNReal.ofReal M₂ ∂μ :=
              setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hpt2
          _ = ENNReal.ofReal M₂ * μ (Metric.ball z₀ R \ Metric.ball x 1) := by
              rw [setLIntegral_const]
          _ ≤ ENNReal.ofReal M₂ * μ (Metric.ball z₀ R) :=
              mul_le_mul_right (measure_mono sdiff_subset) _
          _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hball_lt
    have hmeas_G : Measurable fun y ↦ ENNReal.ofReal |newtonKernel n (x - y)| :=
      ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp
          (measurable_newtonKernel.comp (measurable_const.sub measurable_id)))
    calc ∫⁻ y in Metric.ball z₀ R \ Metric.ball z₀ δ, ‖rieszPotentialIntegrand n z₀ x y‖ₑ ∂μ
        ≤ ∫⁻ y in Metric.ball z₀ R \ Metric.ball z₀ δ,
            (ENNReal.ofReal |newtonKernel n (x - y)| + ENNReal.ofReal M₁) ∂μ :=
          setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hpt1
      _ = ∫⁻ y in Metric.ball z₀ R \ Metric.ball z₀ δ,
            ENNReal.ofReal |newtonKernel n (x - y)| ∂μ +
            ENNReal.ofReal M₁ * μ (Metric.ball z₀ R \ Metric.ball z₀ δ) := by
          rw [lintegral_add_left hmeas_G, setLIntegral_const]
      _ ≤ ∫⁻ y in Metric.ball z₀ R, ENNReal.ofReal |newtonKernel n (x - y)| ∂μ +
            ENNReal.ofReal M₁ * μ (Metric.ball z₀ R) :=
          add_le_add (lintegral_mono_set sdiff_subset)
            (mul_le_mul_right (measure_mono sdiff_subset) _)
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hG_int, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hball_lt⟩
  exact (integrableOn_union.mpr ⟨hnear, hfar⟩).mono_set (by simp) |> fun h ↦ by
    rwa [integrableOn_univ] at h

/-- Global continuity of the renormalized Newtonian potential `rieszPotential n μ z₀` on all of
$\mathbb{R}^{n+1}$ ($n \ge 1$). -/
lemma continuous_rieszPotential {A : ℝ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n A μ)
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} {δ : ℝ} (hδ : 0 < δ)
    (hz₀ : μ (Metric.ball z₀ δ) = 0) :
    Continuous (rieszPotential n μ z₀) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hA : 0 < A := hμ.1
  set C_loc : ℝ := ((2 : ℝ) ^ (2 * n) + 18) * A
  have hCloc : 0 < C_loc := by positivity
  set ρ : ℝ := min (1 / 4) ((ε / (12 * C_loc)) ^ 2 / 3)
  have hρ_pos : 0 < ρ := lt_min (by norm_num) (by positivity)
  have h3ρ_le1 : 3 * ρ ≤ 1 := by linarith [min_le_left (1 / 4) ((ε / (12 * C_loc)) ^ 2 / 3)]
  have hloc_bd : C_loc * Real.sqrt (3 * ρ) ≤ ε / 12 := by
    have h1 : 3 * ρ ≤ (ε / (12 * C_loc)) ^ 2 := by
      linarith [min_le_right (1 / 4) ((ε / (12 * C_loc)) ^ 2 / 3)]
    have h2 : Real.sqrt (3 * ρ) ≤ ε / (12 * C_loc) := by
      calc Real.sqrt (3 * ρ) ≤ Real.sqrt ((ε / (12 * C_loc)) ^ 2) := Real.sqrt_le_sqrt h1
        _ = ε / (12 * C_loc) := Real.sqrt_sq (by positivity)
    calc C_loc * Real.sqrt (3 * ρ) ≤ C_loc * (ε / (12 * C_loc)) :=
          mul_le_mul_of_nonneg_left h2 hCloc.le
      _ = ε / 12 := by field_simp [hCloc.ne']
  let U : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.ball x₀ (2 * ρ)
  have hU : MeasurableSet U := measurableSet_ball
  set R : ℝ := max (2 * (‖x₀ - z₀‖ + 1) + 2) (δ + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hR_ge : 2 * (‖x₀ - z₀‖ + 1) + 2 ≤ R := le_max_left _ _
  have hR_ge_δ : δ ≤ R := (by linarith : δ ≤ δ + 1).trans (le_max_right _ _)
  have hcont_out : ContinuousAt (fun x ↦ ∫ y in Uᶜ, rieszPotentialIntegrand n z₀ x y ∂μ) x₀ := by
    set R' : ℝ := R + ‖x₀ - z₀‖ + 2
    have hρR' : ρ ≤ R' := by
      have : ρ ≤ 1 / 4 := min_le_left _ _
      linarith [norm_nonneg (x₀ - z₀)]
    set M_in : ℝ :=
      max (|Real.log ρ| + |Real.log R'|) (ρ ^ (1 - (n : ℝ))) +
      max (|Real.log δ| + |Real.log R|) (δ ^ (1 - (n : ℝ))) +
      δ ^ (-(n : ℝ)) * (‖x₀ - z₀‖ + 1)
    set C_far : ℝ := ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * (‖x₀ - z₀‖ + 1) ^ 2
    let bound : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
      (Metric.ball z₀ R).indicator (fun _ ↦ M_in) +
        (Metric.ball z₀ R)ᶜ.indicator (fun y ↦ C_far * ‖z₀ - y‖ ^ (-(n : ℝ) - 1))
    have hbound_int : IntegrableOn bound Uᶜ μ := by
      refine Integrable.mono_measure ?_ Measure.restrict_le_self
      have h1 : IntegrableOn (fun _ ↦ M_in) (Metric.ball z₀ R) μ :=
        integrableOn_const ((hμ.2 z₀ R hR_pos).trans_lt ENNReal.ofReal_lt_top).ne
      have h2 :
          IntegrableOn (fun y ↦ C_far * ‖z₀ - y‖ ^ (-(n : ℝ) - 1)) (Metric.ball z₀ R)ᶜ μ := by
        refine Integrable.const_mul ?_ C_far
        have hcont_r : ContinuousOn (fun y ↦ ‖z₀ - y‖ ^ (-(n : ℝ) - 1)) (Metric.ball z₀ R)ᶜ :=
          ((continuous_const.sub continuous_id).norm.continuousOn).rpow_const fun y hy ↦ by
            left; change ‖z₀ - y‖ ≠ 0; rw [norm_ne_zero_iff, sub_ne_zero]
            rintro rfl; exact hy (Metric.mem_ball_self hR_pos)
        refine ⟨hcont_r.aestronglyMeasurable measurableSet_ball.compl, ?_⟩
        rw [HasFiniteIntegral]
        have heq : ∀ y ∈ (Metric.ball z₀ R)ᶜ,
            ‖‖z₀ - y‖ ^ (-(n : ℝ) - 1)‖ₑ = ENNReal.ofReal (‖z₀ - y‖ ^ (-(n : ℝ) - 1)) :=
          fun y _ ↦ by
            rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        rw [setLIntegral_congr_fun measurableSet_ball.compl heq]
        exact (setLIntegral_rpow_neg_succ_le hμ z₀ hR_pos).trans_lt ENNReal.ofReal_lt_top
      exact (h1.integrable_indicator measurableSet_ball).add
        (h2.integrable_indicator measurableSet_ball.compl)
    refine continuousAt_of_dominated (F := fun x y ↦ rieszPotentialIntegrand n z₀ x y)
      (bound := bound) ?_ ?_ hbound_int ?_
    · refine Eventually.of_forall fun x ↦ ?_
      exact (integrable_rieszPotentialIntegrand hn hμ hδ hz₀ x).aestronglyMeasurable.restrict
    · filter_upwards [Metric.ball_mem_nhds x₀ hρ_pos] with x hx
      have hxρ : ‖x - x₀‖ < ρ := by rw [Metric.mem_ball, dist_eq_norm] at hx; exact hx
      have hx1 : ‖x - z₀‖ ≤ ‖x₀ - z₀‖ + 1 := by
        have htri : ‖x - z₀‖ ≤ ‖x - x₀‖ + ‖x₀ - z₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (x - x₀) (x₀ - z₀)
        have : ρ ≤ 1 / 4 := min_le_left _ _
        linarith
      have hnull_δ : ∀ᵐ y ∂(μ.restrict Uᶜ), y ∉ Metric.ball z₀ δ := by
        rw [ae_iff]; push Not
        exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hz₀) zero_le
      filter_upwards [ae_restrict_mem hU.compl, hnull_δ] with y hyU hyδ
      rw [Real.norm_eq_abs]
      by_cases hyR : y ∈ Metric.ball z₀ R
      · have hb : bound y = M_in := by
          simp [bound, hyR]
        rw [hb]
        have hlo_x : ρ ≤ ‖x - y‖ := by
          have hyU' : 2 * ρ ≤ ‖x₀ - y‖ := by
            rw [mem_compl_iff, Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hyU; exact hyU
          have htri : ‖x₀ - y‖ ≤ ‖x₀ - x‖ + ‖x - y‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (x₀ - x) (x - y)
          rw [norm_sub_rev x₀ x] at htri
          linarith
        have hhi_x : ‖x - y‖ ≤ R' := by
          have hyR' : ‖z₀ - y‖ < R := by
            rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hyR; exact hyR
          have htri : ‖x - y‖ ≤ ‖x - z₀‖ + ‖z₀ - y‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (x - z₀) (z₀ - y)
          linarith
        have hlo_z : δ ≤ ‖z₀ - y‖ := by
          rw [Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hyδ; exact hyδ
        have hhi_z : ‖z₀ - y‖ ≤ R := by
          rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hyR; exact hyR.le
        have h1 := abs_newtonKernel_le_on_annulus hn hρ_pos hρR' hlo_x hhi_x
        have h2 := abs_newtonKernel_le_on_annulus hn hδ hR_ge_δ hlo_z hhi_z
        have h3 : |⟪rieszLayerKernel n (z₀ - y), x - z₀⟫| ≤
            δ ^ (-(n : ℝ)) * (‖x₀ - z₀‖ + 1) := by
          calc |⟪rieszLayerKernel n (z₀ - y), x - z₀⟫|
              ≤ ‖rieszLayerKernel n (z₀ - y)‖ * ‖x - z₀‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖z₀ - y‖ ^ (-(n : ℝ)) * (‖x₀ - z₀‖ + 1) :=
                mul_le_mul (norm_rieszLayerKernel_le _) hx1 (norm_nonneg _)
                  (Real.rpow_nonneg (norm_nonneg _) _)
            _ ≤ δ ^ (-(n : ℝ)) * (‖x₀ - z₀‖ + 1) :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_nonpos hδ hlo_z (neg_nonpos.mpr (Nat.cast_nonneg n)))
                  (by positivity)
        unfold rieszPotentialIntegrand
        have htri : |newtonKernel n (x - y) - newtonKernel n (z₀ - y) -
              ⟪rieszLayerKernel n (z₀ - y), x - z₀⟫| ≤
            |newtonKernel n (x - y)| + |newtonKernel n (z₀ - y)| +
              |⟪rieszLayerKernel n (z₀ - y), x - z₀⟫| := by
          linarith [abs_sub (newtonKernel n (x - y) - newtonKernel n (z₀ - y))
            ⟪rieszLayerKernel n (z₀ - y), x - z₀⟫,
            abs_sub (newtonKernel n (x - y)) (newtonKernel n (z₀ - y))]
        dsimp only [M_in]
        linarith
      · have hb : bound y = C_far * ‖z₀ - y‖ ^ (-(n : ℝ) - 1) := by
          simp [bound, hyR]
        rw [hb]
        have hyR' : R ≤ ‖z₀ - y‖ := by
          rw [Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hyR; exact hyR
        have hne : z₀ - y ≠ 0 := norm_pos_iff.mp (hR_pos.trans_le hyR')
        have h2 : 2 * ‖x - z₀‖ ≤ ‖z₀ - y‖ := by linarith
        have ht := abs_newtonKernel_sub_taylor_le hn (z := z₀ - y) (h := x - z₀) hne h2
        have hadd : (z₀ - y) + (x - z₀) = x - y := by abel
        rw [hadd] at ht
        refine ht.trans ?_
        have hsq : ‖x - z₀‖ ^ 2 ≤ (‖x₀ - z₀‖ + 1) ^ 2 := by nlinarith [norm_nonneg (x - z₀)]
        have hpos_f : 0 ≤ ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ‖z₀ - y‖ ^ (-(n : ℝ) - 1) := by
          positivity
        calc ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ‖x - z₀‖ ^ 2 * ‖z₀ - y‖ ^ (-(n : ℝ) - 1)
            = (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ‖z₀ - y‖ ^ (-(n : ℝ) - 1)) * ‖x - z₀‖ ^ 2 := by
              ring
          _ ≤ (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ‖z₀ - y‖ ^ (-(n : ℝ) - 1)) *
                (‖x₀ - z₀‖ + 1) ^ 2 := mul_le_mul_of_nonneg_left hsq hpos_f
          _ = C_far * ‖z₀ - y‖ ^ (-(n : ℝ) - 1) := by ring
    · filter_upwards [ae_restrict_mem hU.compl] with y hyU
      have hne : x₀ - y ≠ 0 := by
        intro h0
        have hy_eq : y = x₀ := (sub_eq_zero.mp h0).symm
        exact hyU (hy_eq ▸ Metric.mem_ball_self (by positivity))
      have hsub : ContinuousAt (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x - y) x₀ :=
        continuousAt_id.sub continuousAt_const
      have h1 : ContinuousAt (fun x ↦ newtonKernel n (x - y)) x₀ :=
        ContinuousAt.comp (g := newtonKernel n) (f := fun x ↦ x - y)
          (continuousOn_newtonKernel.continuousAt (isOpen_compl_singleton.mem_nhds hne)) hsub
      have h2 : ContinuousAt (fun x ↦ ⟪rieszLayerKernel n (z₀ - y), x - z₀⟫) x₀ :=
        continuousAt_const.inner (continuousAt_id.sub continuousAt_const)
      exact (h1.sub continuousAt_const).sub h2
  have hnear_lin : ∃ η₁ > 0, ∀ x, dist x x₀ < η₁ →
      |∫ y in U, ⟪rieszLayerKernel n (z₀ - y), x - x₀⟫ ∂μ| < ε / 4 := by
    have hint_K : IntegrableOn (fun y ↦ ‖rieszLayerKernel n (z₀ - y)‖) U μ := by
      have hae : ∀ᵐ y ∂(μ.restrict U), ‖rieszLayerKernel n (z₀ - y)‖ ≤ δ ^ (-(n : ℝ)) := by
        have hnull_δ : ∀ᵐ y ∂(μ.restrict U), y ∉ Metric.ball z₀ δ := by
          rw [ae_iff]; push Not
          exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hz₀) zero_le
        filter_upwards [hnull_δ] with y hyδ
        have hlo : δ ≤ ‖z₀ - y‖ := by
          rw [Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hyδ; exact hyδ
        exact (norm_rieszLayerKernel_le _).trans
          (Real.rpow_le_rpow_of_nonpos hδ hlo (neg_nonpos.mpr (Nat.cast_nonneg n)))
      have hmeas_K :
          AEStronglyMeasurable (fun y ↦ ‖rieszLayerKernel n (z₀ - y)‖) (μ.restrict U) :=
        ((measurable_rieszLayerKernel.comp (measurable_const.sub measurable_id)).norm
          ).aestronglyMeasurable
      exact (integrableOn_const (C := δ ^ (-(n : ℝ)))
        ((hμ.2 x₀ (2 * ρ) (by positivity)).trans_lt
          ENNReal.ofReal_lt_top).ne).mono' hmeas_K (hae.mono fun y hy ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hy)
    set M_K : ℝ := (∫ y in U, ‖rieszLayerKernel n (z₀ - y)‖ ∂μ) + 1
    have hMK : 0 < M_K := by
      have : 0 ≤ ∫ y in U, ‖rieszLayerKernel n (z₀ - y)‖ ∂μ :=
        integral_nonneg fun _ ↦ norm_nonneg _
      linarith
    refine ⟨ε / (4 * M_K), by positivity, fun x hx ↦ ?_⟩
    have hdist : ‖x - x₀‖ < ε / (4 * M_K) := by rwa [dist_eq_norm] at hx
    calc |∫ y in U, ⟪rieszLayerKernel n (z₀ - y), x - x₀⟫ ∂μ|
        ≤ ∫ y in U, |⟪rieszLayerKernel n (z₀ - y), x - x₀⟫| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ y in U, ‖rieszLayerKernel n (z₀ - y)‖ * ‖x - x₀‖ ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
            (hint_K.mul_const _) (ae_of_all _ fun y ↦ abs_real_inner_le_norm _ _)
      _ = (∫ y in U, ‖rieszLayerKernel n (z₀ - y)‖ ∂μ) * ‖x - x₀‖ := integral_mul_const _ _
      _ ≤ M_K * ‖x - x₀‖ := by
          have : ∫ y in U, ‖rieszLayerKernel n (z₀ - y)‖ ∂μ ≤ M_K := by linarith
          exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ < M_K * (ε / (4 * M_K)) := mul_lt_mul_of_pos_left hdist hMK
      _ = ε / 4 := by field_simp [hMK.ne']
  obtain ⟨η₁, hη₁, hlin_small⟩ := hnear_lin
  obtain ⟨η₂, hη₂, hout_small⟩ := Metric.continuousAt_iff.mp hcont_out (ε / 4) (by positivity)
  refine ⟨min ρ (min η₁ η₂), lt_min hρ_pos (lt_min hη₁ hη₂), fun x hx ↦ ?_⟩
  have hxρ : dist x x₀ < ρ := hx.trans_le (min_le_left _ _)
  have hxη₁ : dist x x₀ < η₁ := hx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hxη₂ : dist x x₀ < η₂ := hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hint_x := integrable_rieszPotentialIntegrand hn hμ hδ hz₀ x
  have hint_x₀ := integrable_rieszPotentialIntegrand hn hμ hδ hz₀ x₀
  have hsplit_x : rieszPotential n μ z₀ x =
      (∫ y in U, rieszPotentialIntegrand n z₀ x y ∂μ) +
        (∫ y in Uᶜ, rieszPotentialIntegrand n z₀ x y ∂μ) :=
    (integral_add_compl hU hint_x).symm
  have hsplit_x₀ : rieszPotential n μ z₀ x₀ =
      (∫ y in U, rieszPotentialIntegrand n z₀ x₀ y ∂μ) +
        (∫ y in Uᶜ, rieszPotentialIntegrand n z₀ x₀ y ∂μ) :=
    (integral_add_compl hU hint_x₀).symm
  have hU_sub : U ⊆ Metric.ball x (3 * ρ) := fun y hy ↦ by
    rw [Metric.mem_ball] at hy ⊢
    linarith [dist_triangle_right y x x₀]
  have hG_bd : ∀ w ∈ Metric.ball x₀ ρ,
      U ⊆ Metric.ball w (3 * ρ) →
      |∫ y in U, newtonKernel n (w - y) ∂μ| ≤ ε / 12 := fun w _ hsub ↦ by
    have hfin : ∫⁻ y in U, ENNReal.ofReal |newtonKernel n (w - y)| ∂μ ≤
        ENNReal.ofReal (ε / 12) := by
      calc ∫⁻ y in U, ENNReal.ofReal |newtonKernel n (w - y)| ∂μ
          ≤ ∫⁻ y in Metric.ball w (3 * ρ), ENNReal.ofReal |newtonKernel n (w - y)| ∂μ :=
            lintegral_mono_set hsub
        _ ≤ ENNReal.ofReal (C_loc * Real.sqrt (3 * ρ)) :=
            setLIntegral_abs_newtonKernel_ball_le hn hμ w (by positivity) h3ρ_le1
        _ ≤ ENNReal.ofReal (ε / 12) := ENNReal.ofReal_le_ofReal hloc_bd
    have hint_w : IntegrableOn (fun y ↦ newtonKernel n (w - y)) U μ := by
      refine ⟨(measurable_newtonKernel.comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      simp_rw [← ofReal_norm, Real.norm_eq_abs]
      exact hfin.trans_lt ENNReal.ofReal_lt_top
    calc |∫ y in U, newtonKernel n (w - y) ∂μ|
        ≤ ∫ y in U, |newtonKernel n (w - y)| ∂μ := abs_integral_le_integral_abs
      _ = (∫⁻ y in U, ENNReal.ofReal |newtonKernel n (w - y)| ∂μ).toReal :=
          integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
            hint_w.norm.aestronglyMeasurable
      _ ≤ (ENNReal.ofReal (ε / 12)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfin
      _ = ε / 12 := ENNReal.toReal_ofReal (by positivity)
  have hnear_diff :
      (∫ y in U, rieszPotentialIntegrand n z₀ x y ∂μ) -
        (∫ y in U, rieszPotentialIntegrand n z₀ x₀ y ∂μ) =
      (∫ y in U, newtonKernel n (x - y) ∂μ) - (∫ y in U, newtonKernel n (x₀ - y) ∂μ) -
        (∫ y in U, ⟪rieszLayerKernel n (z₀ - y), x - x₀⟫ ∂μ) := by
    rw [← integral_sub hint_x.integrableOn hint_x₀.integrableOn]
    have hfun : ∀ y, rieszPotentialIntegrand n z₀ x y - rieszPotentialIntegrand n z₀ x₀ y =
        newtonKernel n (x - y) - newtonKernel n (x₀ - y) -
          ⟪rieszLayerKernel n (z₀ - y), x - x₀⟫ := fun y ↦ by
      unfold rieszPotentialIntegrand
      have : ⟪rieszLayerKernel n (z₀ - y), x - z₀⟫ - ⟪rieszLayerKernel n (z₀ - y), x₀ - z₀⟫ =
          ⟪rieszLayerKernel n (z₀ - y), x - x₀⟫ := by
        rw [← inner_sub_right]; congr 1; abel
      linarith
    simp_rw [hfun]
    have hGx : IntegrableOn (fun y ↦ newtonKernel n (x - y)) U μ := by
      refine ⟨(measurable_newtonKernel.comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      simp_rw [← ofReal_norm, Real.norm_eq_abs]
      exact (lintegral_mono_set hU_sub).trans_lt
        ((setLIntegral_abs_newtonKernel_ball_le hn hμ x (by positivity) h3ρ_le1).trans_lt
          ENNReal.ofReal_lt_top)
    have hGx₀ : IntegrableOn (fun y ↦ newtonKernel n (x₀ - y)) U μ := by
      refine ⟨(measurable_newtonKernel.comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      simp_rw [← ofReal_norm, Real.norm_eq_abs]
      exact (lintegral_mono_set (Metric.ball_subset_ball (by linarith))).trans_lt
        ((setLIntegral_abs_newtonKernel_ball_le hn hμ x₀ (by positivity) h3ρ_le1).trans_lt
          ENNReal.ofReal_lt_top)
    have hlin_int : IntegrableOn (fun y ↦ ⟪rieszLayerKernel n (z₀ - y), x - x₀⟫) U μ := by
      have hae : ∀ᵐ y ∂(μ.restrict U),
          ‖⟪rieszLayerKernel n (z₀ - y), x - x₀⟫‖ ≤ δ ^ (-(n : ℝ)) * ‖x - x₀‖ := by
        have hnull_δ : ∀ᵐ y ∂(μ.restrict U), y ∉ Metric.ball z₀ δ := by
          rw [ae_iff]; push Not
          exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hz₀) zero_le
        filter_upwards [hnull_δ] with y hyδ
        have hlo : δ ≤ ‖z₀ - y‖ := by
          rw [Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hyδ; exact hyδ
        calc ‖⟪rieszLayerKernel n (z₀ - y), x - x₀⟫‖
            ≤ ‖rieszLayerKernel n (z₀ - y)‖ * ‖x - x₀‖ := norm_inner_le_norm _ _
          _ ≤ ‖z₀ - y‖ ^ (-(n : ℝ)) * ‖x - x₀‖ :=
              mul_le_mul_of_nonneg_right (norm_rieszLayerKernel_le _) (norm_nonneg _)
          _ ≤ δ ^ (-(n : ℝ)) * ‖x - x₀‖ :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_nonpos hδ hlo (neg_nonpos.mpr (Nat.cast_nonneg n)))
                (norm_nonneg _)
      have hmeas_l : AEStronglyMeasurable (fun y ↦ ⟪rieszLayerKernel n (z₀ - y), x - x₀⟫)
          (μ.restrict U) :=
        (continuous_inner.measurable.comp
          ((measurable_rieszLayerKernel.comp (measurable_const.sub measurable_id)).prodMk
            measurable_const)).aestronglyMeasurable
      exact (integrableOn_const ((hμ.2 x₀ (2 * ρ) (by positivity)).trans_lt
        ENNReal.ofReal_lt_top).ne).mono' hmeas_l hae
    have hGx_sub : IntegrableOn (fun y ↦ newtonKernel n (x - y) - newtonKernel n (x₀ - y)) U μ :=
      hGx.sub hGx₀
    rw [integral_sub hGx_sub hlin_int, integral_sub hGx hGx₀]
  rw [Real.dist_eq, hsplit_x, hsplit_x₀]
  have h1 := hG_bd x (Metric.mem_ball.mpr hxρ) hU_sub
  have h2 := hG_bd x₀ (Metric.mem_ball_self hρ_pos) (Metric.ball_subset_ball (by linarith))
  have h3 := hlin_small x hxη₁
  have h4 := hout_small hxη₂
  rw [Real.dist_eq] at h4
  have hrearr :
      ((∫ y in U, rieszPotentialIntegrand n z₀ x y ∂μ) +
        (∫ y in Uᶜ, rieszPotentialIntegrand n z₀ x y ∂μ)) -
      ((∫ y in U, rieszPotentialIntegrand n z₀ x₀ y ∂μ) +
        (∫ y in Uᶜ, rieszPotentialIntegrand n z₀ x₀ y ∂μ)) =
      ((∫ y in U, rieszPotentialIntegrand n z₀ x y ∂μ) -
        (∫ y in U, rieszPotentialIntegrand n z₀ x₀ y ∂μ)) +
      ((∫ y in Uᶜ, rieszPotentialIntegrand n z₀ x y ∂μ) -
        (∫ y in Uᶜ, rieszPotentialIntegrand n z₀ x₀ y ∂μ)) := by ring
  rw [hrearr, hnear_diff]
  have habs := abs_add_le
    ((∫ y in U, newtonKernel n (x - y) ∂μ) - (∫ y in U, newtonKernel n (x₀ - y) ∂μ) -
      (∫ y in U, ⟪rieszLayerKernel n (z₀ - y), x - x₀⟫ ∂μ))
    ((∫ y in Uᶜ, rieszPotentialIntegrand n z₀ x y ∂μ) -
      (∫ y in Uᶜ, rieszPotentialIntegrand n z₀ x₀ y ∂μ))
  have habs1 := abs_sub
    ((∫ y in U, newtonKernel n (x - y) ∂μ) - (∫ y in U, newtonKernel n (x₀ - y) ∂μ))
    (∫ y in U, ⟪rieszLayerKernel n (z₀ - y), x - x₀⟫ ∂μ)
  have habs2 := abs_sub
    (∫ y in U, newtonKernel n (x - y) ∂μ) (∫ y in U, newtonKernel n (x₀ - y) ∂μ)
  linarith

/-- Away from `spt μ`, the Fréchet derivative of `rieszPotential n μ z₀` at `x₀` is
`innerSL ℝ (rieszDiff n μ x₀ z₀)`. -/
lemma hasFDerivAt_rieszPotential {A : ℝ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n A μ)
    {x₀ z₀ : EuclideanSpace ℝ (Fin (n + 1))} {δ : ℝ} (hδ : 0 < δ)
    (hx₀ : μ (Metric.ball x₀ δ) = 0) (hz₀ : μ (Metric.ball z₀ δ) = 0) :
    HasFDerivAt (rieszPotential n μ z₀) (innerSL ℝ (rieszDiff n μ x₀ z₀)) x₀ := by
  let s : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.ball x₀ (δ / 2)
  have hs_nhds : s ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ (half_pos hδ)
  set R : ℝ := max (2 * (‖x₀ - z₀‖ + δ) + 2) (2 * δ)
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hR_ge : 2 * (‖x₀ - z₀‖ + δ) + 2 ≤ R := le_max_left _ _
  set M_in : ℝ := (δ / 2) ^ (-(n : ℝ)) + δ ^ (-(n : ℝ))
  set C_far : ℝ := ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * (‖x₀ - z₀‖ + δ)
  let bound : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    (Metric.ball z₀ R).indicator (fun _ ↦ M_in) +
      (Metric.ball z₀ R)ᶜ.indicator (fun y ↦ C_far * ‖z₀ - y‖ ^ (-(n : ℝ) - 1))
  have hbound_int : Integrable bound μ := by
    have h1 : IntegrableOn (fun _ ↦ M_in) (Metric.ball z₀ R) μ :=
      integrableOn_const ((hμ.2 z₀ R hR_pos).trans_lt ENNReal.ofReal_lt_top).ne
    have h2 :
        IntegrableOn (fun y ↦ C_far * ‖z₀ - y‖ ^ (-(n : ℝ) - 1)) (Metric.ball z₀ R)ᶜ μ := by
      refine Integrable.const_mul ?_ C_far
      have hcont_r : ContinuousOn (fun y ↦ ‖z₀ - y‖ ^ (-(n : ℝ) - 1)) (Metric.ball z₀ R)ᶜ :=
        ((continuous_const.sub continuous_id).norm.continuousOn).rpow_const fun y hy ↦ by
          left; change ‖z₀ - y‖ ≠ 0; rw [norm_ne_zero_iff, sub_ne_zero]
          rintro rfl; exact hy (Metric.mem_ball_self hR_pos)
      refine ⟨hcont_r.aestronglyMeasurable measurableSet_ball.compl, ?_⟩
      rw [HasFiniteIntegral]
      have heq : ∀ y ∈ (Metric.ball z₀ R)ᶜ,
          ‖‖z₀ - y‖ ^ (-(n : ℝ) - 1)‖ₑ = ENNReal.ofReal (‖z₀ - y‖ ^ (-(n : ℝ) - 1)) :=
        fun y _ ↦ by
          rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      rw [setLIntegral_congr_fun measurableSet_ball.compl heq]
      exact (setLIntegral_rpow_neg_succ_le hμ z₀ hR_pos).trans_lt ENNReal.ofReal_lt_top
    exact (h1.integrable_indicator measurableSet_ball).add
      (h2.integrable_indicator measurableSet_ball.compl)
  have hnull_x : ∀ᵐ y ∂μ, y ∉ Metric.ball x₀ δ := by
    rw [ae_iff]; push Not; exact hx₀
  have hnull_z : ∀ᵐ y ∂μ, y ∉ Metric.ball z₀ δ := by
    rw [ae_iff]; push Not; exact hz₀
  have hdiff := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x y ↦ rieszPotentialIntegrand n z₀ x y)
    (F' := fun x y ↦ innerSL ℝ (rieszLayerKernel n (x - y) - rieszLayerKernel n (z₀ - y)))
    (bound := bound) (s := s) (x₀ := x₀) (μ := μ)
    hs_nhds
    (Eventually.of_forall fun x ↦
      (integrable_rieszPotentialIntegrand hn hμ hδ hz₀ x).aestronglyMeasurable)
    (integrable_rieszPotentialIntegrand hn hμ hδ hz₀ x₀)
    (by
      have hK_int := integrable_rieszDiff_of_measure_ball_zero hμ hδ hx₀ hz₀
      exact ((innerSL ℝ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] _).integrable_comp
        hK_int).aestronglyMeasurable)
    (by
      filter_upwards [hnull_x, hnull_z] with y hyx hyz x hx
      have hxx₀ : ‖x - x₀‖ < δ / 2 := by rw [Metric.mem_ball, dist_eq_norm] at hx; exact hx
      have hxz₀ : ‖x - z₀‖ ≤ ‖x₀ - z₀‖ + δ := by
        have htri : ‖x - z₀‖ ≤ ‖x - x₀‖ + ‖x₀ - z₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (x - x₀) (x₀ - z₀)
        linarith
      have hnorm_inner :
          ‖innerSL ℝ (rieszLayerKernel n (x - y) - rieszLayerKernel n (z₀ - y))‖ ≤
            ‖rieszLayerKernel n (x - y) - rieszLayerKernel n (z₀ - y)‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ norm_inner_le_norm _ w
      refine hnorm_inner.trans ?_
      by_cases hyR : y ∈ Metric.ball z₀ R
      · have hb : bound y = M_in := by simp [bound, hyR]
        rw [hb]
        have hlo_x : δ / 2 ≤ ‖x - y‖ := by
          have hyx' : δ ≤ ‖x₀ - y‖ := by
            rw [Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hyx; exact hyx
          have htri : ‖x₀ - y‖ ≤ ‖x₀ - x‖ + ‖x - y‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (x₀ - x) (x - y)
          rw [norm_sub_rev x₀ x] at htri; linarith
        have hlo_z : δ ≤ ‖z₀ - y‖ := by
          rw [Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hyz; exact hyz
        calc ‖rieszLayerKernel n (x - y) - rieszLayerKernel n (z₀ - y)‖
            ≤ ‖rieszLayerKernel n (x - y)‖ + ‖rieszLayerKernel n (z₀ - y)‖ := norm_sub_le _ _
          _ ≤ ‖x - y‖ ^ (-(n : ℝ)) + ‖z₀ - y‖ ^ (-(n : ℝ)) :=
              add_le_add (norm_rieszLayerKernel_le _) (norm_rieszLayerKernel_le _)
          _ ≤ (δ / 2) ^ (-(n : ℝ)) + δ ^ (-(n : ℝ)) :=
              add_le_add
                (Real.rpow_le_rpow_of_nonpos (half_pos hδ) hlo_x
                  (neg_nonpos.mpr (Nat.cast_nonneg n)))
                (Real.rpow_le_rpow_of_nonpos hδ hlo_z (neg_nonpos.mpr (Nat.cast_nonneg n)))
      · have hb : bound y = C_far * ‖z₀ - y‖ ^ (-(n : ℝ) - 1) := by simp [bound, hyR]
        rw [hb]
        have hyR' : R ≤ ‖z₀ - y‖ := by
          rw [Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hyR; exact hyR
        have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
            ‖z₀ - y‖ / 2 ≤ ‖((1 - t) • z₀ + t • x) - y‖ := fun t ht ↦ by
          have heq : ((1 - t) • z₀ + t • x) - y = (z₀ - y) + t • (x - z₀) := by module
          rw [heq]
          have ht_le : ‖t • (x - z₀)‖ ≤ ‖x - z₀‖ := by
            rw [norm_smul, Real.norm_of_nonneg ht.1]
            exact mul_le_of_le_one_left (norm_nonneg _) ht.2
          have htri : ‖z₀ - y‖ ≤ ‖(z₀ - y) + t • (x - z₀)‖ + ‖t • (x - z₀)‖ := by
            simpa [add_sub_cancel_right] using
              norm_sub_le ((z₀ - y) + t • (x - z₀)) (t • (x - z₀))
          linarith
        have hmd := norm_rieszLayerKernel_sub_le_of_segment_dist (n := n)
          (z₁ := x) (z₂ := z₀) (y := y) (half_pos (hR_pos.trans_le hyR')) hseg
        have hpow : (‖z₀ - y‖ / 2) ^ (-(n : ℝ) - 1) =
            (2 : ℝ) ^ (n + 1) * ‖z₀ - y‖ ^ (-(n : ℝ) - 1) := by
          rw [div_eq_mul_inv, Real.mul_rpow (hR_pos.le.trans hyR') (by positivity),
            Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
            show -(-(n : ℝ) - 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast, mul_comm]
        rw [hpow] at hmd
        refine hmd.trans ?_
        have hpos_f : 0 ≤ ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ‖z₀ - y‖ ^ (-(n : ℝ) - 1) := by
          positivity
        calc ((n : ℝ) + 2) * ((2 : ℝ) ^ (n + 1) * ‖z₀ - y‖ ^ (-(n : ℝ) - 1)) * ‖x - z₀‖
            = (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ‖z₀ - y‖ ^ (-(n : ℝ) - 1)) * ‖x - z₀‖ := by
              ring
          _ ≤ (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ‖z₀ - y‖ ^ (-(n : ℝ) - 1)) *
                (‖x₀ - z₀‖ + δ) := mul_le_mul_of_nonneg_left hxz₀ hpos_f
          _ = C_far * ‖z₀ - y‖ ^ (-(n : ℝ) - 1) := by ring)
    hbound_int
    (by
      filter_upwards [hnull_x] with y hyx x hx
      have hne : x - y ≠ 0 := by
        have hxx₀ : ‖x - x₀‖ < δ / 2 := by rw [Metric.mem_ball, dist_eq_norm] at hx; exact hx
        have hyx' : δ ≤ ‖x₀ - y‖ := by
          rw [Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hyx; exact hyx
        have htri : ‖x₀ - y‖ ≤ ‖x₀ - x‖ + ‖x - y‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (x₀ - x) (x - y)
        rw [norm_sub_rev x₀ x] at htri
        exact norm_pos_iff.mp (by linarith)
      have h1 : HasFDerivAt (fun w ↦ newtonKernel n (w - y))
          (innerSL ℝ (rieszLayerKernel n (x - y))) x := by
        have h := (hasFDerivAt_newtonKernel hn hne).comp x ((hasFDerivAt_id x).sub_const y)
        exact h.congr_fderiv (by ext v; simp)
      have h2 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ newtonKernel n (z₀ - y))
          (0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) x :=
        hasFDerivAt_const (newtonKernel n (z₀ - y)) x
      have h3 : HasFDerivAt (fun w ↦ ⟪rieszLayerKernel n (z₀ - y), w - z₀⟫)
          (innerSL ℝ (rieszLayerKernel n (z₀ - y))) x := by
        let L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := innerSL ℝ (rieszLayerKernel n (z₀ - y))
        have h := L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z₀)
        exact h.congr_fderiv (by ext v; simp [L])
      refine ((h1.sub h2).sub h3).congr_fderiv ?_
      ext v
      simp)
  have hcomm :
      ∫ y, innerSL ℝ (rieszLayerKernel n (x₀ - y) - rieszLayerKernel n (z₀ - y)) ∂μ =
        innerSL ℝ (rieszDiff n μ x₀ z₀) := by
    have hK_int := integrable_rieszDiff_of_measure_ball_zero hμ hδ hx₀ hz₀
    rw [rieszDiff_def]
    exact (innerSL ℝ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] _).integral_comp_comm hK_int
  rw [hcomm] at hdiff
  exact hdiff

/-- If `U ⊆ Eᶜ` is open and preconnected and `rieszFieldGrad n μ = 0` on `U`, then
`rieszDiff n μ · z₀` is constant `v` on `U`, and `rieszPotential n μ z₀` is affine
`x ↦ c + ⟪v, x⟫` on `closure U`. -/
lemma rieszPotential_affine_on_component {A : ℝ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n A μ)
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hz₀ : μ (Metric.ball z₀ δ₀) = 0)
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    (hU_ne : U.Nonempty) (hU_off : ∀ x ∈ U, ∃ δ > 0, μ (Metric.ball x δ) = 0)
    (hH_zero : ∀ x ∈ U, rieszFieldGrad n μ x = 0) :
    ∃ (v : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ),
      (∀ x ∈ U, rieszDiff n μ x z₀ = v) ∧
      (∀ x ∈ closure U, rieszPotential n μ z₀ x = c + ⟪v, x⟫) := by
  obtain ⟨x₁, hx₁U⟩ := hU_ne
  set v : EuclideanSpace ℝ (Fin (n + 1)) := rieszDiff n μ x₁ z₀
  have hV_const : ∀ x ∈ U, rieszDiff n μ x z₀ = v := by
    have hloc : ∀ x ∈ U, ∃ r > 0, Metric.ball x r ⊆ U ∧
        ∀ y ∈ Metric.ball x r, rieszDiff n μ y z₀ = rieszDiff n μ x z₀ := fun x hx ↦ by
      obtain ⟨r₁, hr₁, hsub⟩ := Metric.isOpen_iff.mp hU_open x hx
      obtain ⟨δ, hδ, hδ_zero⟩ := hU_off x hx
      set r : ℝ := min r₁ (min (δ / 2) δ₀)
      have hr : 0 < r := lt_min hr₁ (lt_min (half_pos hδ) hδ₀)
      refine ⟨r, hr, (Metric.ball_subset_ball (min_le_left _ _)).trans hsub, fun y hy ↦ ?_⟩
      have hderiv_zero : ∀ w ∈ Metric.ball x r,
          HasFDerivWithinAt (fun u ↦ rieszDiff n μ u z₀) 0 (Metric.ball x r) w := fun w hw ↦ by
        have hwU : w ∈ U := hsub (Metric.ball_subset_ball (min_le_left _ _) hw)
        have hδw : 0 < min (δ / 2) δ₀ := lt_min (half_pos hδ) hδ₀
        have hw_zero : μ (Metric.ball w (min (δ / 2) δ₀)) = 0 :=
          measure_mono_null (fun u hu ↦ Metric.mem_ball.mpr (by
            have h1 : dist u w < δ / 2 := (Metric.mem_ball.mp hu).trans_le (min_le_left _ _)
            have h2 : dist w x < δ / 2 :=
              (Metric.mem_ball.mp hw).trans_le ((min_le_right _ _).trans (min_le_left _ _))
            linarith [dist_triangle u w x])) hδ_zero
        have hz_zero : μ (Metric.ball z₀ (min (δ / 2) δ₀)) = 0 :=
          measure_mono_null (Metric.ball_subset_ball (min_le_right _ _)) hz₀
        have hfd := hasFDerivAt_rieszDiff hμ hδw hw_zero hz_zero
        rw [hH_zero w hwU] at hfd
        exact hfd.hasFDerivWithinAt
      exact (convex_ball x r).is_const_of_fderivWithin_eq_zero
        (fun w hw ↦ (hderiv_zero w hw).differentiableWithinAt)
        (fun w hw ↦ (hderiv_zero w hw).fderivWithin (Metric.isOpen_ball.uniqueDiffOn w hw))
        hy (Metric.mem_ball_self hr)
    let S : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x ∈ U | rieszDiff n μ x z₀ = v}
    have hS_open : IsOpen S := Metric.isOpen_iff.mpr fun x ⟨hxU, hxv⟩ ↦ by
      obtain ⟨r, hr, hsub, hconst⟩ := hloc x hxU
      exact ⟨r, hr, fun y hy ↦ ⟨hsub hy, (hconst y hy).trans hxv⟩⟩
    have hSc_open : IsOpen {x ∈ U | rieszDiff n μ x z₀ ≠ v} :=
      Metric.isOpen_iff.mpr fun x ⟨hxU, hxv⟩ ↦ by
        obtain ⟨r, hr, hsub, hconst⟩ := hloc x hxU
        exact ⟨r, hr, fun y hy ↦ ⟨hsub hy, by rw [hconst y hy]; exact hxv⟩⟩
    intro x hxU
    by_contra hne
    have hne_inter := hU_conn S {x ∈ U | rieszDiff n μ x z₀ ≠ v} hS_open hSc_open
      (fun w hw ↦ by
        by_cases h : rieszDiff n μ w z₀ = v <;> [exact Or.inl ⟨hw, h⟩; exact Or.inr ⟨hw, h⟩])
      ⟨x₁, hx₁U, hx₁U, rfl⟩ ⟨x, hxU, hxU, hne⟩
    obtain ⟨w, _, ⟨_, hw1⟩, ⟨_, hw2⟩⟩ := hne_inter
    exact hw2 hw1
  set c : ℝ := rieszPotential n μ z₀ x₁ - ⟪v, x₁⟫
  have hPsi_const : ∀ x ∈ U, rieszPotential n μ z₀ x - ⟪v, x⟫ = c := by
    let g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ rieszPotential n μ z₀ x - ⟪v, x⟫
    have hloc : ∀ x ∈ U, ∃ r > 0, Metric.ball x r ⊆ U ∧
        ∀ y ∈ Metric.ball x r, g y = g x := fun x hx ↦ by
      obtain ⟨r₁, hr₁, hsub⟩ := Metric.isOpen_iff.mp hU_open x hx
      obtain ⟨δ, hδ, hδ_zero⟩ := hU_off x hx
      set r : ℝ := min r₁ (min (δ / 2) δ₀)
      have hr : 0 < r := lt_min hr₁ (lt_min (half_pos hδ) hδ₀)
      refine ⟨r, hr, (Metric.ball_subset_ball (min_le_left _ _)).trans hsub, fun y hy ↦ ?_⟩
      have hderiv_zero : ∀ w ∈ Metric.ball x r,
          HasFDerivWithinAt g 0 (Metric.ball x r) w := fun w hw ↦ by
        have hwU : w ∈ U := hsub (Metric.ball_subset_ball (min_le_left _ _) hw)
        have hδw : 0 < min (δ / 2) δ₀ := lt_min (half_pos hδ) hδ₀
        have hw_zero : μ (Metric.ball w (min (δ / 2) δ₀)) = 0 :=
          measure_mono_null (fun u hu ↦ Metric.mem_ball.mpr (by
            have h1 : dist u w < δ / 2 := (Metric.mem_ball.mp hu).trans_le (min_le_left _ _)
            have h2 : dist w x < δ / 2 :=
              (Metric.mem_ball.mp hw).trans_le ((min_le_right _ _).trans (min_le_left _ _))
            linarith [dist_triangle u w x])) hδ_zero
        have hz_zero : μ (Metric.ball z₀ (min (δ / 2) δ₀)) = 0 :=
          measure_mono_null (Metric.ball_subset_ball (min_le_right _ _)) hz₀
        have hfd := hasFDerivAt_rieszPotential hn hμ hδw hw_zero hz_zero
        rw [hV_const w hwU] at hfd
        have hlin : HasFDerivAt (fun u ↦ ⟪v, u⟫) (innerSL ℝ v) w := (innerSL ℝ v).hasFDerivAt
        have hsub_fd := hfd.sub hlin
        rw [sub_self] at hsub_fd
        exact hsub_fd.hasFDerivWithinAt
      exact (convex_ball x r).is_const_of_fderivWithin_eq_zero
        (fun w hw ↦ (hderiv_zero w hw).differentiableWithinAt)
        (fun w hw ↦ (hderiv_zero w hw).fderivWithin (Metric.isOpen_ball.uniqueDiffOn w hw))
        hy (Metric.mem_ball_self hr)
    let S : Set (EuclideanSpace ℝ (Fin (n + 1))) := {x ∈ U | g x = c}
    have hS_open : IsOpen S := Metric.isOpen_iff.mpr fun x ⟨hxU, hxc⟩ ↦ by
      obtain ⟨r, hr, hsub, hconst⟩ := hloc x hxU
      exact ⟨r, hr, fun y hy ↦ ⟨hsub hy, (hconst y hy).trans hxc⟩⟩
    have hSc_open : IsOpen {x ∈ U | g x ≠ c} := Metric.isOpen_iff.mpr fun x ⟨hxU, hxc⟩ ↦ by
      obtain ⟨r, hr, hsub, hconst⟩ := hloc x hxU
      exact ⟨r, hr, fun y hy ↦ ⟨hsub hy, by rw [hconst y hy]; exact hxc⟩⟩
    intro x hxU
    by_contra hne
    have hne_inter := hU_conn S {x ∈ U | g x ≠ c} hS_open hSc_open
      (fun w hw ↦ by by_cases h : g w = c <;> [exact Or.inl ⟨hw, h⟩; exact Or.inr ⟨hw, h⟩])
      ⟨x₁, hx₁U, hx₁U, rfl⟩ ⟨x, hxU, hxU, hne⟩
    obtain ⟨w, _, ⟨_, hw1⟩, ⟨_, hw2⟩⟩ := hne_inter
    exact hw2 hw1
  refine ⟨v, c, hV_const, fun x hx ↦ ?_⟩
  have hcl :
      IsClosed {y : EuclideanSpace ℝ (Fin (n + 1)) | rieszPotential n μ z₀ y = c + ⟪v, y⟫} :=
    isClosed_eq (continuous_rieszPotential hn hμ hδ₀ hz₀)
      (continuous_const.add (continuous_const.inner continuous_id))
  exact (closure_minimal (fun y hy ↦ show rieszPotential n μ z₀ y = c + ⟪v, y⟫ by
    linarith [hPsi_const y hy]) hcl) hx

end CanonicalNewtonianPotential

section DistributionalDivergence

variable {n : ℕ}

/-- Divergence normalization constant $c_n = (n + 1) \mathrm{vol}(B(0, 1))$ in
$\mathbb{R}^{n+1}$, satisfying $\mathrm{div}(K_n) = c_n \delta_0$ for every $n \ge 1$. -/
noncomputable def divConst (n : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

@[simp] lemma divConst_def (n : ℕ) :
    divConst n =
      ((n + 1 : ℕ) : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  rfl

lemma divConst_pos (n : ℕ) : 0 < divConst n := by
  have hvol : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  rw [divConst_def]
  positivity

/-- Distributional divergence of the vector Riesz kernel centered at `y`: for every $C^1_c$ test
function $\varphi$ and every $n \ge 1$,
$\int \varphi'(x)(K_n(x - y)) \, dx = -c_n \varphi(y)$. -/
lemma integral_fderiv_rieszLayerKernel_eq (y : EuclideanSpace ℝ (Fin (n + 1)))
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, fderiv ℝ φ x (rieszLayerKernel n (x - y)) ∂volume = -divConst n * φ y := by
  let ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun u ↦ φ (u + y)
  have hψ : ContDiff ℝ 1 ψ := hφ.comp (contDiff_id.add contDiff_const)
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph (Homeomorph.addRight y)
  have htrans :
      ∫ x, fderiv ℝ φ x (rieszLayerKernel n (x - y)) ∂volume =
        ∫ u, fderiv ℝ ψ u (rieszLayerKernel n u) ∂volume := by
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun x ↦ fderiv ℝ φ x (rieszLayerKernel n (x - y))) y]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    have hfd : fderiv ℝ ψ u = fderiv ℝ φ (u + y) := by
      have h1 := ((hφ.differentiable one_ne_zero).differentiableAt (x := u + y)).hasFDerivAt.comp u
        ((hasFDerivAt_id u).add_const y)
      simpa [ψ, Function.comp_def] using h1.fderiv
    dsimp only
    rw [hfd, add_sub_cancel_right]
  rw [htrans]
  have hrew : ∀ u : EuclideanSpace ℝ (Fin (n + 1)),
      fderiv ℝ ψ u (rieszLayerKernel n u) =
        ‖u‖ ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) : ℝ)) *
          fderiv ℝ ψ u u := fun u ↦ by
    rw [rieszLayerKernel_def, map_smul, smul_eq_mul, finrank_euclideanSpace_fin]
    congr 2; push_cast; ring
  simp_rw [hrew]
  rw [TauCeti.integral_norm_rpow_neg_finrank_mul_fderiv_apply_self hψ hψc]
  simp only [ψ, zero_add, finrank_euclideanSpace_fin, divConst_def]

/-- Joint integrability of `(x, y) ↦ K_n(x - y) - K_n(z₀ - y)` on
`(volume.restrict (ball x₀ R)).prod μ`. -/
lemma integrable_rieszDiff_prod_ball {A : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [SigmaFinite μ] (hμ : HasUpperGrowth n A μ)
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} {δ : ℝ} (hδ : 0 < δ)
    (hz₀ : μ (Metric.ball z₀ δ) = 0) (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {R : ℝ} (hR : 0 < R) :
    Integrable (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        rieszLayerKernel n (p.1 - p.2) - rieszLayerKernel n (z₀ - p.2))
      ((volume.restrict (Metric.ball x₀ R)).prod μ) := by
  set R₁ : ℝ := max (2 * (R + ‖x₀ - z₀‖) + 2) (2 * δ)
  have hR₁ : 0 < R₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hR₁_ge : 2 * (R + ‖x₀ - z₀‖) + 2 ≤ R₁ := le_max_left _ _
  have hmeas_prod :
      Measurable (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        rieszLayerKernel n (p.1 - p.2) - rieszLayerKernel n (z₀ - p.2)) :=
    (measurable_rieszLayerKernel.comp (measurable_fst.sub measurable_snd)).sub
      (measurable_rieszLayerKernel.comp (measurable_const.sub measurable_snd))
  refine ⟨hmeas_prod.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hmeas_prod.eNorm.aemeasurable,
    lintegral_lintegral_swap hmeas_prod.eNorm.aemeasurable]
  rw [(lintegral_add_compl _ (measurableSet_ball (x := z₀) (ε := R₁))).symm]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · have hnull_δ : ∀ᵐ y ∂(μ.restrict (Metric.ball z₀ R₁)), y ∉ Metric.ball z₀ δ := by
      rw [ae_iff]; push Not
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hz₀) zero_le
    set R₂ : ℝ := R + R₁ + ‖x₀ - z₀‖ + 1
    have hR₂ : 0 < R₂ := by positivity
    set M_vol : ℝ := (2 : ℝ) ^ (2 * n + 2) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) * R₂ +
      δ ^ (-(n : ℝ)) * volume.real (Metric.ball x₀ R)
    have hinner : ∀ᵐ y ∂(μ.restrict (Metric.ball z₀ R₁)),
        ∫⁻ x in Metric.ball x₀ R,
          ‖rieszLayerKernel n (x - y) - rieszLayerKernel n (z₀ - y)‖ₑ ∂volume ≤
          ENNReal.ofReal M_vol := by
      filter_upwards [ae_restrict_mem measurableSet_ball, hnull_δ] with y hyR₁ hyδ
      have hlo_z : δ ≤ ‖z₀ - y‖ := by
        rw [Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hyδ; exact hyδ
      have hsub : Metric.ball x₀ R ⊆ Metric.ball y R₂ := fun x hx ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hx hyR₁ ⊢
        have ht1 : ‖x - y‖ ≤ ‖x - x₀‖ + ‖x₀ - y‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (x - x₀) (x₀ - y)
        have ht2 : ‖x₀ - y‖ ≤ ‖x₀ - z₀‖ + ‖z₀ - y‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (x₀ - z₀) (z₀ - y)
        rw [norm_sub_rev z₀ y] at ht2
        linarith
      have hpt : ∀ x ∈ Metric.ball x₀ R,
          ‖rieszLayerKernel n (x - y) - rieszLayerKernel n (z₀ - y)‖ₑ ≤
            ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ))) + ENNReal.ofReal (δ ^ (-(n : ℝ))) :=
        fun x _ ↦ by
          rw [← ofReal_norm, ← ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) _)
            (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc ‖rieszLayerKernel n (x - y) - rieszLayerKernel n (z₀ - y)‖
              ≤ ‖rieszLayerKernel n (x - y)‖ + ‖rieszLayerKernel n (z₀ - y)‖ := norm_sub_le _ _
            _ ≤ ‖x - y‖ ^ (-(n : ℝ)) + ‖z₀ - y‖ ^ (-(n : ℝ)) :=
                add_le_add (norm_rieszLayerKernel_le _) (norm_rieszLayerKernel_le _)
            _ ≤ ‖x - y‖ ^ (-(n : ℝ)) + δ ^ (-(n : ℝ)) :=
                add_le_add_right
                  (Real.rpow_le_rpow_of_nonpos hδ hlo_z (neg_nonpos.mpr (Nat.cast_nonneg n))) _
      calc ∫⁻ x in Metric.ball x₀ R,
            ‖rieszLayerKernel n (x - y) - rieszLayerKernel n (z₀ - y)‖ₑ ∂volume
          ≤ ∫⁻ x in Metric.ball x₀ R,
              (ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ))) +
                ENNReal.ofReal (δ ^ (-(n : ℝ)))) ∂volume :=
            setLIntegral_mono' measurableSet_ball hpt
        _ = ∫⁻ x in Metric.ball x₀ R, ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ))) ∂volume +
              ENNReal.ofReal (δ ^ (-(n : ℝ))) * volume (Metric.ball x₀ R) := by
            have hmeas_r : Measurable fun x ↦ ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ))) :=
              ENNReal.measurable_ofReal.comp
                ((continuous_id.sub continuous_const).norm.measurable.pow_const _)
            rw [lintegral_add_left hmeas_r, setLIntegral_const]
        _ ≤ ∫⁻ x in Metric.ball y R₂, ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ))) ∂volume +
              ENNReal.ofReal (δ ^ (-(n : ℝ)) * volume.real (Metric.ball x₀ R)) := by
            refine add_le_add (lintegral_mono_set hsub) ?_
            rw [Measure.real, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_toReal measure_ball_lt_top.ne]
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * n + 2) *
              volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) * R₂) +
              ENNReal.ofReal (δ ^ (-(n : ℝ)) * volume.real (Metric.ball x₀ R)) :=
            add_le_add_left (setLIntegral_volume_rpow_neg_dim_le y hR₂) _
        _ = ENNReal.ofReal M_vol := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    calc ∫⁻ y in Metric.ball z₀ R₁, (∫⁻ x in Metric.ball x₀ R,
            ‖rieszLayerKernel n (x - y) - rieszLayerKernel n (z₀ - y)‖ₑ ∂volume) ∂μ
        ≤ ∫⁻ _y in Metric.ball z₀ R₁, ENNReal.ofReal M_vol ∂μ := lintegral_mono_ae hinner
      _ = ENNReal.ofReal M_vol * μ (Metric.ball z₀ R₁) := by rw [setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((hμ.2 z₀ R₁ hR₁).trans_lt ENNReal.ofReal_lt_top)
  · set C_far : ℝ := ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * (R + ‖x₀ - z₀‖) *
      volume.real (Metric.ball x₀ R)
    have hinner_far : ∀ y ∈ (Metric.ball z₀ R₁)ᶜ,
        ∫⁻ x in Metric.ball x₀ R,
          ‖rieszLayerKernel n (x - y) - rieszLayerKernel n (z₀ - y)‖ₑ ∂volume ≤
          ENNReal.ofReal C_far * ENNReal.ofReal (‖z₀ - y‖ ^ (-(n : ℝ) - 1)) := fun y hy ↦ by
      have hyR₁ : R₁ ≤ ‖z₀ - y‖ := by
        rw [mem_compl_iff, Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hy; exact hy
      have hpt : ∀ x ∈ Metric.ball x₀ R,
          ‖rieszLayerKernel n (x - y) - rieszLayerKernel n (z₀ - y)‖ₑ ≤
            ENNReal.ofReal (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * (R + ‖x₀ - z₀‖) *
              ‖z₀ - y‖ ^ (-(n : ℝ) - 1)) := fun x hx ↦ by
        have hxz₀ : ‖x - z₀‖ ≤ R + ‖x₀ - z₀‖ := by
          rw [Metric.mem_ball, dist_eq_norm] at hx
          have htri : ‖x - z₀‖ ≤ ‖x - x₀‖ + ‖x₀ - z₀‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (x - x₀) (x₀ - z₀)
          linarith
        have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
            ‖z₀ - y‖ / 2 ≤ ‖((1 - t) • z₀ + t • x) - y‖ := fun t ht ↦ by
          have heq : ((1 - t) • z₀ + t • x) - y = (z₀ - y) + t • (x - z₀) := by module
          rw [heq]
          have ht_le : ‖t • (x - z₀)‖ ≤ ‖x - z₀‖ := by
            rw [norm_smul, Real.norm_of_nonneg ht.1]
            exact mul_le_of_le_one_left (norm_nonneg _) ht.2
          have htri : ‖z₀ - y‖ ≤ ‖(z₀ - y) + t • (x - z₀)‖ + ‖t • (x - z₀)‖ := by
            simpa [add_sub_cancel_right] using
              norm_sub_le ((z₀ - y) + t • (x - z₀)) (t • (x - z₀))
          linarith
        have hmd := norm_rieszLayerKernel_sub_le_of_segment_dist (n := n)
          (z₁ := x) (z₂ := z₀) (y := y) (half_pos (hR₁.trans_le hyR₁)) hseg
        have hpow : (‖z₀ - y‖ / 2) ^ (-(n : ℝ) - 1) =
            (2 : ℝ) ^ (n + 1) * ‖z₀ - y‖ ^ (-(n : ℝ) - 1) := by
          rw [div_eq_mul_inv, Real.mul_rpow (hR₁.le.trans hyR₁) (by positivity),
            Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
            show -(-(n : ℝ) - 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast, mul_comm]
        rw [hpow] at hmd
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal (hmd.trans ?_)
        have hpos_f : 0 ≤ ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ‖z₀ - y‖ ^ (-(n : ℝ) - 1) := by
          positivity
        calc ((n : ℝ) + 2) * ((2 : ℝ) ^ (n + 1) * ‖z₀ - y‖ ^ (-(n : ℝ) - 1)) * ‖x - z₀‖
            = (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ‖z₀ - y‖ ^ (-(n : ℝ) - 1)) * ‖x - z₀‖ := by
              ring
          _ ≤ (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * ‖z₀ - y‖ ^ (-(n : ℝ) - 1)) *
                (R + ‖x₀ - z₀‖) := mul_le_mul_of_nonneg_left hxz₀ hpos_f
          _ = ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * (R + ‖x₀ - z₀‖) *
                ‖z₀ - y‖ ^ (-(n : ℝ) - 1) := by ring
      calc ∫⁻ x in Metric.ball x₀ R,
            ‖rieszLayerKernel n (x - y) - rieszLayerKernel n (z₀ - y)‖ₑ ∂volume
          ≤ ∫⁻ _x in Metric.ball x₀ R,
              ENNReal.ofReal (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * (R + ‖x₀ - z₀‖) *
                ‖z₀ - y‖ ^ (-(n : ℝ) - 1)) ∂volume :=
            setLIntegral_mono' measurableSet_ball hpt
        _ = ENNReal.ofReal (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * (R + ‖x₀ - z₀‖) *
              ‖z₀ - y‖ ^ (-(n : ℝ) - 1)) * volume (Metric.ball x₀ R) := by rw [setLIntegral_const]
        _ = ENNReal.ofReal C_far * ENNReal.ofReal (‖z₀ - y‖ ^ (-(n : ℝ) - 1)) := by
            have hvol_eq : volume (Metric.ball x₀ R) =
                ENNReal.ofReal (volume.real (Metric.ball x₀ R)) := by
              rw [Measure.real, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
            rw [hvol_eq, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; simp only [C_far]; ring
    calc ∫⁻ y in (Metric.ball z₀ R₁)ᶜ, (∫⁻ x in Metric.ball x₀ R,
            ‖rieszLayerKernel n (x - y) - rieszLayerKernel n (z₀ - y)‖ₑ ∂volume) ∂μ
        ≤ ∫⁻ y in (Metric.ball z₀ R₁)ᶜ,
            ENNReal.ofReal C_far * ENNReal.ofReal (‖z₀ - y‖ ^ (-(n : ℝ) - 1)) ∂μ :=
          setLIntegral_mono' measurableSet_ball.compl hinner_far
      _ = ENNReal.ofReal C_far *
            ∫⁻ y in (Metric.ball z₀ R₁)ᶜ, ENNReal.ofReal (‖z₀ - y‖ ^ (-(n : ℝ) - 1)) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((setLIntegral_rpow_neg_succ_le hμ z₀ hR₁).trans_lt ENNReal.ofReal_lt_top)

/-- Local Lebesgue integrability of the canonical Riesz difference field `rieszDiff n μ · z₀`
on every open ball. -/
lemma integrableOn_rieszDiff_ball {A : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [SigmaFinite μ] (hμ : HasUpperGrowth n A μ)
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} {δ : ℝ} (hδ : 0 < δ)
    (hz₀ : μ (Metric.ball z₀ δ) = 0) (x₀ : EuclideanSpace ℝ (Fin (n + 1))) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x ↦ rieszDiff n μ x z₀) (Metric.ball x₀ R) volume := by
  have h := (integrable_rieszDiff_prod_ball hμ hδ hz₀ x₀ hR).integral_prod_left
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  exact (rieszDiff_def n μ x z₀).symm

/-- **Uniform distributional divergence identity** for all $n \ge 1$:
for any measure $\mu$ with $n$-dimensional upper growth and any $z_0 \notin \mathrm{spt} \mu$,
$$\int_{\mathbb{R}^{n+1}} \varphi'(x)\bigl(\mathrm{rieszDiff}_n(\mu, x, z_0)\bigr) \, dx
  = -c_n \int \varphi \, d\mu$$
for every $\varphi \in C^1_c(\mathbb{R}^{n+1}, \mathbb{R})$. -/
lemma integral_fderiv_rieszDiff_eq {A : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} [SigmaFinite μ] (hμ : HasUpperGrowth n A μ)
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} {δ : ℝ} (hδ : 0 < δ)
    (hz₀ : μ (Metric.ball z₀ δ) = 0)
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, fderiv ℝ φ x (rieszDiff n μ x z₀) ∂volume = -divConst n * ∫ y, φ y ∂μ := by
  obtain ⟨R, hR_pos, hsupp⟩ : ∃ R > 0, tsupport φ ⊆ Metric.ball z₀ R := by
    obtain ⟨R₀, hR₀⟩ := hφc.isBounded.subset_ball z₀
    exact ⟨max R₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _),
      hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))⟩
  have hf'_cont : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  obtain ⟨Mφ, hMφ_pos, hMφ⟩ : ∃ Mφ > 0, ∀ x, ‖fderiv ℝ φ x‖ ≤ Mφ := by
    obtain ⟨C, hC⟩ := (hf'_cont.norm).bounded_above_of_compact_support (hφc.fderiv ℝ).norm
    exact ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _),
      fun x ↦ (by simpa [norm_norm] using hC x : ‖fderiv ℝ φ x‖ ≤ C).trans (le_max_left _ _)⟩
  let F : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun p ↦ fderiv ℝ φ p.1 (rieszLayerKernel n (p.1 - p.2) - rieszLayerKernel n (z₀ - p.2))
  have hK_joint := integrable_rieszDiff_prod_ball hμ hδ hz₀ z₀ hR_pos
  have happ_meas : Measurable
      (fun q : (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        q.1 q.2) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (n + 1))) (F := ℝ)
      ).continuous.measurable
  have hmeas_F : Measurable F :=
    happ_meas.comp ((hf'_cont.measurable.comp measurable_fst).prodMk
      ((measurable_rieszLayerKernel.comp (measurable_fst.sub measurable_snd)).sub
        (measurable_rieszLayerKernel.comp (measurable_const.sub measurable_snd))))
  have hF_int : Integrable F ((volume.restrict (Metric.ball z₀ R)).prod μ) := by
    refine (hK_joint.norm.const_mul Mφ).mono' hmeas_F.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    calc ‖F p‖ ≤ ‖fderiv ℝ φ p.1‖ *
            ‖rieszLayerKernel n (p.1 - p.2) - rieszLayerKernel n (z₀ - p.2)‖ :=
          (fderiv ℝ φ p.1).le_opNorm _
      _ ≤ Mφ * ‖rieszLayerKernel n (p.1 - p.2) - rieszLayerKernel n (z₀ - p.2)‖ :=
          mul_le_mul_of_nonneg_right (hMφ p.1) (norm_nonneg _)
  have hout_zero : ∀ x ∉ Metric.ball z₀ R, fderiv ℝ φ x (rieszDiff n μ x z₀) = 0 := fun x hx ↦ by
    have hx_not : x ∉ tsupport φ := fun h ↦ hx (hsupp h)
    rw [fderiv_of_notMem_tsupport ℝ hx_not, zero_apply]
  have hstep1 :
      ∫ x, fderiv ℝ φ x (rieszDiff n μ x z₀) ∂volume =
        ∫ x in Metric.ball z₀ R, fderiv ℝ φ x (rieszDiff n μ x z₀) ∂volume :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hout_zero).symm
  have hstep2 :
      ∫ x in Metric.ball z₀ R, fderiv ℝ φ x (rieszDiff n μ x z₀) ∂volume =
        ∫ x in Metric.ball z₀ R, (∫ y, F (x, y) ∂μ) ∂volume := by
    refine setIntegral_congr_ae measurableSet_ball ?_
    filter_upwards [ae_imp_of_ae_restrict hK_joint.prod_right_ae] with x hx hxB
    rw [rieszDiff_def]
    exact ((fderiv ℝ φ x).integral_comp_comm (hx hxB)).symm
  have hstep3 :
      ∫ x in Metric.ball z₀ R, (∫ y, F (x, y) ∂μ) ∂volume =
        ∫ y, (∫ x in Metric.ball z₀ R, F (x, y) ∂volume) ∂μ :=
    integral_integral_swap hF_int
  have hslice : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
      ∫ x in Metric.ball z₀ R, F (x, y) ∂volume = -divConst n * φ y := fun y ↦ by
    have hcompl : ∀ x ∉ Metric.ball z₀ R, F (x, y) = 0 := fun x hx ↦ by
      have hx_not : x ∉ tsupport φ := fun h ↦ hx (hsupp h)
      simp [F, fderiv_of_notMem_tsupport ℝ hx_not]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
    have hsub : ∀ x, F (x, y) =
        fderiv ℝ φ x (rieszLayerKernel n (x - y)) - fderiv ℝ φ x (rieszLayerKernel n (z₀ - y)) :=
      fun x ↦ map_sub (fderiv ℝ φ x) _ _
    simp_rw [hsub]
    have hint2 : Integrable (fun x ↦ fderiv ℝ φ x (rieszLayerKernel n (z₀ - y))) volume :=
      TauCeti.integrable_fderiv_apply_of_hasCompactSupport hφ hφc _
    have hint1 : Integrable (fun x ↦ fderiv ℝ φ x (rieszLayerKernel n (x - y))) volume := by
      have hmeas1 : Measurable (fun x ↦ fderiv ℝ φ x (rieszLayerKernel n (x - y))) :=
        happ_meas.comp (hf'_cont.measurable.prodMk
          (measurable_rieszLayerKernel.comp (measurable_id.sub measurable_const)))
      refine ⟨hmeas1.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have h0_out : ∀ x ∈ (Metric.ball z₀ R)ᶜ,
          ‖fderiv ℝ φ x (rieszLayerKernel n (x - y))‖ₑ = 0 := fun x hx ↦ by
        have hx_not : x ∉ tsupport φ := fun h ↦ hx (hsupp h)
        simp [fderiv_of_notMem_tsupport ℝ hx_not]
      have hsplit :
          ∫⁻ x, ‖fderiv ℝ φ x (rieszLayerKernel n (x - y))‖ₑ ∂volume =
            ∫⁻ x in Metric.ball z₀ R, ‖fderiv ℝ φ x (rieszLayerKernel n (x - y))‖ₑ ∂volume := by
        rw [← lintegral_add_compl _ measurableSet_ball,
          setLIntegral_congr_fun measurableSet_ball.compl h0_out, lintegral_zero, add_zero]
      rw [hsplit]
      set R_y : ℝ := R + ‖z₀ - y‖ + 1
      have hsub_y : Metric.ball z₀ R ⊆ Metric.ball y R_y := fun x hx ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
        have htri : ‖x - y‖ ≤ ‖x - z₀‖ + ‖z₀ - y‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (x - z₀) (z₀ - y)
        linarith
      have hpt : ∀ x ∈ Metric.ball z₀ R,
          ‖fderiv ℝ φ x (rieszLayerKernel n (x - y))‖ₑ ≤
            ENNReal.ofReal Mφ * ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ))) := fun x _ ↦ by
        rw [← ofReal_norm, ← ENNReal.ofReal_mul hMφ_pos.le]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖fderiv ℝ φ x (rieszLayerKernel n (x - y))‖
            ≤ ‖fderiv ℝ φ x‖ * ‖rieszLayerKernel n (x - y)‖ := (fderiv ℝ φ x).le_opNorm _
          _ ≤ Mφ * ‖x - y‖ ^ (-(n : ℝ)) :=
              mul_le_mul (hMφ x) (norm_rieszLayerKernel_le _) (norm_nonneg _) hMφ_pos.le
      calc ∫⁻ x in Metric.ball z₀ R, ‖fderiv ℝ φ x (rieszLayerKernel n (x - y))‖ₑ ∂volume
          ≤ ∫⁻ x in Metric.ball z₀ R,
              ENNReal.ofReal Mφ * ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ))) ∂volume :=
            setLIntegral_mono' measurableSet_ball hpt
        _ = ENNReal.ofReal Mφ *
              ∫⁻ x in Metric.ball z₀ R, ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ))) ∂volume :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal Mφ *
              ∫⁻ x in Metric.ball y R_y, ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ))) ∂volume :=
            mul_le_mul_right (lintegral_mono_set hsub_y) _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            ((setLIntegral_volume_rpow_neg_dim_le y (by positivity)).trans_lt ENNReal.ofReal_lt_top)
    rw [integral_sub hint1 hint2, integral_fderiv_rieszLayerKernel_eq y hφ hφc,
      TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hφ hφc, sub_zero]
  rw [hstep1, hstep2, hstep3]
  simp_rw [hslice]
  rw [integral_const_mul]

end DistributionalDivergence

end MeasureTheory
