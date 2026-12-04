module

public import PaperLib.Analysis.CoronaCauchyBeltrami.TwbAnnulus

import PaperLib.Analysis.CoronaCauchyBeltrami.TwbSobolev
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Analysis.Complex.ContinuousLog.Basic
import TauCeti.Analysis.Complex.Wirtinger.Weyl

/-!
# Blow-Up Compactness, Conformal Linearity, and Circle Coherence

For a compactly supported `k`-Beltrami solution `ρ : ℂ ≃ₜ ℂ` conformal at `∞` whose dilatation `μ`
satisfies uniform TWB real-axis integrability, this module proves:
1. Uniform radial bounds and Courant–Lebesgue equicontinuity of the blow-up family
   `blowupMap ρ t r ζ = (ρ (t + r * ζ) - ρ t) / r` as `r → 0⁺`.
2. Sequential compactness (`exists_blowup_subseq`) via Arzelà–Ascoli and a diagonal argument.
3. Every blow-up limit `g` along `r n → 0⁺` satisfies `∂̄ g = 0` weakly (by rescaling test
   functions and Cauchy–Schwarz against the vanishing TWB ball integral), hence is entire by
   Weyl's lemma and complex linear `g ζ = a * ζ` with `c₁ ≤ ‖a‖ ≤ c₂` by Cauchy's estimate.
4. Uniform circle coherence (`tendsto_log_circle_coherence`) and asymptotic circularity
   (`tendsto_log_circleMax_div_circleMin_zero`) as `u → -∞`.
-/

@[expose] public section

namespace Complex

open PaperLib.Complex

open Set Metric Filter MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Real Topology Distributions

section BlowupFamily

/-- The rescaled blow-up map `ζ ↦ (ρ (t + r * ζ) - ρ t) / r` at `t ∈ ℝ` and scale `r > 0`. -/
noncomputable def blowupMap (ρ : ℂ ≃ₜ ℂ) (t r : ℝ) (ζ : ℂ) : ℂ :=
  (ρ ((t : ℂ) + (r : ℂ) * ζ) - ρ (t : ℂ)) / (r : ℂ)

lemma blowupMap_zero (ρ : ℂ ≃ₜ ℂ) (t r : ℝ) : blowupMap ρ t r 0 = 0 := by
  simp [blowupMap]

lemma continuous_blowupMap (ρ : ℂ ≃ₜ ℂ) (t r : ℝ) : Continuous (blowupMap ρ t r) :=
  ((ρ.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).sub
    continuous_const).div_const _

lemma blowupMap_radial_bounds {ρ : ℂ ≃ₜ ℂ} {t c₁ c₂ : ℝ}
    (hrad : ∀ z : ℂ, c₁ * ‖z - (t : ℂ)‖ ≤ ‖ρ z - ρ (t : ℂ)‖ ∧
      ‖ρ z - ρ (t : ℂ)‖ ≤ c₂ * ‖z - (t : ℂ)‖)
    {r : ℝ} (hr : 0 < r) (ζ : ℂ) :
    c₁ * ‖ζ‖ ≤ ‖blowupMap ρ t r ζ‖ ∧ ‖blowupMap ρ t r ζ‖ ≤ c₂ * ‖ζ‖ := by
  have h := hrad ((t : ℂ) + (r : ℂ) * ζ)
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at h
  simp only [blowupMap, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
  constructor
  · rw [le_div_iff₀ hr]; linarith [h.1]
  · rw [div_le_iff₀ hr]; linarith [h.2]

/-- Scale-invariant Courant–Lebesgue modulus of continuity for `blowupMap ρ t r` on
`closedBall 0 R₀`. -/
lemma blowupMap_oscillation_bound {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) {t c₂ : ℝ} (hc₂ : 0 < c₂)
    (hrad_up : ∀ z : ℂ, ‖ρ z - ρ (t : ℂ)‖ ≤ c₂ * ‖z - (t : ℂ)‖)
    {r R₀ δ : ℝ} (hr : 0 < r) (hR₀ : 0 < R₀) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {ζ₁ ζ₂ : ℂ} (hζ₁ : ζ₁ ∈ Metric.closedBall (0 : ℂ) R₀) (hdist : ‖ζ₁ - ζ₂‖ ≤ δ) :
    ‖blowupMap ρ t r ζ₁ - blowupMap ρ t r ζ₂‖ ^ 2 ≤
      (2 * π ^ 2 * maximalDilatation k * c₂ ^ 2 * (R₀ + 1) ^ 2) / Real.log δ⁻¹ := by
  set z₀ : ℂ := (t : ℂ) + (r : ℂ) * ζ₁
  set w₂ : ℂ := (t : ℂ) + (r : ℂ) * ζ₂
  have hζ₁_n : ‖ζ₁‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hζ₁
  have hz₀_mem : z₀ ∈ Metric.closedBall z₀ (r * δ) := Metric.mem_closedBall_self (by positivity)
  have hw₂_mem : w₂ ∈ Metric.closedBall z₀ (r * δ) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have heq : w₂ - z₀ = (r : ℂ) * (ζ₂ - ζ₁) := by simp only [w₂, z₀]; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_sub_rev]
    nlinarith
  have hcl := courantLebesgue_oscillation hρ.2.1 z₀ (by positivity : 0 < r * δ)
    (by nlinarith : r * δ < r) hz₀_mem hw₂_mem
  have himg_sub : ρ '' Metric.closedBall z₀ r ⊆
      Metric.closedBall (ρ (t : ℂ)) (c₂ * r * (R₀ + 1)) := by
    rintro _ ⟨w, hw, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
    have hwn : ‖w - (t : ℂ)‖ ≤ r * (R₀ + 1) := by
      have heq : w - (t : ℂ) = (w - z₀) + (r : ℂ) * ζ₁ := by simp only [z₀]; ring
      calc ‖w - (t : ℂ)‖ = ‖(w - z₀) + (r : ℂ) * ζ₁‖ := by rw [heq]
        _ ≤ ‖w - z₀‖ + ‖(r : ℂ) * ζ₁‖ := norm_add_le _ _
        _ = ‖w - z₀‖ + r * ‖ζ₁‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
        _ ≤ r + r * R₀ := by nlinarith
        _ = r * (R₀ + 1) := by ring
    exact (hrad_up w).trans (by nlinarith)
  have hvol_le : volume.real (ρ '' Metric.closedBall z₀ r) ≤
      π * (c₂ * r * (R₀ + 1)) ^ 2 := by
    have hrad_nn : 0 ≤ c₂ * r * (R₀ + 1) := by positivity
    have hfin : volume (Metric.closedBall (ρ (t : ℂ)) (c₂ * r * (R₀ + 1))) ≠ ⊤ := by
      rw [Complex.volume_closedBall]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
    have hmono := measureReal_mono himg_sub hfin
    rw [Measure.real] at hmono
    simp only [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hrad_nn, ENNReal.coe_toReal, NNReal.coe_real_pi] at hmono
    rw [Measure.real]
    linarith
  have hdiv_eq : r / (r * δ) = δ⁻¹ := by field_simp [hr.ne', hδ0.ne']
  have hlog_pos : 0 < Real.log δ⁻¹ := Real.log_pos ((one_lt_inv₀ hδ0).mpr hδ1)
  have hK_nn : 0 ≤ maximalDilatation k := zero_le_one.trans hρ.2.1.one_le
  have hsub_eq : blowupMap ρ t r ζ₁ - blowupMap ρ t r ζ₂ = (ρ z₀ - ρ w₂) / (r : ℂ) := by
    simp only [blowupMap, z₀, w₂]; ring
  rw [hsub_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_pow]
  rw [hdiv_eq] at hcl
  have hnum : ‖ρ z₀ - ρ w₂‖ ^ 2 ≤
      (2 * π * maximalDilatation k * (π * (c₂ * r * (R₀ + 1)) ^ 2)) / Real.log δ⁻¹ :=
    hcl.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hvol_le (by positivity)) hlog_pos.le)
  rw [div_le_iff₀ (sq_pos_of_pos hr)]
  calc ‖ρ z₀ - ρ w₂‖ ^ 2
      ≤ (2 * π * maximalDilatation k * (π * (c₂ * r * (R₀ + 1)) ^ 2)) / Real.log δ⁻¹ := hnum
    _ = (2 * π ^ 2 * maximalDilatation k * c₂ ^ 2 * (R₀ + 1) ^ 2) / Real.log δ⁻¹ * r ^ 2 := by
        ring

private lemma exists_blowup_subseq_on_closedBall {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) {t c₂ : ℝ} (hc₂ : 0 < c₂)
    (hrad_up : ∀ z : ℂ, ‖ρ z - ρ (t : ℂ)‖ ≤ c₂ * ‖z - (t : ℂ)‖)
    (R₀ : ℝ) (hR₀ : 0 < R₀) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧ ContinuousOn g (Metric.closedBall 0 R₀) ∧
      TendstoUniformlyOn (fun n ↦ blowupMap ρ t (r (φ n))) g atTop (Metric.closedBall 0 R₀) := by
  let B := Metric.closedBall (0 : ℂ) R₀
  have hbound_x : ∀ (n : ℕ) (x : B), ‖blowupMap ρ t (r n) x.1‖ ≤ c₂ * R₀ := fun n x ↦ by
    have hx : ‖x.1‖ ≤ R₀ := by
      have hmem : x.1 ∈ Metric.closedBall (0 : ℂ) R₀ := x.2
      rwa [Metric.mem_closedBall, dist_zero_right] at hmem
    have h := hrad_up ((t : ℂ) + (r n : ℂ) * x.1)
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr n).le] at h
    simp only [blowupMap, norm_div, Complex.norm_real, Real.norm_of_nonneg (hr n).le]
    rw [div_le_iff₀ (hr n)]
    calc ‖ρ ((t : ℂ) + (r n : ℂ) * x.1) - ρ (t : ℂ)‖
        ≤ c₂ * (r n * ‖x.1‖) := h
      _ ≤ c₂ * (r n * R₀) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (hr n).le) hc₂.le
      _ = c₂ * R₀ * r n := by ring
  let F : ℕ → BoundedContinuousFunction B ℂ := fun n ↦
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : B ↦ blowupMap ρ t (r n) x.1)
      ((continuous_blowupMap ρ t (r n)).comp continuous_subtype_val)
      (c₂ * R₀) (hbound_x n)
  let A : Set (BoundedContinuousFunction B ℂ) := Set.range F
  let s : Set ℂ := Metric.closedBall (0 : ℂ) (c₂ * R₀)
  have hin_s : ∀ (f : BoundedContinuousFunction B ℂ) (x : B), f ∈ A → f x ∈ s := by
    rintro _ x ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hbound_x n x
  have hequi : Equicontinuous (fun (f : A) (x : B) ↦ (f.1 : B → ℂ) x) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    set C : ℝ := 2 * π ^ 2 * maximalDilatation k * c₂ ^ 2 * (R₀ + 1) ^ 2 + 1
    have hC_pos : 0 < C := by
      have hK_nn : 0 ≤ maximalDilatation k := zero_le_one.trans hρ.2.1.one_le
      positivity
    set δ : ℝ := min (1 / 2) (Real.exp (-(C / ε ^ 2)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.exp_pos _)
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨δ, hδ_pos, fun x hx f ↦ ?_⟩
    rcases f.2 with ⟨n, hn⟩
    rw [← hn]
    change dist (blowupMap ρ t (r n) x₀.1) (blowupMap ρ t (r n) x.1) < ε
    rw [dist_eq_norm]
    have hdist : ‖x₀.1 - x.1‖ ≤ δ := by
      rw [norm_sub_rev, ← dist_eq_norm]
      exact hx.le
    have hosc := blowupMap_oscillation_bound hρ hc₂ hrad_up (hr n) hR₀ hδ_pos hδ_lt1 x₀.2 hdist
    have hlog_ge : C / ε ^ 2 ≤ Real.log δ⁻¹ := by
      have hle : δ ≤ Real.exp (-(C / ε ^ 2)) := min_le_right _ _
      have hinv : Real.exp (C / ε ^ 2) ≤ δ⁻¹ := by
        rw [Real.exp_neg] at hle
        exact (le_inv_comm₀ (Real.exp_pos _) hδ_pos).mpr hle
      have := Real.log_le_log (Real.exp_pos _) hinv
      rwa [Real.log_exp] at this
    have hlog_pos : 0 < Real.log δ⁻¹ := lt_of_lt_of_le (by positivity) hlog_ge
    have hsq_lt : ‖blowupMap ρ t (r n) x₀.1 - blowupMap ρ t (r n) x.1‖ ^ 2 < ε ^ 2 := by
      calc ‖blowupMap ρ t (r n) x₀.1 - blowupMap ρ t (r n) x.1‖ ^ 2
          ≤ (2 * π ^ 2 * maximalDilatation k * c₂ ^ 2 * (R₀ + 1) ^ 2) / Real.log δ⁻¹ := hosc
        _ < C / Real.log δ⁻¹ := div_lt_div_of_pos_right (by linarith) hlog_pos
        _ ≤ C / (C / ε ^ 2) := div_le_div_of_nonneg_left hC_pos.le (by positivity) hlog_ge
        _ = ε ^ 2 := by field_simp [hC_pos.ne', hε.ne']
    nlinarith [norm_nonneg (blowupMap ρ t (r n) x₀.1 - blowupMap ρ t (r n) x.1)]
  have hcomp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli s (isCompact_closedBall _ _) A hin_s hequi
  obtain ⟨g₀, _, φ, hφ_mono, hφ_tend⟩ :=
    hcomp.tendsto_subseq (fun n ↦ subset_closure (mem_range_self n))
  let g : ℂ → ℂ := Function.extend (Subtype.val : B → ℂ) (g₀ : B → ℂ) (fun _ ↦ 0)
  have hg_apply : ∀ (z : ℂ) (hz : z ∈ B), g z = g₀ ⟨z, hz⟩ := fun z hz ↦
    Subtype.val_injective.extend_apply (g₀ : B → ℂ) (fun _ ↦ 0) ⟨z, hz⟩
  have hg_cont : ContinuousOn g B := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : B.domRestrict g = (g₀ : B → ℂ) := by
      ext ⟨z, hz⟩
      exact hg_apply z hz
    rw [heq]
    exact g₀.continuous
  refine ⟨φ, g, hφ_mono, hg_cont, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hφ_tend ε hε
  filter_upwards [Filter.eventually_ge_atTop N] with n hn z hz
  have hdist_le := BoundedContinuousFunction.dist_coe_le_dist (f := F (φ n)) (g := g₀) ⟨z, hz⟩
  have hfg : dist (g z) (blowupMap ρ t (r (φ n)) z) = dist (F (φ n) ⟨z, hz⟩) (g₀ ⟨z, hz⟩) := by
    rw [hg_apply z hz, dist_comm]
    rfl
  rw [hfg]
  exact lt_of_le_of_lt hdist_le (hN n hn)

/-- **Blow-up sequential compactness**: for every `t ∈ ℝ` and every sequence of scales `r n > 0`,
there exist a strictly increasing subsequence `ψ` and a continuous map `g : ℂ → ℂ` such that
`blowupMap ρ t (r (ψ n)) → g` uniformly on every closed ball `closedBall 0 R`. -/
theorem exists_blowup_subseq {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hTWB : SatisfiesUniformTWB μ)
    (t : ℝ) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) :
    ∃ (ψ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono ψ ∧ Continuous g ∧
      ∀ R : ℝ, TendstoUniformlyOn (fun n ↦ blowupMap ρ t (r (ψ n))) g atTop
        (Metric.closedBall 0 R) := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hrad⟩ := exists_uniform_radial_biLipschitz hρ hTWB
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  have hrad_up : ∀ z : ℂ, ‖ρ z - ρ (t : ℂ)‖ ≤ c₂ * ‖z - (t : ℂ)‖ := fun z ↦ (hrad t z).2
  let step : ∀ (m : ℕ) (idx : ℕ → ℕ),
      { p : (ℕ → ℕ) × (ℂ → ℂ) // StrictMono p.1 ∧
        ContinuousOn p.2 (Metric.closedBall 0 ((m : ℝ) + 1)) ∧
        TendstoUniformlyOn (fun n ↦ blowupMap ρ t (r (idx (p.1 n)))) p.2 atTop
          (Metric.closedBall 0 ((m : ℝ) + 1)) } := fun m idx ↦
    let h := exists_blowup_subseq_on_closedBall hρ hc₂ hrad_up ((m : ℝ) + 1) (by positivity)
      (fun n ↦ r (idx n)) (fun n ↦ hr (idx n))
    ⟨(Classical.choose h, Classical.choose (Classical.choose_spec h)),
      Classical.choose_spec (Classical.choose_spec h)⟩
  let recData : ℕ → (ℕ → ℕ) × (ℂ → ℂ) :=
    Nat.rec (id, fun _ ↦ 0) fun m prev ↦
      let st := step m prev.1
      (prev.1 ∘ st.1.1, st.1.2)
  have hstep_mono : ∀ m, StrictMono (step m (recData m).1).1.1 :=
    fun m ↦ (step m (recData m).1).2.1
  have hidx_mono : ∀ m, StrictMono (recData m).1 := by
    intro m
    induction m with
    | zero => exact strictMono_id
    | succ m ih => exact ih.comp (hstep_mono m)
  have hidx_succ_eq : ∀ m, (recData (m + 1)).1 = (recData m).1 ∘ (step m (recData m).1).1.1 :=
    fun _ ↦ rfl
  have hidx_tail : ∀ m d, ∃ τ : ℕ → ℕ, StrictMono τ ∧ (recData (m + d)).1 = (recData m).1 ∘ τ := by
    intro m d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨τ, hτ_mono, hτ_eq⟩ := ih
      refine ⟨τ ∘ (step (m + d) (recData (m + d)).1).1.1,
        hτ_mono.comp (hstep_mono (m + d)), ?_⟩
      change (recData (m + d + 1)).1 = (recData m).1 ∘ (τ ∘ (step (m + d) (recData (m + d)).1).1.1)
      rw [hidx_succ_eq (m + d), hτ_eq, Function.comp_assoc]
  let ψ : ℕ → ℕ := fun n ↦ (recData (n + 1)).1 n
  have hψ_mono : StrictMono ψ := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    change (recData (n + 1)).1 n < (recData (n + 2)).1 (n + 1)
    rw [hidx_succ_eq (n + 1)]
    have hle : n + 1 ≤ (step (n + 1) (recData (n + 1)).1).1.1 (n + 1) :=
      (hstep_mono (n + 1)).id_le (n + 1)
    exact (hidx_mono (n + 1)) (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hle)
  have hconv_m : ∀ m, TendstoUniformlyOn (fun n ↦ blowupMap ρ t (r (ψ n)))
      (recData (m + 1)).2 atTop (Metric.closedBall 0 ((m : ℝ) + 1)) := by
    intro m
    have hunif := (step m (recData m).1).2.2.2
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := (hunif ε hε).exists_forall_of_atTop
    filter_upwards [Filter.eventually_ge_atTop (max m N)] with n hn z hz
    have hmn : m ≤ n := le_trans (le_max_left _ _) hn
    have hNn : N ≤ n := le_trans (le_max_right _ _) hn
    obtain ⟨τ, hτ_mono, hτ_eq⟩ := hidx_tail (m + 1) (n - m)
    have hm_eq : m + 1 + (n - m) = n + 1 := by omega
    have hψn : ψ n = (recData (m + 1)).1 (τ n) := by
      change (recData (n + 1)).1 n = (recData (m + 1)).1 (τ n)
      rw [← hm_eq, hτ_eq]
      rfl
    rw [hψn]
    have hN_le_τ : N ≤ τ n := le_trans hNn (hτ_mono.id_le n)
    exact hN (τ n) hN_le_τ z hz
  have hcompat : ∀ (m₁ m₂ : ℕ) (z : ℂ), z ∈ Metric.closedBall 0 ((m₁ : ℝ) + 1) →
      z ∈ Metric.closedBall 0 ((m₂ : ℝ) + 1) → (recData (m₁ + 1)).2 z = (recData (m₂ + 1)).2 z := by
    intro m₁ m₂ z hz₁ hz₂
    have h1 := (hconv_m m₁).tendsto_at hz₁
    have h2 := (hconv_m m₂).tendsto_at hz₂
    exact tendsto_nhds_unique h1 h2
  let g : ℂ → ℂ := fun z ↦ (recData (Nat.floor ‖z‖ + 1)).2 z
  have hg_eq : ∀ (m : ℕ), ∀ z ∈ Metric.closedBall (0 : ℂ) ((m : ℝ) + 1),
      g z = (recData (m + 1)).2 z := by
    intro m z hz
    refine hcompat (Nat.floor ‖z‖) m z ?_ hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Nat.lt_floor_add_one ‖z‖).le
  have hg_unif : ∀ (m : ℕ), TendstoUniformlyOn (fun n ↦ blowupMap ρ t (r (ψ n))) g atTop
      (Metric.closedBall 0 ((m : ℝ) + 1)) := fun m ↦ by
    refine (hconv_m m).congr_right fun z hz ↦ (hg_eq m z hz).symm
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro z
    set m : ℕ := Nat.floor ‖z‖ + 1
    have hball_sub : Metric.ball (0 : ℂ) ((m : ℝ) + 1) ⊆ Metric.closedBall (0 : ℂ) ((m : ℝ) + 1) :=
      Metric.ball_subset_closedBall
    have hz_mem : z ∈ Metric.ball (0 : ℂ) ((m : ℝ) + 1) := by
      rw [Metric.mem_ball, dist_zero_right]
      have hlt : ‖z‖ < (Nat.floor ‖z‖ : ℝ) + 1 := Nat.lt_floor_add_one ‖z‖
      push_cast [m]
      linarith
    have hcont_on : ContinuousOn g (Metric.closedBall (0 : ℂ) ((m : ℝ) + 1)) :=
      ((step m (recData m).1).2.2.1).congr fun w hw ↦ hg_eq m w hw
    exact (hcont_on.mono hball_sub).continuousAt (Metric.isOpen_ball.mem_nhds hz_mem)
  refine ⟨ψ, g, hψ_mono, hg_cont, fun R ↦ ?_⟩
  set m : ℕ := Nat.ceil (max R 0)
  have hsub : Metric.closedBall (0 : ℂ) R ⊆ Metric.closedBall (0 : ℂ) ((m : ℝ) + 1) :=
    Metric.closedBall_subset_closedBall (by linarith [le_max_left R 0, Nat.le_ceil (max R 0)])
  exact (hg_unif m).mono hsub

end BlowupFamily

section BlowupHolomorphicity

private lemma tendsto_lintegral_twb_closedBall_zero {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hTWB : SatisfiesUniformTWB μ) (t : ℝ)
    (R : ℝ) {r : ℕ → ℝ} (hr0 : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫⁻ z in Metric.closedBall (t : ℂ) (r n * R),
      ENNReal.ofReal (‖μ z‖ / ‖z - (t : ℂ)‖ ^ 2) ∂volume) atTop (𝓝 0) := by
  obtain ⟨_, _, htwb⟩ := hTWB
  have hint : Integrable (fun z : ℂ ↦ ‖μ z‖ / ‖z - (t : ℂ)‖ ^ 2) volume := by
    simpa [sub_add_cancel] using (htwb t).1.comp_sub_right (t : ℂ)
  let μ₀ : ℂ → ℂ := hρ.1.2.1.mk μ
  have hμ₀_meas : Measurable μ₀ := hρ.1.2.1.measurable_mk
  have hμ_ae : μ =ᵐ[volume] μ₀ := hρ.1.2.1.ae_eq_mk
  let h : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖μ₀ z‖ / ‖z - (t : ℂ)‖ ^ 2)
  have hh_meas : Measurable h :=
    (hμ₀_meas.norm.div ((continuous_norm.comp
      (continuous_id.sub continuous_const)).measurable.pow_const 2)).ennreal_ofReal
  let F : ℕ → ℂ → ℝ≥0∞ := fun n ↦
    Set.indicator (Metric.closedBall (t : ℂ) (r n * R)) h
  have hF_meas : ∀ n, Measurable (F n) := fun n ↦
    hh_meas.indicator Metric.isClosed_closedBall.measurableSet
  have hF_le : ∀ n, ∀ᵐ z ∂volume, F n z ≤ h z := fun n ↦
    Eventually.of_forall fun z ↦ Set.indicator_le_self _ _ z
  have hbound_fin : ∫⁻ z, h z ∂volume ≠ ⊤ := by
    have hae : h =ᵐ[volume] fun z ↦ ENNReal.ofReal (‖μ z‖ / ‖z - (t : ℂ)‖ ^ 2) := by
      filter_upwards [hμ_ae] with z hz
      simp [h, hz]
    rw [lintegral_congr_ae hae]
    have heq : (fun z : ℂ ↦ ENNReal.ofReal (‖μ z‖ / ‖z - (t : ℂ)‖ ^ 2)) =
        fun z ↦ ‖‖μ z‖ / ‖z - (t : ℂ)‖ ^ 2‖ₑ := by
      ext z
      rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    rw [heq]
    exact hint.hasFiniteIntegral.ne
  have hF_lim : ∀ᵐ z ∂volume, Tendsto (fun n ↦ F n z) atTop (𝓝 0) := by
    have hae_ne : ∀ᵐ z : ℂ ∂volume, z ≠ (t : ℂ) := by
      rw [ae_iff]
      have hset : {z : ℂ | ¬z ≠ (t : ℂ)} = {(t : ℂ)} := by ext z; simp
      rw [hset]
      exact measure_singleton (t : ℂ)
    filter_upwards [hae_ne] with z hz
    have hzn : 0 < ‖z - (t : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    have hmul0 : Tendsto (fun n ↦ r n * R) atTop (𝓝 0) := by
      simpa using hr0.mul_const R
    have hev : ∀ᶠ n in atTop, F n z = 0 := by
      filter_upwards [hmul0.eventually (gt_mem_nhds hzn)] with n hn
      apply Set.indicator_of_notMem
      rw [Metric.mem_closedBall, dist_eq_norm, not_le]
      exact hn
    exact tendsto_const_nhds.congr' (hev.mono fun _ h0 ↦ h0.symm)
  have htend := MeasureTheory.tendsto_lintegral_of_dominated_convergence (bound := h) hF_meas hF_le
    hbound_fin hF_lim
  simp only [lintegral_zero] at htend
  refine htend.congr fun n ↦ ?_
  have hae : (fun z : ℂ ↦ ENNReal.ofReal (‖μ z‖ / ‖z - (t : ℂ)‖ ^ 2)) =ᵐ[
      volume.restrict (Metric.closedBall (t : ℂ) (r n * R))] h := by
    filter_upwards [ae_restrict_of_ae hμ_ae] with z hz
    simp [h, hz]
  rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet, lintegral_congr_ae hae.symm]

private lemma rescaled_testFunction_lineDeriv (φ : 𝓓((⊤ : Opens ℂ), ℝ)) (t r : ℝ) (z v : ℂ) :
    lineDeriv ℝ (fun w : ℂ ↦ (φ : ℂ → ℝ) (r⁻¹ • (w - (t : ℂ)))) z v =
      r⁻¹ * lineDeriv ℝ (φ : ℂ → ℝ) (r⁻¹ • (z - (t : ℂ))) v := by
  let A : ℂ → ℂ := fun w ↦ r⁻¹ • (w - (t : ℂ))
  have hA_d : HasFDerivAt A (r⁻¹ • ContinuousLinearMap.id ℝ ℂ) z :=
    ((hasFDerivAt_id z).sub_const (t : ℂ)).const_smul r⁻¹
  have hφ_d : DifferentiableAt ℝ (φ : ℂ → ℝ) (A z) :=
    (φ.contDiff.differentiable (by simp)).differentiableAt
  have hcomp_d : HasFDerivAt (fun w : ℂ ↦ (φ : ℂ → ℝ) (A w))
      ((fderiv ℝ (φ : ℂ → ℝ) (A z)).comp (r⁻¹ • ContinuousLinearMap.id ℝ ℂ)) z :=
    hφ_d.hasFDerivAt.comp z hA_d
  rw [hcomp_d.differentiableAt.lineDeriv_eq_fderiv, hcomp_d.fderiv,
    hφ_d.lineDeriv_eq_fderiv]
  simp [smul_eq_mul]

private lemma blowup_hasWeakConjWirtingerDerivOn_zero {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hTWB : SatisfiesUniformTWB μ) (t : ℝ)
    {c₂ : ℝ} (hc₂ : 0 < c₂) (hrad_up : ∀ z : ℂ, ‖ρ z - ρ (t : ℂ)‖ ≤ c₂ * ‖z - (t : ℂ)‖)
    {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0))
    {g : ℂ → ℂ} (hg : Continuous g)
    (hunif : ∀ R : ℝ, TendstoUniformlyOn (fun n ↦ blowupMap ρ t (r n)) g atTop
      (Metric.closedBall 0 R)) :
    TauCeti.HasWeakConjWirtingerDerivOn volume (⊤ : Opens ℂ) g 0 := by
  have hk : IsBeltramiCoeff k := hρ.1.1
  have hk0 : 0 ≤ k := hk.nonneg
  have h1k2 : 0 < 1 - k ^ 2 := by nlinarith [hk.nonneg, hk.lt_one]
  rw [TauCeti.hasWeakConjWirtingerDerivOn_iff]
  refine ⟨inferInstance, hg.locallyIntegrable.locallyIntegrableOn _,
    locallyIntegrableOn_zero, fun φ ↦ ?_⟩
  simp only [Pi.zero_apply, smul_zero, integral_zero]
  obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : ℂ)
  set R : ℝ := max 1 R₀
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htsupp_sub : tsupport (φ : ℂ → ℝ) ⊆ Metric.closedBall (0 : ℂ) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_right _ _))
  have hld_supp : ∀ v : ℂ, ∀ ζ : ℂ, ζ ∉ Metric.closedBall (0 : ℂ) R →
      lineDeriv ℝ (φ : ℂ → ℝ) ζ v = 0 := by
    intro v ζ hζ
    have hnot : ζ ∉ tsupport (φ : ℂ → ℝ) := fun h ↦ hζ (htsupp_sub h)
    have hzero : (φ : ℂ → ℝ) =ᶠ[𝓝 ζ] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hfd : fderiv ℝ (φ : ℂ → ℝ) ζ = 0 := by
      rw [hzero.fderiv_eq]
      exact fderiv_const_apply (0 : ℝ)
    rw [(φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv, hfd]
    simp
  have h1_weak := hρ.2.1.hasWeakConjWirtingerDerivOn
  have h2_weak := (differentiableOn_const (ρ (t : ℂ)) (s := ((⊤ : Opens ℂ) : Set ℂ)))
    |>.hasWeakConjWirtingerDerivOn_zero (μ := volume) (Ω := (⊤ : Opens ℂ))
  have hweak_sub := h1_weak.sub h2_weak
  simp only [sub_zero] at hweak_sub
  let L : ℕ → ℂ := fun n ↦
    (∫ ζ, lineDeriv ℝ (φ : ℂ → ℝ) ζ 1 • blowupMap ρ t (r n) ζ ∂volume) +
      I • (∫ ζ, lineDeriv ℝ (φ : ℂ → ℝ) ζ I • blowupMap ρ t (r n) ζ ∂volume)
  have hL_lim : Tendsto L atTop
      (𝓝 ((∫ ζ, lineDeriv ℝ (φ : ℂ → ℝ) ζ 1 • g ζ ∂volume) +
        I • (∫ ζ, lineDeriv ℝ (φ : ℂ → ℝ) ζ I • g ζ ∂volume))) := by
    have hdir : ∀ v : ℂ, Tendsto (fun n ↦ ∫ ζ, lineDeriv ℝ (φ : ℂ → ℝ) ζ v •
        blowupMap ρ t (r n) ζ ∂volume) atTop
        (𝓝 (∫ ζ, lineDeriv ℝ (φ : ℂ → ℝ) ζ v • g ζ ∂volume)) := by
      intro v
      have hld_c : Continuous (fun ζ : ℂ ↦ lineDeriv ℝ (φ : ℂ → ℝ) ζ v) := by
        have heq : (fun ζ : ℂ ↦ lineDeriv ℝ (φ : ℂ → ℝ) ζ v) =
            fun ζ ↦ fderiv ℝ (φ : ℂ → ℝ) ζ v := by
          ext ζ
          exact (φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv
        rw [heq]
        exact ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
        hld_c.continuousOn
      set M' : ℝ := max 1 M
      have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hvol_nn : 0 ≤ volume.real (Metric.closedBall (0 : ℂ) R) := measureReal_nonneg
      rw [Metric.tendsto_atTop]
      intro ε hε
      set δ : ℝ := ε / (M' * (volume.real (Metric.closedBall (0 : ℂ) R) + 1))
      have hδ_pos : 0 < δ := by positivity
      obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp (hunif R) δ hδ_pos).exists_forall_of_atTop
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hint1 : Integrable (fun ζ : ℂ ↦ lineDeriv ℝ (φ : ℂ → ℝ) ζ v • blowupMap ρ t (r n) ζ)
          volume := by
        refine (hld_c.smul (continuous_blowupMap ρ t (r n))).integrable_of_hasCompactSupport ?_
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
          fun ζ hζ ↦ by_contra fun hnot ↦ hζ (by simp [hld_supp v ζ hnot])
      have hint2 : Integrable (fun ζ : ℂ ↦ lineDeriv ℝ (φ : ℂ → ℝ) ζ v • g ζ) volume := by
        refine (hld_c.smul hg).integrable_of_hasCompactSupport ?_
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
          fun ζ hζ ↦ by_contra fun hnot ↦ hζ (by simp [hld_supp v ζ hnot])
      rw [← integral_sub hint1 hint2]
      have hsub_eq : (∫ ζ, (lineDeriv ℝ (φ : ℂ → ℝ) ζ v • blowupMap ρ t (r n) ζ -
          lineDeriv ℝ (φ : ℂ → ℝ) ζ v • g ζ) ∂volume) =
          ∫ ζ in Metric.closedBall (0 : ℂ) R,
            lineDeriv ℝ (φ : ℂ → ℝ) ζ v • (blowupMap ρ t (r n) ζ - g ζ) ∂volume := by
        rw [← integral_indicator Metric.isClosed_closedBall.measurableSet]
        congr 1; ext ζ
        by_cases hζ : ζ ∈ Metric.closedBall (0 : ℂ) R
        · simp [hζ, smul_sub]
        · simp [hζ, hld_supp v ζ hζ]
      rw [hsub_eq]
      have hbound := norm_setIntegral_le_of_norm_le_const
        (hs := (isCompact_closedBall (0 : ℂ) R).measure_lt_top (μ := volume))
        (C := M' * δ) (f := fun ζ ↦ lineDeriv ℝ (φ : ℂ → ℝ) ζ v • (blowupMap ρ t (r n) ζ - g ζ))
        fun ζ hζ ↦ by
          rw [norm_smul]
          have h1 : ‖lineDeriv ℝ (φ : ℂ → ℝ) ζ v‖ ≤ M' := (hM ζ hζ).trans (le_max_right _ _)
          have h2 : ‖blowupMap ρ t (r n) ζ - g ζ‖ ≤ δ := by
            have hd := hN n hn ζ hζ
            rw [dist_eq_norm, norm_sub_rev] at hd
            exact hd.le
          exact mul_le_mul h1 h2 (norm_nonneg _) hM'_pos.le
      calc ‖∫ ζ in Metric.closedBall (0 : ℂ) R,
              lineDeriv ℝ (φ : ℂ → ℝ) ζ v • (blowupMap ρ t (r n) ζ - g ζ) ∂volume‖
          ≤ M' * δ * volume.real (Metric.closedBall (0 : ℂ) R) := hbound
        _ < M' * δ * (volume.real (Metric.closedBall (0 : ℂ) R) + 1) := by
            nlinarith [mul_pos hM'_pos hδ_pos]
        _ = ε := by simp only [δ]; field_simp [hM'_pos.ne',
            show volume.real (Metric.closedBall (0 : ℂ) R) + 1 ≠ 0 by linarith]
    exact (hdir 1).add ((hdir I).const_smul I)
  have hL_zero : Tendsto L atTop (𝓝 0) := by
    obtain ⟨Mφ, hMφ⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      φ.continuous.continuousOn
    set Mφ' : ℝ := max 0 Mφ
    have hMφ_all : ∀ ζ : ℂ, ‖(φ : ℂ → ℝ) ζ‖ ≤ Mφ' := fun ζ ↦ by
      by_cases hζ : ζ ∈ Metric.closedBall (0 : ℂ) R
      · exact (hMφ ζ hζ).trans (le_max_right _ _)
      · have hnot : ζ ∉ tsupport (φ : ℂ → ℝ) := fun h ↦ hζ (htsupp_sub h)
        rw [image_eq_zero_of_notMem_tsupport hnot, norm_zero]
        exact le_max_left _ _
    have hMφ'_nn : 0 ≤ Mφ' := le_max_left _ _
    have hnorm_L : ∀ n, ‖L n‖ ≤ 2 * Mφ' * R ^ 2 * c₂ * Real.sqrt (π * k / (1 - k ^ 2)) *
        Real.sqrt (∫⁻ z in Metric.closedBall (t : ℂ) (r n * R),
          ENNReal.ofReal (‖μ z‖ / ‖z - (t : ℂ)‖ ^ 2) ∂volume).toReal := by
      intro n
      set rn : ℝ := r n
      have hrn : 0 < rn := hr_pos n
      let B_n : Set ℂ := Metric.closedBall (t : ℂ) (rn * R)
      have hφn_supp : Function.support (fun z : ℂ ↦ (φ : ℂ → ℝ) (rn⁻¹ • (z - (t : ℂ)))) ⊆ B_n := by
        intro z hz
        rw [Function.mem_support] at hz
        have hmem : rn⁻¹ • (z - (t : ℂ)) ∈ Metric.closedBall (0 : ℂ) R :=
          htsupp_sub (subset_tsupport _ hz)
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
          at hmem
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact (inv_mul_le_iff₀ hrn).mp hmem
      let φ_n : 𝓓((⊤ : Opens ℂ), ℝ) :=
        ⟨fun z ↦ (φ : ℂ → ℝ) (rn⁻¹ • (z - (t : ℂ))),
          φ.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul rn⁻¹),
          HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hφn_supp,
          subset_univ _⟩
      have heq_w := hweak_sub.integral_lineDeriv_smul_add_I_smul_eq_neg_two_smul_integral_smul φ_n
      have hsub_dir : ∀ v : ℂ,
          (∫ z, lineDeriv ℝ (φ_n : ℂ → ℝ) z v • (ρ z - ρ (t : ℂ)) ∂volume) =
            (rn ^ 2 : ℝ) • ∫ ζ, lineDeriv ℝ (φ : ℂ → ℝ) ζ v • blowupMap ρ t rn ζ ∂volume := by
        intro v
        let f : ℂ → ℂ := fun z ↦ lineDeriv ℝ (φ_n : ℂ → ℝ) z v • (ρ z - ρ (t : ℂ))
        have h1 : ∫ z, f z ∂volume = ∫ w, f ((t : ℂ) + w) ∂volume :=
          (MeasureTheory.integral_add_left_eq_self f (t : ℂ)).symm
        have h2 := MeasureTheory.Measure.integral_comp_smul volume (fun w ↦ f ((t : ℂ) + w)) rn
        rw [Complex.finrank_real_complex, abs_inv, abs_of_nonneg (sq_nonneg rn)] at h2
        have h3 : ∫ z, f z ∂volume = (rn ^ 2 : ℝ) • ∫ ζ, f ((t : ℂ) + rn • ζ) ∂volume := by
          rw [h1, h2, smul_smul, mul_inv_cancel₀ (sq_pos_of_pos hrn).ne', one_smul]
        rw [h3]
        congr 1; congr 1; ext ζ
        have hld : lineDeriv ℝ (φ_n : ℂ → ℝ) ((t : ℂ) + rn • ζ) v =
            rn⁻¹ * lineDeriv ℝ (φ : ℂ → ℝ) ζ v := by
          have h := rescaled_testFunction_lineDeriv φ t rn ((t : ℂ) + rn • ζ) v
          rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hrn.ne', one_smul] at h
          exact h
        change lineDeriv ℝ (φ_n : ℂ → ℝ) ((t : ℂ) + rn • ζ) v •
            (ρ ((t : ℂ) + rn • ζ) - ρ (t : ℂ)) =
            lineDeriv ℝ (φ : ℂ → ℝ) ζ v • blowupMap ρ t rn ζ
        rw [hld]
        simp only [blowupMap, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv]
        field_simp [Complex.ofReal_ne_zero.mpr hrn.ne']
      simp only [Pi.sub_apply] at heq_w
      rw [hsub_dir 1, hsub_dir I, smul_comm I (rn ^ 2 : ℝ), ← smul_add] at heq_w
      have hLn_eq : L n = -(2 : ℂ) * ((rn ^ 2 : ℝ)⁻¹ : ℂ) *
          ∫ z, (φ_n : ℂ → ℝ) z • planarWirtingerDerivBar (ρ : ℂ → ℂ) z ∂volume := by
        have h1 : (rn ^ 2 : ℝ) • L n =
            -(2 : ℂ) • ∫ z, (φ_n : ℂ → ℝ) z • planarWirtingerDerivBar (ρ : ℂ → ℂ) z ∂volume :=
          heq_w
        have h2 := congr_arg (fun w : ℂ ↦ (rn ^ 2 : ℝ)⁻¹ • w) h1
        rw [smul_smul, inv_mul_cancel₀ (sq_pos_of_pos hrn).ne', one_smul] at h2
        rw [h2]
        simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_inv]
        ring
      have hL_le_lin : ‖L n‖ ≤ 2 * Mφ' * (rn ^ 2)⁻¹ *
          (∫⁻ z in B_n, ‖planarWirtingerDerivBar (ρ : ℂ → ℂ) z‖ₑ ∂volume).toReal := by
        have hnorm1 : ‖L n‖ = 2 * (rn ^ 2)⁻¹ *
            ‖∫ z, (φ_n : ℂ → ℝ) z • planarWirtingerDerivBar (ρ : ℂ → ℂ) z ∂volume‖ := by
          rw [hLn_eq, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_inv,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hnorm2 : ‖∫ z, (φ_n : ℂ → ℝ) z • planarWirtingerDerivBar (ρ : ℂ → ℂ) z ∂volume‖ ≤
            Mφ' * (∫⁻ z in B_n, ‖planarWirtingerDerivBar (ρ : ℂ → ℂ) z‖ₑ ∂volume).toReal := by
          have hint_eq : (∫ z, (φ_n : ℂ → ℝ) z • planarWirtingerDerivBar (ρ : ℂ → ℂ) z ∂volume) =
              ∫ z in B_n, (φ_n : ℂ → ℝ) z • planarWirtingerDerivBar (ρ : ℂ → ℂ) z ∂volume := by
            rw [← integral_indicator Metric.isClosed_closedBall.measurableSet]
            congr 1; ext z
            by_cases hz : z ∈ B_n
            · rw [Set.indicator_of_mem hz]
            · have h0 : (φ_n : ℂ → ℝ) z = 0 := by_contra fun hne ↦ hz (hφn_supp hne)
              rw [Set.indicator_of_notMem hz, h0, zero_smul]
          rw [hint_eq]
          have hbar_int : IntegrableOn (planarWirtingerDerivBar (ρ : ℂ → ℂ)) B_n volume :=
            (locallyIntegrableOn_univ.mp hweak_sub.locallyIntegrableOn_deriv).integrableOn_isCompact
              (isCompact_closedBall _ _)
          have hle1 : ‖∫ z in B_n,
                (φ_n : ℂ → ℝ) z • planarWirtingerDerivBar (ρ : ℂ → ℂ) z ∂volume‖ ≤
              ∫ z in B_n, Mφ' * ‖planarWirtingerDerivBar (ρ : ℂ → ℂ) z‖ ∂volume := by
            refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
              (Eventually.of_forall fun _ ↦ norm_nonneg _) (hbar_int.norm.const_mul Mφ')
              (Eventually.of_forall fun z ↦ ?_))
            dsimp only
            rw [norm_smul]
            exact mul_le_mul_of_nonneg_right (hMφ_all _) (norm_nonneg _)
          rw [integral_const_mul, integral_norm_eq_lintegral_eNorm hbar_int.aestronglyMeasurable]
            at hle1
          exact hle1
        rw [hnorm1]
        nlinarith [inv_nonneg.mpr (sq_nonneg rn)]
      let μ₀ : ℂ → ℂ := hρ.1.2.1.mk μ
      have hμ₀_meas : Measurable μ₀ := hρ.1.2.1.measurable_mk
      have hμ_ae : μ =ᵐ[volume] μ₀ := hρ.1.2.1.ae_eq_mk
      have hd_meas : AEMeasurable (fun z : ℂ ↦ ‖planarWirtingerDeriv (ρ : ℂ → ℂ) z‖ₑ)
          (volume.restrict B_n) := by
        have hloc := hρ.2.1.hasWeakFDerivOn.locallyIntegrableOn_deriv.aestronglyMeasurable
        have hf_sm : AEStronglyMeasurable (fderiv ℝ (ρ : ℂ → ℂ)) (volume.restrict B_n) :=
          hloc.mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)
        have h1 : AEStronglyMeasurable (fun z : ℂ ↦ fderiv ℝ (ρ : ℂ → ℂ) z 1)
            (volume.restrict B_n) :=
          (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp_aestronglyMeasurable hf_sm
        have hI : AEStronglyMeasurable (fun z : ℂ ↦ fderiv ℝ (ρ : ℂ → ℂ) z I)
            (volume.restrict B_n) :=
          (ContinuousLinearMap.apply ℝ ℂ (I : ℂ)).continuous.comp_aestronglyMeasurable hf_sm
        have hpw : AEStronglyMeasurable (planarWirtingerDeriv (ρ : ℂ → ℂ)) (volume.restrict B_n) :=
          ((h1.sub (hI.const_mul I)).const_mul ((2 : ℂ)⁻¹)).congr (Eventually.of_forall fun z ↦
            (planarWirtingerDeriv_eq_fderiv (ρ : ℂ → ℂ) z).symm)
        exact hpw.eNorm
      have hholder : ∫⁻ z in B_n, ‖planarWirtingerDerivBar (ρ : ℂ → ℂ) z‖ₑ ∂volume ≤
          (∫⁻ z in B_n, ‖μ₀ z‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) *
          (∫⁻ z in B_n, ‖planarWirtingerDeriv (ρ : ℂ → ℂ) z‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) := by
        have hae : (fun z ↦ ‖planarWirtingerDerivBar (ρ : ℂ → ℂ) z‖ₑ) =ᵐ[volume.restrict B_n]
            fun z ↦ ‖μ₀ z‖ₑ * ‖planarWirtingerDeriv (ρ : ℂ → ℂ) z‖ₑ := by
          filter_upwards [ae_restrict_of_ae hρ.2.2.1, ae_restrict_of_ae hμ_ae] with z h1 h2
          rw [h1, h2, eNorm_mul]
        rw [lintegral_congr_ae hae]
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict B_n)
          Real.HolderConjugate.two_two hμ₀_meas.eNorm.aemeasurable hd_meas
      have hfac1 : ∫⁻ z in B_n, ‖μ₀ z‖ₑ ^ (2 : ℝ) ∂volume ≤
          ENNReal.ofReal (k * (rn * R) ^ 2) *
            ∫⁻ z in B_n, ENNReal.ofReal (‖μ z‖ / ‖z - (t : ℂ)‖ ^ 2) ∂volume := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae ?_
        have hae_ne : ∀ᵐ z : ℂ ∂volume, z ≠ (t : ℂ) := by
          rw [ae_iff]
          have hset : {z : ℂ | ¬z ≠ (t : ℂ)} = {(t : ℂ)} := by ext z; simp
          rw [hset]
          exact measure_singleton (t : ℂ)
        filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet,
          ae_restrict_of_ae hμ_ae, ae_restrict_of_ae hρ.1.2.2.2, ae_restrict_of_ae hae_ne]
          with z hz hμz hle hne
        rw [← hμz, ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hzn_pos : 0 < ‖z - (t : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        have hzn_le : ‖z - (t : ℂ)‖ ≤ rn * R := by
          simpa [B_n, Metric.mem_closedBall, dist_eq_norm] using hz
        have hsq_le : ‖z - (t : ℂ)‖ ^ 2 ≤ (rn * R) ^ 2 := by nlinarith
        rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hzn_pos)]
        have h1 : ‖μ z‖ ^ 2 * ‖z - (t : ℂ)‖ ^ 2 ≤ (k * ‖μ z‖) * (rn * R) ^ 2 :=
          mul_le_mul (by nlinarith [norm_nonneg (μ z)]) hsq_le (sq_nonneg _)
            (mul_nonneg hk.nonneg (norm_nonneg _))
        linarith
      have hfac2 : ∫⁻ z in B_n, ‖planarWirtingerDeriv (ρ : ℂ → ℂ) z‖ₑ ^ (2 : ℝ) ∂volume ≤
          ENNReal.ofReal ((1 - k ^ 2)⁻¹ * (π * (c₂ * rn * R) ^ 2)) := by
        have hpt : (fun z ↦ ‖planarWirtingerDeriv (ρ : ℂ → ℂ) z‖ₑ ^ (2 : ℝ))
            ≤ᵐ[volume.restrict B_n] fun z ↦
              ENNReal.ofReal (1 - k ^ 2)⁻¹ * ENNReal.ofReal (complexJacobian (ρ : ℂ → ℂ) z) := by
          filter_upwards [ae_restrict_of_ae hρ.2.2.1, ae_restrict_of_ae hρ.1.2.2.2] with z hbelt hle
          rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [inv_mul_eq_div, le_div_iff₀ h1k2, complexJacobian_apply, hbelt, norm_mul, mul_pow]
          have hsq : ‖μ z‖ ^ 2 ≤ k ^ 2 := by nlinarith [norm_nonneg (μ z)]
          nlinarith [sq_nonneg ‖planarWirtingerDeriv (ρ : ℂ → ℂ) z‖]
        have hJ_le : ∫⁻ z in B_n, ENNReal.ofReal (complexJacobian (ρ : ℂ → ℂ) z) ∂volume ≤
            ENNReal.ofReal (π * (c₂ * rn * R) ^ 2) := by
          have hdiff : ∀ᵐ z : ℂ ∂volume.restrict B_n, DifferentiableAt ℝ (ρ : ℂ → ℂ) z :=
            ae_restrict_of_ae (by
              simpa only [Measure.restrict_univ] using hρ.2.1.ae_differentiableAt)
          have hJ_pos : ∀ᵐ z : ℂ ∂volume, 0 < complexJacobian (ρ : ℂ → ℂ) z := by
            simpa only [Measure.restrict_univ] using hρ.2.1.ae_complexJacobian_pos
          have hJnn : ∀ᵐ z : ℂ ∂volume.restrict B_n, 0 ≤ complexJacobian (ρ : ℂ → ℂ) z :=
            ae_restrict_of_ae (hJ_pos.mono fun _ hp ↦ hp.le)
          have h1 := lintegral_complexJacobian_le_volume_image
            Metric.isClosed_closedBall.measurableSet (ρ.injective.injOn) hdiff hJnn
          have himg : ρ '' B_n ⊆ Metric.closedBall (ρ (t : ℂ)) (c₂ * rn * R) := by
            rintro _ ⟨w, hw, rfl⟩
            rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
            exact (hrad_up w).trans (by nlinarith)
          refine h1.trans ((measure_mono himg).trans ?_)
          rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
            ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
        calc ∫⁻ z in B_n, ‖planarWirtingerDeriv (ρ : ℂ → ℂ) z‖ₑ ^ (2 : ℝ) ∂volume
            ≤ ∫⁻ z in B_n, ENNReal.ofReal (1 - k ^ 2)⁻¹ *
                ENNReal.ofReal (complexJacobian (ρ : ℂ → ℂ) z) ∂volume := lintegral_mono_ae hpt
          _ = ENNReal.ofReal (1 - k ^ 2)⁻¹ *
                ∫⁻ z in B_n, ENNReal.ofReal (complexJacobian (ρ : ℂ → ℂ) z) ∂volume :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (1 - k ^ 2)⁻¹ * ENNReal.ofReal (π * (c₂ * rn * R) ^ 2) := by
              gcongr
          _ = ENNReal.ofReal ((1 - k ^ 2)⁻¹ * (π * (c₂ * rn * R) ^ 2)) :=
              (ENNReal.ofReal_mul (by positivity)).symm
      set I_n : ℝ≥0∞ := ∫⁻ z in B_n, ENNReal.ofReal (‖μ z‖ / ‖z - (t : ℂ)‖ ^ 2) ∂volume
      have hI_fin : I_n ≠ ⊤ := by
        obtain ⟨_, _, htwb⟩ := hTWB
        have hint : Integrable (fun z : ℂ ↦ ‖μ z‖ / ‖z - (t : ℂ)‖ ^ 2) volume := by
          simpa [sub_add_cancel] using (htwb t).1.comp_sub_right (t : ℂ)
        have hle_all : I_n ≤ ∫⁻ z, ENNReal.ofReal (‖μ z‖ / ‖z - (t : ℂ)‖ ^ 2) ∂volume :=
          setLIntegral_le_lintegral B_n _
        refine ne_top_of_le_ne_top ?_ hle_all
        have heq : (fun z : ℂ ↦ ENNReal.ofReal (‖μ z‖ / ‖z - (t : ℂ)‖ ^ 2)) =
            fun z ↦ ‖‖μ z‖ / ‖z - (t : ℂ)‖ ^ 2‖ₑ := by
          ext z; rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
        rw [heq]
        exact hint.hasFiniteIntegral.ne
      have hprod_le : ∫⁻ z in B_n, ‖planarWirtingerDerivBar (ρ : ℂ → ℂ) z‖ₑ ∂volume ≤
          (ENNReal.ofReal (k * (rn * R) ^ 2) * I_n) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal ((1 - k ^ 2)⁻¹ * (π * (c₂ * rn * R) ^ 2))) ^ (1 / 2 : ℝ) :=
        hholder.trans (mul_le_mul' (ENNReal.rpow_le_rpow hfac1 (by positivity))
          (ENNReal.rpow_le_rpow hfac2 (by positivity)))
      have htoReal : (∫⁻ z in B_n, ‖planarWirtingerDerivBar (ρ : ℂ → ℂ) z‖ₑ ∂volume).toReal ≤
          Real.sqrt (k * (rn * R) ^ 2 * I_n.toReal) *
          Real.sqrt ((1 - k ^ 2)⁻¹ * (π * (c₂ * rn * R) ^ 2)) := by
        have hfin_rhs : (ENNReal.ofReal (k * (rn * R) ^ 2) * I_n) ^ (1 / 2 : ℝ) *
            (ENNReal.ofReal ((1 - k ^ 2)⁻¹ * (π * (c₂ * rn * R) ^ 2))) ^ (1 / 2 : ℝ) ≠ ⊤ :=
          ENNReal.mul_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (by positivity)
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI_fin))
            (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
        have h1 := ENNReal.toReal_mono hfin_rhs hprod_le
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
          ENNReal.toReal_ofReal (by positivity), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h1
        exact h1
      have hsqrt_simp : Real.sqrt (k * (rn * R) ^ 2 * I_n.toReal) *
          Real.sqrt ((1 - k ^ 2)⁻¹ * (π * (c₂ * rn * R) ^ 2)) =
          rn ^ 2 * R ^ 2 * c₂ * Real.sqrt (π * k / (1 - k ^ 2)) * Real.sqrt I_n.toReal := by
        rw [← Real.sqrt_mul (by positivity)]
        have hrad_eq : k * (rn * R) ^ 2 * I_n.toReal * ((1 - k ^ 2)⁻¹ * (π * (c₂ * rn * R) ^ 2)) =
            (rn ^ 2 * R ^ 2 * c₂) ^ 2 * ((π * k / (1 - k ^ 2)) * I_n.toReal) := by
          field_simp [h1k2.ne']
        rw [hrad_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
          Real.sqrt_mul (by positivity)]
        ring
      calc ‖L n‖
          ≤ 2 * Mφ' * (rn ^ 2)⁻¹ *
              (∫⁻ z in B_n, ‖planarWirtingerDerivBar (ρ : ℂ → ℂ) z‖ₑ ∂volume).toReal := hL_le_lin
        _ ≤ 2 * Mφ' * (rn ^ 2)⁻¹ *
              (rn ^ 2 * R ^ 2 * c₂ * Real.sqrt (π * k / (1 - k ^ 2)) * Real.sqrt I_n.toReal) := by
            rw [← hsqrt_simp]
            exact mul_le_mul_of_nonneg_left htoReal (by positivity)
        _ = 2 * Mφ' * R ^ 2 * c₂ * Real.sqrt (π * k / (1 - k ^ 2)) * Real.sqrt I_n.toReal := by
            field_simp [hrn.ne']
    have hI_lim := tendsto_lintegral_twb_closedBall_zero hρ hTWB t R hr0
    have htoReal_lim : Tendsto (fun n ↦ (∫⁻ z in Metric.closedBall (t : ℂ) (r n * R),
        ENNReal.ofReal (‖μ z‖ / ‖z - (t : ℂ)‖ ^ 2) ∂volume).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hI_lim
    have hsqrt_lim : Tendsto (fun n ↦ Real.sqrt (∫⁻ z in Metric.closedBall (t : ℂ) (r n * R),
        ENNReal.ofReal (‖μ z‖ / ‖z - (t : ℂ)‖ ^ 2) ∂volume).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        Real.continuous_sqrt.continuousAt.tendsto.comp htoReal_lim
    have hrhs_lim : Tendsto (fun n ↦ 2 * Mφ' * R ^ 2 * c₂ * Real.sqrt (π * k / (1 - k ^ 2)) *
        Real.sqrt (∫⁻ z in Metric.closedBall (t : ℂ) (r n * R),
          ENNReal.ofReal (‖μ z‖ / ‖z - (t : ℂ)‖ ^ 2) ∂volume).toReal) atTop (𝓝 0) := by
      simpa using hsqrt_lim.const_mul (2 * Mφ' * R ^ 2 * c₂ * Real.sqrt (π * k / (1 - k ^ 2)))
    exact squeeze_zero_norm hnorm_L hrhs_lim
  exact tendsto_nhds_unique hL_lim hL_zero

/-- **Blow-up linearity**: every locally uniform blow-up limit `g` along `r n → 0⁺` at `t ∈ ℝ` is
complex linear, `g ζ = a * ζ`, with `c₁ ≤ ‖a‖ ≤ c₂`. -/
theorem blowup_is_linear {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hTWB : SatisfiesUniformTWB μ) (t : ℝ)
    {c₁ c₂ : ℝ} (hc₂ : 0 < c₂)
    (hrad : ∀ z : ℂ, c₁ * ‖z - (t : ℂ)‖ ≤ ‖ρ z - ρ (t : ℂ)‖ ∧
      ‖ρ z - ρ (t : ℂ)‖ ≤ c₂ * ‖z - (t : ℂ)‖)
    {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0))
    {g : ℂ → ℂ} (hg : Continuous g)
    (hunif : ∀ R : ℝ, TendstoUniformlyOn (fun n ↦ blowupMap ρ t (r n)) g atTop
      (Metric.closedBall 0 R)) :
    ∃ a : ℂ, c₁ ≤ ‖a‖ ∧ ‖a‖ ≤ c₂ ∧ ∀ ζ : ℂ, g ζ = a * ζ := by
  have hweak := blowup_hasWeakConjWirtingerDerivOn_zero hρ hTWB t hc₂ (fun z ↦ (hrad z).2)
    hr_pos hr0 hg hunif
  have hdiff_on : DifferentiableOn ℂ g (⊤ : Opens ℂ) :=
    hweak.differentiableOn hg.continuousOn
  have hdiff : Differentiable ℂ g := differentiableOn_univ.mp hdiff_on
  have hg_bounds : ∀ ζ : ℂ, c₁ * ‖ζ‖ ≤ ‖g ζ‖ ∧ ‖g ζ‖ ≤ c₂ * ‖ζ‖ := by
    intro ζ
    have htend : Tendsto (fun n ↦ ‖blowupMap ρ t (r n) ζ‖) atTop (𝓝 ‖g ζ‖) :=
      ((hunif ‖ζ‖).tendsto_at (by simp [Metric.mem_closedBall])).norm
    exact ⟨ge_of_tendsto htend (Eventually.of_forall fun n ↦
        (blowupMap_radial_bounds hrad (hr_pos n) ζ).1),
      le_of_tendsto htend (Eventually.of_forall fun n ↦
        (blowupMap_radial_bounds hrad (hr_pos n) ζ).2)⟩
  have hg0 : g 0 = 0 := by
    have h := (hg_bounds 0).2
    rw [norm_zero, mul_zero] at h
    exact norm_le_zero_iff.mp h
  have hderiv2_zero : ∀ z₀ : ℂ, deriv (deriv g) z₀ = 0 := by
    intro z₀
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    set R : ℝ := max 1 ((2 * c₂ * (‖z₀‖ + 1)) / ε)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hR_ge1 : 1 ≤ R := le_max_left _ _
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hR_pos
      hdiff.diffContOnCl (C := c₂ * (‖z₀‖ + R)) fun ζ hζ ↦ by
        have hζn : ‖ζ‖ ≤ ‖z₀‖ + R := by
          have hs : ‖ζ - z₀‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hζ
          calc ‖ζ‖ = ‖(ζ - z₀) + z₀‖ := by ring_nf
            _ ≤ ‖ζ - z₀‖ + ‖z₀‖ := norm_add_le _ _
            _ = ‖z₀‖ + R := by linarith
        exact (hg_bounds ζ).2.trans (by nlinarith)
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero] at hcauchy
    have hle : (2 : ℕ).factorial * (c₂ * (‖z₀‖ + R)) / R ^ 2 ≤ ε := by
      simp only [Nat.factorial_two, Nat.cast_ofNat]
      rw [div_le_iff₀ (sq_pos_of_pos hR_pos)]
      have h1 : ‖z₀‖ + R ≤ (‖z₀‖ + 1) * R := by nlinarith [norm_nonneg z₀]
      have h2 : 2 * c₂ * (‖z₀‖ + 1) ≤ ε * R := by
        have hge : (2 * c₂ * (‖z₀‖ + 1)) / ε ≤ R := le_max_right _ _
        linarith [(div_le_iff₀ hε).mp hge]
      nlinarith
    linarith
  set a : ℂ := deriv g 0
  have hderiv_const : ∀ ζ : ℂ, deriv g ζ = a := fun ζ ↦
    is_const_of_deriv_eq_zero hdiff.deriv hderiv2_zero ζ 0
  have hlin : ∀ ζ : ℂ, g ζ = a * ζ := by
    intro ζ
    let h : ℂ → ℂ := fun w ↦ g w - a * w
    have hh_diff : Differentiable ℂ h := hdiff.sub (differentiable_id.const_mul a)
    have hh_deriv : ∀ w : ℂ, deriv h w = 0 := fun w ↦ by
      have hd : HasDerivAt h (deriv g w - a) w :=
        (hdiff w).hasDerivAt.sub (by simpa using (hasDerivAt_id w).const_mul a)
      rw [hd.deriv, hderiv_const w, sub_self]
    have heq := is_const_of_deriv_eq_zero hh_diff hh_deriv ζ 0
    simp only [h, hg0, mul_zero, sub_zero] at heq
    exact sub_eq_zero.mp heq
  have ha_bounds := hg_bounds 1
  rw [hlin 1, mul_one, norm_one, mul_one, mul_one] at ha_bounds
  exact ⟨a, ha_bounds.1, ha_bounds.2, hlin⟩

end BlowupHolomorphicity

section CircleCoherence

private lemma mem_slitPlane_of_norm_sub_one_lt {w : ℂ} (hw : ‖w - 1‖ < 1) :
    w ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  have hre : (1 - w).re ≤ ‖1 - w‖ := Complex.re_le_norm (1 - w)
  rw [norm_sub_rev, sub_re, one_re] at hre
  linarith

/-- **Uniform circle coherence**: for any global continuous logarithm `F` of
`ζ ↦ ρ (t + exp ζ) - ρ t`, the discrepancy `F (u + θ I) - F u - θ I` converges uniformly on
`θ ∈ [-π, π]` to `0` as `u → -∞`. -/
theorem tendsto_log_circle_coherence {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hTWB : SatisfiesUniformTWB μ) (t : ℝ)
    {F : ℂ → ℂ} (hFc : Continuous F)
    (hFexp : ∀ ζ : ℂ, Complex.exp (F ζ) = ρ ((t : ℂ) + Complex.exp ζ) - ρ (t : ℂ)) :
    ∀ ε > 0, ∃ U : ℝ, ∀ u ≤ U, ∀ θ ∈ Set.Icc (-π) π,
      ‖F ((u : ℂ) + (θ : ℂ) * I) - F (u : ℂ) - (θ : ℂ) * I‖ < ε := by
  intro ε hε
  by_contra hnot
  push Not at hnot
  choose u hu θ hθ hge using fun n : ℕ ↦ hnot (-(n : ℝ))
  let r : ℕ → ℝ := fun n ↦ Real.exp (u n)
  have hr_pos : ∀ n, 0 < r n := fun n ↦ Real.exp_pos (u n)
  have hr0 : Tendsto r atTop (𝓝 0) := by
    have hu_bot : Tendsto u atTop atBot :=
      tendsto_atBot_mono hu (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    exact Real.tendsto_exp_atBot.comp hu_bot
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hrad⟩ := exists_uniform_radial_biLipschitz hρ hTWB
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  obtain ⟨ψ, g, hψ_mono, hg_cont, hg_unif⟩ := exists_blowup_subseq hρ hTWB t r hr_pos
  obtain ⟨a, ha₁, _, hga⟩ := blowup_is_linear hρ hTWB t hc₂ (hrad t)
    (fun n ↦ hr_pos (ψ n)) (hr0.comp hψ_mono.tendsto_atTop) hg_cont hg_unif
  have ha_pos : 0 < ‖a‖ := lt_of_lt_of_le hc₁ ha₁
  obtain ⟨η₀, hη₀_pos, hlog_η₀⟩ :=
    Metric.continuousAt_iff.mp (continuousAt_clog (by simp : (1 : ℂ) ∈ Complex.slitPlane)) ε hε
  set η : ℝ := min (1 / 2) η₀
  have hη_pos : 0 < η := lt_min (by norm_num) hη₀_pos
  set δ : ℝ := min (‖a‖ / 2) (‖a‖ * η / 6)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨N, hN⟩ :=
    (Metric.tendstoUniformlyOn_iff.mp (hg_unif 1) δ hδ_pos).exists_forall_of_atTop
  set m : ℕ := ψ N
  have hclose : ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, ‖blowupMap ρ t (r m) ζ - a * ζ‖ < δ := by
    intro ζ hζ
    have h := hN N le_rfl ζ hζ
    rw [dist_eq_norm, norm_sub_rev, hga ζ] at h
    exact h
  have h1_mem : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have hb1_ge : ‖a‖ / 2 ≤ ‖blowupMap ρ t (r m) 1‖ := by
    have h1 := hclose 1 h1_mem
    rw [mul_one] at h1
    have htri : ‖a‖ - ‖blowupMap ρ t (r m) 1 - a‖ ≤ ‖blowupMap ρ t (r m) 1‖ := by
      have := norm_sub_norm_le a (a - blowupMap ρ t (r m) 1)
      simpa [sub_sub_cancel, norm_sub_rev] using this
    linarith [min_le_left (‖a‖ / 2) (‖a‖ * η / 6)]
  have hb1_ne : blowupMap ρ t (r m) 1 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hb1_ge; linarith
  let q : ℝ → ℂ := fun φ ↦
    (blowupMap ρ t (r m) (Complex.exp ((φ : ℂ) * I)) / blowupMap ρ t (r m) 1) *
      Complex.exp (-((φ : ℂ) * I))
  have hq_cont : Continuous q := by
    have hexp1 : Continuous (fun φ : ℝ ↦ Complex.exp ((φ : ℂ) * I)) :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    have hexp2 : Continuous (fun φ : ℝ ↦ Complex.exp (-((φ : ℂ) * I))) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.mul continuous_const).neg)
    exact (((continuous_blowupMap ρ t (r m)).comp hexp1).div_const _).mul hexp2
  have hq_close : ∀ φ : ℝ, ‖q φ - 1‖ < η := by
    intro φ
    set e : ℂ := Complex.exp ((φ : ℂ) * I)
    have he_norm : ‖e‖ = 1 := by simp [e, Complex.norm_exp]
    have he_mem : e ∈ Metric.closedBall (0 : ℂ) 1 := by simp [he_norm]
    have hnum_eq : q φ - 1 =
        ((blowupMap ρ t (r m) e - a * e) - (blowupMap ρ t (r m) 1 - a) * e) /
          (blowupMap ρ t (r m) 1 * e) := by
      simp only [q, e, Complex.exp_neg]
      have he_ne : Complex.exp ((φ : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
      field_simp [hb1_ne, he_ne]
      ring
    rw [hnum_eq, norm_div, norm_mul, he_norm, mul_one]
    have h1 := hclose e he_mem
    have h2 := hclose 1 h1_mem
    rw [mul_one] at h2
    have htop : ‖(blowupMap ρ t (r m) e - a * e) - (blowupMap ρ t (r m) 1 - a) * e‖ < 2 * δ := by
      calc ‖(blowupMap ρ t (r m) e - a * e) - (blowupMap ρ t (r m) 1 - a) * e‖
          ≤ ‖blowupMap ρ t (r m) e - a * e‖ + ‖(blowupMap ρ t (r m) 1 - a) * e‖ :=
            norm_sub_le _ _
        _ = ‖blowupMap ρ t (r m) e - a * e‖ + ‖blowupMap ρ t (r m) 1 - a‖ := by
            rw [norm_mul, he_norm, mul_one]
        _ < δ + δ := add_lt_add h1 h2
        _ = 2 * δ := by ring
    rw [div_lt_iff₀ (by linarith)]
    have hδ_le : δ ≤ ‖a‖ * η / 6 := min_le_right _ _
    nlinarith
  have hq_slit : ∀ φ : ℝ, q φ ∈ Complex.slitPlane := fun φ ↦
    mem_slitPlane_of_norm_sub_one_lt ((hq_close φ).trans_le ((min_le_left _ _).trans (by norm_num)))
  let ψf : ℝ → ℂ := fun φ ↦
    F ((u m : ℂ) + (φ : ℂ) * I) - F (u m : ℂ) - (φ : ℂ) * I - Complex.log (q φ)
  have hψf_cont : Continuous ψf := by
    have hlin : Continuous (fun φ : ℝ ↦ (u m : ℂ) + (φ : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hlog_c : Continuous (fun φ : ℝ ↦ Complex.log (q φ)) :=
      continuous_iff_continuousAt.mpr fun φ ↦ hq_cont.continuousAt.clog (hq_slit φ)
    exact (((hFc.comp hlin).sub continuous_const).sub
      (Complex.continuous_ofReal.mul continuous_const)).sub hlog_c
  have hψf_exp : ∀ φ : ℝ, Complex.exp (ψf φ) = 1 := fun φ ↦ by
    have hq_ne : q φ ≠ 0 := Complex.slitPlane_ne_zero (hq_slit φ)
    simp only [ψf, Complex.exp_sub, hFexp, Complex.exp_log hq_ne]
    have hq_eq : q φ =
        ((ρ ((t : ℂ) + Complex.exp ((u m : ℂ) + (φ : ℂ) * I)) - ρ (t : ℂ)) /
          (ρ ((t : ℂ) + Complex.exp (u m : ℂ)) - ρ (t : ℂ))) / Complex.exp ((φ : ℂ) * I) := by
      simp only [q, blowupMap, Complex.exp_add, Complex.exp_neg, r, Complex.ofReal_exp]
      have h1 : (ρ ((t : ℂ) + Complex.exp (u m : ℂ) * Complex.exp ((φ : ℂ) * I)) - ρ (t : ℂ)) /
          Complex.exp (u m : ℂ) /
          ((ρ ((t : ℂ) + Complex.exp (u m : ℂ) * 1) - ρ (t : ℂ)) / Complex.exp (u m : ℂ)) =
          (ρ ((t : ℂ) + Complex.exp (u m : ℂ) * Complex.exp ((φ : ℂ) * I)) - ρ (t : ℂ)) /
            (ρ ((t : ℂ) + Complex.exp (u m : ℂ)) - ρ (t : ℂ)) := by
        rw [mul_one, div_div_div_cancel_right₀ (Complex.exp_ne_zero _)]
      rw [h1, ← div_eq_mul_inv]
    rw [← hq_eq]
    exact div_self hq_ne
  have hψf_0 : ψf 0 = 0 := by
    have hq0 : q 0 = 1 := by simp [q, div_self hb1_ne]
    simp [ψf, hq0]
  have hψf_eq : ψf (θ m) = ψf 0 :=
    TauCeti.eq_of_isPreconnected_of_forall_exp_eq_one (isPreconnected_range hψf_cont)
      (by rintro _ ⟨φ, rfl⟩; exact hψf_exp φ) (mem_range_self (θ m)) (mem_range_self 0)
  rw [hψf_0] at hψf_eq
  have hdiff_eq : F ((u m : ℂ) + (θ m : ℂ) * I) - F (u m : ℂ) - (θ m : ℂ) * I =
      Complex.log (q (θ m)) := sub_eq_zero.mp hψf_eq
  have hlog_lt : ‖Complex.log (q (θ m))‖ < ε := by
    have h1 := hlog_η₀ (by
      rw [dist_eq_norm]
      exact (hq_close (θ m)).trans_le (min_le_right _ _))
    simpa [Complex.log_one, dist_zero_right] using h1
  have hcontra := hge m
  rw [hdiff_eq] at hcontra
  linarith

/-- Asymptotic circularity: `Real.log (circleMax ρ t (exp u) / circleMin ρ t (exp u)) → 0` as
`u → -∞`. -/
theorem tendsto_log_circleMax_div_circleMin_zero {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hTWB : SatisfiesUniformTWB μ) (t : ℝ) :
    Tendsto (fun u : ℝ ↦
      Real.log (circleMax ρ (t : ℂ) (Real.exp u) / circleMin ρ (t : ℂ) (Real.exp u)))
      atBot (𝓝 0) := by
  obtain ⟨F, hFc, hFexp, _⟩ := exists_continuous_log_exp_comp hρ (t : ℂ)
  have hcoh := tendsto_log_circle_coherence hρ hTWB t hFc hFexp
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨U, hU⟩ := hcoh (ε / 3) (by positivity)
  rw [Filter.eventually_atBot]
  refine ⟨U, fun u hu ↦ ?_⟩
  set r : ℝ := Real.exp u
  have hr : 0 < r := Real.exp_pos u
  have hm_pos : 0 < circleMin ρ (t : ℂ) r := circleMin_pos ρ (t : ℂ) hr
  have hM_ge : circleMin ρ (t : ℂ) r ≤ circleMax ρ (t : ℂ) r :=
    circleMin_le_circleMax ρ (t : ℂ) hr.le
  have hlog_nn : 0 ≤ Real.log (circleMax ρ (t : ℂ) r / circleMin ρ (t : ℂ) r) :=
    Real.log_nonneg ((one_le_div hm_pos).mpr hM_ge)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hlog_nn]
  have hre_close : ∀ z ∈ Metric.sphere (t : ℂ) r,
      |Real.log ‖ρ z - ρ (t : ℂ)‖ - (F (u : ℂ)).re| < ε / 3 := by
    intro z hz
    obtain ⟨θ, hθ, rfl⟩ := exists_angle_circleMap_eq hz
    have hcm : circleMap (t : ℂ) r θ = (t : ℂ) + Complex.exp ((u : ℂ) + (θ : ℂ) * I) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, circleMap]
    rw [hcm, ← hFexp, Complex.norm_exp, Real.log_exp]
    have hlt := hU u hu θ hθ
    have hre_le : |(F ((u : ℂ) + (θ : ℂ) * I) - F (u : ℂ) - (θ : ℂ) * I).re| ≤
        ‖F ((u : ℂ) + (θ : ℂ) * I) - F (u : ℂ) - (θ : ℂ) * I‖ := Complex.abs_re_le_norm _
    have hre_eq : (F ((u : ℂ) + (θ : ℂ) * I) - F (u : ℂ) - (θ : ℂ) * I).re =
        (F ((u : ℂ) + (θ : ℂ) * I)).re - (F (u : ℂ)).re := by simp
    rw [hre_eq] at hre_le
    linarith
  obtain ⟨z₁, hz₁_s, hz₁_eq⟩ := exists_mem_sphere_eq_circleMin ρ (t : ℂ) hr.le
  obtain ⟨z₂, hz₂_s, hz₂_eq⟩ := exists_mem_sphere_eq_circleMax ρ (t : ℂ) hr.le
  have h1 := hre_close z₁ hz₁_s
  have h2 := hre_close z₂ hz₂_s
  rw [hz₁_eq] at h1
  rw [hz₂_eq] at h2
  rw [Real.log_div (lt_of_lt_of_le hm_pos hM_ge).ne' hm_pos.ne']
  rw [abs_lt] at h1 h2
  linarith

end CircleCoherence

end Complex
