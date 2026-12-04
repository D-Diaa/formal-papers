/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.SimsTrichotomy.Trichotomy

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Spectral-Parameter Invariance and Real-Coefficient Weyl Collapse

Global spectral-parameter invariance across `ℂ` of `MemWeightedL2On` and `HasFiniteSimsEnergyOn`
for all complex Sturm–Liouville solutions, spectral-parameter invariance of `IsSimsLimitCircle`,
`IsSimsLimitPointI`, and `IsSimsLimitPointII` across `ODE.separatingHalfPlane θ K`, collapse
of Limit Point II to the classical Weyl dichotomy when `p` and `q` are real-valued a.e. on
`[a, b)`, and a concrete Limit Point I spectral-invariance witness on `[0, ∞)`, all proved under
standard Lean axioms.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace ODE

/-! ### 1. Global `L²_w` and finite-Sims-energy spectral-parameter invariance -/

section GlobalInvariance

private lemma locallyIntegrableOn_shift_weight_mul {w : ℝ → ℝ} {y : ℝ → ℂ} {a : ℝ}
    {b : WithTop ℝ} (hw_loc : LocallyIntegrableOn w (sturmInterval a b) volume)
    (hy_cont : ContinuousOn y (sturmInterval a b)) (c₀ : ℂ) :
    LocallyIntegrableOn (fun x ↦ c₀ * (w x : ℂ) * y x) (sturmInterval a b) volume := by
  rw [locallyIntegrableOn_sturmInterval_iff_Icc] at hw_loc ⊢
  intro c hc
  have hwc : IntegrableOn (fun x ↦ Complex.ofRealCLM (w x)) (Icc a c) volume :=
    Complex.ofRealCLM.integrable_comp (hw_loc c hc)
  have hmul : IntegrableOn (fun x ↦ c₀ * Complex.ofRealCLM (w x)) (Icc a c) volume :=
    hwc.const_mul c₀
  have hmul' : IntegrableOn (fun x ↦ c₀ * (w x : ℂ)) (Icc a c) volume := by
    simpa only [Complex.ofRealCLM_apply] using hmul
  simpa only [mul_comm _ (y _)] using
    hmul'.continuousOn_mul (hy_cont.mono (Icc_subset_sturmInterval hc)) isCompact_Icc

private lemma cauchy_schwarz_weighted_Ioc {w : ℝ → ℝ} {u v : ℝ → ℂ} {α β : ℝ} (hαβ : α ≤ β)
    (hw_nonneg : ∀ᵐ x ∂volume.restrict (Ioc α β), 0 ≤ w x)
    (hu : IntegrableOn (fun x ↦ ‖u x‖ ^ 2 * w x) (Ioc α β) volume)
    (hv : IntegrableOn (fun x ↦ ‖v x‖ ^ 2 * w x) (Ioc α β) volume)
    (huv : IntegrableOn (fun x ↦ ‖u x‖ * ‖v x‖ * w x) (Ioc α β) volume) :
    (∫ x in α..β, ‖u x‖ * ‖v x‖ * w x) ^ 2 ≤
      (∫ x in α..β, ‖u x‖ ^ 2 * w x) * (∫ x in α..β, ‖v x‖ ^ 2 * w x) := by
  rw [intervalIntegral.integral_of_le hαβ, intervalIntegral.integral_of_le hαβ,
    intervalIntegral.integral_of_le hαβ]
  let A : ℝ := ∫ x in Ioc α β, ‖u x‖ ^ 2 * w x
  let B : ℝ := ∫ x in Ioc α β, ‖u x‖ * ‖v x‖ * w x
  let C : ℝ := ∫ x in Ioc α β, ‖v x‖ ^ 2 * w x
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := fun t ↦ by
    have hcomb : A * t ^ 2 + 2 * B * t + C =
        ∫ x in Ioc α β, (t * ‖u x‖ + ‖v x‖) ^ 2 * w x := by
      have h1 : (∫ x in Ioc α β, t ^ 2 * (‖u x‖ ^ 2 * w x)) = A * t ^ 2 := by
        rw [integral_const_mul]; ring
      have h2 : (∫ x in Ioc α β, (2 * t) * (‖u x‖ * ‖v x‖ * w x)) = 2 * B * t := by
        rw [integral_const_mul]; ring
      have heq : (fun x ↦ (t * ‖u x‖ + ‖v x‖) ^ 2 * w x) =
          (fun x ↦ (t ^ 2 * (‖u x‖ ^ 2 * w x) + (2 * t) * (‖u x‖ * ‖v x‖ * w x)) +
            ‖v x‖ ^ 2 * w x) := by ext x; ring
      have hadd₁ := integral_add (hu.const_mul (t ^ 2)) (huv.const_mul (2 * t))
      have hadd₂ := integral_add ((hu.const_mul (t ^ 2)).add (huv.const_mul (2 * t))) hv
      dsimp only [Pi.add_apply] at hadd₁ hadd₂
      rw [heq, hadd₂, hadd₁, h1, h2]
    rw [hcomb]
    exact setIntegral_nonneg_of_ae_restrict (hw_nonneg.mono fun x hx ↦ mul_nonneg (sq_nonneg _) hx)
  have hA_nonneg : 0 ≤ A :=
    setIntegral_nonneg_of_ae_restrict (hw_nonneg.mono fun x hx ↦ mul_nonneg (sq_nonneg _) hx)
  rcases eq_or_lt_of_le hA_nonneg with hA0 | hApos
  · have hB0 : B = 0 := by
      by_contra hBne
      have h := hquad (-(C + 1) / (2 * B))
      rw [← hA0, zero_mul, zero_add] at h
      have : 2 * B * (-(C + 1) / (2 * B)) = -(C + 1) := by field_simp [hBne]
      linarith
    change B ^ 2 ≤ A * C
    rw [hB0, ← hA0]; norm_num
  · have h := hquad (-B / A)
    have hsimp : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hApos.ne']; ring
    rw [hsimp] at h
    have hnum : 0 ≤ A * C - B ^ 2 :=
      (div_nonneg_iff.mp h).elim (fun h' ↦ h'.1) (fun h' ↦ by linarith)
    linarith

/-- **Global `L²_w` spectral-parameter invariance across `ℂ`**: if every Sturm–Liouville solution
at some `lam₀ : ℂ` lies in `L²_w([a, b))`, then the same holds for every `lam : ℂ`. -/
theorem forall_memWeightedL2On_of_exists {p q : ℝ → ℂ} {w : ℝ → ℝ} {a : ℝ} {b : WithTop ℝ}
    (hab : (a : WithTop ℝ) < b)
    (hp : LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (sturmInterval a b) volume)
    (hq : LocallyIntegrableOn q (sturmInterval a b) volume)
    (hw_loc : LocallyIntegrableOn w (sturmInterval a b) volume)
    (hw_pos : ∀ᵐ x ∂volume.restrict (sturmInterval a b), 0 < w x)
    {lam₀ : ℂ} (h₀ : ∀ y : ℝ → ℂ, IsComplexSLSolOn p q w lam₀ a b y → MemWeightedL2On w a b y)
    (lam : ℂ) (y : ℝ → ℂ) (hy : IsComplexSLSolOn p q w lam a b y) :
    MemWeightedL2On w a b y := by
  let s₀ : ℝ → ℂ := fun x ↦ q x - (w x : ℂ) * lam₀
  let φ₀ := complexQuasiDerivBasis₁ p s₀ a
  let ψ₀ := complexQuasiDerivBasis₂ p s₀ a
  have hs₀ := locallyIntegrableOn_sub_ofReal_mul hq hw_loc lam₀
  have hφ₀_pair := isComplexQuasiDerivPairOn_complexQuasiDerivBasis₁ hp hs₀
  have hψ₀_pair := isComplexQuasiDerivPairOn_complexQuasiDerivBasis₂ hp hs₀
  have hφ₀_L2 : MemWeightedL2On w a b φ₀ := h₀ φ₀ (isComplexSLSolOn_iff.mpr ⟨_, hφ₀_pair⟩)
  have hψ₀_L2 : MemWeightedL2On w a b ψ₀ := h₀ ψ₀ (isComplexSLSolOn_iff.mpr ⟨_, hψ₀_pair⟩)
  obtain ⟨y₁, hy₁⟩ := isComplexSLSolOn_iff_exists_isComplexSLPairOn.mp hy
  have hy_shift := hy₁.to_inhomogeneous_shift (lam₀ := lam₀)
  have hf_loc := locallyIntegrableOn_shift_weight_mul hw_loc
    (isComplexSLPairOn_iff.mp hy₁).continuousOn_fst (lam₀ - lam)
  obtain ⟨cseq, hc_mono, hc_mem, hc_tend⟩ := exists_seq_strictMono_tendsto_sturmEndpointFilter hab
  have hsum_int : IntegrableOn (fun x ↦ (‖φ₀ x‖ ^ 2 + ‖ψ₀ x‖ ^ 2) * w x)
      (sturmInterval a b) volume := by
    have heq : (fun x ↦ (‖φ₀ x‖ ^ 2 + ‖ψ₀ x‖ ^ 2) * w x) =
        (fun x ↦ ‖φ₀ x‖ ^ 2 * w x + ‖ψ₀ x‖ ^ 2 * w x) := by ext x; ring
    rw [heq]; exact (memWeightedL2On_iff.mp hφ₀_L2).add (memWeightedL2On_iff.mp hψ₀_L2)
  have htail : Tendsto (fun n ↦ ∫ x in Ioc a (cseq n), (‖φ₀ x‖ ^ 2 + ‖ψ₀ x‖ ^ 2) * w x)
      atTop (𝓝 (∫ x in sturmInterval a b, (‖φ₀ x‖ ^ 2 + ‖ψ₀ x‖ ^ 2) * w x)) := by
    have hcov : (⋃ n : ℕ, Ioc a (cseq n)) = sturmOpenInterval a b :=
      iUnion_Ioc_eq_sturmOpenInterval (fun n ↦ (hc_mem n).2) hc_tend
    have hsum_open : IntegrableOn (fun x ↦ (‖φ₀ x‖ ^ 2 + ‖ψ₀ x‖ ^ 2) * w x)
        (⋃ n : ℕ, Ioc a (cseq n)) volume := by
      rw [hcov]
      change Integrable (fun x ↦ (‖φ₀ x‖ ^ 2 + ‖ψ₀ x‖ ^ 2) * w x)
        (volume.restrict (sturmOpenInterval a b))
      rw [restrict_sturmOpenInterval_eq_restrict_sturmInterval]
      exact hsum_int
    have hres := tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Ioc)
      (fun m n hmn ↦ Ioc_subset_Ioc_right (hc_mono.monotone hmn)) hsum_open
    rw [hcov] at hres
    simpa only [← restrict_sturmOpenInterval_eq_restrict_sturmInterval] using hres
  have htail_eps : ∃ n₀ : ℕ,
      (1 + ‖lam₀ - lam‖ ^ 2) *
        ((∫ x in sturmInterval a b, (‖φ₀ x‖ ^ 2 + ‖ψ₀ x‖ ^ 2) * w x) -
          (∫ x in Ioc a (cseq n₀), (‖φ₀ x‖ ^ 2 + ‖ψ₀ x‖ ^ 2) * w x)) ≤ 1 / 8 := by
    have hden_pos : 0 < 1 + ‖lam₀ - lam‖ ^ 2 := by positivity
    have hpos : 0 < (1 / 8 : ℝ) / (1 + ‖lam₀ - lam‖ ^ 2) := by positivity
    obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp htail
      ((1 / 8 : ℝ) / (1 + ‖lam₀ - lam‖ ^ 2)) hpos
    refine ⟨n₀, ?_⟩
    have hn₀' := hn₀ n₀ le_rfl
    rw [Real.dist_eq] at hn₀'
    have hle : (∫ x in sturmInterval a b, (‖φ₀ x‖ ^ 2 + ‖ψ₀ x‖ ^ 2) * w x) -
        (∫ x in Ioc a (cseq n₀), (‖φ₀ x‖ ^ 2 + ‖ψ₀ x‖ ^ 2) * w x) ≤
        (1 / 8 : ℝ) / (1 + ‖lam₀ - lam‖ ^ 2) := by linarith [(abs_lt.mp hn₀').1]
    have hmul := mul_le_mul_of_nonneg_left hle hden_pos.le
    rwa [mul_div_cancel₀ _ hden_pos.ne'] at hmul
  obtain ⟨n₀, hn₀⟩ := htail_eps
  let c₀ : ℝ := cseq n₀
  have hc₀ : c₀ ∈ sturmInterval a b := (hc_mem n₀).2
  have hac₀ : a ≤ c₀ := (hc_mem n₀).1.le
  let M : ℝ := ∫ x in sturmInterval a b, (‖φ₀ x‖ ^ 2 + ‖ψ₀ x‖ ^ 2) * w x
  have hM_nonneg : 0 ≤ M := setIntegral_nonneg_of_ae_restrict
    (hw_pos.mono fun x hx ↦ mul_nonneg (by positivity) hx.le)
  have hI_nonneg : ∀ (u : ℝ → ℂ) (α β : ℝ),
      α ≤ β → β ∈ sturmInterval a b → α ∈ sturmInterval a b →
      0 ≤ ∫ t in α..β, ‖u t‖ ^ 2 * w t := fun u α β hαβ hβ hα ↦ by
    have hsub_icc : Icc α β ⊆ sturmInterval a b := fun x hx ↦ mem_sturmInterval.mpr
      ⟨(mem_sturmInterval.mp hα).1.trans hx.1,
        (WithTop.coe_le_coe.mpr hx.2).trans_lt (mem_sturmInterval.mp hβ).2⟩
    exact intervalIntegral.integral_nonneg_of_ae_restrict hαβ
      ((ae_restrict_of_ae_restrict_of_subset hsub_icc hw_pos).mono fun x hx ↦
        mul_nonneg (sq_nonneg _) hx.le)
  let C₁ : ℝ := ‖y a‖ + ‖lam₀ - lam‖ * ∫ t in a..c₀, ‖ψ₀ t‖ * ‖y t‖ * w t
  let C₂ : ℝ := ‖y₁ a‖ + ‖lam₀ - lam‖ * ∫ t in a..c₀, ‖φ₀ t‖ * ‖y t‖ * w t
  have hbound_c : ∀ c ∈ sturmInterval a b, c₀ ≤ c →
      (∫ t in c₀..c, ‖y t‖ ^ 2 * w t) ≤ 8 * (C₁ ^ 2 + C₂ ^ 2) * M := by
    intro c hc hc₀c
    have hac : a ≤ c := hac₀.trans hc₀c
    have hsub_c : Icc a c ⊆ sturmInterval a b := Icc_subset_sturmInterval hc
    have hsub_c₀c : Icc c₀ c ⊆ sturmInterval a b := (Icc_subset_Icc_left hac₀).trans hsub_c
    have hsub_Ioc : Ioc c₀ c ⊆ sturmInterval a b := Ioc_subset_Icc_self.trans hsub_c₀c
    have hw_c : IntegrableOn w (Icc a c) volume :=
      (locallyIntegrableOn_sturmInterval_iff_Icc.mp hw_loc) c hc
    have hint_prod : ∀ u v : ℝ → ℂ, ContinuousOn u (sturmInterval a b) →
        ContinuousOn v (sturmInterval a b) →
        IntegrableOn (fun t ↦ ‖u t‖ * ‖v t‖ * w t) (Icc a c) volume := fun u v hu hv ↦ by
      have hcont : ContinuousOn (fun t ↦ ‖u t‖ * ‖v t‖) (Icc a c) :=
        ((hu.mono hsub_c).norm).mul ((hv.mono hsub_c).norm)
      simpa only [mul_comm] using hw_c.continuousOn_mul hcont isCompact_Icc
    have hint_sq_Ioc : ∀ u : ℝ → ℂ, ContinuousOn u (sturmInterval a b) →
        IntegrableOn (fun t ↦ ‖u t‖ ^ 2 * w t) (Ioc c₀ c) volume := fun u hu ↦
      ((hint_prod u u hu hu).mono_set
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hac₀))).congr_fun
        (fun t _ ↦ by ring) measurableSet_Ioc
    have hint_f : ∀ u : ℝ → ℂ, ContinuousOn u (sturmInterval a b) →
        IntegrableOn (fun t ↦ u t * ((lam₀ - lam) * (w t : ℂ) * y t)) (Icc a c) volume :=
      fun u hu ↦ ((locallyIntegrableOn_sturmInterval_iff_Icc.mp hf_loc) c hc).continuousOn_mul
        (hu.mono hsub_c) isCompact_Icc
    have hint_φ₀ := hint_sq_Ioc φ₀ hφ₀_pair.continuousOn_fst
    have hint_ψ₀ := hint_sq_Ioc ψ₀ hψ₀_pair.continuousOn_fst
    have hint_y := hint_sq_Ioc y (isComplexSLPairOn_iff.mp hy₁).continuousOn_fst
    have htail_c : (1 + ‖lam₀ - lam‖ ^ 2) *
        ((∫ t in c₀..c, ‖φ₀ t‖ ^ 2 * w t) + (∫ t in c₀..c, ‖ψ₀ t‖ ^ 2 * w t)) ≤ 1 / 8 := by
      have hadd_Ioc : (∫ t in c₀..c, ‖φ₀ t‖ ^ 2 * w t) + (∫ t in c₀..c, ‖ψ₀ t‖ ^ 2 * w t) =
          ∫ t in Ioc c₀ c, (‖φ₀ t‖ ^ 2 + ‖ψ₀ t‖ ^ 2) * w t := by
        rw [intervalIntegral.integral_of_le hc₀c, intervalIntegral.integral_of_le hc₀c,
          ← integral_add hint_φ₀ hint_ψ₀]
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by ring
      have hsplit : (∫ t in Ioc a c₀, (‖φ₀ t‖ ^ 2 + ‖ψ₀ t‖ ^ 2) * w t) +
          (∫ t in Ioc c₀ c, (‖φ₀ t‖ ^ 2 + ‖ψ₀ t‖ ^ 2) * w t) =
          ∫ t in Ioc a c, (‖φ₀ t‖ ^ 2 + ‖ψ₀ t‖ ^ 2) * w t := by
        rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hsum_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_sturmInterval hc₀)))
          (hsum_int.mono_set hsub_Ioc), Ioc_union_Ioc_eq_Ioc hac₀ hc₀c]
      have hle_M : (∫ t in Ioc a c, (‖φ₀ t‖ ^ 2 + ‖ψ₀ t‖ ^ 2) * w t) ≤ M :=
        setIntegral_mono_set hsum_int (hw_pos.mono fun x hx ↦ mul_nonneg (by positivity) hx.le)
          (Eventually.of_forall (Ioc_subset_Icc_self.trans hsub_c))
      rw [hadd_Ioc]
      nlinarith [sq_nonneg ‖lam₀ - lam‖, hn₀]
    let Yc : ℝ := ∫ t in c₀..c, ‖y t‖ ^ 2 * w t
    have hYc_nonneg : 0 ≤ Yc := hI_nonneg y c₀ c hc₀c hc hc₀
    have hu_bound : ∀ x ∈ Icc c₀ c,
        ‖y a - ∫ t in a..x, ψ₀ t * ((lam₀ - lam) * (w t : ℂ) * y t)‖ ^ 2 ≤
          2 * C₁ ^ 2 + 2 * ‖lam₀ - lam‖ ^ 2 * (∫ t in c₀..c, ‖ψ₀ t‖ ^ 2 * w t) * Yc ∧
        ‖y₁ a + ∫ t in a..x, φ₀ t * ((lam₀ - lam) * (w t : ℂ) * y t)‖ ^ 2 ≤
          2 * C₂ ^ 2 + 2 * ‖lam₀ - lam‖ ^ 2 * (∫ t in c₀..c, ‖φ₀ t‖ ^ 2 * w t) * Yc := by
      intro x hx
      have hbound_one : ∀ (u : ℝ → ℂ) (hu_cont : ContinuousOn u (sturmInterval a b)),
          ‖∫ t in a..x, u t * ((lam₀ - lam) * (w t : ℂ) * y t)‖ ≤
            ‖lam₀ - lam‖ * (∫ t in a..c₀, ‖u t‖ * ‖y t‖ * w t) +
            ‖lam₀ - lam‖ * Real.sqrt ((∫ t in c₀..c, ‖u t‖ ^ 2 * w t) * Yc) :=
        fun u hu_cont ↦ by
        have hf_int := hint_f u hu_cont
        have hf_ac₀ : IntervalIntegrable (fun t ↦ u t * ((lam₀ - lam) * (w t : ℂ) * y t))
            volume a c₀ := (intervalIntegrable_iff_integrableOn_Icc_of_le hac₀).mpr
          (hf_int.mono_set (Icc_subset_Icc_right hc₀c))
        have hf_c₀x : IntervalIntegrable (fun t ↦ u t * ((lam₀ - lam) * (w t : ℂ) * y t))
            volume c₀ x := (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
          (hf_int.mono_set (fun t ht ↦ ⟨hac₀.trans ht.1, ht.2.trans hx.2⟩))
        rw [← intervalIntegral.integral_add_adjacent_intervals hf_ac₀ hf_c₀x]
        have hnorm_ae : ∀ α β : ℝ, α ≤ β → Icc α β ⊆ Icc a c →
            ‖∫ t in α..β, u t * ((lam₀ - lam) * (w t : ℂ) * y t)‖ ≤
              ‖lam₀ - lam‖ * ∫ t in α..β, ‖u t‖ * ‖y t‖ * w t := fun α β hαβ hsub' ↦ by
          have hle1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hαβ
            (f := fun t ↦ u t * ((lam₀ - lam) * (w t : ℂ) * y t))
          have hcongr : (∫ t in α..β, ‖u t * ((lam₀ - lam) * (w t : ℂ) * y t)‖) =
              ‖lam₀ - lam‖ * ∫ t in α..β, ‖u t‖ * ‖y t‖ * w t := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr_ae ?_
            have hsub_uIoc : uIoc α β ⊆ sturmInterval a b := by
              rw [uIoc_of_le hαβ]; exact (Ioc_subset_Icc_self.trans hsub').trans hsub_c
            filter_upwards [(ae_restrict_iff' (measurableSet_sturmInterval a b)).mp hw_pos]
              with t hwt ht
            have hwt' : 0 < w t := hwt (hsub_uIoc ht)
            simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hwt'.le]; ring
          linarith
        have h1 := hnorm_ae a c₀ hac₀ (Icc_subset_Icc_right hc₀c)
        have h2 := hnorm_ae c₀ x hx.1 (fun t ht ↦ ⟨hac₀.trans ht.1, ht.2.trans hx.2⟩)
        have h3 : (∫ t in c₀..x, ‖u t‖ * ‖y t‖ * w t) ≤
            ∫ t in c₀..c, ‖u t‖ * ‖y t‖ * w t := by
          rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hc₀c]
          exact setIntegral_mono_set
            ((hint_prod u y hu_cont (isComplexSLPairOn_iff.mp hy₁).continuousOn_fst).mono_set
              (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hac₀)))
            ((ae_restrict_of_ae_restrict_of_subset hsub_Ioc hw_pos).mono fun t ht ↦
              mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ht.le)
            (Eventually.of_forall (Ioc_subset_Ioc_right hx.2))
        have hcs := cauchy_schwarz_weighted_Ioc hc₀c
          ((ae_restrict_of_ae_restrict_of_subset hsub_Ioc hw_pos).mono fun _ h ↦ h.le)
          (hint_sq_Ioc u hu_cont) hint_y
          ((hint_prod u y hu_cont (isComplexSLPairOn_iff.mp hy₁).continuousOn_fst).mono_set
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hac₀)))
        have h4 : (∫ t in c₀..c, ‖u t‖ * ‖y t‖ * w t) ≤
            Real.sqrt ((∫ t in c₀..c, ‖u t‖ ^ 2 * w t) * Yc) :=
          Real.le_sqrt_of_sq_le hcs
        calc ‖(∫ t in a..c₀, u t * ((lam₀ - lam) * (w t : ℂ) * y t)) +
              ∫ t in c₀..x, u t * ((lam₀ - lam) * (w t : ℂ) * y t)‖
            ≤ ‖∫ t in a..c₀, u t * ((lam₀ - lam) * (w t : ℂ) * y t)‖ +
              ‖∫ t in c₀..x, u t * ((lam₀ - lam) * (w t : ℂ) * y t)‖ := norm_add_le _ _
          _ ≤ ‖lam₀ - lam‖ * (∫ t in a..c₀, ‖u t‖ * ‖y t‖ * w t) +
              ‖lam₀ - lam‖ * Real.sqrt ((∫ t in c₀..c, ‖u t‖ ^ 2 * w t) * Yc) := by
            nlinarith [norm_nonneg (lam₀ - lam)]
      have hsq_add : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B → (A + B) ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 :=
        fun A B _ _ ↦ by nlinarith [sq_nonneg (A - B)]
      have hC₁_nn : 0 ≤ C₁ := by
        have hi : 0 ≤ ∫ t in a..c₀, ‖ψ₀ t‖ * ‖y t‖ * w t :=
          intervalIntegral.integral_nonneg_of_ae_restrict hac₀
            ((ae_restrict_of_ae_restrict_of_subset (Icc_subset_sturmInterval hc₀) hw_pos).mono
              fun t ht ↦ mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ht.le)
        dsimp only [C₁]; positivity
      have hC₂_nn : 0 ≤ C₂ := by
        have hi : 0 ≤ ∫ t in a..c₀, ‖φ₀ t‖ * ‖y t‖ * w t :=
          intervalIntegral.integral_nonneg_of_ae_restrict hac₀
            ((ae_restrict_of_ae_restrict_of_subset (Icc_subset_sturmInterval hc₀) hw_pos).mono
              fun t ht ↦ mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ht.le)
        dsimp only [C₂]; positivity
      refine ⟨?_, ?_⟩
      · have hle : ‖y a - ∫ t in a..x, ψ₀ t * ((lam₀ - lam) * (w t : ℂ) * y t)‖ ≤
            C₁ + ‖lam₀ - lam‖ * Real.sqrt ((∫ t in c₀..c, ‖ψ₀ t‖ ^ 2 * w t) * Yc) := by
          calc ‖y a - ∫ t in a..x, ψ₀ t * ((lam₀ - lam) * (w t : ℂ) * y t)‖
              ≤ ‖y a‖ + ‖∫ t in a..x, ψ₀ t * ((lam₀ - lam) * (w t : ℂ) * y t)‖ := norm_sub_le _ _
            _ ≤ C₁ + ‖lam₀ - lam‖ * Real.sqrt ((∫ t in c₀..c, ‖ψ₀ t‖ ^ 2 * w t) * Yc) := by
              linarith [hbound_one ψ₀ hψ₀_pair.continuousOn_fst]
        have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hle
        have hsqrt_sq : (‖lam₀ - lam‖ * Real.sqrt ((∫ t in c₀..c, ‖ψ₀ t‖ ^ 2 * w t) * Yc)) ^ 2 =
            ‖lam₀ - lam‖ ^ 2 * ((∫ t in c₀..c, ‖ψ₀ t‖ ^ 2 * w t) * Yc) := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (hI_nonneg ψ₀ c₀ c hc₀c hc hc₀) hYc_nonneg)]
        have h2 := hsq_add C₁ (‖lam₀ - lam‖ * Real.sqrt ((∫ t in c₀..c, ‖ψ₀ t‖ ^ 2 * w t) * Yc))
          hC₁_nn (by positivity)
        linarith
      · have hle : ‖y₁ a + ∫ t in a..x, φ₀ t * ((lam₀ - lam) * (w t : ℂ) * y t)‖ ≤
            C₂ + ‖lam₀ - lam‖ * Real.sqrt ((∫ t in c₀..c, ‖φ₀ t‖ ^ 2 * w t) * Yc) := by
          calc ‖y₁ a + ∫ t in a..x, φ₀ t * ((lam₀ - lam) * (w t : ℂ) * y t)‖
              ≤ ‖y₁ a‖ + ‖∫ t in a..x, φ₀ t * ((lam₀ - lam) * (w t : ℂ) * y t)‖ := norm_add_le _ _
            _ ≤ C₂ + ‖lam₀ - lam‖ * Real.sqrt ((∫ t in c₀..c, ‖φ₀ t‖ ^ 2 * w t) * Yc) := by
              linarith [hbound_one φ₀ hφ₀_pair.continuousOn_fst]
        have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hle
        have hsqrt_sq : (‖lam₀ - lam‖ * Real.sqrt ((∫ t in c₀..c, ‖φ₀ t‖ ^ 2 * w t) * Yc)) ^ 2 =
            ‖lam₀ - lam‖ ^ 2 * ((∫ t in c₀..c, ‖φ₀ t‖ ^ 2 * w t) * Yc) := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (hI_nonneg φ₀ c₀ c hc₀c hc hc₀) hYc_nonneg)]
        have h2 := hsq_add C₂ (‖lam₀ - lam‖ * Real.sqrt ((∫ t in c₀..c, ‖φ₀ t‖ ^ 2 * w t) * Yc))
          hC₂_nn (by positivity)
        linarith
    have hpt_ae : ∀ᵐ x ∂volume.restrict (Ioc c₀ c),
        ‖y x‖ ^ 2 * w x ≤
          (4 * C₁ ^ 2 + 4 * ‖lam₀ - lam‖ ^ 2 * (∫ t in c₀..c, ‖ψ₀ t‖ ^ 2 * w t) * Yc) *
            (‖φ₀ x‖ ^ 2 * w x) +
          (4 * C₂ ^ 2 + 4 * ‖lam₀ - lam‖ ^ 2 * (∫ t in c₀..c, ‖φ₀ t‖ ^ 2 * w t) * Yc) *
            (‖ψ₀ x‖ ^ 2 * w x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae_restrict_of_subset hsub_Ioc hw_pos] with x hx hwx
      have hx_Icc : x ∈ Icc c₀ c := Ioc_subset_Icc_self hx
      have hvop := (eq_variationOfParameters_complexQuasiDerivBasis hp hs₀ hf_loc hy_shift
        (hsub_c₀c hx_Icc)).1
      obtain ⟨hu1, hu2⟩ := hu_bound x hx_Icc
      have hy_sq : ‖y x‖ ^ 2 ≤
          2 * ‖y a - ∫ t in a..x, ψ₀ t * ((lam₀ - lam) * (w t : ℂ) * y t)‖ ^ 2 * ‖φ₀ x‖ ^ 2 +
          2 * ‖y₁ a + ∫ t in a..x, φ₀ t * ((lam₀ - lam) * (w t : ℂ) * y t)‖ ^ 2 * ‖ψ₀ x‖ ^ 2 := by
        rw [hvop]
        have htri := norm_add_le
          ((y a - ∫ t in a..x, ψ₀ t * ((lam₀ - lam) * (w t : ℂ) * y t)) * φ₀ x)
          ((y₁ a + ∫ t in a..x, φ₀ t * ((lam₀ - lam) * (w t : ℂ) * y t)) * ψ₀ x)
        simp only [norm_mul] at htri
        have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri
        nlinarith [sq_nonneg
          (‖y a - ∫ t in a..x, ψ₀ t * ((lam₀ - lam) * (w t : ℂ) * y t)‖ * ‖φ₀ x‖ -
            ‖y₁ a + ∫ t in a..x, φ₀ t * ((lam₀ - lam) * (w t : ℂ) * y t)‖ * ‖ψ₀ x‖)]
      have h1 : ‖y a - ∫ t in a..x, ψ₀ t * ((lam₀ - lam) * (w t : ℂ) * y t)‖ ^ 2 * ‖φ₀ x‖ ^ 2 ≤
          (2 * C₁ ^ 2 + 2 * ‖lam₀ - lam‖ ^ 2 * (∫ t in c₀..c, ‖ψ₀ t‖ ^ 2 * w t) * Yc) *
            ‖φ₀ x‖ ^ 2 := mul_le_mul_of_nonneg_right hu1 (sq_nonneg _)
      have h2 : ‖y₁ a + ∫ t in a..x, φ₀ t * ((lam₀ - lam) * (w t : ℂ) * y t)‖ ^ 2 * ‖ψ₀ x‖ ^ 2 ≤
          (2 * C₂ ^ 2 + 2 * ‖lam₀ - lam‖ ^ 2 * (∫ t in c₀..c, ‖φ₀ t‖ ^ 2 * w t) * Yc) *
            ‖ψ₀ x‖ ^ 2 := mul_le_mul_of_nonneg_right hu2 (sq_nonneg _)
      have h3 : ‖y x‖ ^ 2 ≤
          (4 * C₁ ^ 2 + 4 * ‖lam₀ - lam‖ ^ 2 * (∫ t in c₀..c, ‖ψ₀ t‖ ^ 2 * w t) * Yc) *
            ‖φ₀ x‖ ^ 2 +
          (4 * C₂ ^ 2 + 4 * ‖lam₀ - lam‖ ^ 2 * (∫ t in c₀..c, ‖φ₀ t‖ ^ 2 * w t) * Yc) *
            ‖ψ₀ x‖ ^ 2 := by linarith
      exact (mul_le_mul_of_nonneg_right h3 hwx.le).trans_eq (by ring)
    have hint_le := setIntegral_mono_ae_restrict hint_y
      ((hint_φ₀.const_mul _).add (hint_ψ₀.const_mul _)) hpt_ae
    dsimp only [Pi.add_apply] at hint_le
    have hadd := integral_add (hint_φ₀.const_mul
        (4 * C₁ ^ 2 + 4 * ‖lam₀ - lam‖ ^ 2 * (∫ t in c₀..c, ‖ψ₀ t‖ ^ 2 * w t) * Yc))
      (hint_ψ₀.const_mul
        (4 * C₂ ^ 2 + 4 * ‖lam₀ - lam‖ ^ 2 * (∫ t in c₀..c, ‖φ₀ t‖ ^ 2 * w t) * Yc))
    rw [hadd, integral_const_mul, integral_const_mul, ← intervalIntegral.integral_of_le hc₀c,
      ← intervalIntegral.integral_of_le hc₀c, ← intervalIntegral.integral_of_le hc₀c] at hint_le
    let Aφ : ℝ := ∫ t in c₀..c, ‖φ₀ t‖ ^ 2 * w t
    let Aψ : ℝ := ∫ t in c₀..c, ‖ψ₀ t‖ ^ 2 * w t
    have hAφ_nn : 0 ≤ Aφ := hI_nonneg φ₀ c₀ c hc₀c hc hc₀
    have hAψ_nn : 0 ≤ Aψ := hI_nonneg ψ₀ c₀ c hc₀c hc hc₀
    have hAφ_le : Aφ ≤ M := by
      rw [show Aφ = ∫ t in Ioc c₀ c, ‖φ₀ t‖ ^ 2 * w t from intervalIntegral.integral_of_le hc₀c]
      exact (setIntegral_mono_ae_restrict hint_φ₀ (hsum_int.mono_set hsub_Ioc)
        ((ae_restrict_of_ae_restrict_of_subset hsub_Ioc hw_pos).mono fun x hx ↦ by
          nlinarith [sq_nonneg ‖ψ₀ x‖, hx.le])).trans
        (setIntegral_mono_set hsum_int (hw_pos.mono fun x hx ↦ mul_nonneg (by positivity) hx.le)
          (Eventually.of_forall hsub_Ioc))
    have hAψ_le : Aψ ≤ M := by
      rw [show Aψ = ∫ t in Ioc c₀ c, ‖ψ₀ t‖ ^ 2 * w t from intervalIntegral.integral_of_le hc₀c]
      exact (setIntegral_mono_ae_restrict hint_ψ₀ (hsum_int.mono_set hsub_Ioc)
        ((ae_restrict_of_ae_restrict_of_subset hsub_Ioc hw_pos).mono fun x hx ↦ by
          nlinarith [sq_nonneg ‖φ₀ x‖, hx.le])).trans
        (setIntegral_mono_set hsum_int (hw_pos.mono fun x hx ↦ mul_nonneg (by positivity) hx.le)
          (Eventually.of_forall hsub_Ioc))
    have hprod_le : 8 * ‖lam₀ - lam‖ ^ 2 * Aψ * Aφ ≤ 1 / 2 := by
      have h1 : Aφ + Aψ ≤ 1 / 8 := by nlinarith [htail_c, sq_nonneg ‖lam₀ - lam‖]
      have h2 : ‖lam₀ - lam‖ ^ 2 * (Aφ + Aψ) ≤ 1 / 8 := by nlinarith [htail_c]
      have h3 : Aφ ≤ 1 / 8 := by linarith
      have h4 : ‖lam₀ - lam‖ ^ 2 * Aψ ≤ 1 / 8 := by nlinarith [sq_nonneg ‖lam₀ - lam‖]
      nlinarith [sq_nonneg ‖lam₀ - lam‖]
    change Yc ≤ (4 * C₁ ^ 2 + 4 * ‖lam₀ - lam‖ ^ 2 * Aψ * Yc) * Aφ +
      (4 * C₂ ^ 2 + 4 * ‖lam₀ - lam‖ ^ 2 * Aφ * Yc) * Aψ at hint_le
    nlinarith [sq_nonneg C₁, sq_nonneg C₂]
  refine (memWeightedL2On_iff_bddAbove_intervalIntegral_of_continuousOn
    (fun n ↦ (hc_mem n).2) hc_tend (hw_pos.mono fun _ h ↦ h.le) hw_loc
    (isComplexSLPairOn_iff.mp hy₁).continuousOn_fst).mpr ?_
  refine ⟨(∫ t in a..c₀, ‖y t‖ ^ 2 * w t) + 8 * (C₁ ^ 2 + C₂ ^ 2) * M, fun _ ⟨n, hn⟩ ↦ ?_⟩
  rw [← hn]
  rcases le_or_gt (cseq n) c₀ with hle | hgt
  · have hsub_Ioc : Ioc a (cseq n) ⊆ Ioc a c₀ := Ioc_subset_Ioc_right hle
    have hint_c₀ : IntegrableOn (fun t ↦ ‖y t‖ ^ 2 * w t) (Ioc a c₀) volume := by
      have hw_c₀ := (locallyIntegrableOn_sturmInterval_iff_Icc.mp hw_loc) c₀ hc₀
      have hcont : ContinuousOn (fun t ↦ ‖y t‖ ^ 2) (Icc a c₀) :=
        ((isComplexSLPairOn_iff.mp hy₁).continuousOn_fst.mono
          (Icc_subset_sturmInterval hc₀)).norm.pow 2
      have h_icc : IntegrableOn (fun t ↦ ‖y t‖ ^ 2 * w t) (Icc a c₀) volume := by
        simpa only [mul_comm] using hw_c₀.continuousOn_mul hcont isCompact_Icc
      exact h_icc.mono_set Ioc_subset_Icc_self
    have hle_int : (∫ t in a..cseq n, ‖y t‖ ^ 2 * w t) ≤ ∫ t in a..c₀, ‖y t‖ ^ 2 * w t := by
      rw [intervalIntegral.integral_of_le (hc_mem n).1.le, intervalIntegral.integral_of_le hac₀]
      exact setIntegral_mono_set hint_c₀
        ((ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Icc_self.trans (Icc_subset_sturmInterval hc₀)) hw_pos).mono fun x hx ↦
            mul_nonneg (sq_nonneg _) hx.le)
        (Eventually.of_forall hsub_Ioc)
    nlinarith [sq_nonneg C₁, sq_nonneg C₂, hM_nonneg]
  · have hw_cn := (locallyIntegrableOn_sturmInterval_iff_Icc.mp hw_loc) (cseq n) (hc_mem n).2
    have hcont : ContinuousOn (fun t ↦ ‖y t‖ ^ 2) (Icc a (cseq n)) :=
      ((isComplexSLPairOn_iff.mp hy₁).continuousOn_fst.mono
        (Icc_subset_sturmInterval (hc_mem n).2)).norm.pow 2
    have hint_cn : IntegrableOn (fun t ↦ ‖y t‖ ^ 2 * w t) (Icc a (cseq n)) volume := by
      simpa only [mul_comm] using hw_cn.continuousOn_mul hcont isCompact_Icc
    have hsplit : (∫ t in a..cseq n, ‖y t‖ ^ 2 * w t) =
        (∫ t in a..c₀, ‖y t‖ ^ 2 * w t) + ∫ t in c₀..cseq n, ‖y t‖ ^ 2 * w t :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hac₀).mpr
          (hint_cn.mono_set (Icc_subset_Icc_right hgt.le)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hgt.le).mpr
          (hint_cn.mono_set (Icc_subset_Icc_left hac₀)))).symm
    linarith [hbound_c (cseq n) (hc_mem n).2 hgt.le]

/-- **Global finite-Sims-energy spectral-parameter invariance across `ℂ`**: if `(θ, K)` is
admissible and every solution at `lam₀` has finite Sims energy, then every solution at every
`lam : ℂ` has finite Sims energy. -/
theorem forall_hasFiniteSimsEnergyOn_of_exists {p q : ℝ → ℂ} {w : ℝ → ℝ} {E : Set ℝ}
    {θ : ℝ} {K : ℂ} {a : ℝ} {b : WithTop ℝ} (hab : (a : WithTop ℝ) < b)
    (hp : LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (sturmInterval a b) volume)
    (hq : LocallyIntegrableOn q (sturmInterval a b) volume)
    (hw_loc : LocallyIntegrableOn w (sturmInterval a b) volume)
    (hS : IsAdmissibleSeparatingPair p q w E θ K)
    (hE_ae : ∀ᵐ x ∂volume.restrict (sturmInterval a b), x ∈ E)
    (hw_pos : ∀ᵐ x ∂volume.restrict (sturmInterval a b), 0 < w x)
    {lam₀ : ℂ}
    (h₀ : ∀ y : ℝ → ℂ, IsComplexSLSolOn p q w lam₀ a b y → HasFiniteSimsEnergyOn p q w θ K a b y)
    (lam : ℂ) (y : ℝ → ℂ) (hy : IsComplexSLSolOn p q w lam a b y) :
    HasFiniteSimsEnergyOn p q w θ K a b y := by
  let s₀ : ℝ → ℂ := fun x ↦ q x - (w x : ℂ) * lam₀
  let φ₀ := complexQuasiDerivBasis₁ p s₀ a
  let ψ₀ := complexQuasiDerivBasis₂ p s₀ a
  have hs₀ := locallyIntegrableOn_sub_ofReal_mul hq hw_loc lam₀
  have hφ₀_pair := isComplexQuasiDerivPairOn_complexQuasiDerivBasis₁ hp hs₀
  have hψ₀_pair := isComplexQuasiDerivPairOn_complexQuasiDerivBasis₂ hp hs₀
  obtain ⟨_, hφ₀_p, hφ₀_q, hφ₀_L2⟩ := hasFiniteSimsEnergyOn_iff.mp
    (h₀ φ₀ (isComplexSLSolOn_iff.mpr ⟨_, hφ₀_pair⟩))
  obtain ⟨_, hψ₀_p, hψ₀_q, hψ₀_L2⟩ := hasFiniteSimsEnergyOn_iff.mp
    (h₀ ψ₀ (isComplexSLSolOn_iff.mpr ⟨_, hψ₀_pair⟩))
  have hy_L2 : MemWeightedL2On w a b y :=
    forall_memWeightedL2On_of_exists hab hp hq hw_loc hw_pos
      (fun z hz ↦ (h₀ z hz).memWeightedL2On) lam y hy
  obtain ⟨y₁, hy₁⟩ := isComplexSLSolOn_iff_exists_isComplexSLPairOn.mp hy
  have hy_shift := hy₁.to_inhomogeneous_shift (lam₀ := lam₀)
  have hf_loc := locallyIntegrableOn_shift_weight_mul hw_loc
    (isComplexSLPairOn_iff.mp hy₁).continuousOn_fst (lam₀ - lam)
  let u₁ : ℝ → ℂ := fun x ↦ y a - ∫ t in a..x, ψ₀ t * ((lam₀ - lam) * (w t : ℂ) * y t)
  let u₂ : ℝ → ℂ := fun x ↦ y₁ a + ∫ t in a..x, φ₀ t * ((lam₀ - lam) * (w t : ℂ) * y t)
  let B : ℝ := max
    (‖y a‖ + ‖lam₀ - lam‖ * ((∫ t in sturmInterval a b, ‖ψ₀ t‖ ^ 2 * w t) +
      (∫ t in sturmInterval a b, ‖y t‖ ^ 2 * w t)))
    (‖y₁ a‖ + ‖lam₀ - lam‖ * ((∫ t in sturmInterval a b, ‖φ₀ t‖ ^ 2 * w t) +
      (∫ t in sturmInterval a b, ‖y t‖ ^ 2 * w t)))
  have hu_le : ∀ x ∈ sturmInterval a b, ‖u₁ x‖ ≤ B ∧ ‖u₂ x‖ ≤ B := by
    intro x hx
    have hax := (mem_sturmInterval.mp hx).1
    have hbound_int : ∀ (v : ℝ → ℂ), ContinuousOn v (sturmInterval a b) →
        MemWeightedL2On w a b v →
        ‖∫ t in a..x, v t * ((lam₀ - lam) * (w t : ℂ) * y t)‖ ≤
          ‖lam₀ - lam‖ * ((∫ t in sturmInterval a b, ‖v t‖ ^ 2 * w t) +
            (∫ t in sturmInterval a b, ‖y t‖ ^ 2 * w t)) := fun v hv_cont hv_L2 ↦ by
      have hle1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hax
        (f := fun t ↦ v t * ((lam₀ - lam) * (w t : ℂ) * y t))
      have hsub := Ioc_subset_Icc_self.trans (Icc_subset_sturmInterval hx)
      have hcongr : (∫ t in a..x, ‖v t * ((lam₀ - lam) * (w t : ℂ) * y t)‖) =
          ‖lam₀ - lam‖ * ∫ t in Ioc a x, ‖v t‖ * ‖y t‖ * w t := by
        rw [intervalIntegral.integral_of_le hax, ← integral_const_mul]
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp
          (ae_restrict_of_ae_restrict_of_subset hsub hw_pos)] with t hwt ht
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwt ht).le]; ring
      have hprod_int : IntegrableOn (fun t ↦ ‖v t‖ * ‖y t‖ * w t) (Ioc a x) volume := by
        have hw_x := (locallyIntegrableOn_sturmInterval_iff_Icc.mp hw_loc) x hx
        have hcont : ContinuousOn (fun t ↦ ‖v t‖ * ‖y t‖) (Icc a x) :=
          ((hv_cont.mono (Icc_subset_sturmInterval hx)).norm).mul
            (((isComplexSLPairOn_iff.mp hy₁).continuousOn_fst.mono
              (Icc_subset_sturmInterval hx)).norm)
        have h_icc : IntegrableOn (fun t ↦ ‖v t‖ * ‖y t‖ * w t) (Icc a x) volume := by
          simpa only [mul_comm] using hw_x.continuousOn_mul hcont isCompact_Icc
        exact h_icc.mono_set Ioc_subset_Icc_self
      have hsum_L2 : IntegrableOn (fun t ↦ ‖v t‖ ^ 2 * w t + ‖y t‖ ^ 2 * w t)
          (sturmInterval a b) volume :=
        (memWeightedL2On_iff.mp hv_L2).add (memWeightedL2On_iff.mp hy_L2)
      have hAM : (∫ t in Ioc a x, ‖v t‖ * ‖y t‖ * w t) ≤
          ∫ t in sturmInterval a b, (‖v t‖ ^ 2 * w t + ‖y t‖ ^ 2 * w t) :=
        (setIntegral_mono_ae_restrict hprod_int (hsum_L2.mono_set hsub)
          ((ae_restrict_of_ae_restrict_of_subset hsub hw_pos).mono fun t hwt ↦ by
            dsimp only
            have hv0 := norm_nonneg (v t)
            have hy0 := norm_nonneg (y t)
            have hw0 := hwt.le
            nlinarith [sq_nonneg (‖v t‖ - ‖y t‖)])).trans
          (setIntegral_mono_set hsum_L2
            (hw_pos.mono fun t hwt ↦ by positivity) (Eventually.of_forall hsub))
      have hadd := integral_add (memWeightedL2On_iff.mp hv_L2) (memWeightedL2On_iff.mp hy_L2)
      rw [hadd] at hAM
      nlinarith [norm_nonneg (lam₀ - lam)]
    refine ⟨?_, ?_⟩
    · dsimp only [u₁]
      have hsub_le : ‖y a - ∫ t in a..x, ψ₀ t * ((lam₀ - lam) * (w t : ℂ) * y t)‖ ≤
          ‖y a‖ + ‖lam₀ - lam‖ * ((∫ t in sturmInterval a b, ‖ψ₀ t‖ ^ 2 * w t) +
            (∫ t in sturmInterval a b, ‖y t‖ ^ 2 * w t)) := by
        linarith [norm_sub_le (y a) (∫ t in a..x, ψ₀ t * ((lam₀ - lam) * (w t : ℂ) * y t)),
          hbound_int ψ₀ hψ₀_pair.continuousOn_fst hψ₀_L2]
      exact hsub_le.trans (le_max_left _ _)
    · dsimp only [u₂]
      have hadd_le : ‖y₁ a + ∫ t in a..x, φ₀ t * ((lam₀ - lam) * (w t : ℂ) * y t)‖ ≤
          ‖y₁ a‖ + ‖lam₀ - lam‖ * ((∫ t in sturmInterval a b, ‖φ₀ t‖ ^ 2 * w t) +
            (∫ t in sturmInterval a b, ‖y t‖ ^ 2 * w t)) := by
        linarith [norm_add_le (y₁ a) (∫ t in a..x, φ₀ t * ((lam₀ - lam) * (w t : ℂ) * y t)),
          hbound_int φ₀ hφ₀_pair.continuousOn_fst hφ₀_L2]
      exact hadd_le.trans (le_max_right _ _)
  have hS_ae := ae_re_nonneg_of_isAdmissibleSeparatingPair hS hE_ae hw_pos
  have hmeas := measurableSet_sturmInterval a b
  have hy_meas : AEStronglyMeasurable y (volume.restrict (sturmInterval a b)) :=
    (isComplexSLPairOn_iff.mp hy₁).continuousOn_fst.aestronglyMeasurable hmeas
  let rotRe : ℂ →L[ℝ] ℝ := Complex.reCLM.comp
    (ContinuousLinearMap.mul ℝ ℂ (Complex.exp ((θ : ℂ) * Complex.I)))
  have hdom_y : IntegrableOn
      (fun x ↦ (Complex.exp ((θ : ℂ) * Complex.I) * (q x - (w x : ℂ) * K)).re * ‖y x‖ ^ 2)
      (sturmInterval a b) volume := by
    have hMaj : IntegrableOn
        (fun x ↦ (2 * B ^ 2) *
          ((Complex.exp ((θ : ℂ) * Complex.I) * (q x - (w x : ℂ) * K)).re * ‖φ₀ x‖ ^ 2 +
            (Complex.exp ((θ : ℂ) * Complex.I) * (q x - (w x : ℂ) * K)).re * ‖ψ₀ x‖ ^ 2))
        (sturmInterval a b) volume :=
      (hφ₀_q.add hψ₀_q).const_mul (2 * B ^ 2)
    have hcoeff_meas : AEStronglyMeasurable
        (fun x ↦ (Complex.exp ((θ : ℂ) * Complex.I) * (q x - (w x : ℂ) * K)).re)
        (volume.restrict (sturmInterval a b)) :=
      rotRe.continuous.comp_aestronglyMeasurable
        (locallyIntegrableOn_sub_ofReal_mul hq hw_loc K).aestronglyMeasurable
    refine hMaj.mono' (hcoeff_meas.mul ((hy_meas.norm).pow 2)) ?_
    filter_upwards [ae_restrict_mem hmeas, hS_ae] with x hx hSx
    have hvop := (eq_variationOfParameters_complexQuasiDerivBasis hp hs₀ hf_loc hy_shift hx).1
    obtain ⟨hu1, hu2⟩ := hu_le x hx
    have hB_nn : 0 ≤ B := (norm_nonneg (u₁ x)).trans hu1
    have hy_sq : ‖y x‖ ^ 2 ≤ 2 * B ^ 2 * (‖φ₀ x‖ ^ 2 + ‖ψ₀ x‖ ^ 2) := by
      rw [hvop]
      have htri : ‖u₁ x * φ₀ x + u₂ x * ψ₀ x‖ ≤ B * ‖φ₀ x‖ + B * ‖ψ₀ x‖ := by
        calc ‖u₁ x * φ₀ x + u₂ x * ψ₀ x‖ ≤ ‖u₁ x‖ * ‖φ₀ x‖ + ‖u₂ x‖ * ‖ψ₀ x‖ := by
              simpa only [norm_mul] using norm_add_le (u₁ x * φ₀ x) (u₂ x * ψ₀ x)
          _ ≤ B * ‖φ₀ x‖ + B * ‖ψ₀ x‖ :=
              add_le_add (mul_le_mul_of_nonneg_right hu1 (norm_nonneg _))
                (mul_le_mul_of_nonneg_right hu2 (norm_nonneg _))
      have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri
      nlinarith [sq_nonneg (B * ‖φ₀ x‖ - B * ‖ψ₀ x‖)]
    rw [Real.norm_of_nonneg (mul_nonneg hSx.2 (sq_nonneg _))]
    nlinarith [hSx.2]
  have hdom_dy : IntegrableOn
      (fun x ↦ (Complex.exp ((θ : ℂ) * Complex.I) * p x).re * ‖deriv y x‖ ^ 2)
      (sturmInterval a b) volume := by
    have hMaj : IntegrableOn
        (fun x ↦ (2 * B ^ 2) *
          ((Complex.exp ((θ : ℂ) * Complex.I) * p x).re * ‖deriv φ₀ x‖ ^ 2 +
            (Complex.exp ((θ : ℂ) * Complex.I) * p x).re * ‖deriv ψ₀ x‖ ^ 2))
        (sturmInterval a b) volume :=
      (hφ₀_p.add hψ₀_p).const_mul (2 * B ^ 2)
    have hp_meas : AEStronglyMeasurable
        (fun x ↦ (Complex.exp ((θ : ℂ) * Complex.I) * p x).re)
        (volume.restrict (sturmInterval a b)) := by
      have hp_eq : p =ᵐ[volume.restrict (sturmInterval a b)] fun x ↦ ((p x)⁻¹)⁻¹ :=
        Eventually.of_forall fun x ↦ (inv_inv (p x)).symm
      have hp_m : AEStronglyMeasurable p (volume.restrict (sturmInterval a b)) :=
        hp.aestronglyMeasurable.aemeasurable.inv.aestronglyMeasurable.congr hp_eq.symm
      exact rotRe.continuous.comp_aestronglyMeasurable hp_m
    refine hMaj.mono'
      (hp_meas.mul (((measurable_deriv (f := y)).aestronglyMeasurable.norm).pow 2)) ?_
    filter_upwards [ae_restrict_mem hmeas, hS_ae, (isComplexSLPairOn_iff.mp hy₁).ae_deriv_fst,
      hφ₀_pair.ae_deriv_fst, hψ₀_pair.ae_deriv_fst] with x hx hSx hdy hdφ hdψ
    have hvop₁ := (eq_variationOfParameters_complexQuasiDerivBasis hp hs₀ hf_loc hy_shift hx).2
    obtain ⟨hu1, hu2⟩ := hu_le x hx
    have hB_nn : 0 ≤ B := (norm_nonneg (u₁ x)).trans hu1
    have hdy_eq : deriv y x = u₁ x * deriv φ₀ x + u₂ x * deriv ψ₀ x := by
      rw [hdy, hdφ, hdψ, hvop₁]; ring
    have hdy_sq : ‖deriv y x‖ ^ 2 ≤ 2 * B ^ 2 * (‖deriv φ₀ x‖ ^ 2 + ‖deriv ψ₀ x‖ ^ 2) := by
      rw [hdy_eq]
      have htri : ‖u₁ x * deriv φ₀ x + u₂ x * deriv ψ₀ x‖ ≤
          B * ‖deriv φ₀ x‖ + B * ‖deriv ψ₀ x‖ := by
        calc ‖u₁ x * deriv φ₀ x + u₂ x * deriv ψ₀ x‖
            ≤ ‖u₁ x‖ * ‖deriv φ₀ x‖ + ‖u₂ x‖ * ‖deriv ψ₀ x‖ := by
              simpa only [norm_mul] using norm_add_le (u₁ x * deriv φ₀ x) (u₂ x * deriv ψ₀ x)
          _ ≤ B * ‖deriv φ₀ x‖ + B * ‖deriv ψ₀ x‖ :=
              add_le_add (mul_le_mul_of_nonneg_right hu1 (norm_nonneg _))
                (mul_le_mul_of_nonneg_right hu2 (norm_nonneg _))
      have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr htri
      nlinarith [sq_nonneg (B * ‖deriv φ₀ x‖ - B * ‖deriv ψ₀ x‖)]
    rw [Real.norm_of_nonneg (mul_nonneg hSx.1 (sq_nonneg _))]
    nlinarith [hSx.1]
  exact hasFiniteSimsEnergyOn_iff.mpr
    ⟨(isComplexSLPairOn_iff.mp hy₁).locallyAbsolutelyContinuousOn_fst, hdom_dy, hdom_y, hy_L2⟩

end GlobalInvariance

/-! ### 2. Half-plane invariance, real-coefficient collapse, and concrete witness -/

section HalfPlaneAndRealWeyl

/-- Spectral-parameter invariance of `ODE.IsSimsLimitCircle` across
`ODE.separatingHalfPlane θ K`. -/
theorem isSimsLimitCircle_iff_of_mem_separatingHalfPlane {p q : ℝ → ℂ} {w : ℝ → ℝ} {E : Set ℝ}
    {θ : ℝ} {K lam₁ lam₂ : ℂ} {a : ℝ} {b : WithTop ℝ} (hab : (a : WithTop ℝ) < b)
    (hp : LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (sturmInterval a b) volume)
    (hq : LocallyIntegrableOn q (sturmInterval a b) volume)
    (hw_loc : LocallyIntegrableOn w (sturmInterval a b) volume)
    (hS : IsAdmissibleSeparatingPair p q w E θ K)
    (hE_ae : ∀ᵐ x ∂volume.restrict (sturmInterval a b), x ∈ E)
    (hw_pos : ∀ᵐ x ∂volume.restrict (sturmInterval a b), 0 < w x) :
    IsSimsLimitCircle p q w θ K lam₁ a b ↔ IsSimsLimitCircle p q w θ K lam₂ a b :=
  ⟨fun h ↦ isSimsLimitCircle_iff.mpr fun z hz ↦
      forall_hasFiniteSimsEnergyOn_of_exists hab hp hq hw_loc hS hE_ae hw_pos
        (isSimsLimitCircle_iff.mp h) lam₂ z hz,
   fun h ↦ isSimsLimitCircle_iff.mpr fun z hz ↦
      forall_hasFiniteSimsEnergyOn_of_exists hab hp hq hw_loc hS hE_ae hw_pos
        (isSimsLimitCircle_iff.mp h) lam₁ z hz⟩

/-- Spectral-parameter invariance of `ODE.IsSimsLimitPointI` across
`ODE.separatingHalfPlane θ K`. -/
theorem isSimsLimitPointI_iff_of_mem_separatingHalfPlane {p q : ℝ → ℂ} {w : ℝ → ℝ} {E : Set ℝ}
    {θ : ℝ} {K lam₁ lam₂ : ℂ} {a : ℝ} {b : WithTop ℝ} (hab : (a : WithTop ℝ) < b)
    (hp : LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (sturmInterval a b) volume)
    (hp₀ : ∀ᵐ x ∂volume.restrict (sturmInterval a b), p x ≠ 0)
    (hq : LocallyIntegrableOn q (sturmInterval a b) volume)
    (hw_loc : LocallyIntegrableOn w (sturmInterval a b) volume)
    (hS : IsAdmissibleSeparatingPair p q w E θ K)
    (hlam₁ : lam₁ ∈ separatingHalfPlane θ K) (hlam₂ : lam₂ ∈ separatingHalfPlane θ K)
    (hE_ae : ∀ᵐ x ∂volume.restrict (sturmInterval a b), x ∈ E)
    (hw_pos : ∀ᵐ x ∂volume.restrict (sturmInterval a b), 0 < w x) :
    IsSimsLimitPointI p q w θ K lam₁ a b ↔ IsSimsLimitPointI p q w θ K lam₂ a b := by
  have hL2_equiv : (∀ z, IsComplexSLSolOn p q w lam₁ a b z → MemWeightedL2On w a b z) ↔
      (∀ z, IsComplexSLSolOn p q w lam₂ a b z → MemWeightedL2On w a b z) :=
    ⟨fun h z hz ↦ forall_memWeightedL2On_of_exists hab hp hq hw_loc hw_pos h lam₂ z hz,
     fun h z hz ↦ forall_memWeightedL2On_of_exists hab hp hq hw_loc hw_pos h lam₁ z hz⟩
  have hnot_allL2_iff : ∀ lam ∈ separatingHalfPlane θ K,
      IsSimsLimitPointI p q w θ K lam a b ↔
        ¬ (∀ z, IsComplexSLSolOn p q w lam a b z → MemWeightedL2On w a b z) := fun lam hlam ↦ by
    have htri := sims_trichotomy hab hp hp₀ hq hw_loc hS hlam hE_ae hw_pos
    have hhs := locallyIntegrableOn_sub_ofReal_mul hq hw_loc lam
    have hψ_sol : IsComplexSLSolOn p q w lam a b
        (complexQuasiDerivBasis₂ p (fun x ↦ q x - (w x : ℂ) * lam) a) :=
      isComplexSLSolOn_iff.mpr ⟨_, isComplexQuasiDerivPairOn_complexQuasiDerivBasis₂ hp hhs⟩
    constructor
    · intro hI hall
      exact (htri.1.mp hI).2 (hall _ hψ_sol)
    · intro hnot
      obtain ⟨k, hk, _⟩ := htri.2.2.2.2.2.2
      cases k with
      | limitPointI => exact hk
      | limitPointII => exact False.elim (hnot ((isSimsLimitPointII_iff.mp hk).1))
      | limitCircle =>
        exact False.elim (hnot fun z hz ↦ ((isSimsLimitCircle_iff.mp hk) z hz).memWeightedL2On)
  rw [hnot_allL2_iff lam₁ hlam₁, hnot_allL2_iff lam₂ hlam₂, hL2_equiv]

/-- Spectral-parameter invariance of `ODE.IsSimsLimitPointII` across
`ODE.separatingHalfPlane θ K`. -/
theorem isSimsLimitPointII_iff_of_mem_separatingHalfPlane {p q : ℝ → ℂ} {w : ℝ → ℝ} {E : Set ℝ}
    {θ : ℝ} {K lam₁ lam₂ : ℂ} {a : ℝ} {b : WithTop ℝ} (hab : (a : WithTop ℝ) < b)
    (hp : LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (sturmInterval a b) volume)
    (hp₀ : ∀ᵐ x ∂volume.restrict (sturmInterval a b), p x ≠ 0)
    (hq : LocallyIntegrableOn q (sturmInterval a b) volume)
    (hw_loc : LocallyIntegrableOn w (sturmInterval a b) volume)
    (hS : IsAdmissibleSeparatingPair p q w E θ K)
    (hlam₁ : lam₁ ∈ separatingHalfPlane θ K) (hlam₂ : lam₂ ∈ separatingHalfPlane θ K)
    (hE_ae : ∀ᵐ x ∂volume.restrict (sturmInterval a b), x ∈ E)
    (hw_pos : ∀ᵐ x ∂volume.restrict (sturmInterval a b), 0 < w x) :
    IsSimsLimitPointII p q w θ K lam₁ a b ↔ IsSimsLimitPointII p q w θ K lam₂ a b := by
  have hchar : ∀ lam ∈ separatingHalfPlane θ K,
      IsSimsLimitPointII p q w θ K lam a b ↔
        ¬ IsSimsLimitPointI p q w θ K lam a b ∧ ¬ IsSimsLimitCircle p q w θ K lam a b :=
    fun lam hlam ↦ by
    obtain ⟨k, hk, huniq⟩ := (sims_trichotomy hab hp hp₀ hq hw_loc hS hlam hE_ae hw_pos).2.2.2.2.2.2
    constructor
    · intro hII
      have hk_eq : k = .limitPointII := (huniq .limitPointII hII).symm
      refine ⟨fun hI ↦ ?_, fun hC ↦ ?_⟩
      · exact SimsEndpointCase.noConfusion ((huniq .limitPointI hI).trans hk_eq)
      · exact SimsEndpointCase.noConfusion ((huniq .limitCircle hC).trans hk_eq)
    · rintro ⟨hnI, hnC⟩
      cases k with
      | limitPointI => exact False.elim (hnI hk)
      | limitPointII => exact hk
      | limitCircle => exact False.elim (hnC hk)
  rw [hchar lam₁ hlam₁, hchar lam₂ hlam₂,
    isSimsLimitPointI_iff_of_mem_separatingHalfPlane
      hab hp hp₀ hq hw_loc hS hlam₁ hlam₂ hE_ae hw_pos,
    isSimsLimitCircle_iff_of_mem_separatingHalfPlane hab hp hq hw_loc hS hE_ae hw_pos]

/-- **Collapse of Limit Point II for real coefficients**: when `p.im = 0` and `q.im = 0` a.e. on
`[a, b)`, `(± π/2, 0)` are admissible separating pairs whose half-planes are the open upper and
lower half-planes, every `LocallyAbsolutelyContinuousOn` function in `L²_w([a, b))` has finite
Sims energy, and `IsSimsLimitPointII` cannot occur. -/
theorem not_isSimsLimitPointII_of_ae_im_eq_zero {p q : ℝ → ℂ} {w : ℝ → ℝ}
    {a : ℝ} {b : WithTop ℝ} (hab : (a : WithTop ℝ) < b)
    (hp : LocallyIntegrableOn (fun x ↦ (p x)⁻¹) (sturmInterval a b) volume)
    (hp₀ : ∀ᵐ x ∂volume.restrict (sturmInterval a b), p x ≠ 0)
    (hq : LocallyIntegrableOn q (sturmInterval a b) volume)
    (hw_loc : LocallyIntegrableOn w (sturmInterval a b) volume)
    (hw_pos : ∀ᵐ x ∂volume.restrict (sturmInterval a b), 0 < w x)
    (hp_real : ∀ᵐ x ∂volume.restrict (sturmInterval a b), (p x).im = 0)
    (hq_real : ∀ᵐ x ∂volume.restrict (sturmInterval a b), (q x).im = 0) :
    let E : Set ℝ := {x ∈ sturmInterval a b | 0 < w x ∧ (p x).im = 0 ∧ (q x).im = 0}
    (∀ᵐ x ∂volume.restrict (sturmInterval a b), x ∈ E) ∧
    IsAdmissibleSeparatingPair p q w E (Real.pi / 2) 0 ∧
    IsAdmissibleSeparatingPair p q w E (-(Real.pi / 2)) 0 ∧
    separatingHalfPlane (Real.pi / 2) 0 = {lam : ℂ | 0 < lam.im} ∧
    separatingHalfPlane (-(Real.pi / 2)) 0 = {lam : ℂ | lam.im < 0} ∧
    (∀ y : ℝ → ℂ, LocallyAbsolutelyContinuousOn y (sturmInterval a b) → MemWeightedL2On w a b y →
      HasFiniteSimsEnergyOn p q w (Real.pi / 2) 0 a b y ∧
      HasFiniteSimsEnergyOn p q w (-(Real.pi / 2)) 0 a b y) ∧
    (∀ lam : ℂ, 0 < lam.im →
      ¬ IsSimsLimitPointII p q w (Real.pi / 2) 0 lam a b ∧
      (IsSimsLimitPointI p q w (Real.pi / 2) 0 lam a b ∨
        IsSimsLimitCircle p q w (Real.pi / 2) 0 lam a b)) ∧
    (∀ lam : ℂ, lam.im < 0 →
      ¬ IsSimsLimitPointII p q w (-(Real.pi / 2)) 0 lam a b ∧
      (IsSimsLimitPointI p q w (-(Real.pi / 2)) 0 lam a b ∨
        IsSimsLimitCircle p q w (-(Real.pi / 2)) 0 lam a b)) := by
  let E : Set ℝ := {x ∈ sturmInterval a b | 0 < w x ∧ (p x).im = 0 ∧ (q x).im = 0}
  have hexp_pos : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
      Real.sin_pi_div_two]; simp
  have hexp_neg : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have hE_ae : ∀ᵐ x ∂volume.restrict (sturmInterval a b), x ∈ E := by
    filter_upwards [ae_restrict_mem (measurableSet_sturmInterval a b), hw_pos, hp_real, hq_real]
      with x hx hw hp' hq'
    exact ⟨hx, hw, hp', hq'⟩
  have hS_pos : IsAdmissibleSeparatingPair p q w E (Real.pi / 2) 0 := by
    rw [isAdmissibleSeparatingPair_iff_forall_mem fun _ hx ↦ by
      dsimp only [E, mem_ofPred_eq] at hx; exact hx.2.1]
    intro x hx
    dsimp only [E, mem_ofPred_eq] at hx
    rw [hexp_pos]; simp [hx.2.2.1, hx.2.2.2]
  have hS_neg : IsAdmissibleSeparatingPair p q w E (-(Real.pi / 2)) 0 := by
    rw [isAdmissibleSeparatingPair_iff_forall_mem fun _ hx ↦ by
      dsimp only [E, mem_ofPred_eq] at hx; exact hx.2.1]
    intro x hx
    dsimp only [E, mem_ofPred_eq] at hx
    rw [hexp_neg]; simp [hx.2.2.1, hx.2.2.2]
  have hH_pos : separatingHalfPlane (Real.pi / 2) 0 = {lam : ℂ | 0 < lam.im} := by
    ext lam
    simp only [mem_separatingHalfPlane, mem_ofPred_eq, sub_zero]
    rw [hexp_pos]; simp
  have hH_neg : separatingHalfPlane (-(Real.pi / 2)) 0 = {lam : ℂ | lam.im < 0} := by
    ext lam
    simp only [mem_separatingHalfPlane, mem_ofPred_eq, sub_zero]
    rw [hexp_neg]; simp
  have hEn : ∀ y : ℝ → ℂ, LocallyAbsolutelyContinuousOn y (sturmInterval a b) →
      MemWeightedL2On w a b y →
      HasFiniteSimsEnergyOn p q w (Real.pi / 2) 0 a b y ∧
      HasFiniteSimsEnergyOn p q w (-(Real.pi / 2)) 0 a b y := fun y hy_ac hy_L2 ↦ by
    have hzero_p_pos : (fun x ↦ (Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) * p x).re *
        ‖deriv y x‖ ^ 2) =ᵐ[volume.restrict (sturmInterval a b)] 0 := by
      filter_upwards [hp_real] with x hx; rw [hexp_pos]; simp [hx]
    have hzero_q_pos : (fun x ↦ (Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
        (q x - (w x : ℂ) * 0)).re * ‖y x‖ ^ 2) =ᵐ[volume.restrict (sturmInterval a b)] 0 := by
      filter_upwards [hq_real] with x hx; rw [hexp_pos]; simp [hx]
    have hzero_p_neg : (fun x ↦ (Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) * p x).re *
        ‖deriv y x‖ ^ 2) =ᵐ[volume.restrict (sturmInterval a b)] 0 := by
      filter_upwards [hp_real] with x hx; rw [hexp_neg]; simp [hx]
    have hzero_q_neg : (fun x ↦ (Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) *
        (q x - (w x : ℂ) * 0)).re * ‖y x‖ ^ 2) =ᵐ[volume.restrict (sturmInterval a b)] 0 := by
      filter_upwards [hq_real] with x hx; rw [hexp_neg]; simp [hx]
    exact ⟨hasFiniteSimsEnergyOn_iff.mpr
        ⟨hy_ac, (integrableOn_zero (s := sturmInterval a b)).congr_fun_ae hzero_p_pos.symm,
          (integrableOn_zero (s := sturmInterval a b)).congr_fun_ae hzero_q_pos.symm, hy_L2⟩,
      hasFiniteSimsEnergyOn_iff.mpr
        ⟨hy_ac, (integrableOn_zero (s := sturmInterval a b)).congr_fun_ae hzero_p_neg.symm,
          (integrableOn_zero (s := sturmInterval a b)).congr_fun_ae hzero_q_neg.symm, hy_L2⟩⟩
  have hcollapse : ∀ θ : ℝ, IsAdmissibleSeparatingPair p q w E θ 0 →
      (∀ y, LocallyAbsolutelyContinuousOn y (sturmInterval a b) → MemWeightedL2On w a b y →
        HasFiniteSimsEnergyOn p q w θ 0 a b y) →
      ∀ lam ∈ separatingHalfPlane θ 0,
        ¬ IsSimsLimitPointII p q w θ 0 lam a b ∧
        (IsSimsLimitPointI p q w θ 0 lam a b ∨ IsSimsLimitCircle p q w θ 0 lam a b) := by
    intro θ hSθ hEnθ lam hlam
    obtain ⟨k, hk, huniq⟩ :=
      (sims_trichotomy hab hp hp₀ hq hw_loc hSθ hlam hE_ae hw_pos).2.2.2.2.2.2
    have hnotII : ¬ IsSimsLimitPointII p q w θ 0 lam a b := fun hII ↦ by
      have hcirc : IsSimsLimitCircle p q w θ 0 lam a b := isSimsLimitCircle_iff.mpr fun z hz ↦ by
        obtain ⟨z₁, hz₁⟩ := isComplexSLSolOn_iff.mp hz
        exact hEnθ z hz₁.locallyAbsolutelyContinuousOn_fst ((isSimsLimitPointII_iff.mp hII).1 z hz)
      have hk1 := huniq .limitPointII hII
      have hk2 := huniq .limitCircle hcirc
      exact SimsEndpointCase.noConfusion (hk1.trans hk2.symm)
    refine ⟨hnotII, ?_⟩
    cases k with
    | limitPointI => exact Or.inl hk
    | limitPointII => exact False.elim (hnotII hk)
    | limitCircle => exact Or.inr hk
  exact ⟨hE_ae, hS_pos, hS_neg, hH_pos, hH_neg, hEn,
    fun lam hlam ↦ hcollapse (Real.pi / 2) hS_pos (fun y hy1 hy2 ↦ (hEn y hy1 hy2).1) lam
      (by rw [hH_pos]; exact hlam),
    fun lam hlam ↦ hcollapse (-(Real.pi / 2)) hS_neg (fun y hy1 hy2 ↦ (hEn y hy1 hy2).2) lam
      (by rw [hH_neg]; exact hlam)⟩

/-- Concrete spectral-invariance witness on `[0, ∞)`: with `p = 1`, `q = i`, `w = 1`, and
`(θ, K) = (0, i)`, transferring `ODE.isSimsLimitPointI_const_I` from `λ₁ = i - 1` to
`λ₂ = i - 2 ∈ separatingHalfPlane 0 i` places `-y'' + i y = (i - 2) y` in Limit Point I. -/
theorem isSimsLimitPointI_const_I_shift :
    Complex.I - 2 ∈ separatingHalfPlane 0 Complex.I ∧
      IsSimsLimitPointI (1 : ℝ → ℂ) (fun _ ↦ Complex.I) (1 : ℝ → ℝ) 0 Complex.I
        (Complex.I - 2) 0 ⊤ := by
  have hlam₂ : Complex.I - 2 ∈ separatingHalfPlane 0 Complex.I := by
    simp [mem_separatingHalfPlane]
  have hiff := isSimsLimitPointI_iff_of_mem_separatingHalfPlane
    (p := (1 : ℝ → ℂ)) (q := fun _ ↦ Complex.I) (w := (1 : ℝ → ℝ))
    (E := sturmInterval 0 ⊤) (θ := 0) (K := Complex.I)
    (lam₁ := Complex.I - 1) (lam₂ := Complex.I - 2) (a := 0) (b := ⊤)
    (WithTop.coe_lt_top 0)
    (by simpa using locallyIntegrableOn_const (1 : ℂ))
    (Eventually.of_forall fun _ ↦ one_ne_zero)
    (locallyIntegrableOn_const Complex.I)
    (locallyIntegrableOn_const (1 : ℝ))
    isAdmissibleSeparatingPair_const_I
    mem_separatingHalfPlane_I_sub_one.1 hlam₂
    (ae_restrict_mem (measurableSet_sturmInterval 0 ⊤))
    (Eventually.of_forall fun _ ↦ zero_lt_one)
  exact ⟨hlam₂, hiff.mp isSimsLimitPointI_const_I.1⟩

end HalfPlaneAndRealWeyl

end ODE

end
