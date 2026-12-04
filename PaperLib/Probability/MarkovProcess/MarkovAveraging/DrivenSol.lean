module

public import PaperLib.Analysis.ODE.RetardedEquation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Probability.ParabolicSPDE.MildSolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.ODE.Gronwall

/-!
# Carathéodory Driven Retarded Functional Differential Equations

This module develops driven history-Lipschitz retarded vector fields
`ProbabilityTheory.IsDrivenRetardedLipschitz`, Carathéodory driven retarded solutions
`ProbabilityTheory.IsDrivenRetardedSol`, finite-horizon and global Banach–Bielecki well-posedness,
and integral Grönwall stability estimates.

## Main declarations

* `ProbabilityTheory.IsDrivenRetardedLipschitz` (with `_def`, `_iff`, `.nonneg`, `.norm_sub_le`,
  `.measurable_eval`, `.linear_growth`, `.congr`,
  `.stronglyMeasurable_indicator_historySegment`, `.measurable_historySegment`,
  `.intervalIntegrable_historySegment`).
* `ProbabilityTheory.IsDrivenRetardedSol` (with `_def`, `_iff`, `.eqOn`, `.continuousOn`,
  `.intervalIntegrable`, `.integral_eq`, `.apply_zero`, `.of_eqOn_init`,
  `ProbabilityTheory.isDrivenRetardedSol_iff_integral`,
  `ProbabilityTheory.isDrivenRetardedSol_iff_hasDerivWithinAt`).
* `ProbabilityTheory.existsUnique_on_Icc_of_isDrivenRetardedLipschitz`,
  `ProbabilityTheory.exists_isDrivenRetardedSol_of_isDrivenRetardedLipschitz`: finite-horizon and
  global existence and uniqueness via Bielecki weighted norms.
* `ProbabilityTheory.historySupNorm_historySegment_sub_le_of_isDrivenRetardedSol`,
  `ProbabilityTheory.norm_sub_le_of_isDrivenRetardedSol`,
  `ProbabilityTheory.eqOn_of_isDrivenRetardedSol`: quantitative Grönwall continuous dependence and
  global uniqueness.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ODE Set
open scoped NNReal Topology

namespace ProbabilityTheory

/-! ### 3. Driven Retarded Functional Differential Equations -/

section DrivenRetardedEquations

section HistoryHelpers

private lemma continuousOn_historySegment_Icc {E : Type*} [TopologicalSpace E]
    {x : ℝ → E} {τ T s : ℝ} (hx : ContinuousOn x (Icc (-τ) T)) (hs : s ∈ Icc 0 T) :
    ContinuousOn (historySegment x s) (Icc (-τ) 0) :=
  continuousOn_historySegment_of_continuousOn hx
    fun _ hθ ↦ ⟨by linarith [hs.1, hθ.1], by linarith [hs.2, hθ.2]⟩

private lemma continuousOn_historySegment_Ici {E : Type*} [TopologicalSpace E]
    {x : ℝ → E} {τ s : ℝ} (hx : ContinuousOn x (Ici (-τ))) (hs : 0 ≤ s) :
    ContinuousOn (historySegment x s) (Icc (-τ) 0) :=
  continuousOn_historySegment_of_continuousOn hx fun _ hθ ↦ by
    simp only [mem_Ici]; linarith [hθ.1]

private lemma exists_delta_historySupNorm_sub_le {E : Type*} [NormedAddCommGroup E]
    {τ T ε : ℝ} {x : ℝ → E} (hτ : 0 ≤ τ) (hx : ContinuousOn x (Icc (-τ) T)) (hε : 0 < ε) :
    ∃ δ > 0, ∀ s₁ ∈ Icc 0 T, ∀ s₂ ∈ Icc 0 T, dist s₁ s₂ < δ →
      historySupNorm τ (historySegment x s₁ - historySegment x s₂) ≤ ε := by
  obtain ⟨δ, hδ, huc⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hx) ε hε
  refine ⟨δ, hδ, fun s₁ hs₁ s₂ hs₂ hdist ↦ historySupNorm_le_of_forall_le hτ fun θ hθ ↦ ?_⟩
  change ‖x (s₁ + θ) - x (s₂ + θ)‖ ≤ ε; rw [← dist_eq_norm]
  exact (huc (s₁ + θ) ⟨by linarith [hs₁.1, hθ.1], by linarith [hs₁.2, hθ.2]⟩
    (s₂ + θ) ⟨by linarith [hs₂.1, hθ.1], by linarith [hs₂.2, hθ.2]⟩
    (by simpa only [Real.dist_eq, add_sub_add_right_eq_sub] using hdist)).le

private lemma Icc_mem_nhdsWithin_Ici_of_lt {a b t : ℝ} (hb : t < b) : Icc a b ∈ 𝓝[Ici a] t :=
  mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, mem_Iio.mpr hb, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩

private noncomputable def drivenGlueCurve {E : Type*} [TopologicalSpace E] {T : ℝ} (hT : 0 ≤ T)
    (φ : ℝ → E) (u : C(Icc (0 : ℝ) T, E)) (t : ℝ) : E :=
  if t ≤ 0 then φ t else u (projIcc 0 T hT t)

private lemma continuousOn_drivenGlueCurve {E : Type*} [TopologicalSpace E] {τ T : ℝ}
    (hτ : 0 ≤ τ) (hT : 0 ≤ T) {φ : ℝ → E} (hφ : ContinuousOn φ (Icc (-τ) 0))
    {u : C(Icc (0 : ℝ) T, E)} (hu : u ⟨0, le_rfl, hT⟩ = φ 0) :
    ContinuousOn (drivenGlueCurve hT φ u) (Icc (-τ) T) := by
  have hc : ContinuousOn (fun t ↦ u (projIcc 0 T hT t)) (Icc 0 T) :=
    (u.continuous.comp continuous_projIcc).continuousOn
  have h2 : ContinuousOn (drivenGlueCurve hT φ u) (Icc 0 T) := hc.congr fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | ht0 <;> simp [drivenGlueCurve, *]
  rw [← Icc_union_Icc_eq_Icc (neg_nonpos.mpr hτ) hT]
  exact (hφ.congr fun t ht ↦ by simp [drivenGlueCurve, ht.2]).union_of_isClosed h2
    isClosed_Icc isClosed_Icc

private lemma drivenGlueCurve_eqOn_Icc {E : Type*} [TopologicalSpace E] {T : ℝ} (hT : 0 ≤ T)
    (φ : ℝ → E) {u : C(Icc (0 : ℝ) T, E)} (hu : u ⟨0, le_rfl, hT⟩ = φ 0) {t : ℝ}
    (ht : t ∈ Icc 0 T) : drivenGlueCurve hT φ u t = u ⟨t, ht⟩ := by
  rcases ht.1.eq_or_lt with rfl | ht0 <;> simp [drivenGlueCurve, projIcc_of_mem hT ht, *]

private lemma integral_exp_mul_le_exp_div {β t : ℝ} (hβ : 0 < β) :
    ∫ s in (0 : ℝ)..t, Real.exp (β * s) ≤ Real.exp (β * t) / β := by
  rw [intervalIntegral.integral_comp_mul_left Real.exp hβ.ne', mul_zero, integral_exp,
    Real.exp_zero, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (inv_nonneg.mpr hβ.le)).trans_eq
    (by ring)

end HistoryHelpers

section DrivenRetardedLipschitz

variable {E S : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSpace S]

/-- A driven retarded vector field `f : (ℝ → E) → S → E` is **driven history-Lipschitz** with
delay `τ` and constant `L ≥ 0` if it is uniformly `L`-Lipschitz in the history segment on
`Icc (-τ) 0` for the `historySupNorm τ`, measurable in the driving state `s : S` on every
continuous history, and uniformly bounded at the zero history. -/
def IsDrivenRetardedLipschitz (f : (ℝ → E) → S → E) (τ L : ℝ) : Prop :=
  0 ≤ L ∧
    (∀ s : S, ∀ φ₁ φ₂ : ℝ → E,
      ContinuousOn φ₁ (Icc (-τ) 0) → ContinuousOn φ₂ (Icc (-τ) 0) →
      ‖f φ₁ s - f φ₂ s‖ ≤ L * historySupNorm τ (φ₁ - φ₂)) ∧
    (∀ φ : ℝ → E, ContinuousOn φ (Icc (-τ) 0) → Measurable (fun s ↦ f φ s)) ∧
    ∃ M₀ ≥ 0, ∀ s : S, ‖f 0 s‖ ≤ M₀

/-- Definitional unfolding of `ProbabilityTheory.IsDrivenRetardedLipschitz`. -/
theorem isDrivenRetardedLipschitz_def (f : (ℝ → E) → S → E) (τ L : ℝ) :
    IsDrivenRetardedLipschitz f τ L =
      (0 ≤ L ∧
        (∀ s : S, ∀ φ₁ φ₂ : ℝ → E,
          ContinuousOn φ₁ (Icc (-τ) 0) → ContinuousOn φ₂ (Icc (-τ) 0) →
          ‖f φ₁ s - f φ₂ s‖ ≤ L * historySupNorm τ (φ₁ - φ₂)) ∧
        (∀ φ : ℝ → E, ContinuousOn φ (Icc (-τ) 0) → Measurable (fun s ↦ f φ s)) ∧
        ∃ M₀ ≥ 0, ∀ s : S, ‖f 0 s‖ ≤ M₀) := rfl

/-- Defining characterization of `ProbabilityTheory.IsDrivenRetardedLipschitz`. -/
@[grind =]
theorem isDrivenRetardedLipschitz_iff (f : (ℝ → E) → S → E) (τ L : ℝ) :
    IsDrivenRetardedLipschitz f τ L ↔
      0 ≤ L ∧
        (∀ s : S, ∀ φ₁ φ₂ : ℝ → E,
          ContinuousOn φ₁ (Icc (-τ) 0) → ContinuousOn φ₂ (Icc (-τ) 0) →
          ‖f φ₁ s - f φ₂ s‖ ≤ L * historySupNorm τ (φ₁ - φ₂)) ∧
        (∀ φ : ℝ → E, ContinuousOn φ (Icc (-τ) 0) → Measurable (fun s ↦ f φ s)) ∧
        ∃ M₀ ≥ 0, ∀ s : S, ‖f 0 s‖ ≤ M₀ := Iff.rfl

/-- Nonnegativity of the Lipschitz constant in `IsDrivenRetardedLipschitz`. -/
theorem IsDrivenRetardedLipschitz.nonneg {f : (ℝ → E) → S → E} {τ L : ℝ}
    (hf : IsDrivenRetardedLipschitz f τ L) : 0 ≤ L := hf.1

/-- Uniform Lipschitz bound on continuous histories over `Icc (-τ) 0`. -/
theorem IsDrivenRetardedLipschitz.norm_sub_le {f : (ℝ → E) → S → E} {τ L : ℝ}
    (hf : IsDrivenRetardedLipschitz f τ L) (s : S) {φ₁ φ₂ : ℝ → E}
    (hφ₁ : ContinuousOn φ₁ (Icc (-τ) 0)) (hφ₂ : ContinuousOn φ₂ (Icc (-τ) 0)) :
    ‖f φ₁ s - f φ₂ s‖ ≤ L * historySupNorm τ (φ₁ - φ₂) := hf.2.1 s φ₁ φ₂ hφ₁ hφ₂

/-- Measurability in the driving parameter `s : S` for any continuous history `φ`. -/
theorem IsDrivenRetardedLipschitz.measurable_eval {f : (ℝ → E) → S → E} {τ L : ℝ}
    (hf : IsDrivenRetardedLipschitz f τ L) {φ : ℝ → E} (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    Measurable (fun s ↦ f φ s) := hf.2.2.1 φ hφ

/-- Uniform linear growth bound `‖f φ s‖ ≤ M₀ + L * historySupNorm τ φ` for continuous histories
`φ`. -/
theorem IsDrivenRetardedLipschitz.linear_growth {f : (ℝ → E) → S → E} {τ L : ℝ}
    (hf : IsDrivenRetardedLipschitz f τ L) :
    ∃ M₀ ≥ 0, ∀ (s : S) (φ : ℝ → E), ContinuousOn φ (Icc (-τ) 0) →
      ‖f φ s‖ ≤ M₀ + L * historySupNorm τ φ := by
  obtain ⟨M₀, hM₀, hbdd⟩ := hf.2.2.2
  refine ⟨M₀, hM₀, fun s φ hφ ↦ ?_⟩
  have hdiff := hf.norm_sub_le s hφ (continuousOn_const (c := (0 : E)))
  change ‖f φ s - f 0 s‖ ≤ L * historySupNorm τ (φ - 0) at hdiff
  rw [sub_zero] at hdiff
  calc ‖f φ s‖ = ‖(f φ s - f 0 s) + f 0 s‖ := by abel_nf
    _ ≤ ‖f φ s - f 0 s‖ + ‖f 0 s‖ := norm_add_le _ _
    _ ≤ L * historySupNorm τ φ + M₀ := add_le_add hdiff (hbdd s)
    _ = M₀ + L * historySupNorm τ φ := add_comm _ _

/-- Congruence of `f φ₁ s = f φ₂ s` for continuous histories agreeing on `Icc (-τ) 0`. -/
theorem IsDrivenRetardedLipschitz.congr {f : (ℝ → E) → S → E} {τ L : ℝ}
    (hf : IsDrivenRetardedLipschitz f τ L) (s : S) {φ₁ φ₂ : ℝ → E}
    (hφ₁ : ContinuousOn φ₁ (Icc (-τ) 0)) (hφ₂ : ContinuousOn φ₂ (Icc (-τ) 0))
    (heq : EqOn φ₁ φ₂ (Icc (-τ) 0)) : f φ₁ s = f φ₂ s := by
  have hsub := hf.norm_sub_le s hφ₁ hφ₂
  rw [historySupNorm_congr (ψ := (0 : ℝ → E)) fun θ hθ ↦ by simp [heq hθ],
    historySupNorm_zero, mul_zero] at hsub
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hsub)

/-- Strong measurability of `(Icc 0 T).indicator (fun t ↦ f (historySegment x t) (z t))` for
continuous `x` on `Icc (-τ) T` and measurable `z`, via dyadic step approximation. -/
theorem IsDrivenRetardedLipschitz.stronglyMeasurable_indicator_historySegment
    [BorelSpace E] [SecondCountableTopology E] {f : (ℝ → E) → S → E} {τ L T : ℝ}
    (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hf : IsDrivenRetardedLipschitz f τ L)
    {x : ℝ → E} (hx : ContinuousOn x (Icc (-τ) T)) {z : ℝ → S} (hz : Measurable z) :
    StronglyMeasurable ((Icc 0 T).indicator (fun t ↦ f (historySegment x t) (z t))) := by
  rcases hT.eq_or_lt with rfl | hTpos
  · have heq : (Icc (0 : ℝ) 0).indicator (fun t ↦ f (historySegment x t) (z t)) =
        ({(0 : ℝ)} : Set ℝ).indicator (fun t ↦ f (historySegment x 0) (z t)) := by
      ext t
      by_cases ht : t = 0 <;> simp [ht]
    rw [heq]
    have hm0 : Measurable (fun t ↦ f (historySegment x 0) (z t)) :=
      (hf.measurable_eval (continuousOn_historySegment_Icc hx ⟨le_rfl, le_rfl⟩)).comp hz
    exact hm0.stronglyMeasurable.indicator (measurableSet_singleton 0)
  · let c (n k : ℕ) : ℝ := (k : ℝ) * T / (2 ^ n : ℝ)
    let g (n : ℕ) (t : ℝ) : E :=
      if t = T then f (historySegment x T) (z t)
      else ∑ k ∈ Finset.range (2 ^ n),
        (Ico (c n k) (c n (k + 1))).indicator
          (fun s ↦ f (historySegment x (c n k)) (z s)) t
    have hg_sm : ∀ n : ℕ, StronglyMeasurable (g n) := fun n ↦ by
      have hmT : Measurable (fun t ↦ f (historySegment x T) (z t)) :=
        (hf.measurable_eval (continuousOn_historySegment_Icc hx ⟨hTpos.le, le_rfl⟩)).comp hz
      refine StronglyMeasurable.ite (measurableSet_singleton T) hmT.stronglyMeasurable ?_
      refine Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ ?_
      have hk_lt : k < 2 ^ n := Finset.mem_range.mp hk
      have hck : c n k ∈ Icc 0 T := by
        have hN : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
        refine ⟨by positivity, ?_⟩
        dsimp only [c]
        rw [div_le_iff₀ hN]
        have hkn : (k : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast hk_lt.le
        nlinarith
      have hmk : Measurable (fun s ↦ f (historySegment x (c n k)) (z s)) :=
        (hf.measurable_eval (continuousOn_historySegment_Icc hx hck)).comp hz
      exact hmk.stronglyMeasurable.indicator measurableSet_Ico
    have hlim : ∀ t : ℝ, Tendsto (fun n ↦ g n t) atTop
        (𝓝 ((Icc 0 T).indicator (fun s ↦ f (historySegment x s) (z s)) t)) := by
      intro t
      by_cases htT : t = T
      · have heq : (fun n ↦ g n t) = fun _ ↦ f (historySegment x t) (z t) := by
          ext n; simp [g, htT]
        rw [heq, Set.indicator_of_mem (by rw [htT]; exact ⟨hTpos.le, le_rfl⟩)]
        exact tendsto_const_nhds
      · by_cases htIco : t ∈ Ico 0 T
        · have htIcc : t ∈ Icc 0 T := Ico_subset_Icc_self htIco
          rw [Set.indicator_of_mem htIcc, Metric.tendsto_atTop]
          intro ε hε
          have hL1 : 0 < L + 1 := by linarith [hf.nonneg]
          obtain ⟨δ, hδ, hsub⟩ := exists_delta_historySupNorm_sub_le hτ hx (div_pos hε hL1)
          have htend0 : Tendsto (fun n : ℕ ↦ T * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
            simpa only [mul_zero] using
              tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
                (by norm_num) (by norm_num))
          obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend0) δ hδ
          refine ⟨N₀, fun n hn ↦ ?_⟩
          have hNpow : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
          let k₀ : ℕ := Nat.floor ((2 ^ n : ℝ) * t / T)
          have hdiv_nn : 0 ≤ (2 ^ n : ℝ) * t / T :=
            div_nonneg (mul_nonneg hNpow.le htIco.1) hTpos.le
          have hdiv_lt : (2 ^ n : ℝ) * t / T < (2 ^ n : ℝ) := by
            rw [div_lt_iff₀ hTpos]
            exact mul_lt_mul_of_pos_left htIco.2 hNpow
          have hk₀_lt : k₀ < 2 ^ n := by
            have hkreal : (k₀ : ℝ) < (2 ^ n : ℝ) := (Nat.floor_le hdiv_nn).trans_lt hdiv_lt
            exact_mod_cast hkreal
          have hk₀_le_t : c n k₀ ≤ t := by
            have hfl : (k₀ : ℝ) ≤ (2 ^ n : ℝ) * t / T := Nat.floor_le hdiv_nn
            dsimp only [c]
            rw [div_le_iff₀ hNpow]
            linarith [(le_div_iff₀ hTpos).mp hfl]
          have ht_lt_k₀ : t < c n (k₀ + 1) := by
            have hfl : (2 ^ n : ℝ) * t / T < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
            dsimp only [c]
            rw [lt_div_iff₀ hNpow]
            push_cast
            linarith [(div_lt_iff₀ hTpos).mp hfl]
          have hmem_k₀ : t ∈ Ico (c n k₀) (c n (k₀ + 1)) := ⟨hk₀_le_t, ht_lt_k₀⟩
          have hsum_eq : g n t = f (historySegment x (c n k₀)) (z t) := by
            simp only [g, htT, ↓reduceIte]
            rw [Finset.sum_eq_single k₀]
            · simp [hmem_k₀]
            · intro k hk hne
              have hnot : t ∉ Ico (c n k) (c n (k + 1)) := by
                intro hmem
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · have hcle : c n (k + 1) ≤ c n k₀ := by
                    dsimp only [c]
                    gcongr
                    exact_mod_cast Nat.succ_le_of_lt hlt
                  linarith [hmem.2, hmem_k₀.1]
                · have hcle : c n (k₀ + 1) ≤ c n k := by
                    dsimp only [c]
                    gcongr
                    exact_mod_cast Nat.succ_le_of_lt hgt
                  linarith [hmem.1, hmem_k₀.2]
              simp [hnot]
            · intro hnot; exact absurd (Finset.mem_range.mpr hk₀_lt) hnot
          have hck₀_mem : c n k₀ ∈ Icc 0 T := ⟨by dsimp [c]; positivity, hk₀_le_t.trans htIcc.2⟩
          have hdist : dist (c n k₀) t < δ := by
            have h1 : |c n k₀ - t| ≤ c n (k₀ + 1) - c n k₀ := by
              rw [abs_of_nonpos (sub_nonpos.mpr hk₀_le_t)]
              linarith
            have h2 : c n (k₀ + 1) - c n k₀ = T * (1 / 2 : ℝ) ^ n := by
              dsimp only [c]
              push_cast
              rw [one_div, inv_pow]
              ring
            have h3 := hN₀ n hn
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h3
            rw [Real.dist_eq]
            linarith
          rw [hsum_eq, dist_eq_norm]
          calc ‖f (historySegment x (c n k₀)) (z t) - f (historySegment x t) (z t)‖
              ≤ L * historySupNorm τ (historySegment x (c n k₀) - historySegment x t) :=
                hf.norm_sub_le (z t) (continuousOn_historySegment_Icc hx hck₀_mem)
                  (continuousOn_historySegment_Icc hx htIcc)
            _ ≤ L * (ε / (L + 1)) :=
                mul_le_mul_of_nonneg_left (hsub (c n k₀) hck₀_mem t htIcc hdist) hf.nonneg
            _ < (L + 1) * (ε / (L + 1)) :=
                mul_lt_mul_of_pos_right (by linarith) (div_pos hε hL1)
            _ = ε := mul_div_cancel₀ ε hL1.ne'
        · have htIcc : t ∉ Icc 0 T := fun h ↦ htIco ⟨h.1, lt_of_le_of_ne h.2 htT⟩
          have hg0 : ∀ n : ℕ, g n t = 0 := fun n ↦ by
            simp only [g, htT, ↓reduceIte]
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hk_lt : k < 2 ^ n := Finset.mem_range.mp hk
            have hnot : t ∉ Ico (c n k) (c n (k + 1)) := fun hmem ↦ by
              apply htIco
              refine ⟨le_trans (by dsimp [c]; positivity) hmem.1, ?_⟩
              have hcle : c n (k + 1) ≤ T := by
                dsimp only [c]
                rw [div_le_iff₀ (by positivity)]
                have hkn : ((k + 1 : ℕ) : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast hk_lt
                nlinarith
              exact hmem.2.trans_le hcle
            simp [hnot]
          simp_rw [hg0]
          rw [Set.indicator_of_notMem htIcc]
          exact tendsto_const_nhds
    exact stronglyMeasurable_of_tendsto atTop hg_sm (tendsto_pi_nhds.mpr hlim)

/-- Measurability of `t ↦ f (historySegment x t) (z t)` on `Icc 0 T` for continuous `x` on
`Icc (-τ) T` and measurable `z`. -/
theorem IsDrivenRetardedLipschitz.measurable_historySegment
    [BorelSpace E] [SecondCountableTopology E] {f : (ℝ → E) → S → E} {τ L T : ℝ}
    (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hf : IsDrivenRetardedLipschitz f τ L)
    {x : ℝ → E} (hx : ContinuousOn x (Icc (-τ) T)) {z : ℝ → S} (hz : Measurable z) :
    Measurable (fun t : Icc (0 : ℝ) T ↦ f (historySegment x t.1) (z t.1)) := by
  have hsub : Measurable (Subtype.val : Icc (0 : ℝ) T → ℝ) := continuous_subtype_val.measurable
  have hm := (hf.stronglyMeasurable_indicator_historySegment hτ hT hx hz).measurable.comp hsub
  convert hm using 1
  ext t
  exact (Set.indicator_of_mem t.2 (fun s ↦ f (historySegment x s) (z s))).symm

/-- Interval integrability of `s ↦ f (historySegment x s) (z s)` on `[0, t]` for `t ∈ Icc 0 T`
when `x` is continuous on `Icc (-τ) T` and `z` is measurable. -/
theorem IsDrivenRetardedLipschitz.intervalIntegrable_historySegment
    [BorelSpace E] [SecondCountableTopology E] {f : (ℝ → E) → S → E} {τ L T : ℝ}
    (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hf : IsDrivenRetardedLipschitz f τ L)
    {x : ℝ → E} (hx : ContinuousOn x (Icc (-τ) T)) {z : ℝ → S} (hz : Measurable z)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (fun s ↦ f (historySegment x s) (z s)) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  have hsm := hf.stronglyMeasurable_indicator_historySegment hτ hT hx hz
  have hae : AEStronglyMeasurable (fun s ↦ f (historySegment x s) (z s))
      (volume.restrict (Ioc 0 t)) := by
    refine hsm.aestronglyMeasurable.restrict.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact Set.indicator_of_mem (s := Icc 0 T) ⟨hs.1.le, hs.2.trans ht.2⟩ _
  obtain ⟨M₀, hM₀, hgrow⟩ := hf.linear_growth
  let M₁ : ℝ := sSup ((fun s ↦ historySupNorm τ (historySegment x s)) '' Icc 0 T)
  have hcont_sup := continuousOn_historySupNorm_historySegment hτ hx
  have hbdd_sup : BddAbove ((fun s ↦ historySupNorm τ (historySegment x s)) '' Icc 0 T) :=
    isCompact_Icc.bddAbove_image hcont_sup
  have : IsFiniteMeasure (volume.restrict (Ioc 0 t)) := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  refine Integrable.of_bound hae (M₀ + L * M₁) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
  have hnorm_le := hgrow (z s) (historySegment x s) (continuousOn_historySegment_Icc hx hsT)
  have hsup_le : historySupNorm τ (historySegment x s) ≤ M₁ := le_csSup hbdd_sup ⟨s, hsT, rfl⟩
  have := hf.nonneg
  exact hnorm_le.trans (by gcongr)

end DrivenRetardedLipschitz

section DrivenRetardedSol

variable {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` is a **Carathéodory driven retarded solution** of
`x'(t) = f(x_t, z(t))` from initial history `φ` with delay `τ` if `x = φ` on `Icc (-τ) 0`, `x` is
continuous on `Ici (-τ)`, `s ↦ f (historySegment x s) (z s)` is interval integrable on `[0, t]`
for every `t ≥ 0`, and `x t = φ 0 + ∫ s in 0..t, f (historySegment x s) (z s)` for all `t ≥ 0`. -/
def IsDrivenRetardedSol (τ : ℝ) (f : (ℝ → E) → S → E) (z : ℝ → S) (φ x : ℝ → E) : Prop :=
  EqOn x φ (Icc (-τ) 0) ∧ ContinuousOn x (Ici (-τ)) ∧
    (∀ t ≥ 0, IntervalIntegrable (fun s ↦ f (historySegment x s) (z s)) volume 0 t) ∧
    ∀ t ≥ 0, x t = φ 0 + ∫ s in (0 : ℝ)..t, f (historySegment x s) (z s)

/-- Definitional unfolding of `ProbabilityTheory.IsDrivenRetardedSol`. -/
theorem isDrivenRetardedSol_def (τ : ℝ) (f : (ℝ → E) → S → E) (z : ℝ → S) (φ x : ℝ → E) :
    IsDrivenRetardedSol τ f z φ x =
      (EqOn x φ (Icc (-τ) 0) ∧ ContinuousOn x (Ici (-τ)) ∧
        (∀ t ≥ 0, IntervalIntegrable (fun s ↦ f (historySegment x s) (z s)) volume 0 t) ∧
        ∀ t ≥ 0, x t = φ 0 + ∫ s in (0 : ℝ)..t, f (historySegment x s) (z s)) := rfl

/-- Defining characterization of `ProbabilityTheory.IsDrivenRetardedSol`. -/
@[grind =]
theorem isDrivenRetardedSol_iff (τ : ℝ) (f : (ℝ → E) → S → E) (z : ℝ → S) (φ x : ℝ → E) :
    IsDrivenRetardedSol τ f z φ x ↔
      EqOn x φ (Icc (-τ) 0) ∧ ContinuousOn x (Ici (-τ)) ∧
        (∀ t ≥ 0, IntervalIntegrable (fun s ↦ f (historySegment x s) (z s)) volume 0 t) ∧
        ∀ t ≥ 0, x t = φ 0 + ∫ s in (0 : ℝ)..t, f (historySegment x s) (z s) := Iff.rfl

/-- Initial-history agreement of a driven retarded solution on `Icc (-τ) 0`. -/
theorem IsDrivenRetardedSol.eqOn {τ : ℝ} {f : (ℝ → E) → S → E} {z : ℝ → S} {φ x : ℝ → E}
    (hx : IsDrivenRetardedSol τ f z φ x) : EqOn x φ (Icc (-τ) 0) := hx.1

/-- Forward continuity of a driven retarded solution on `Ici (-τ)`. -/
theorem IsDrivenRetardedSol.continuousOn {τ : ℝ} {f : (ℝ → E) → S → E} {z : ℝ → S} {φ x : ℝ → E}
    (hx : IsDrivenRetardedSol τ f z φ x) : ContinuousOn x (Ici (-τ)) := hx.2.1

/-- Interval integrability of the driven vector field along a solution. -/
theorem IsDrivenRetardedSol.intervalIntegrable {τ : ℝ} {f : (ℝ → E) → S → E} {z : ℝ → S}
    {φ x : ℝ → E} (hx : IsDrivenRetardedSol τ f z φ x) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ f (historySegment x s) (z s)) volume 0 t := hx.2.2.1 t ht

/-- Volterra integral identity of a driven retarded solution for `t ≥ 0`. -/
theorem IsDrivenRetardedSol.integral_eq {τ : ℝ} {f : (ℝ → E) → S → E} {z : ℝ → S} {φ x : ℝ → E}
    (hx : IsDrivenRetardedSol τ f z φ x) {t : ℝ} (ht : 0 ≤ t) :
    x t = φ 0 + ∫ s in (0 : ℝ)..t, f (historySegment x s) (z s) := hx.2.2.2 t ht

/-- Initial value at `t = 0` when `0 ≤ τ`: `x 0 = φ 0`. -/
theorem IsDrivenRetardedSol.apply_zero {τ : ℝ} {f : (ℝ → E) → S → E} {z : ℝ → S} {φ x : ℝ → E}
    (hτ : 0 ≤ τ) (hx : IsDrivenRetardedSol τ f z φ x) : x 0 = φ 0 :=
  hx.eqOn ⟨neg_nonpos.mpr hτ, le_rfl⟩

/-- Replacing the initial history by one agreeing on `Icc (-τ) 0` (when `0 ≤ τ`) preserves
being a driven retarded solution. -/
theorem IsDrivenRetardedSol.of_eqOn_init {τ : ℝ} {f : (ℝ → E) → S → E} {z : ℝ → S}
    {φ₁ φ₂ x : ℝ → E} (hτ : 0 ≤ τ) (hx : IsDrivenRetardedSol τ f z φ₁ x)
    (hφ : EqOn φ₁ φ₂ (Icc (-τ) 0)) : IsDrivenRetardedSol τ f z φ₂ x := by
  have h0 : φ₁ 0 = φ₂ 0 := hφ ⟨neg_nonpos.mpr hτ, le_rfl⟩
  refine ⟨hx.eqOn.trans hφ, hx.continuousOn, hx.2.2.1, fun t ht ↦ ?_⟩
  simpa only [h0] using hx.integral_eq ht

/-- Under `IsDrivenRetardedLipschitz` and measurable driving trajectory `z`, explicit interval
integrability is automatic from continuity of `x` on `Ici (-τ)`. -/
theorem isDrivenRetardedSol_iff_integral [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [MeasurableSpace S] {τ L : ℝ} {f : (ℝ → E) → S → E} {z : ℝ → S}
    {φ x : ℝ → E} (hτ : 0 ≤ τ) (hf : IsDrivenRetardedLipschitz f τ L) (hz : Measurable z)
    (hx : ContinuousOn x (Ici (-τ))) :
    IsDrivenRetardedSol τ f z φ x ↔
      EqOn x φ (Icc (-τ) 0) ∧
        ∀ t ≥ 0, x t = φ 0 + ∫ s in (0 : ℝ)..t, f (historySegment x s) (z s) :=
  ⟨fun h ↦ ⟨h.eqOn, h.2.2.2⟩, fun ⟨heq, hint⟩ ↦
    ⟨heq, hx, fun _ ht ↦ hf.intervalIntegrable_historySegment hτ ht
      (hx.mono Icc_subset_Ici_self) hz ⟨ht, le_rfl⟩, hint⟩⟩

private lemma hasDerivWithinAt_integral_of_continuousOn_Icc [CompleteSpace E] {g : ℝ → E}
    {a b : ℝ} (hg : ContinuousOn g (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun u ↦ ∫ s in a..u, g s) (g t) (Icc a b) t := by
  have hint : IntervalIntegrable g volume a t :=
    (hg.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
  have : Fact (t ∈ Icc a b) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right hint
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)

/-- When `s ↦ f (historySegment x s) (z s)` is continuous on `Ici 0`, Carathéodory driven
solutions coincide with classical right-differentiable retarded solutions. -/
theorem isDrivenRetardedSol_iff_hasDerivWithinAt [CompleteSpace E] {τ : ℝ}
    {f : (ℝ → E) → S → E} {z : ℝ → S} {φ x : ℝ → E} (hτ : 0 ≤ τ)
    (hx : ContinuousOn x (Ici (-τ)))
    (hg : ContinuousOn (fun s ↦ f (historySegment x s) (z s)) (Ici 0)) :
    IsDrivenRetardedSol τ f z φ x ↔
      EqOn x φ (Icc (-τ) 0) ∧
        ∀ t ∈ Ici 0, HasDerivWithinAt x (f (historySegment x t) (z t)) (Ici 0) t := by
  refine ⟨fun hsol ↦ ⟨hsol.eqOn, fun t ht ↦ ?_⟩, fun ⟨heq, hder⟩ ↦ ⟨heq, hx, fun t ht ↦ ?_,
    fun t ht ↦ ?_⟩⟩
  · have hd := (hasDerivWithinAt_integral_of_continuousOn_Icc
      (hg.mono (Icc_subset_Ici_self : Icc 0 (t + 1) ⊆ _)) ⟨ht, by linarith⟩).const_add (φ 0)
    exact (hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici_of_lt (by linarith))).congr
      (fun u hu ↦ hsol.integral_eq hu) (hsol.integral_eq ht)
  · exact (hg.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (hx.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (neg_nonpos.mpr hτ))))
      (fun s hs ↦ (hder s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
      (hg.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable
    have hx0 : x 0 = φ 0 := heq ⟨neg_nonpos.mpr hτ, le_rfl⟩
    rw [hftc, hx0]; abel

end DrivenRetardedSol

section DrivenWellPosedness

section DrivenPicard

variable {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace S]

omit [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma integral_drivenHistorySegment_congr {τ L T t : ℝ} {f : (ℝ → E) → S → E}
    {z : ℝ → S} (hf : IsDrivenRetardedLipschitz f τ L) {x y : ℝ → E}
    (hx : ContinuousOn x (Icc (-τ) T)) (hy : ContinuousOn y (Icc (-τ) T))
    (heq : EqOn x y (Icc (-τ) T)) (ht : t ∈ Icc 0 T) :
    ∫ s in (0 : ℝ)..t, f (historySegment x s) (z s) =
      ∫ s in (0 : ℝ)..t, f (historySegment y s) (z s) :=
  intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le ht.1] at hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    exact hf.congr (z s) (continuousOn_historySegment_Icc hx hsT)
      (continuousOn_historySegment_Icc hy hsT)
      fun θ hθ ↦ heq ⟨by linarith [hsT.1, hθ.1], by linarith [hsT.2, hθ.2]⟩

private noncomputable def drivenRetardedPicard {τ L T : ℝ} (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    {f : (ℝ → E) → S → E} (hf : IsDrivenRetardedLipschitz f τ L) {z : ℝ → S} (hz : Measurable z)
    {φ : ℝ → E} (hφ : ContinuousOn φ (Icc (-τ) 0))
    (u : {w : C(Icc (0 : ℝ) T, E) // w ⟨0, le_rfl, hT⟩ = φ 0}) :
    {w : C(Icc (0 : ℝ) T, E) // w ⟨0, le_rfl, hT⟩ = φ 0} :=
  ⟨⟨fun t ↦ φ 0 + ∫ s in (0 : ℝ)..(t : ℝ), f (historySegment (drivenGlueCurve hT φ u.1) s) (z s),
      by
        have hc := continuousOn_drivenGlueCurve hτ hT hφ u.2
        have hint : IntervalIntegrable
            (fun s ↦ f (historySegment (drivenGlueCurve hT φ u.1) s) (z s)) volume 0 T :=
          hf.intervalIntegrable_historySegment hτ hT hc hz ⟨hT, le_rfl⟩
        have hint_u : IntegrableOn
            (fun s ↦ f (historySegment (drivenGlueCurve hT φ u.1) s) (z s)) (uIcc 0 T) volume := by
          rw [uIcc_of_le hT, integrableOn_Icc_iff_integrableOn_Ioc]
          exact hint.1
        have hprim := intervalIntegral.continuousOn_primitive_interval hint_u
        rw [uIcc_of_le hT] at hprim
        exact continuous_const.add (hprim.comp_continuous continuous_subtype_val fun t ↦ t.2)⟩,
    by simp⟩

omit [CompleteSpace E] in
private lemma drivenRetardedPicard_bieleckiNorm_sub_le {τ L T β : ℝ} (hτ : 0 ≤ τ) (hT : 0 ≤ T)
    (hβ : 0 < β) {f : (ℝ → E) → S → E} (hf : IsDrivenRetardedLipschitz f τ L) {z : ℝ → S}
    (hz : Measurable z) {φ : ℝ → E} (hφ : ContinuousOn φ (Icc (-τ) 0))
    (u₁ u₂ : {w : C(Icc (0 : ℝ) T, E) // w ⟨0, le_rfl, hT⟩ = φ 0}) :
    bieleckiNorm β T
        ((drivenRetardedPicard hτ hT hf hz hφ u₁).1 -
          (drivenRetardedPicard hτ hT hf hz hφ u₂).1) ≤
      (L / β) * bieleckiNorm β T (u₁.1 - u₂.1) := by
  rw [bieleckiNorm_le_iff (mul_nonneg (div_nonneg hf.nonneg hβ.le) (bieleckiNorm_nonneg _ _ _))]
  intro t
  let g (u : {w : C(Icc (0 : ℝ) T, E) // w ⟨0, le_rfl, hT⟩ = φ 0}) (s : ℝ) :=
    f (historySegment (drivenGlueCurve hT φ u.1) s) (z s)
  have hi (u : {w : C(Icc (0 : ℝ) T, E) // w ⟨0, le_rfl, hT⟩ = φ 0}) :
      IntervalIntegrable (g u) volume 0 (t : ℝ) :=
    hf.intervalIntegrable_historySegment hτ hT (continuousOn_drivenGlueCurve hτ hT hφ u.2) hz t.2
  have hpt : ∀ s ∈ Icc (0 : ℝ) (t : ℝ),
      ‖g u₁ s - g u₂ s‖ ≤ (L * bieleckiNorm β T (u₁.1 - u₂.1)) * Real.exp (β * s) :=
    fun s hs ↦ by
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
      have hsup : historySupNorm τ (historySegment (drivenGlueCurve hT φ u₁.1) s -
            historySegment (drivenGlueCurve hT φ u₂.1) s) ≤
          Real.exp (β * s) * bieleckiNorm β T (u₁.1 - u₂.1) :=
        historySupNorm_le_of_forall_le hτ fun θ hθ ↦ by
          change ‖drivenGlueCurve hT φ u₁.1 (s + θ) - drivenGlueCurve hT φ u₂.1 (s + θ)‖ ≤ _
          by_cases hst : s + θ ≤ 0
          · simp only [drivenGlueCurve, hst, ↓reduceIte, sub_self, norm_zero]
            exact mul_nonneg (Real.exp_nonneg _) (bieleckiNorm_nonneg _ _ _)
          · have hmem : s + θ ∈ Icc 0 T := ⟨by linarith, by linarith [hsT.2, hθ.2]⟩
            rw [drivenGlueCurve_eqOn_Icc hT φ u₁.2 hmem, drivenGlueCurve_eqOn_Icc hT φ u₂.2 hmem]
            exact (norm_apply_le_exp_mul_bieleckiNorm β T (u₁.1 - u₂.1) ⟨s + θ, hmem⟩).trans
              (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hθ.2]))
                (bieleckiNorm_nonneg _ _ _))
      exact ((hf.norm_sub_le (z s)
        (continuousOn_historySegment_Icc (continuousOn_drivenGlueCurve hτ hT hφ u₁.2) hsT)
        (continuousOn_historySegment_Icc (continuousOn_drivenGlueCurve hτ hT hφ u₂.2) hsT)).trans
        (mul_le_mul_of_nonneg_left hsup hf.nonneg)).trans_eq (by ring)
  have hint_le : ‖(drivenRetardedPicard hτ hT hf hz hφ u₁).1 t -
        (drivenRetardedPicard hτ hT hf hz hφ u₂).1 t‖ ≤
      (L * bieleckiNorm β T (u₁.1 - u₂.1)) * (Real.exp (β * (t : ℝ)) / β) := by
    change ‖(φ 0 + ∫ s in (0 : ℝ)..(t : ℝ), g u₁ s) -
      (φ 0 + ∫ s in (0 : ℝ)..(t : ℝ), g u₂ s)‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hi u₁) (hi u₂)]
    refine (intervalIntegral.norm_integral_le_integral_norm t.2.1).trans <|
      (intervalIntegral.integral_mono_on t.2.1 ((hi u₁).sub (hi u₂)).norm
        (Continuous.intervalIntegrable (by fun_prop) 0 (t : ℝ)) hpt).trans ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_exp_mul_le_exp_div hβ)
      (mul_nonneg hf.nonneg (bieleckiNorm_nonneg _ _ _))
  have hexp : Real.exp (-β * (t : ℝ)) * Real.exp (β * (t : ℝ)) = 1 := by
    rw [← Real.exp_add, show -β * (t : ℝ) + β * (t : ℝ) = 0 by ring, Real.exp_zero]
  exact (mul_le_mul_of_nonneg_left hint_le (Real.exp_nonneg (-β * (t : ℝ)))).trans_eq
    (by linear_combination (L / β) * bieleckiNorm β T (u₁.1 - u₂.1) * hexp)

/-- **Finite-horizon existence and uniqueness on `[0, T]`** for driven retarded equations via the
Bielecki weighted norm contraction on `C([0, T], E)`. -/
theorem existsUnique_on_Icc_of_isDrivenRetardedLipschitz {τ L T : ℝ} {f : (ℝ → E) → S → E}
    {z : ℝ → S} {φ : ℝ → E} (hτ : 0 ≤ τ) (hT : 0 ≤ T) (hf : IsDrivenRetardedLipschitz f τ L)
    (hz : Measurable z) (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    ∃ x : ℝ → E, EqOn x φ (Icc (-τ) 0) ∧ ContinuousOn x (Icc (-τ) T) ∧
      (∀ t ∈ Icc 0 T, IntervalIntegrable (fun s ↦ f (historySegment x s) (z s)) volume 0 t) ∧
      (∀ t ∈ Icc 0 T, x t = φ 0 + ∫ s in (0 : ℝ)..t, f (historySegment x s) (z s)) ∧
      ∀ y : ℝ → E, EqOn y φ (Icc (-τ) 0) → ContinuousOn y (Icc (-τ) T) →
        (∀ t ∈ Icc 0 T, y t = φ 0 + ∫ s in (0 : ℝ)..t, f (historySegment y s) (z s)) →
        EqOn y x (Icc (-τ) T) := by
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
  let Sset : Set C(Icc (0 : ℝ) T, E) := {w | w t₀ = φ 0}
  have hS_comp : CompleteSpace Sset :=
    (isClosed_eq (continuous_eval_const t₀) continuous_const).completeSpace_coe
  have hS_ne : Nonempty Sset := ⟨⟨ContinuousMap.const _ (φ 0), rfl⟩⟩
  let β : ℝ := 2 * L + 1
  have hβ : 0 < β := by linarith [hf.nonneg]
  let wrap (u : Sset) : Sset := ⟨bieleckiRescale E β T u.1,
    by have hu : u.1 t₀ = φ 0 := u.2; change bieleckiRescale E β T u.1 t₀ = φ 0; simpa [t₀]⟩
  let unwrap (w : Sset) : Sset := ⟨(bieleckiRescale E β T).symm w.1,
    by have hw : w.1 t₀ = φ 0 := w.2; change _ = φ 0; simpa [t₀] using hw⟩
  let Mβ (w : Sset) : Sset := wrap (drivenRetardedPicard hτ hT hf hz hφ (unwrap w))
  let θ : ℝ≥0 := ⟨L / β, div_nonneg hf.nonneg hβ.le⟩
  have hθ_lt : θ < 1 := by change L / (2 * L + 1) < 1; rw [div_lt_one hβ]; linarith [hf.nonneg]
  have hcontr : ContractingWith θ Mβ := ⟨hθ_lt, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
    change dist (wrap (drivenRetardedPicard hτ hT hf hz hφ (unwrap w₁))).1
      (wrap (drivenRetardedPicard hτ hT hf hz hφ (unwrap w₂))).1 ≤ (L / β) * dist w₁.1 w₂.1
    rw [dist_eq_norm, dist_eq_norm, ← map_sub (bieleckiRescale E β T), ← bieleckiNorm_def]
    simpa only [unwrap, ← map_sub, bieleckiNorm_symm] using
      drivenRetardedPicard_bieleckiNorm_sub_le hτ hT hβ hf hz hφ (unwrap w₁) (unwrap w₂)⟩
  let uStar : Sset := unwrap (hcontr.fixedPoint Mβ)
  have huStar_fix : drivenRetardedPicard hτ hT hf hz hφ uStar = uStar := Subtype.ext <|
    (bieleckiRescale E β T).injective <| by
      simpa [uStar, unwrap, wrap] using congrArg Subtype.val hcontr.fixedPoint_isFixedPt
  let x : ℝ → E := drivenGlueCurve hT φ uStar.1
  have hx_eq : EqOn x φ (Icc (-τ) 0) := fun t ht ↦ by simp [x, drivenGlueCurve, ht.2]
  have hx_cont : ContinuousOn x (Icc (-τ) T) := continuousOn_drivenGlueCurve hτ hT hφ uStar.2
  have hx_int : ∀ t ∈ Icc 0 T, x t = φ 0 + ∫ s in (0 : ℝ)..t, f (historySegment x s) (z s) :=
    fun t ht ↦ by
      dsimp only [x]; rw [drivenGlueCurve_eqOn_Icc hT φ uStar.2 ht]
      exact (congrArg (fun u : Sset ↦ u.1 ⟨t, ht⟩) huStar_fix).symm
  refine ⟨x, hx_eq, hx_cont,
    fun t ht ↦ hf.intervalIntegrable_historySegment hτ hT hx_cont hz ht, hx_int,
    fun y hy_eq hy_cont hy_int ↦ ?_⟩
  let v : Sset := ⟨⟨fun t ↦ y t.1, (hy_cont.mono (Icc_subset_Icc_left
    (neg_nonpos.mpr hτ))).comp_continuous continuous_subtype_val fun t ↦ t.2⟩,
    hy_eq ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩
  have hv_glue : EqOn (drivenGlueCurve hT φ v.1) y (Icc (-τ) T) := fun t ht ↦ by
    by_cases ht0 : t ≤ 0
    · simp [drivenGlueCurve, ht0, (hy_eq ⟨ht.1, ht0⟩).symm]
    · rw [drivenGlueCurve_eqOn_Icc hT φ v.2 ⟨(not_le.mp ht0).le, ht.2⟩]; rfl
  have hv_fix : drivenRetardedPicard hτ hT hf hz hφ v = v := Subtype.ext <|
    ContinuousMap.ext fun t ↦ by
      change φ 0 + ∫ s in (0 : ℝ)..(t : ℝ), f (historySegment (drivenGlueCurve hT φ v.1) s) (z s) =
        y t.1
      rw [integral_drivenHistorySegment_congr hf (continuousOn_drivenGlueCurve hτ hT hφ v.2)
        hy_cont hv_glue t.2]
      exact (hy_int t.1 t.2).symm
  have hWv : Mβ (wrap v) = wrap v := Subtype.ext <| by
    have huv : unwrap (wrap v) = v := Subtype.ext (by simp [unwrap, wrap])
    change bieleckiRescale E β T (drivenRetardedPicard hτ hT hf hz hφ (unwrap (wrap v))).1 = _
    rw [huv, hv_fix]
  have hv_eq_uStar : v = uStar := Subtype.ext <| (bieleckiRescale E β T).injective <| by
    simpa [uStar, unwrap, wrap] using congrArg Subtype.val (hcontr.fixedPoint_unique hWv)
  intro t ht
  by_cases ht0 : t ≤ 0
  · exact (hy_eq ⟨ht.1, ht0⟩).trans (hx_eq ⟨ht.1, ht0⟩).symm
  · dsimp only [x]
    rw [drivenGlueCurve_eqOn_Icc hT φ uStar.2 ⟨(not_le.mp ht0).le, ht.2⟩, ← hv_eq_uStar]; rfl

/-- **Global existence for driven history-Lipschitz RFDEs** via patching finite-horizon solutions
on `[0, n + 1]`. -/
theorem exists_isDrivenRetardedSol_of_isDrivenRetardedLipschitz {τ L : ℝ} {f : (ℝ → E) → S → E}
    {z : ℝ → S} {φ : ℝ → E} (hτ : 0 ≤ τ) (hf : IsDrivenRetardedLipschitz f τ L)
    (hz : Measurable z) (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    ∃ x : ℝ → E, IsDrivenRetardedSol τ f z φ x := by
  choose xn hxn_eq hxn_cont _ hxn_int hxn_uniq using fun n : ℕ ↦
    existsUnique_on_Icc_of_isDrivenRetardedLipschitz (T := (n : ℝ) + 1) hτ (by positivity) hf hz hφ
  have hpatch : ∀ {m n : ℕ}, m ≤ n → EqOn (xn n) (xn m) (Icc (-τ) ((m : ℝ) + 1)) :=
    fun {m n} hmn ↦ hxn_uniq m (xn n) (hxn_eq n)
      ((hxn_cont n).mono (Icc_subset_Icc_right (by exact_mod_cast Nat.succ_le_succ hmn)))
      fun t ht ↦ hxn_int n t (Icc_subset_Icc_right (by exact_mod_cast Nat.succ_le_succ hmn) ht)
  let x : ℝ → E := fun t ↦ if t ≤ 0 then φ t else xn (Nat.floor t) t
  have hx_agree (m : ℕ) : EqOn x (xn m) (Icc (-τ) ((m : ℝ) + 1)) := fun t ht ↦ by
    by_cases ht0 : t ≤ 0
    · simp only [x, ht0, ↓reduceIte]; exact (hxn_eq m ⟨ht.1, ht0⟩).symm
    · simp only [x, ht0, ↓reduceIte]
      rcases le_total (Nat.floor t) m with hkm | hmk
      · exact (hpatch hkm ⟨ht.1, (Nat.lt_floor_add_one t).le⟩).symm
      · exact hpatch hmk ht
  have hx_cont : ContinuousOn x (Ici (-τ)) := fun t ht ↦ by
    obtain ⟨m, hm⟩ := exists_nat_gt t
    exact (((hxn_cont m).congr fun s hs ↦ hx_agree m hs) t
      ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici_of_lt (by linarith))
  have hx_int : ∀ t ≥ 0, x t = φ 0 + ∫ s in (0 : ℝ)..t, f (historySegment x s) (z s) :=
    fun t ht ↦ by
      let m := Nat.floor t
      have hm_lt : t < (m : ℝ) + 1 := Nat.lt_floor_add_one t
      rw [hx_agree m ⟨by linarith, hm_lt.le⟩,
        integral_drivenHistorySegment_congr hf (hx_cont.mono Icc_subset_Ici_self) (hxn_cont m)
          (hx_agree m) ⟨ht, hm_lt.le⟩]
      exact hxn_int m t ⟨ht, hm_lt.le⟩
  exact ⟨x, (isDrivenRetardedSol_iff_integral hτ hf hz hx_cont).mpr
    ⟨fun t ht ↦ by simp [x, ht.2], hx_int⟩⟩

end DrivenPicard

section DrivenGronwall

variable {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [MeasurableSpace S]

/-- **Quantitative Grönwall continuous dependence in the history norm for driven RFDEs**:
`historySupNorm τ (historySegment (x₁ - x₂) t) ≤ historySupNorm τ (φ₁ - φ₂) * exp (L * t)`. -/
theorem historySupNorm_historySegment_sub_le_of_isDrivenRetardedSol
    {τ L : ℝ} {f : (ℝ → E) → S → E} {z : ℝ → S} {φ₁ φ₂ x₁ x₂ : ℝ → E}
    (hτ : 0 ≤ τ) (hf : IsDrivenRetardedLipschitz f τ L)
    (hx₁ : IsDrivenRetardedSol τ f z φ₁ x₁) (hx₂ : IsDrivenRetardedSol τ f z φ₂ x₂)
    {t : ℝ} (ht : 0 ≤ t) :
    historySupNorm τ (historySegment (x₁ - x₂) t) ≤
      historySupNorm τ (φ₁ - φ₂) * Real.exp (L * t) := by
  let w : ℝ → E := x₁ - x₂
  let m : ℝ → ℝ := fun s ↦ historySupNorm τ (historySegment w s)
  have hx_cont : ContinuousOn w (Ici (-τ)) := hx₁.continuousOn.sub hx₂.continuousOn
  have hm_cont : ContinuousOn m (Icc 0 t) :=
    continuousOn_historySupNorm_historySegment hτ (hx_cont.mono Icc_subset_Ici_self)
  have hφ_cont : ContinuousOn (φ₁ - φ₂) (Icc (-τ) 0) :=
    (hx_cont.mono Icc_subset_Ici_self).congr fun θ hθ ↦ by simp [w, hx₁.eqOn hθ, hx₂.eqOn hθ]
  have hw_le : ∀ r ∈ Icc 0 t, ∀ u ∈ Icc 0 r,
      ‖w u‖ ≤ historySupNorm τ (φ₁ - φ₂) + L * ∫ s in (0 : ℝ)..r, m s := by
    intro r hr u hu
    have hdiff : w u = (φ₁ 0 - φ₂ 0) +
        ∫ s in (0 : ℝ)..u, (f (historySegment x₁ s) (z s) - f (historySegment x₂ s) (z s)) := by
      change x₁ u - x₂ u = _
      rw [hx₁.integral_eq hu.1, hx₂.integral_eq hu.1,
        show (φ₁ 0 + ∫ s in (0 : ℝ)..u, f (historySegment x₁ s) (z s)) -
            (φ₂ 0 + ∫ s in (0 : ℝ)..u, f (historySegment x₂ s) (z s)) =
          (φ₁ 0 - φ₂ 0) + ((∫ s in (0 : ℝ)..u, f (historySegment x₁ s) (z s)) -
            (∫ s in (0 : ℝ)..u, f (historySegment x₂ s) (z s))) by abel,
        ← intervalIntegral.integral_sub (hx₁.intervalIntegrable hu.1)
          (hx₂.intervalIntegrable hu.1)]
    have hφ0 : ‖φ₁ 0 - φ₂ 0‖ ≤ historySupNorm τ (φ₁ - φ₂) :=
      norm_apply_le_historySupNorm hφ_cont ⟨neg_nonpos.mpr hτ, le_rfl⟩
    have hi_sub := (hx₁.intervalIntegrable hu.1).sub (hx₂.intervalIntegrable hu.1)
    have hm_int_u : IntervalIntegrable (fun s ↦ L * m s) volume 0 u :=
      (continuousOn_const.mul (hm_cont.mono (Icc_subset_Icc_right (hu.2.trans hr.2)))).mono
        (uIcc_of_le hu.1 ▸ Subset.rfl) |>.intervalIntegrable
    have hint_le : ∫ s in (0 : ℝ)..u,
          ‖f (historySegment x₁ s) (z s) - f (historySegment x₂ s) (z s)‖ ≤
        L * ∫ s in (0 : ℝ)..u, m s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hu.1 hi_sub.norm hm_int_u fun s hs ↦ ?_
      simpa only [m, w, historySegment_sub] using hf.norm_sub_le (z s)
        (continuousOn_historySegment_Ici hx₁.continuousOn hs.1)
        (continuousOn_historySegment_Ici hx₂.continuousOn hs.1)
    have hmono : ∫ s in (0 : ℝ)..u, m s ≤ ∫ s in (0 : ℝ)..r, m s :=
      intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
        (Eventually.of_forall fun _ ↦ historySupNorm_nonneg _ _)
        ((hm_cont.mono (uIcc_of_le hr.1 ▸ Icc_subset_Icc_right hr.2)).intervalIntegrable)
    have := hf.nonneg
    rw [hdiff]
    calc ‖(φ₁ 0 - φ₂ 0) +
            ∫ s in (0 : ℝ)..u, (f (historySegment x₁ s) (z s) - f (historySegment x₂ s) (z s))‖
        ≤ ‖φ₁ 0 - φ₂ 0‖ +
            ‖∫ s in (0 : ℝ)..u, (f (historySegment x₁ s) (z s) - f (historySegment x₂ s) (z s))‖ :=
          norm_add_le _ _
      _ ≤ historySupNorm τ (φ₁ - φ₂) +
            ∫ s in (0 : ℝ)..u, ‖f (historySegment x₁ s) (z s) - f (historySegment x₂ s) (z s)‖ :=
          add_le_add hφ0 (intervalIntegral.norm_integral_le_integral_norm hu.1)
      _ ≤ historySupNorm τ (φ₁ - φ₂) + L * ∫ s in (0 : ℝ)..u, m s := by gcongr
      _ ≤ historySupNorm τ (φ₁ - φ₂) + L * ∫ s in (0 : ℝ)..r, m s := by gcongr
  have hgr_hyp : ∀ r ∈ Icc 0 t, m r ≤ historySupNorm τ (φ₁ - φ₂) + L * ∫ s in (0 : ℝ)..r, m s :=
    fun r hr ↦ historySupNorm_le_of_forall_le hτ fun θ hθ ↦ by
      change ‖w (r + θ)‖ ≤ _
      by_cases hrt : r + θ ≤ 0
      · have hmem : r + θ ∈ Icc (-τ) 0 := ⟨by linarith [hr.1, hθ.1], hrt⟩
        have hwr : w (r + θ) = φ₁ (r + θ) - φ₂ (r + θ) := by
          simp [w, hx₁.eqOn hmem, hx₂.eqOn hmem]
        rw [hwr]
        exact (norm_apply_le_historySupNorm hφ_cont hmem).trans <| le_add_of_nonneg_right <|
          mul_nonneg hf.nonneg (intervalIntegral.integral_nonneg hr.1
            fun _ _ ↦ historySupNorm_nonneg _ _)
      · exact hw_le r hr (r + θ) ⟨(not_le.mp hrt).le, by linarith [hθ.2]⟩
  simpa only [sub_zero] using
    TauCeti.le_mul_exp_of_le_add_mul_integral hm_cont hf.nonneg hgr_hyp t ⟨ht, le_rfl⟩

/-- **Pointwise Grönwall continuous-dependence bound for driven RFDEs**:
`‖x₁ t - x₂ t‖ ≤ historySupNorm τ (φ₁ - φ₂) * exp (L * t)` for all `t ≥ 0`. -/
theorem norm_sub_le_of_isDrivenRetardedSol
    {τ L : ℝ} {f : (ℝ → E) → S → E} {z : ℝ → S} {φ₁ φ₂ x₁ x₂ : ℝ → E}
    (hτ : 0 ≤ τ) (hf : IsDrivenRetardedLipschitz f τ L)
    (hx₁ : IsDrivenRetardedSol τ f z φ₁ x₁) (hx₂ : IsDrivenRetardedSol τ f z φ₂ x₂)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖x₁ t - x₂ t‖ ≤ historySupNorm τ (φ₁ - φ₂) * Real.exp (L * t) := by
  have hpt : ‖x₁ t - x₂ t‖ ≤ historySupNorm τ (historySegment (x₁ - x₂) t) := by
    simpa only [historySegment_apply, Pi.sub_apply, add_zero] using norm_apply_le_historySupNorm
      (continuousOn_historySegment_Ici (hx₁.continuousOn.sub hx₂.continuousOn) ht)
      ⟨neg_nonpos.mpr hτ, le_rfl⟩
  exact hpt.trans (historySupNorm_historySegment_sub_le_of_isDrivenRetardedSol hτ hf hx₁ hx₂ ht)

/-- **Global uniqueness for driven history-Lipschitz RFDEs**: agreeing initial histories on
`Icc (-τ) 0` force driven retarded solutions to coincide on `Ici (-τ)`. -/
theorem eqOn_of_isDrivenRetardedSol
    {τ L : ℝ} {f : (ℝ → E) → S → E} {z : ℝ → S} {φ₁ φ₂ x₁ x₂ : ℝ → E}
    (hτ : 0 ≤ τ) (hf : IsDrivenRetardedLipschitz f τ L)
    (hx₁ : IsDrivenRetardedSol τ f z φ₁ x₁) (hx₂ : IsDrivenRetardedSol τ f z φ₂ x₂)
    (hφ : EqOn φ₁ φ₂ (Icc (-τ) 0)) : EqOn x₁ x₂ (Ici (-τ)) := fun t ht ↦ by
  by_cases ht0 : t ≤ 0
  · exact (hx₁.eqOn ⟨ht, ht0⟩).trans ((hφ ⟨ht, ht0⟩).trans (hx₂.eqOn ⟨ht, ht0⟩).symm)
  · have hnorm := norm_sub_le_of_isDrivenRetardedSol hτ hf hx₁ hx₂ (not_le.mp ht0).le
    rw [historySupNorm_congr (ψ := (0 : ℝ → E)) fun θ hθ ↦ by simp [hφ hθ],
      historySupNorm_zero, zero_mul] at hnorm
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

end DrivenGronwall

end DrivenWellPosedness

end DrivenRetardedEquations

end ProbabilityTheory
