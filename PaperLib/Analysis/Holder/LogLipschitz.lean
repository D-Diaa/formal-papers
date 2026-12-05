/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.HolderSpaces
public import PaperLib.Analysis.PlanarEuler.OsgoodDiskFlow
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Holder.Normed

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Topology.MetricSpace.Bounded
import TauCeti.Topology.MetricSpace.Holder

/-!
# Log-Lipschitz Functions, Banach Space, and Domain $LL^1$ Space

Global log-Lipschitz regularity on metric spaces and open domains in real normed spaces:
* `LogLipschitz.logLipWeight`, comparisons with `PlanarEuler.logLipModulus`, and power bounds.
* `LogLipschitz.MemLogLip`, `LogLipschitz.nnLogLipNorm`, and Banach space `LogLipSpace X F`.
* `LogLipschitz.DomainLogLipSpace`, `DomainLogLipOneSpace`, and $C^{1,\alpha}$ / $C^1$ embeddings.
* Positive and negative witnesses (`Real.sqrt |x|` fails `MemLogLip`).
-/

public section
noncomputable section
namespace LogLipschitz

open Filter Metric Set Topology PaperLib.PDE
open TopologicalSpace (Opens)
open TauCeti (HolderSpace)
open scoped BoundedContinuousFunction ENNReal NNReal

/-! ### Section 1: Log-Lipschitz Weight and Modulus Comparisons -/
section Weight

/-- The global log-Lipschitz weight `r ↦ r * (1 + |Real.log r|)`. -/
def logLipWeight (r : ℝ) : ℝ := r * (1 + |Real.log r|)

theorem logLipWeight_def (r : ℝ) : logLipWeight r = r * (1 + |Real.log r|) := by rfl

@[simp] theorem logLipWeight_zero : logLipWeight 0 = 0 := by simp [logLipWeight_def]

@[simp] theorem logLipWeight_one : logLipWeight 1 = 1 := by simp [logLipWeight_def]

theorem logLipWeight_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ logLipWeight r :=
  logLipWeight_def r ▸ mul_nonneg hr (by positivity)

theorem logLipWeight_pos {r : ℝ} (hr : 0 < r) : 0 < logLipWeight r :=
  logLipWeight_def r ▸ mul_pos hr (by positivity)

theorem le_logLipWeight {r : ℝ} (hr : 0 ≤ r) : r ≤ logLipWeight r :=
  logLipWeight_def r ▸ le_mul_of_one_le_right hr (le_add_of_nonneg_right (abs_nonneg _))

/-- Global continuity of `logLipWeight` on `ℝ`. -/
theorem continuous_logLipWeight : Continuous logLipWeight := by
  refine continuous_iff_continuousAt.2 fun r ↦ ?_; rcases eq_or_ne r 0 with rfl | hr
  · rw [ContinuousAt, logLipWeight_zero]
    have h0 := (Real.continuous_mul_log.tendsto 0).abs; simp only [zero_mul, abs_zero] at h0
    have hm : Tendsto (fun x : ℝ ↦ x * |Real.log x|) (𝓝 0) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 <|
        h0.congr fun x ↦ by rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_abs]
    exact (by simpa using tendsto_id.add hm : Tendsto (fun x : ℝ ↦ x + x * |Real.log x|)
      (𝓝 0) (𝓝 0)).congr fun x ↦ by rw [logLipWeight_def]; ring
  · exact (continuousAt_id.mul (continuousAt_const.add (Real.continuousAt_log hr).abs)).congr
      (Eventually.of_forall fun x ↦ (logLipWeight_def x).symm)

/-- Submultiplicativity of `logLipWeight` on `[0, ∞)`. -/
theorem logLipWeight_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    logLipWeight (a * b) ≤ logLipWeight a * logLipWeight b := by
  rcases ha.eq_or_lt with rfl | ha0; · simp
  rcases hb.eq_or_lt with rfl | hb0; · simp
  rw [logLipWeight_def, logLipWeight_def, logLipWeight_def, Real.log_mul ha0.ne' hb0.ne']
  have hlog : 1 + |Real.log a + Real.log b| ≤ (1 + |Real.log a|) * (1 + |Real.log b|) := by
    have := abs_add_le (Real.log a) (Real.log b)
    nlinarith [mul_nonneg (abs_nonneg (Real.log a)) (abs_nonneg (Real.log b))]
  nlinarith [mul_le_mul_of_nonneg_left hlog (mul_nonneg ha hb)]

/-- On `[0, 1]`, `logLipWeight r ≤ PlanarEuler.logLipModulus r`. -/
theorem logLipWeight_le_logLipModulus_of_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    logLipWeight r ≤ PlanarEuler.logLipModulus r := by
  rcases hr0.eq_or_lt with rfl | hrpos; · simp
  rw [logLipWeight_def, PlanarEuler.logLipModulus_of_pos_le_one hrpos hr1,
    abs_of_nonpos (Real.log_nonpos hr0 hr1)]; nlinarith [Real.log_nonpos hr0 hr1]

/-- On `[0, R]`, `logLipWeight r ≤ (1 + max 0 (Real.log R)) * PlanarEuler.logLipModulus r`. -/
theorem logLipWeight_le_mul_logLipModulus {R r : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R) :
    logLipWeight r ≤ (1 + max 0 (Real.log R)) * PlanarEuler.logLipModulus r := by
  rcases le_or_gt r 1 with hr1 | hr1
  · exact (logLipWeight_le_logLipModulus_of_le_one hr0 hr1).trans (le_mul_of_one_le_left
      (PlanarEuler.logLipModulus_nonneg r) (le_add_of_nonneg_right (le_max_left _ _)))
  · rw [logLipWeight_def, abs_of_nonneg (Real.log_pos hr1).le,
      PlanarEuler.logLipModulus_of_one_lt hr1]
    have hfac : 1 + Real.log r ≤ 1 + max 0 (Real.log R) := by
      linarith [Real.log_le_log (zero_lt_one.trans hr1) hrR, le_max_right (0 : ℝ) (Real.log R)]
    have hpos : 0 ≤ 1 + max 0 (Real.log R) := by positivity
    nlinarith

/-- Globally on `[0, ∞)`, `PlanarEuler.logLipModulus r ≤ 2 * logLipWeight r`. -/
theorem logLipModulus_le_two_mul_logLipWeight {r : ℝ} (hr : 0 ≤ r) :
    PlanarEuler.logLipModulus r ≤ 2 * logLipWeight r := by
  rcases hr.eq_or_lt with rfl | hrpos; · simp
  rcases le_or_gt r 1 with hr1 | hr1
  · rw [PlanarEuler.logLipModulus_of_pos_le_one hrpos hr1, logLipWeight_def,
      abs_of_nonpos (Real.log_nonpos hr hr1)]; nlinarith [Real.log_nonpos hr hr1]
  · rw [PlanarEuler.logLipModulus_of_one_lt hr1]
    exact (show r + 1 ≤ 2 * r by linarith).trans
      (mul_le_mul_of_nonneg_left (le_logLipWeight hr) (by norm_num))

/-- Explicit constant bounding `logLipWeight r / r ^ (α : ℝ)` on `[0, D]` for `α < 1`. -/
def logLipHolderBound (α : ℝ≥0) (D : ℝ) : ℝ :=
  max (1 + 1 / (1 - (α : ℝ))) (D ^ (1 - (α : ℝ)) * (1 + max 0 (Real.log D)))

theorem logLipHolderBound_def (α : ℝ≥0) (D : ℝ) : logLipHolderBound α D =
    max (1 + 1 / (1 - (α : ℝ))) (D ^ (1 - (α : ℝ)) * (1 + max 0 (Real.log D))) := by rfl

theorem one_le_logLipHolderBound {α : ℝ≥0} (hα : α < 1) (D : ℝ) : 1 ≤ logLipHolderBound α D :=
  le_trans (le_add_of_nonneg_right (div_nonneg zero_le_one
    (sub_pos.mpr (by exact_mod_cast hα)).le)) (logLipHolderBound_def α D ▸ le_max_left _ _)

/-- Power-law domination `logLipWeight r ≤ logLipHolderBound α D * r ^ (α : ℝ)` on `[0, D]`. -/
theorem logLipWeight_le_mul_rpow {α : ℝ≥0} (hα : α < 1) {D r : ℝ} (hr0 : 0 ≤ r) (hrD : r ≤ D) :
    logLipWeight r ≤ logLipHolderBound α D * r ^ (α : ℝ) := by
  have hbn : 0 ≤ logLipHolderBound α D := zero_le_one.trans (one_le_logLipHolderBound hα D)
  rcases hr0.eq_or_lt with rfl | hrpos; · rw [logLipWeight_zero]; positivity
  have hβ : (0 : ℝ) < 1 - (α : ℝ) := sub_pos.mpr (by exact_mod_cast hα)
  have hm : r ^ (1 - (α : ℝ)) * (1 + |Real.log r|) ≤ logLipHolderBound α D := by
    rw [logLipHolderBound_def]; rcases le_or_gt r 1 with hr1 | hr1
    · refine le_trans ?_ (le_max_left _ _); rw [abs_of_nonpos (Real.log_nonpos hr0 hr1)]
      have ht : 0 < r ^ (1 - (α : ℝ)) := Real.rpow_pos_of_pos hrpos _
      have hn : -((1 - (α : ℝ)) * Real.log r) ≤ (r ^ (1 - (α : ℝ)))⁻¹ - 1 := by
        simpa [Real.log_inv, Real.log_rpow hrpos] using Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
      have h1 : (1 - (α : ℝ)) * (r ^ (1 - (α : ℝ)) * (-Real.log r)) ≤ 1 :=
        ((mul_le_mul_of_nonneg_left hn ht.le).trans_eq' (by ring)).trans
          (by rw [mul_sub, mul_inv_cancel₀ ht.ne', mul_one]; exact sub_le_self _ ht.le)
      linarith [(le_div_iff₀' hβ).mpr h1, Real.rpow_le_one hr0 hr1 hβ.le]
    · refine le_trans ?_ (le_max_right _ _); rw [abs_of_nonneg (Real.log_pos hr1).le]
      exact mul_le_mul (Real.rpow_le_rpow hr0 hrD hβ.le)
        (by linarith [Real.log_le_log hrpos hrD, le_max_right (0 : ℝ) (Real.log D)])
        (add_nonneg zero_le_one (Real.log_pos hr1).le) (Real.rpow_nonneg (hr0.trans hrD) _)
  rw [logLipWeight_def]; nth_rw 1 [← show r ^ (α : ℝ) * r ^ (1 - (α : ℝ)) = r by
    rw [← Real.rpow_add hrpos, add_sub_cancel, Real.rpow_one]]
  exact (mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hr0 _)).trans_eq' (by ring)
end Weight

/-! ### Section 2: Log-Lipschitz Seminorm and Banach Space `LogLipSpace` -/
section Seminorm
variable {X : Type*} {F : Type*} [MetricSpace X] [NormedAddCommGroup F]

private abbrev logLipRatios (f : X → F) : Set ℝ :=
  {c : ℝ | ∃ x y : X, x ≠ y ∧ c = ‖f x - f y‖ / logLipWeight (dist x y)}

/-- Predicate expressing that `f : X → F` is globally log-Lipschitz. -/
def MemLogLip (f : X → F) : Prop :=
  BddAbove {c : ℝ | ∃ x y : X, x ≠ y ∧ c = ‖f x - f y‖ / logLipWeight (dist x y)}

theorem memLogLip_def (f : X → F) : MemLogLip f ↔
    BddAbove {c : ℝ | ∃ x y : X, x ≠ y ∧ c = ‖f x - f y‖ / logLipWeight (dist x y)} := Iff.rfl

theorem memLogLip_iff {f : X → F} :
    MemLogLip f ↔ ∃ C : ℝ, ∀ x y : X, x ≠ y → ‖f x - f y‖ ≤ C * logLipWeight (dist x y) :=
  ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun x y h ↦ (div_le_iff₀ (logLipWeight_pos (dist_pos.mpr h))).mp
    (hC ⟨x, y, h, rfl⟩)⟩, fun ⟨C, hC⟩ ↦ ⟨C, fun _ ⟨x, y, h, hc⟩ ↦
    hc ▸ (div_le_iff₀ (logLipWeight_pos (dist_pos.mpr h))).mpr (hC x y h)⟩⟩

theorem memLogLip_iff_nonneg {f : X → F} :
    MemLogLip f ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : X, ‖f x - f y‖ ≤ C * logLipWeight (dist x y) := by
  rw [memLogLip_iff]
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨max C 0, le_max_right _ _, fun x y ↦ (eq_or_ne x y).elim
    (fun h ↦ by simp [h]) fun hxy ↦ (hC x y hxy).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (logLipWeight_nonneg dist_nonneg))⟩, fun ⟨C, _, h⟩ ↦ ⟨C, fun x y _ ↦ h x y⟩⟩

/-- The global log-Lipschitz seminorm in `ℝ≥0`. -/
def nnLogLipNorm (f : X → F) : ℝ≥0 :=
  Real.toNNReal (sSup {c : ℝ | ∃ x y : X, x ≠ y ∧ c = ‖f x - f y‖ / logLipWeight (dist x y)})

theorem nnLogLipNorm_def (f : X → F) : nnLogLipNorm f = Real.toNNReal
    (sSup {c : ℝ | ∃ x y : X, x ≠ y ∧ c = ‖f x - f y‖ / logLipWeight (dist x y)}) := by rfl

theorem coe_nnLogLipNorm (f : X → F) : (nnLogLipNorm f : ℝ) =
    sSup {c : ℝ | ∃ x y : X, x ≠ y ∧ c = ‖f x - f y‖ / logLipWeight (dist x y)} :=
  Real.coe_toNNReal _ <| Real.sSup_nonneg fun _ ⟨_, _, _, hc⟩ ↦
    hc ▸ div_nonneg (norm_nonneg _) (logLipWeight_nonneg dist_nonneg)

theorem memLogLip_and_nnLogLipNorm_le_iff {f : X → F} {C : ℝ≥0} :
    (MemLogLip f ∧ nnLogLipNorm f ≤ C) ↔
      ∀ x y : X, ‖f x - f y‖ ≤ (C : ℝ) * logLipWeight (dist x y) :=
  ⟨fun ⟨hB, hle⟩ x y ↦ (eq_or_ne x y).elim (fun h ↦ by simp [h]) fun hxy ↦
    (div_le_iff₀ (logLipWeight_pos (dist_pos.mpr hxy))).mp
      ((coe_nnLogLipNorm f ▸ le_csSup hB ⟨x, y, hxy, rfl⟩).trans (by exact_mod_cast hle)),
   fun h ↦ ⟨memLogLip_iff.mpr ⟨C, fun x y _ ↦ h x y⟩, by
    rw [← NNReal.coe_le_coe, coe_nnLogLipNorm]
    exact Real.sSup_le (fun _ ⟨x, y, hxy, hc⟩ ↦
      hc ▸ (div_le_iff₀ (logLipWeight_pos (dist_pos.mpr hxy))).mpr (h x y)) C.coe_nonneg⟩⟩

theorem norm_sub_le_nnLogLipNorm_mul {f : X → F} (hf : MemLogLip f) (x y : X) :
    ‖f x - f y‖ ≤ (nnLogLipNorm f : ℝ) * logLipWeight (dist x y) :=
  (memLogLip_and_nnLogLipNorm_le_iff.mp ⟨hf, le_rfl⟩) x y

theorem nnLogLipNorm_le_of_forall {f : X → F} {C : ℝ≥0}
    (h : ∀ x y : X, ‖f x - f y‖ ≤ (C : ℝ) * logLipWeight (dist x y)) : nnLogLipNorm f ≤ C :=
  (memLogLip_and_nnLogLipNorm_le_iff.mpr h).2

theorem memLogLip_of_forall {f : X → F} {C : ℝ}
    (h : ∀ x y : X, ‖f x - f y‖ ≤ C * logLipWeight (dist x y)) : MemLogLip f :=
  memLogLip_iff.mpr ⟨C, fun x y _ ↦ h x y⟩

@[simp] theorem memLogLip_const (c : F) : MemLogLip (Function.const X c) :=
  memLogLip_of_forall (C := 0) fun _ _ ↦ by simp

@[simp] theorem memLogLip_zero : MemLogLip (0 : X → F) := memLogLip_const 0

@[simp] theorem nnLogLipNorm_const (c : F) : nnLogLipNorm (Function.const X c) = 0 :=
  le_antisymm (nnLogLipNorm_le_of_forall fun _ _ ↦ by simp) bot_le

@[simp] theorem nnLogLipNorm_zero : nnLogLipNorm (0 : X → F) = 0 := nnLogLipNorm_const 0

theorem MemLogLip.neg {f : X → F} (hf : MemLogLip f) : MemLogLip (-f) := memLogLip_of_forall
  fun x y ↦ by rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, dist_comm]
               exact norm_sub_le_nnLogLipNorm_mul hf y x

@[simp] theorem nnLogLipNorm_neg (f : X → F) : nnLogLipNorm (-f) = nnLogLipNorm f := by
  have heq : logLipRatios (-f) = logLipRatios f := Set.ext fun c ↦ by
    simp only [logLipRatios, Set.mem_ofPred_eq, Pi.neg_apply, neg_sub_neg]
    exact ⟨fun ⟨x, y, h, hc⟩ ↦ ⟨y, x, h.symm, by rw [hc, norm_sub_rev, dist_comm]⟩,
      fun ⟨x, y, h, hc⟩ ↦ ⟨y, x, h.symm, by rw [hc, norm_sub_rev, dist_comm]⟩⟩
  simpa only [nnLogLipNorm_def] using congrArg Real.toNNReal (congrArg sSup heq)

private lemma norm_add_sub_le {f g : X → F} (hf : MemLogLip f) (hg : MemLogLip g) (x y : X) :
    ‖(f + g) x - (f + g) y‖ ≤
      ((nnLogLipNorm f + nnLogLipNorm g : ℝ≥0) : ℝ) * logLipWeight (dist x y) := by
  push_cast; rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_sub_le_nnLogLipNorm_mul hf x y) (norm_sub_le_nnLogLipNorm_mul hg x y))

theorem MemLogLip.add {f g : X → F} (hf : MemLogLip f) (hg : MemLogLip g) : MemLogLip (f + g) :=
  memLogLip_of_forall (norm_add_sub_le hf hg)

theorem nnLogLipNorm_add_le {f g : X → F} (hf : MemLogLip f) (hg : MemLogLip g) :
    nnLogLipNorm (f + g) ≤ nnLogLipNorm f + nnLogLipNorm g :=
  nnLogLipNorm_le_of_forall (norm_add_sub_le hf hg)

theorem MemLogLip.sub {f g : X → F} (hf : MemLogLip f) (hg : MemLogLip g) : MemLogLip (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem MemLogLip.smul [NormedSpace ℝ F] (c : ℝ) {f : X → F} (hf : MemLogLip f) :
    MemLogLip (c • f) := memLogLip_of_forall (C := ‖c‖ * nnLogLipNorm f) fun x y ↦ by
  rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_nnLogLipNorm_mul hf x y) (norm_nonneg c)

@[simp] theorem nnLogLipNorm_smul [NormedSpace ℝ F] (c : ℝ) (f : X → F) :
    nnLogLipNorm (c • f) = ‖c‖₊ * nnLogLipNorm f := by
  rcases eq_or_ne c 0 with rfl | hc; · simp
  rw [← NNReal.coe_inj, NNReal.coe_mul, coe_nnNorm, coe_nnLogLipNorm, coe_nnLogLipNorm]
  have hS : logLipRatios (c • f) = (fun a : ℝ ↦ ‖c‖ * a) '' logLipRatios f := Set.ext fun a ↦ by
    simp only [logLipRatios, Set.mem_ofPred_eq, Set.mem_image, Pi.smul_apply, ← smul_sub,
      norm_smul, mul_div_assoc]; exact ⟨fun ⟨x, y, h, ha⟩ ↦ ⟨_, ⟨x, y, h, rfl⟩, ha.symm⟩,
      fun ⟨_, ⟨x, y, h, rfl⟩, ha⟩ ↦ ⟨x, y, h, ha.symm⟩⟩
  change sSup (logLipRatios (c • f)) = ‖c‖ * sSup (logLipRatios f)
  rw [hS, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg (norm_nonneg c)]; rfl

theorem MemLogLip.nnLogLipNorm_eq_zero_iff {f : X → F} (hf : MemLogLip f) :
    nnLogLipNorm f = 0 ↔ ∀ x y : X, f x = f y :=
  ⟨fun h0 x y ↦ sub_eq_zero.mp <| norm_le_zero_iff.mp <| by
      simpa [h0] using norm_sub_le_nnLogLipNorm_mul hf x y,
    fun hc ↦ le_antisymm (nnLogLipNorm_le_of_forall fun x y ↦ by simp [hc x y]) bot_le⟩

/-- Every `MemLogLip` map is uniformly continuous. -/
theorem MemLogLip.uniformContinuous {f : X → F} (hf : MemLogLip f) : UniformContinuous f := by
  rw [Metric.uniformContinuous_iff]; intro ε hε
  set C : ℝ := (nnLogLipNorm f : ℝ) + 1; have hC : 0 < C := by positivity
  obtain ⟨δ, hδ, hb⟩ := Metric.tendsto_nhds_nhds.mp (show Tendsto logLipWeight (𝓝 0) (𝓝 0) by
    simpa [logLipWeight_zero] using continuous_logLipWeight.tendsto 0) (ε / C) (div_pos hε hC)
  refine ⟨δ, hδ, fun {x y} hxy ↦ ?_⟩
  have hw : logLipWeight (dist x y) < ε / C := by
    simpa [Real.dist_eq, abs_of_nonneg (logLipWeight_nonneg dist_nonneg)] using
      hb (x := dist x y) (by simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hxy)
  calc dist (f x) (f y) = ‖f x - f y‖ := dist_eq_norm _ _
    _ ≤ C * logLipWeight (dist x y) := (norm_sub_le_nnLogLipNorm_mul hf x y).trans
        (mul_le_mul_of_nonneg_right (by linarith) (logLipWeight_nonneg dist_nonneg))
    _ < ε := (mul_lt_mul_of_pos_left hw hC).trans_eq (mul_div_cancel₀ ε hC.ne')

theorem MemLogLip.continuous {f : X → F} (hf : MemLogLip f) : Continuous f :=
  hf.uniformContinuous.continuous
end Seminorm

section Space
universe u v

/-- The `ℝ`-submodule of bounded continuous global log-Lipschitz functions. -/
def logLipSubmodule (X : Type u) (F : Type v) [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : Submodule ℝ (X →ᵇ F) where
  carrier := {f | MemLogLip (f : X → F)}; zero_mem' := memLogLip_zero
  add_mem' hf hg := hf.add hg; smul_mem' c _ hf := hf.smul c

theorem logLipSubmodule_def {X : Type u} {F : Type v} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    (logLipSubmodule X F : Set (X →ᵇ F)) = {f : X →ᵇ F | MemLogLip (f : X → F)} := by rfl

@[simp] theorem mem_logLipSubmodule_iff {X : Type u} {F : Type v} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : X →ᵇ F) :
    f ∈ logLipSubmodule X F ↔ MemLogLip (f : X → F) := Iff.rfl

/-- Banach space of bounded continuous globally log-Lipschitz maps with `‖f‖_∞ + [f]_{LL}`. -/
structure LogLipSpace (X : Type u) (F : Type v) [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- The underlying bounded continuous log-Lipschitz function in `logLipSubmodule`. -/
  toLogLipSubmodule : logLipSubmodule X F

namespace LogLipSpace
variable {X : Type u} {F : Type v} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Underlying bounded continuous function of an element of `LogLipSpace X F`. -/
def toBoundedContinuousFunction (f : LogLipSpace X F) : X →ᵇ F := f.toLogLipSubmodule.1

theorem toBoundedContinuousFunction_def (f : LogLipSpace X F) :
    f.toBoundedContinuousFunction = f.toLogLipSubmodule.1 := by rfl

/-- Promote a bounded continuous `MemLogLip` function to `LogLipSpace X F`. -/
def ofBoundedContinuousFunction (f : X →ᵇ F) (hf : MemLogLip (f : X → F)) : LogLipSpace X F :=
  ⟨⟨f, (mem_logLipSubmodule_iff f).mpr hf⟩⟩

theorem ofBoundedContinuousFunction_def (f : X →ᵇ F) (hf : MemLogLip (f : X → F)) :
    ofBoundedContinuousFunction f hf = ⟨⟨f, (mem_logLipSubmodule_iff f).mpr hf⟩⟩ := by rfl

instance instFunLike : FunLike (LogLipSpace X F) X F where
  coe f x := f.toBoundedContinuousFunction x
  coe_injective f g h := by cases f; cases g; congr 1; exact Subtype.ext (DFunLike.ext' h)

@[simp] theorem toBoundedContinuousFunction_ofBoundedContinuousFunction (f : X →ᵇ F)
    (hf : MemLogLip (f : X → F)) :
    (ofBoundedContinuousFunction f hf).toBoundedContinuousFunction = f := by rfl

@[simp] theorem toBoundedContinuousFunction_apply (f : LogLipSpace X F) (x : X) :
    f.toBoundedContinuousFunction x = f x := by rfl

@[simp] theorem coe_toBoundedContinuousFunction (f : LogLipSpace X F) :
    (f.toBoundedContinuousFunction : X → F) = f := by rfl

@[simp] theorem ofBoundedContinuousFunction_apply (f : X →ᵇ F)
    (hf : MemLogLip (f : X → F)) (x : X) : ofBoundedContinuousFunction f hf x = f x := by rfl

theorem continuous (f : LogLipSpace X F) : Continuous (f : X → F) := f.1.1.continuous

theorem memLogLip (f : LogLipSpace X F) : MemLogLip (f : X → F) := f.1.2

theorem norm_sub_le (f : LogLipSpace X F) (x y : X) :
    ‖f x - f y‖ ≤ (nnLogLipNorm (f : X → F) : ℝ) * logLipWeight (dist x y) :=
  norm_sub_le_nnLogLipNorm_mul f.memLogLip x y

@[ext] theorem ext {f g : LogLipSpace X F} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

theorem toBoundedContinuousFunction_injective :
    Function.Injective (toBoundedContinuousFunction : LogLipSpace X F → X →ᵇ F) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

instance instZero : Zero (LogLipSpace X F) := ⟨⟨0⟩⟩

instance instAdd : Add (LogLipSpace X F) := ⟨fun f g ↦ ⟨f.1 + g.1⟩⟩

instance instNeg : Neg (LogLipSpace X F) := ⟨fun f ↦ ⟨-f.1⟩⟩

instance instSub : Sub (LogLipSpace X F) := ⟨fun f g ↦ ⟨f.1 - g.1⟩⟩

instance instSMulReal : SMul ℝ (LogLipSpace X F) := ⟨fun c f ↦ ⟨c • f.1⟩⟩

instance instSMulNat : SMul ℕ (LogLipSpace X F) := ⟨fun n f ↦ ⟨n • f.1⟩⟩

instance instSMulInt : SMul ℤ (LogLipSpace X F) := ⟨fun n f ↦ ⟨n • f.1⟩⟩

@[simp] theorem toBoundedContinuousFunction_zero :
    (0 : LogLipSpace X F).toBoundedContinuousFunction = 0 := by rfl

@[simp] theorem toBoundedContinuousFunction_add (f g : LogLipSpace X F) :
    (f + g).toBoundedContinuousFunction =
      f.toBoundedContinuousFunction + g.toBoundedContinuousFunction := by rfl

@[simp] theorem toBoundedContinuousFunction_neg (f : LogLipSpace X F) :
    (-f).toBoundedContinuousFunction = -f.toBoundedContinuousFunction := by rfl

@[simp] theorem toBoundedContinuousFunction_sub (f g : LogLipSpace X F) :
    (f - g).toBoundedContinuousFunction =
      f.toBoundedContinuousFunction - g.toBoundedContinuousFunction := by rfl

@[simp] theorem toBoundedContinuousFunction_smul (c : ℝ) (f : LogLipSpace X F) :
    (c • f).toBoundedContinuousFunction = c • f.toBoundedContinuousFunction := by rfl

@[simp] theorem zero_apply (x : X) : (0 : LogLipSpace X F) x = 0 := by rfl

@[simp] theorem add_apply (f g : LogLipSpace X F) (x : X) : (f + g) x = f x + g x := by rfl

@[simp] theorem neg_apply (f : LogLipSpace X F) (x : X) : (-f) x = -f x := by rfl

@[simp] theorem sub_apply (f g : LogLipSpace X F) (x : X) : (f - g) x = f x - g x := by rfl

@[simp] theorem smul_apply (c : ℝ) (f : LogLipSpace X F) (x : X) : (c • f) x = c • f x := by rfl

@[simp] theorem coe_zero : ⇑(0 : LogLipSpace X F) = 0 := funext zero_apply

@[simp] theorem coe_add (f g : LogLipSpace X F) : ⇑(f + g) = f + g := funext (add_apply f g)

@[simp] theorem coe_smul (c : ℝ) (f : LogLipSpace X F) : ⇑(c • f) = c • ⇑f :=
  funext (smul_apply c f)

instance instAddCommGroup : AddCommGroup (LogLipSpace X F) :=
  Function.Injective.addCommGroup toBoundedContinuousFunction
    toBoundedContinuousFunction_injective toBoundedContinuousFunction_zero
    toBoundedContinuousFunction_add toBoundedContinuousFunction_neg
    toBoundedContinuousFunction_sub (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

instance instModule : Module ℝ (LogLipSpace X F) :=
  Function.Injective.module ℝ
    ({ toFun := toBoundedContinuousFunction, map_zero' := toBoundedContinuousFunction_zero,
       map_add' := toBoundedContinuousFunction_add } : LogLipSpace X F →+ (X →ᵇ F))
    toBoundedContinuousFunction_injective toBoundedContinuousFunction_smul

/-- The supremum-plus-log-Lipschitz norm `‖f‖_∞ + [f]_{LL}`. -/
instance instNorm : Norm (LogLipSpace X F) where
  norm f := ‖f.toBoundedContinuousFunction‖ + nnLogLipNorm (f : X → F)

theorem norm_def (f : LogLipSpace X F) :
    ‖f‖ = ‖f.toBoundedContinuousFunction‖ + nnLogLipNorm (f : X → F) := by rfl

instance instNormedAddCommGroup : NormedAddCommGroup (LogLipSpace X F) :=
  NormedAddCommGroup.ofCore (𝕜 := ℝ)
    { norm_nonneg f := norm_def f ▸ add_nonneg (norm_nonneg _) NNReal.zero_le_coe
      norm_smul c f := by
        rw [norm_def, norm_def, toBoundedContinuousFunction_smul, norm_smul, coe_smul,
          nnLogLipNorm_smul, NNReal.coe_mul, coe_nnNorm, mul_add]
      norm_triangle f g := by
        rw [norm_def, norm_def, norm_def, toBoundedContinuousFunction_add, coe_add]
        have : (nnLogLipNorm ((f : X → F) + (g : X → F)) : ℝ) ≤
            nnLogLipNorm (f : X → F) + nnLogLipNorm (g : X → F) := by
          exact_mod_cast nnLogLipNorm_add_le f.memLogLip g.memLogLip
        linarith [norm_add_le f.toBoundedContinuousFunction g.toBoundedContinuousFunction]
      norm_eq_zero_iff f := ⟨fun hf ↦ ext fun x ↦ by
        rw [← f.toBoundedContinuousFunction_apply, zero_apply]
        exact norm_eq_zero.mp <| le_antisymm
          ((f.toBoundedContinuousFunction.norm_coe_le_norm x).trans <| (norm_def f ▸
            le_add_of_nonneg_right NNReal.zero_le_coe : ‖f.toBoundedContinuousFunction‖ ≤ ‖f‖
            ).trans_eq hf) (norm_nonneg _), by rintro rfl; simp [norm_def]⟩ }

instance instNormedSpace : NormedSpace ℝ (LogLipSpace X F) where
  norm_smul_le c f := by
    rw [norm_def, norm_def, toBoundedContinuousFunction_smul, norm_smul, coe_smul,
      nnLogLipNorm_smul, NNReal.coe_mul, coe_nnNorm, mul_add]

theorem norm_toBoundedContinuousFunction_le (f : LogLipSpace X F) :
    ‖f.toBoundedContinuousFunction‖ ≤ ‖f‖ :=
  norm_def f ▸ le_add_of_nonneg_right NNReal.zero_le_coe

theorem nnLogLipNorm_le (f : LogLipSpace X F) : (nnLogLipNorm (f : X → F) : ℝ) ≤ ‖f‖ :=
  norm_def f ▸ le_add_of_nonneg_left (norm_nonneg _)

theorem norm_apply_le (f : LogLipSpace X F) (x : X) : ‖f x‖ ≤ ‖f‖ :=
  (f.toBoundedContinuousFunction.norm_coe_le_norm x).trans f.norm_toBoundedContinuousFunction_le

/-- Continuous linear inclusion into bounded continuous functions. -/
def toBoundedContinuousFunctionCLM : LogLipSpace X F →L[ℝ] (X →ᵇ F) :=
  LinearMap.mkContinuous ⟨⟨toBoundedContinuousFunction, toBoundedContinuousFunction_add⟩,
    toBoundedContinuousFunction_smul⟩ 1 fun f ↦
      (one_mul ‖f‖).symm ▸ f.norm_toBoundedContinuousFunction_le

theorem toBoundedContinuousFunctionCLM_def : toBoundedContinuousFunctionCLM (X := X) (F := F) =
    LinearMap.mkContinuous ⟨⟨toBoundedContinuousFunction, toBoundedContinuousFunction_add⟩,
      toBoundedContinuousFunction_smul⟩ 1 fun f ↦
        (one_mul ‖f‖).symm ▸ f.norm_toBoundedContinuousFunction_le := by rfl

@[simp] theorem toBoundedContinuousFunctionCLM_apply (f : LogLipSpace X F) :
    toBoundedContinuousFunctionCLM f = f.toBoundedContinuousFunction := by rfl

theorem norm_toBoundedContinuousFunctionCLM_le_one :
    ‖toBoundedContinuousFunctionCLM (X := X) (F := F)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Point evaluation as a continuous linear map on `LogLipSpace X F`. -/
def evalCLM (x : X) : LogLipSpace X F →L[ℝ] F :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp toBoundedContinuousFunctionCLM

theorem evalCLM_def (x : X) : evalCLM (X := X) (F := F) x =
    (BoundedContinuousFunction.evalCLM ℝ x).comp toBoundedContinuousFunctionCLM := by rfl

@[simp] theorem evalCLM_apply (x : X) (f : LogLipSpace X F) : evalCLM x f = f x := by rfl

theorem norm_evalCLM_le_one (x : X) : ‖evalCLM (X := X) (F := F) x‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by simpa using f.norm_apply_le x

/-- `LogLipSpace X F` is complete (a Banach space) whenever `F` is complete. -/
instance instCompleteSpace [CompleteSpace F] : CompleteSpace (LogLipSpace X F) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete
      ((toBoundedContinuousFunctionCLM (X := X) (F := F)).uniformContinuous.comp_cauchySeq hu)
    have hG' : Tendsto (fun n ↦ (u n).toBoundedContinuousFunction) atTop (𝓝 G) := hG
    have hsub : ∀ {N : ℕ} {C : ℝ≥0}, (∀ n ≥ N, ‖u n - u N‖ ≤ C) →
        ‖G - (u N).toBoundedContinuousFunction‖ ≤ C ∧
          ∀ x y, ‖(G x - u N x) - (G y - u N y)‖ ≤ (C : ℝ) * logLipWeight (dist x y) :=
      fun {N C} hbd ↦ ⟨by
        rw [← dist_eq_norm]; refine le_of_tendsto (hG'.dist tendsto_const_nhds) ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        rw [dist_eq_norm, ← toBoundedContinuousFunction_sub]
        exact (u n - u N).norm_toBoundedContinuousFunction_le.trans (hbd n hn), fun x y ↦ by
        refine le_of_tendsto (((((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto
          G).comp hG').sub tendsto_const_nhds).sub ((((BoundedContinuousFunction.evalCLM ℝ
          y).continuous.tendsto G).comp hG').sub tendsto_const_nhds)).norm ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        simpa [sub_apply] using ((u n - u N).norm_sub_le x y).trans (mul_le_mul_of_nonneg_right
          ((u n - u N).nnLogLipNorm_le.trans (hbd n hn)) (logLipWeight_nonneg dist_nonneg))⟩
    have hmem : MemLogLip (G : X → F) := by
      rcases Metric.cauchySeq_iff.mp hu 1 zero_lt_one with ⟨N, hN⟩
      have h1 := memLogLip_of_forall (hsub (N := N) (C := 1) fun n hn ↦ by
        simpa only [dist_eq_norm, NNReal.coe_one] using (hN n hn N le_rfl).le).2
      rw [show (G : X → F) = (fun x ↦ G x - u N x) + (u N : X → F) from funext fun _ ↦ by simp]
      exact h1.add (u N).memLogLip
    let Glim := ofBoundedContinuousFunction G hmem
    refine ⟨Glim, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    let C : ℝ≥0 := ⟨ε / 4, by positivity⟩; have hC : (C : ℝ) = ε / 4 := rfl
    rcases Metric.cauchySeq_iff.mp hu (ε / 4) (by positivity) with ⟨N, hN⟩
    have hbd : ∀ n ≥ N, ‖u n - u N‖ ≤ C := fun n hn ↦ by
      rw [hC]; simpa only [dist_eq_norm] using (hN n hn N le_rfl).le
    obtain ⟨hsup, hpt⟩ := hsub hbd
    have hsem : (nnLogLipNorm ((Glim - u N : LogLipSpace X F) : X → F) : ℝ) ≤ C := by
      exact_mod_cast nnLogLipNorm_le_of_forall fun x y ↦ by simpa [Glim] using hpt x y
    have hNlim : ‖u N - Glim‖ ≤ 2 * (C : ℝ) := by
      rw [norm_sub_rev, norm_def, toBoundedContinuousFunction_sub,
        toBoundedContinuousFunction_ofBoundedContinuousFunction]; linarith
    exact ⟨N, fun n hn ↦ by
      rw [dist_eq_norm]
      linarith [norm_sub_le_norm_sub_add_norm_sub (u n) (u N) Glim, hbd n hn, hC]⟩

/-- Constant function as an element of `LogLipSpace X F`. -/
def const (c : F) : LogLipSpace X F :=
  ofBoundedContinuousFunction (BoundedContinuousFunction.const X c) (memLogLip_const c)

theorem const_def (c : F) : const (X := X) c =
    ofBoundedContinuousFunction (BoundedContinuousFunction.const X c) (memLogLip_const c) := by rfl

@[simp] theorem toBoundedContinuousFunction_const (c : F) :
    (const (X := X) c).toBoundedContinuousFunction = BoundedContinuousFunction.const X c := by rfl

@[simp] theorem const_apply (c : F) (x : X) : const c x = c := by rfl

@[simp] theorem const_zero : const (X := X) (0 : F) = 0 := by ext; simp

@[simp] theorem const_add (c d : F) : const (X := X) (c + d) = const c + const d := by ext; simp

@[simp] theorem const_smul (c : ℝ) (d : F) : const (X := X) (c • d) = c • const d := by ext; simp

theorem norm_const_le (c : F) : ‖const (X := X) c‖ ≤ ‖c‖ := by
  rw [norm_def, toBoundedContinuousFunction_const, show ((const (X := X) c : LogLipSpace X F) :
      X → F) = Function.const X c from funext (const_apply c), nnLogLipNorm_const, NNReal.coe_zero,
    add_zero]
  exact BoundedContinuousFunction.norm_const_le c

@[simp] theorem norm_const [Nonempty X] (c : F) : ‖const (X := X) c‖ = ‖c‖ :=
  le_antisymm (norm_const_le c) ((const c).norm_apply_le (Classical.arbitrary X))

/-- Continuous linear map assigning constant functions in `LogLipSpace X F`. -/
def constL : F →L[ℝ] LogLipSpace X F :=
  LinearMap.mkContinuous ⟨⟨const, const_add⟩, const_smul⟩ 1 fun c ↦ by simpa using norm_const_le c

theorem constL_def : constL (X := X) (F := F) =
    LinearMap.mkContinuous ⟨⟨const, const_add⟩, const_smul⟩ 1
      fun c ↦ by simpa using norm_const_le (X := X) c := by rfl

@[simp] theorem constL_apply (c : F) : constL (X := X) c = const c := by rfl

theorem norm_constL_le_one : ‖constL (X := X) (F := F)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp] theorem norm_constL [Nonempty X] [Nontrivial F] : ‖constL (X := X) (F := F)‖ = 1 := by
  obtain ⟨y, hy⟩ := exists_ne (0 : F); refine le_antisymm norm_constL_le_one ?_
  simpa only [constL_apply, norm_const, le_mul_iff_one_le_left (norm_pos_iff.mpr hy)] using
    (constL (X := X)).le_opNorm y

instance instNontrivial [Nonempty X] [Nontrivial F] : Nontrivial (LogLipSpace X F) := by
  obtain ⟨y, hy⟩ := exists_ne (0 : F)
  exact ⟨⟨const y, 0, fun h ↦ hy <| by
    simpa using congrArg (fun f : LogLipSpace X F ↦ f (Classical.arbitrary X)) h⟩⟩

/-! ### Section 3: Embeddings with Hölder Spaces -/
section Embeddings

private lemma holderOne_dist_le (f : HolderSpace 1 X F) (x y : X) :
    ‖f.toBoundedContinuousFunction x - f.toBoundedContinuousFunction y‖ ≤
      (nnHolderNorm 1 (f.toBoundedContinuousFunction : X → F) : ℝ) * logLipWeight (dist x y) := by
  have h := f.holderWith.dist_le x y
  rw [dist_eq_norm, NNReal.coe_one, Real.rpow_one,
    ← HolderSpace.coe_toBoundedContinuousFunction] at h
  exact h.trans (mul_le_mul_of_nonneg_left (le_logLipWeight dist_nonneg) NNReal.zero_le_coe)

/-- A `1`-Hölder (bounded Lipschitz) function satisfies `MemLogLip`. -/
theorem memLogLip_of_holderOne (f : HolderSpace 1 X F) :
    MemLogLip (f.toBoundedContinuousFunction : X → F) := memLogLip_of_forall (holderOne_dist_le f)

/-- Continuous linear embedding `TauCeti.HolderSpace 1 X F →L[ℝ] LogLipSpace X F`. -/
def ofHolderSpaceOneL : HolderSpace 1 X F →L[ℝ] LogLipSpace X F :=
  LinearMap.mkContinuous
    ⟨⟨fun f ↦ ofBoundedContinuousFunction f.toBoundedContinuousFunction (memLogLip_of_holderOne f),
      fun _ _ ↦ ext fun _ ↦ by simp⟩, fun _ _ ↦ ext fun _ ↦ by simp⟩ 1 fun f ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk, norm_def,
        toBoundedContinuousFunction_ofBoundedContinuousFunction, HolderSpace.norm_def,
        ← coe_toBoundedContinuousFunction, toBoundedContinuousFunction_ofBoundedContinuousFunction]
      have hsem : (nnLogLipNorm (f.toBoundedContinuousFunction : X → F) : ℝ) ≤
          nnHolderNorm 1 (f.toBoundedContinuousFunction : X → F) := by
        exact_mod_cast nnLogLipNorm_le_of_forall (holderOne_dist_le f)
      linarith

theorem ofHolderSpaceOneL_def (f : HolderSpace 1 X F) : ofHolderSpaceOneL f =
    ofBoundedContinuousFunction f.toBoundedContinuousFunction (memLogLip_of_holderOne f) := by rfl

@[simp] theorem ofHolderSpaceOneL_apply (f : HolderSpace 1 X F) (x : X) :
    ofHolderSpaceOneL f x = f x := by
  rw [ofHolderSpaceOneL_def, ofBoundedContinuousFunction_apply,
    HolderSpace.toBoundedContinuousFunction_apply]

@[simp] theorem toBoundedContinuousFunction_ofHolderSpaceOneL (f : HolderSpace 1 X F) :
    (ofHolderSpaceOneL f).toBoundedContinuousFunction = f.toBoundedContinuousFunction := by
  rw [ofHolderSpaceOneL_def, toBoundedContinuousFunction_ofBoundedContinuousFunction]

theorem norm_ofHolderSpaceOneL_le_one : ‖ofHolderSpaceOneL (X := X) (F := F)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem ofHolderSpaceOneL_injective : Function.Injective (ofHolderSpaceOneL (X := X) (F := F)) :=
  fun _ _ h ↦ HolderSpace.ext fun x ↦ by simpa using DFunLike.congr_fun h x

/-- On a bounded metric space `X`, every `f : LogLipSpace X F` is `α`-Hölder for `α < 1`. -/
theorem holderWith_of_lt_one [BoundedSpace X] {α : ℝ≥0} (hα : α < 1) (f : LogLipSpace X F) :
    HolderWith (nnLogLipNorm (f : X → F) *
      (logLipHolderBound α (diam (Set.univ : Set X))).toNNReal) α (f : X → F) := by
  intro x y; set D : ℝ := diam (Set.univ : Set X)
  have hbn : 0 ≤ logLipHolderBound α D := zero_le_one.trans (one_le_logLipHolderBound hα D)
  have h3 : dist (f x) (f y) ≤ ((nnLogLipNorm (f : X → F) *
      (logLipHolderBound α D).toNNReal : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
    rw [dist_eq_norm, NNReal.coe_mul, Real.coe_toNNReal _ hbn, mul_assoc]
    exact (f.norm_sub_le x y).trans (mul_le_mul_of_nonneg_left (logLipWeight_le_mul_rpow hα
      dist_nonneg (Metric.dist_le_diam_of_mem (Bornology.isBounded_univ.2 inferInstance)
        (mem_univ x) (mem_univ y))) NNReal.zero_le_coe)
  rw [edist_dist, edist_dist]; refine (ENNReal.ofReal_le_ofReal h3).trans_eq ?_
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg]

theorem memHolder_of_lt_one [BoundedSpace X] {α : ℝ≥0} (hα : α < 1) (f : LogLipSpace X F) :
    MemHolder α (f.toBoundedContinuousFunction : X → F) :=
  (coe_toBoundedContinuousFunction f).symm ▸ (holderWith_of_lt_one hα f).memHolder

/-- On bounded `X`, `LogLipSpace X F →L[ℝ] TauCeti.HolderSpace α X F` for `α < 1`. -/
def toHolderSpaceL [BoundedSpace X] {α : ℝ≥0} (hα : α < 1) :
    LogLipSpace X F →L[ℝ] HolderSpace α X F :=
  LinearMap.mkContinuous
    ⟨⟨fun f ↦ HolderSpace.ofBoundedContinuousFunction f.toBoundedContinuousFunction
        (memHolder_of_lt_one hα f),
      fun _ _ ↦ HolderSpace.ext fun _ ↦ by simp [HolderSpace.add_apply]⟩,
      fun _ _ ↦ HolderSpace.ext fun _ ↦ by simp [HolderSpace.smul_apply]⟩
    (logLipHolderBound α (diam (Set.univ : Set X))) fun f ↦ by
      set D : ℝ := diam (Set.univ : Set X)
      have hC1 : 1 ≤ logLipHolderBound α D := one_le_logLipHolderBound hα D
      have hsem' := NNReal.coe_le_coe.2 (holderWith_of_lt_one hα f).nnholderNorm_le
      rw [NNReal.coe_mul, Real.coe_toNNReal _ (zero_le_one.trans hC1)] at hsem'
      rw [LinearMap.coe_mk, AddHom.coe_mk, HolderSpace.norm_def,
        HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction,
        coe_toBoundedContinuousFunction, norm_def]
      nlinarith [norm_nonneg f.toBoundedContinuousFunction,
        NNReal.coe_nonneg (nnLogLipNorm (f : X → F))]

theorem toHolderSpaceL_def [BoundedSpace X] {α : ℝ≥0} (hα : α < 1) (f : LogLipSpace X F) :
    toHolderSpaceL hα f = HolderSpace.ofBoundedContinuousFunction
      f.toBoundedContinuousFunction (memHolder_of_lt_one hα f) := by rfl

@[simp] theorem toHolderSpaceL_apply [BoundedSpace X] {α : ℝ≥0} (hα : α < 1)
    (f : LogLipSpace X F) (x : X) : toHolderSpaceL hα f x = f x := by
  rw [toHolderSpaceL_def, HolderSpace.ofBoundedContinuousFunction_apply,
    toBoundedContinuousFunction_apply]

@[simp] theorem toBoundedContinuousFunction_toHolderSpaceL [BoundedSpace X] {α : ℝ≥0}
    (hα : α < 1) (f : LogLipSpace X F) :
    (toHolderSpaceL hα f).toBoundedContinuousFunction = f.toBoundedContinuousFunction := by
  rw [toHolderSpaceL_def]
  exact HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction _ _

theorem norm_toHolderSpaceL_le [BoundedSpace X] {α : ℝ≥0} (hα : α < 1) :
    ‖toHolderSpaceL (X := X) (F := F) hα‖ ≤ logLipHolderBound α (diam (Set.univ : Set X)) :=
  LinearMap.mkContinuous_norm_le _ (zero_le_one.trans (one_le_logLipHolderBound hα _)) _

theorem toHolderSpaceL_injective [BoundedSpace X] {α : ℝ≥0} (hα : α < 1) :
    Function.Injective (toHolderSpaceL (X := X) (F := F) hα) :=
  fun _ _ h ↦ ext fun x ↦ by simpa using congrArg (fun g : HolderSpace α X F ↦ g x) h
end Embeddings
end LogLipSpace
end Space

/-! ### Section 4: Domain Spaces `DomainLogLipSpace` and `DomainLogLipOneSpace` -/
section Domain
universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Banach space of bounded continuous globally log-Lipschitz functions on `closure U`. -/
abbrev DomainLogLipSpace (U : Opens E) (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  LogLipSpace (closure (U : Set E)) F

private lemma mem_of_dense_isClosed {α : Type*} [TopologicalSpace α] {s t : Set α}
    (hs : Dense s) (ht : IsClosed t) (h : s ⊆ t) (x : α) : x ∈ t :=
  closure_minimal h ht (hs.closure_eq ▸ mem_univ x)

omit [NormedSpace ℝ E] in
private lemma closure_bcf_norm_le_of_open {U : Opens E} {G : Type*} [NormedAddCommGroup G]
    (g : closure (U : Set E) →ᵇ G) {M : ℝ} (hM : 0 ≤ M)
    (hU : ∀ x (hx : x ∈ (U : Set E)), ‖g ⟨x, subset_closure hx⟩‖ ≤ M) : ‖g‖ ≤ M :=
  (BoundedContinuousFunction.norm_le hM).2 fun y ↦ mem_of_dense_isClosed
    (dense_open_in_closure (U : Set E)) (isClosed_le g.continuous.norm continuous_const)
    (fun z hz ↦ hU z.1 hz) y

omit [NormedSpace ℝ E] in
private lemma forall_closure_le_of_open {F : Type v} [NormedAddCommGroup F] {U : Opens E}
    {g : closure (U : Set E) → F} (hg : Continuous g) (C : ℝ) (hU : ∀ (x : E)
      (hx : x ∈ (U : Set E)) (y : E) (hy : y ∈ (U : Set E)), x ≠ y →
        ‖g ⟨x, subset_closure hx⟩ - g ⟨y, subset_closure hy⟩‖ ≤ C * logLipWeight (dist x y)) :
    ∀ x y : closure (U : Set E), ‖g x - g y‖ ≤ C * logLipWeight (dist x y) := fun x y ↦
  mem_of_dense_isClosed
    ((dense_open_in_closure (U : Set E)).prod (dense_open_in_closure (U : Set E)))
    (isClosed_le ((hg.comp continuous_fst).sub (hg.comp continuous_snd)).norm
      (continuous_const.mul (continuous_logLipWeight.comp (continuous_fst.dist continuous_snd))))
    (fun ⟨⟨a, _⟩, ⟨b, _⟩⟩ ⟨ha, hb⟩ ↦ by
      rcases eq_or_ne a b with rfl | hab; · simp
      simpa [Subtype.dist_eq] using hU a ha b hb hab) (x, y)

omit [NormedSpace ℝ E] in
/-- For continuous `g : closure U → F`, `MemLogLip g` is equivalent to a bound on `U`. -/
theorem memLogLip_closure_iff_on_open {F : Type v} [NormedAddCommGroup F] {U : Opens E}
    {g : closure (U : Set E) → F} (hg : Continuous g) : MemLogLip g ↔ ∃ C : ℝ, ∀ (x : E)
      (hx : x ∈ (U : Set E)) (y : E) (hy : y ∈ (U : Set E)), x ≠ y →
        ‖g ⟨x, subset_closure hx⟩ - g ⟨y, subset_closure hy⟩‖ ≤ C * logLipWeight (dist x y) :=
  ⟨fun h ↦ let ⟨C, _, hC⟩ := memLogLip_iff_nonneg.mp h; ⟨C, fun x hx y hy _ ↦ by
    simpa [Subtype.dist_eq] using hC ⟨x, subset_closure hx⟩ ⟨y, subset_closure hy⟩⟩,
   fun ⟨C, hC⟩ ↦ memLogLip_of_forall (C := max C 0) <| forall_closure_le_of_open hg (max C 0)
    fun x hx y hy hxy ↦ (hC x hx y hy hxy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (logLipWeight_nonneg dist_nonneg))⟩

omit [NormedSpace ℝ E] in
/-- For continuous `g : closure U → F`, `nnLogLipNorm g` is the `sSup` over distinct `U`-pairs. -/
theorem nnLogLipNorm_closure_eq_sSup_open {F : Type v} [NormedAddCommGroup F] {U : Opens E}
    {g : closure (U : Set E) → F} (hg : Continuous g) :
    nnLogLipNorm g = Real.toNNReal (sSup {c : ℝ | ∃ (x : E)
      (hx : x ∈ (U : Set E)) (y : E) (hy : y ∈ (U : Set E)), x ≠ y ∧
      c = ‖g ⟨x, subset_closure hx⟩ - g ⟨y, subset_closure hy⟩‖ / logLipWeight (dist x y)}) := by
  set Sop : Set ℝ := {c : ℝ | ∃ (x : E) (hx : x ∈ (U : Set E)) (y : E) (hy : y ∈ (U : Set E)),
    x ≠ y ∧ c = ‖g ⟨x, subset_closure hx⟩ - g ⟨y, subset_closure hy⟩‖ / logLipWeight (dist x y)}
  have hsub : Sop ⊆ logLipRatios g := fun c ⟨x, hx, y, hy, hxy, hc⟩ ↦
    ⟨⟨x, subset_closure hx⟩, ⟨y, subset_closure hy⟩, fun h ↦ hxy (congrArg Subtype.val h),
      by simpa [Subtype.dist_eq] using hc⟩
  by_cases hbdd : BddAbove Sop
  · have hnonneg : 0 ≤ sSup Sop := Real.sSup_nonneg fun _ ⟨_, _, _, _, _, hc⟩ ↦
      hc ▸ div_nonneg (norm_nonneg _) (logLipWeight_nonneg dist_nonneg)
    obtain ⟨hmem, hle⟩ := memLogLip_and_nnLogLipNorm_le_iff.mpr <| forall_closure_le_of_open
      hg (Real.toNNReal (sSup Sop) : ℝ) fun x hx y hy hxy ↦ by
        rw [Real.coe_toNNReal _ hnonneg]
        exact (div_le_iff₀ (logLipWeight_pos (dist_pos.mpr hxy))).mp
          (le_csSup hbdd ⟨x, hx, y, hy, hxy, rfl⟩)
    refine le_antisymm hle (Real.toNNReal_le_iff_le_coe.mpr ?_)
    by_cases hne : Sop.Nonempty
    · rw [coe_nnLogLipNorm]; exact csSup_le_csSup hmem hne hsub
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact NNReal.coe_nonneg _
  · rw [nnLogLipNorm_def, Real.sSup_of_not_bddAbove (fun h ↦ hbdd (h.mono hsub)),
      Real.sSup_of_not_bddAbove hbdd]

/-- The closed `ℝ`-submodule of `C^1` compatible pairs `(u, ∇u)` with `∇u ∈ LogLipSpace`. -/
def domainLogLipOneSubmodule (U : Opens E) (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Submodule ℝ (WithLp 1 ((closure (U : Set E) →ᵇ F) × DomainLogLipSpace U (E →L[ℝ] F))) where
  carrier := {p | ∀ x : E, ∀ hx : x ∈ (U : Set E),
    HasFDerivAt (ckExtendZero U p.ofLp.1) (p.ofLp.2 ⟨x, subset_closure hx⟩) x}
  zero_mem' x _ := by simp [hasFDerivAt_const]
  add_mem' {p q} hp hq x hx := by
    simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, ckExtendZero_add,
      LogLipSpace.add_apply]; exact (hp x hx).add (hq x hx)
  smul_mem' c {p} hp x hx := by
    change HasFDerivAt (ckExtendZero U (c • p.ofLp.1)) ((c • p.ofLp.2) ⟨x, subset_closure hx⟩) x
    rw [ckExtendZero_smul, LogLipSpace.smul_apply]; exact (hp x hx).const_smul c

theorem domainLogLipOneSubmodule_def {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Opens E) : (domainLogLipOneSubmodule U F :
      Set (WithLp 1 ((closure (U : Set E) →ᵇ F) × DomainLogLipSpace U (E →L[ℝ] F)))) =
    {p | ∀ x : E, ∀ hx : x ∈ (U : Set E),
      HasFDerivAt (ckExtendZero U p.ofLp.1) (p.ofLp.2 ⟨x, subset_closure hx⟩) x} := by rfl

@[simp] theorem mem_domainLogLipOneSubmodule_iff {F : Type v} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Opens E}
    (p : WithLp 1 ((closure (U : Set E) →ᵇ F) × DomainLogLipSpace U (E →L[ℝ] F))) :
    p ∈ domainLogLipOneSubmodule U F ↔ ∀ x : E, ∀ hx : x ∈ (U : Set E),
      HasFDerivAt (ckExtendZero U p.ofLp.1) (p.ofLp.2 ⟨x, subset_closure hx⟩) x := Iff.rfl

/-- `domainLogLipOneSubmodule U F` is closed in the ambient `WithLp 1` product space. -/
theorem isClosed_domainLogLipOneSubmodule {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Opens E) : IsClosed (domainLogLipOneSubmodule U F :
      Set (WithLp 1 ((closure (U : Set E) →ᵇ F) × DomainLogLipSpace U (E →L[ℝ] F)))) := by
  rw [← isSeqClosed_iff_isClosed]; intro pseq p hpseq hlim x hx
  have hval := ((WithLp.fstL 1 ℝ _ _).continuous.tendsto p).comp hlim
  have hder := ((LogLipSpace.toBoundedContinuousFunctionCLM.comp
    (WithLp.sndL 1 ℝ _ _)).continuous.tendsto p).comp hlim
  have hder_unif : TendstoUniformlyOn
      (fun n y ↦ ckExtendZero U (pseq n).ofLp.2.toBoundedContinuousFunction y)
      (fun y ↦ ckExtendZero U p.ofLp.2.toBoundedContinuousFunction y) atTop (U : Set E) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.1
      (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 hder) ε hε] with n hn y hy
    simpa [ckExtendZero_of_mem U _ (subset_closure hy)] using hn ⟨y, subset_closure hy⟩
  have hpt : ∀ y ∈ (U : Set E), Tendsto (fun n ↦ ckExtendZero U (pseq n).ofLp.1 y)
      atTop (𝓝 (ckExtendZero U p.ofLp.1 y)) := fun y hy ↦ by
    simpa [Function.comp_def, ckExtendZero_of_mem U _ (subset_closure hy)] using
      ((BoundedContinuousFunction.evalCLM ℝ ⟨y, subset_closure hy⟩).continuous.tendsto _).comp hval
  simpa [ckExtendZero_of_mem U _ (subset_closure hx)] using
    hasFDerivAt_of_tendstoUniformlyOn U.isOpen hder_unif (fun n y hy ↦ by
      simpa [ckExtendZero_of_mem U _ (subset_closure hy)] using hpseq n y hy) hpt hx

/-- The Banach space `LL^1(closure U, F)` with norm `‖u‖_∞ + ‖∇u‖_∞ + [∇u]_{LL}`. -/
structure DomainLogLipOneSpace (U : Opens E) (F : Type v)
    [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- The underlying pair `(u, ∇u)` in `domainLogLipOneSubmodule U F`. -/
  toSubmodule : domainLogLipOneSubmodule (E := E) U F

namespace DomainLogLipOneSpace
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Opens E}

/-- The underlying bounded continuous function on `closure U`. -/
def toBoundedContinuousFunction (f : DomainLogLipOneSpace U F) : closure (U : Set E) →ᵇ F :=
  f.toSubmodule.1.ofLp.1

theorem toBoundedContinuousFunction_def (f : DomainLogLipOneSpace U F) :
    f.toBoundedContinuousFunction = f.toSubmodule.1.ofLp.1 := by rfl

/-- The Fréchet derivative field in `DomainLogLipSpace U (E →L[ℝ] F)`. -/
def fderivLogLip (f : DomainLogLipOneSpace U F) : DomainLogLipSpace U (E →L[ℝ] F) :=
  f.toSubmodule.1.ofLp.2

theorem fderivLogLip_def (f : DomainLogLipOneSpace U F) :
    f.fderivLogLip = f.toSubmodule.1.ofLp.2 := by rfl

/-- The underlying function `closure U → F`. -/
def toFun (f : DomainLogLipOneSpace U F) (x : closure (U : Set E)) : F :=
  f.toBoundedContinuousFunction x

theorem toFun_def (f : DomainLogLipOneSpace U F) (x : closure (U : Set E)) :
    f.toFun x = f.toBoundedContinuousFunction x := by rfl

/-- The Fréchet derivative evaluated at a point of `closure U`. -/
def toFDeriv (f : DomainLogLipOneSpace U F) (x : closure (U : Set E)) : E →L[ℝ] F :=
  f.fderivLogLip x

theorem toFDeriv_def (f : DomainLogLipOneSpace U F) (x : closure (U : Set E)) :
    f.toFDeriv x = f.fderivLogLip x := by rfl

/-- The zero-extended ambient function `E → F`, agreeing with `toFun` on `closure U`. -/
def toAmbientFun (f : DomainLogLipOneSpace U F) (x : E) : F :=
  ckExtendZero U f.toBoundedContinuousFunction x

theorem toAmbientFun_def (f : DomainLogLipOneSpace U F) (x : E) :
    f.toAmbientFun x = ckExtendZero U f.toBoundedContinuousFunction x := by rfl

theorem toAmbientFun_of_mem (f : DomainLogLipOneSpace U F) {x : E}
    (hx : x ∈ closure (U : Set E)) : f.toAmbientFun x = f.toFun ⟨x, hx⟩ := by
  rw [toAmbientFun_def, toFun_def, ckExtendZero_of_mem U _ hx]

/-- Fréchet differentiability of `f.toAmbientFun` on the open set `U`. -/
theorem hasFDerivAt (f : DomainLogLipOneSpace U F) {x : E} (hx : x ∈ (U : Set E)) :
    HasFDerivAt f.toAmbientFun (f.toFDeriv ⟨x, subset_closure hx⟩) x := f.toSubmodule.2 x hx

/-- Two elements of `DomainLogLipOneSpace U F` agreeing on `U` are equal. -/
theorem ext_on_open {f g : DomainLogLipOneSpace U F} (h : ∀ x (hx : x ∈ (U : Set E)),
    f.toFun ⟨x, subset_closure hx⟩ = g.toFun ⟨x, subset_closure hx⟩) : f = g := by
  have hd := dense_open_in_closure (U : Set E)
  have hbcf : f.toBoundedContinuousFunction = g.toBoundedContinuousFunction := by
    ext y; exact mem_of_dense_isClosed hd (isClosed_eq f.toBoundedContinuousFunction.continuous
      g.toBoundedContinuousFunction.continuous) (fun z hz ↦ h z.1 hz) y
  have hder : f.fderivLogLip = g.fderivLogLip := by
    ext1 y; refine mem_of_dense_isClosed hd
      (isClosed_eq f.fderivLogLip.continuous g.fderivLogLip.continuous) (fun z hz ↦ ?_) y
    have hev : f.toAmbientFun =ᶠ[𝓝 z.1] g.toAmbientFun := Filter.eventuallyEq_iff_exists_mem.2
      ⟨(U : Set E), U.isOpen.mem_nhds hz, fun y hy ↦ by
        rw [toAmbientFun_of_mem f (subset_closure hy), toAmbientFun_of_mem g (subset_closure hy)]
        exact h y hy⟩
    change f.fderivLogLip ⟨z.1, subset_closure hz⟩ = g.fderivLogLip ⟨z.1, subset_closure hz⟩
    rw [← toFDeriv_def, ← (f.hasFDerivAt hz).fderiv, ← toFDeriv_def, ← (g.hasFDerivAt hz).fderiv,
      hev.fderiv_eq]
  cases f; cases g; congr 1; exact Subtype.ext (WithLp.ofLp_injective 1 (Prod.ext hbcf hder))

instance instFunLike : FunLike (DomainLogLipOneSpace U F) (closure (U : Set E)) F where
  coe := toFun
  coe_injective _ _ h := ext_on_open fun x hx ↦ congrFun h ⟨x, subset_closure hx⟩

@[simp] theorem toFun_eq_coe (f : DomainLogLipOneSpace U F) : f.toFun = ⇑f := by rfl

@[simp] theorem toBoundedContinuousFunction_apply (f : DomainLogLipOneSpace U F)
    (x : closure (U : Set E)) : f.toBoundedContinuousFunction x = f x := by rfl

@[simp] theorem toFDeriv_apply (f : DomainLogLipOneSpace U F) (x : closure (U : Set E)) :
    f.toFDeriv x = f.fderivLogLip x := by rfl

@[ext] theorem ext {f g : DomainLogLipOneSpace U F} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

theorem toSubmodule_injective : Function.Injective
    (toSubmodule : DomainLogLipOneSpace U F → domainLogLipOneSubmodule U F) := by
  rintro ⟨_⟩ ⟨_⟩ rfl; rfl

instance instZero : Zero (DomainLogLipOneSpace U F) := ⟨⟨0⟩⟩

instance instAdd : Add (DomainLogLipOneSpace U F) := ⟨fun f g ↦ ⟨f.1 + g.1⟩⟩

instance instNeg : Neg (DomainLogLipOneSpace U F) := ⟨fun f ↦ ⟨-f.1⟩⟩

instance instSub : Sub (DomainLogLipOneSpace U F) := ⟨fun f g ↦ ⟨f.1 - g.1⟩⟩

instance instSMulReal : SMul ℝ (DomainLogLipOneSpace U F) := ⟨fun c f ↦ ⟨c • f.1⟩⟩

instance instSMulNat : SMul ℕ (DomainLogLipOneSpace U F) := ⟨fun n f ↦ ⟨n • f.1⟩⟩

instance instSMulInt : SMul ℤ (DomainLogLipOneSpace U F) := ⟨fun n f ↦ ⟨n • f.1⟩⟩

@[simp] theorem toSubmodule_zero : (0 : DomainLogLipOneSpace U F).toSubmodule = 0 := by rfl

@[simp] theorem toSubmodule_add (f g : DomainLogLipOneSpace U F) :
    (f + g).toSubmodule = f.toSubmodule + g.toSubmodule := by rfl

@[simp] theorem toSubmodule_smul (c : ℝ) (f : DomainLogLipOneSpace U F) :
    (c • f).toSubmodule = c • f.toSubmodule := by rfl

@[simp] theorem zero_apply (x : closure (U : Set E)) :
    (0 : DomainLogLipOneSpace U F) x = 0 := by rfl

@[simp] theorem add_apply (f g : DomainLogLipOneSpace U F) (x : closure (U : Set E)) :
    (f + g) x = f x + g x := by rfl

@[simp] theorem smul_apply (c : ℝ) (f : DomainLogLipOneSpace U F) (x : closure (U : Set E)) :
    (c • f) x = c • f x := by rfl

instance instAddCommGroup : AddCommGroup (DomainLogLipOneSpace U F) :=
  Function.Injective.addCommGroup toSubmodule toSubmodule_injective toSubmodule_zero
    toSubmodule_add (fun _ ↦ by rfl) (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

instance instModule : Module ℝ (DomainLogLipOneSpace U F) :=
  Function.Injective.module ℝ
    ({ toFun := toSubmodule, map_zero' := toSubmodule_zero, map_add' := toSubmodule_add } :
      DomainLogLipOneSpace U F →+ domainLogLipOneSubmodule U F)
    toSubmodule_injective toSubmodule_smul

/-- The `LL^1` norm `‖u‖_∞ + ‖∇u‖_∞ + [∇u]_{LL}`. -/
instance instNorm : Norm (DomainLogLipOneSpace U F) where norm f := ‖f.toSubmodule‖

theorem norm_toSubmodule (f : DomainLogLipOneSpace U F) : ‖f‖ = ‖f.toSubmodule‖ := by rfl

/-- Norm decomposition `‖f‖ = ‖f.toBoundedContinuousFunction‖ + ‖f.fderivLogLip‖`. -/
theorem norm_eq (f : DomainLogLipOneSpace U F) :
    ‖f‖ = ‖f.toBoundedContinuousFunction‖ + ‖f.fderivLogLip‖ := by
  change ‖f.toSubmodule.1‖ = _; rw [WithLp.prod_norm_eq_of_L1]; rfl

/-- Full expanded norm `‖f‖ = ‖u‖_∞ + ‖∇u‖_∞ + [∇u]_{LL}`. -/
theorem norm_eq_sum (f : DomainLogLipOneSpace U F) :
    ‖f‖ = ‖f.toBoundedContinuousFunction‖ + ‖f.fderivLogLip.toBoundedContinuousFunction‖ +
      nnLogLipNorm (f.fderivLogLip : closure (U : Set E) → E →L[ℝ] F) := by
  rw [norm_eq, LogLipSpace.norm_def, add_assoc]

instance instNormedAddCommGroup : NormedAddCommGroup (DomainLogLipOneSpace U F) :=
  NormedAddCommGroup.ofCore (𝕜 := ℝ)
    { norm_nonneg f := norm_toSubmodule f ▸ norm_nonneg f.toSubmodule
      norm_smul c f := by rw [norm_toSubmodule, toSubmodule_smul, norm_smul, norm_toSubmodule]
      norm_triangle f g := by
        rw [norm_toSubmodule, toSubmodule_add, norm_toSubmodule, norm_toSubmodule]
        exact norm_add_le _ _
      norm_eq_zero_iff f := ⟨fun hf ↦ toSubmodule_injective
        (norm_eq_zero.mp (norm_toSubmodule f ▸ hf)), by rintro rfl; simp [norm_toSubmodule]⟩ }

instance instNormedSpace : NormedSpace ℝ (DomainLogLipOneSpace U F) where
  norm_smul_le c f := by rw [norm_toSubmodule, toSubmodule_smul, norm_smul, norm_toSubmodule]

/-- `DomainLogLipOneSpace U F` is complete (a Banach space) whenever `F` is complete. -/
instance instCompleteSpace [CompleteSpace F] : CompleteSpace (DomainLogLipOneSpace U F) := by
  let _ : CompleteSpace (domainLogLipOneSubmodule (E := E) U F) :=
    (isClosed_domainLogLipOneSubmodule (F := F) U).completeSpace_coe
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hsub : ∀ f g : DomainLogLipOneSpace U F,
      (f - g).toSubmodule = f.toSubmodule - g.toSubmodule := fun _ _ ↦ rfl
  have hu' : CauchySeq (fun n ↦ (u n).toSubmodule) := Metric.cauchySeq_iff.2 fun ε hε ↦
    let ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    ⟨N, fun m hm n hn ↦ by simpa only [dist_eq_norm, norm_toSubmodule, ← hsub] using hN m hm n hn⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hu'
  exact ⟨⟨L⟩, Metric.tendsto_atTop.2 fun ε hε ↦ let ⟨N, hN⟩ := Metric.tendsto_atTop.1 hL ε hε
    ⟨N, fun n hn ↦ by simpa only [dist_eq_norm, norm_toSubmodule, hsub] using hN n hn⟩⟩

section Mk
variable (u : closure (U : Set E) →ᵇ F) (du : DomainLogLipSpace U (E →L[ℝ] F))
  (hderiv : ∀ x : E, ∀ hx : x ∈ (U : Set E),
    HasFDerivAt (ckExtendZero U u) (du ⟨x, subset_closure hx⟩) x)

/-- Construct an element of `DomainLogLipOneSpace U F` from compatible `(u, ∇u)`. -/
def mkOfBoundedContinuous : DomainLogLipOneSpace U F :=
  ⟨⟨WithLp.toLp 1 (u, du), (mem_domainLogLipOneSubmodule_iff _).mpr hderiv⟩⟩

theorem mkOfBoundedContinuous_def : mkOfBoundedContinuous u du hderiv =
    ⟨⟨WithLp.toLp 1 (u, du), (mem_domainLogLipOneSubmodule_iff _).mpr hderiv⟩⟩ := by rfl

@[simp] theorem mkOfBoundedContinuous_apply (x : closure (U : Set E)) :
    mkOfBoundedContinuous u du hderiv x = u x := by rfl

@[simp] theorem fderivLogLip_mkOfBoundedContinuous :
    (mkOfBoundedContinuous u du hderiv).fderivLogLip = du := by rfl
end Mk

/-- The underlying ambient function `f.toAmbientFun` is `C^1` on `U`. -/
theorem contDiffOn (f : DomainLogLipOneSpace U F) :
    ContDiffOn ℝ 1 f.toAmbientFun (U : Set E) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl,
    contDiffOn_succ_iff_fderivWithin U.isOpen.uniqueDiffOn]
  refine ⟨fun x hx ↦ (f.hasFDerivAt hx).differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, contDiffOn_zero.mpr ?_⟩
  have hcont : ContinuousOn (fun x : E ↦
      ckExtendZero U f.fderivLogLip.toBoundedContinuousFunction x) (U : Set E) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (f.fderivLogLip.continuous.comp (continuous_subtype_val.subtype_mk _ :
        Continuous (fun y : (U : Set E) ↦
          (⟨y.1, subset_closure y.2⟩ : closure (U : Set E))))).congr
      fun ⟨y, hy⟩ ↦ (ckExtendZero_of_mem U _ (subset_closure hy)).symm
  refine hcont.congr fun x hx ↦ ?_; dsimp only
  rw [ckExtendZero_of_mem U _ (subset_closure hx), LogLipSpace.toBoundedContinuousFunction_apply,
    ← toFDeriv_def, fderivWithin_of_isOpen U.isOpen hx, (f.hasFDerivAt hx).fderiv]

theorem continuousOn_closure (f : DomainLogLipOneSpace U F) :
    ContinuousOn f.toAmbientFun (closure (U : Set E)) :=
  continuousOn_iff_continuous_domRestrict.mpr <| f.toBoundedContinuousFunction.continuous.congr
    fun ⟨_, hy⟩ ↦ (f.toAmbientFun_of_mem hy).symm

section HolderEmbeddings
private lemma iteratedFDeriv_zero_eq (f : DomainLogLipOneSpace U F) {x : E}
    (hx : x ∈ (U : Set E)) : _root_.iteratedFDeriv ℝ 0 f.toAmbientFun x =
      (continuousMultilinearCurryFin0 ℝ E F).symm (f ⟨x, subset_closure hx⟩) := by
  ext m; simp [f.toAmbientFun_of_mem (subset_closure hx)]

private lemma iteratedFDeriv_one_eq (f : DomainLogLipOneSpace U F) {x : E}
    (hx : x ∈ (U : Set E)) : _root_.iteratedFDeriv ℝ 1 f.toAmbientFun x =
      (continuousMultilinearCurryFin1 ℝ E F).symm (f.toFDeriv ⟨x, subset_closure hx⟩) := by
  ext m; rw [iteratedFDeriv_one_apply, (f.hasFDerivAt hx).fderiv]
  simp [continuousMultilinearCurryFin1]

/-- First derivative of `f : DomainLogLipOneSpace U F` is `α`-Hölder on `U` for `α < 1`. -/
theorem holderOnWith_iteratedFDeriv_one [BoundedSpace (closure (U : Set E))]
    {α : ℝ≥0} (hα1 : α < 1) (f : DomainLogLipOneSpace U F) :
    HolderOnWith (nnLogLipNorm (f.fderivLogLip : closure (U : Set E) → E →L[ℝ] F) *
      (logLipHolderBound α (diam (univ : Set (closure (U : Set E))))).toNNReal)
      α (_root_.iteratedFDeriv ℝ 1 f.toAmbientFun) (U : Set E) := by
  intro x hx y hy
  rw [iteratedFDeriv_one_eq f hx, iteratedFDeriv_one_eq f hy, edist_dist, dist_eq_norm, ← map_sub,
    (continuousMultilinearCurryFin1 ℝ E F).symm.norm_map, ← dist_eq_norm, ← edist_dist]
  simpa [Subtype.edist_eq, toFDeriv_def] using (LogLipSpace.holderWith_of_lt_one hα1
    f.fderivLogLip) ⟨x, subset_closure hx⟩ ⟨y, subset_closure hy⟩

/-- Uniform derivative bounds through order `1` on `U` for `f : DomainLogLipOneSpace U F`. -/
theorem bdd_iteratedFDeriv_le (f : DomainLogLipOneSpace U F) (i : ℕ) (hi : i ≤ 1) :
    ∃ C, ∀ x ∈ (U : Set E), ‖_root_.iteratedFDeriv ℝ i f.toAmbientFun x‖ ≤ C := by
  rcases eq_or_lt_of_le hi with rfl | hi0
  · refine ⟨‖f.fderivLogLip.toBoundedContinuousFunction‖, fun x hx ↦ ?_⟩
    rw [iteratedFDeriv_one_eq f hx, (continuousMultilinearCurryFin1 ℝ E F).symm.norm_map,
      toFDeriv_def]
    exact f.fderivLogLip.toBoundedContinuousFunction.norm_coe_le_norm ⟨x, subset_closure hx⟩
  · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi0
    refine ⟨‖f.toBoundedContinuousFunction‖, fun x hx ↦ ?_⟩
    rw [iteratedFDeriv_zero_eq f hx, (continuousMultilinearCurryFin0 ℝ E F).symm.norm_map]
    exact f.toBoundedContinuousFunction.norm_coe_le_norm ⟨x, subset_closure hx⟩

section ToCk
variable [CompleteSpace F]
section
variable (hU_conv : Convex ℝ (U : Set E))

private def toCkAux [BoundedSpace (closure (U : Set E))] {α : ℝ≥0} (hα0 : 0 < α)
    (hα1 : α < 1) (f : DomainLogLipOneSpace U F) : DomainCkHolderSpace 1 α U F :=
  DomainCkHolderSpace.ofContDiffOn hU_conv f.toAmbientFun (by simpa using f.contDiffOn)
    (bdd_iteratedFDeriv_le f) hα0 (holderOnWith_iteratedFDeriv_one hα1 f)

private lemma iteratedFDeriv_ofContDiffOn [BoundedSpace (closure (U : Set E))]
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) (f : DomainLogLipOneSpace U F)
    (i : Fin 2) {x : E} (hx : x ∈ (U : Set E)) :
    (toCkAux hU_conv hα0 hα1 f).iteratedFDeriv i ⟨x, subset_closure hx⟩ =
      _root_.iteratedFDeriv ℝ i f.toAmbientFun x := by
  have hev : (toCkAux hU_conv hα0 hα1 f).toAmbientFun =ᶠ[𝓝 x] f.toAmbientFun :=
    Filter.eventuallyEq_iff_exists_mem.2 ⟨(U : Set E), U.isOpen.mem_nhds hx, fun y hy ↦ by
      rw [DomainCkHolderSpace.toAmbientFun_of_mem _ (subset_closure hy)]
      exact DomainCkHolderSpace.ofContDiffOn_apply_closure
        hU_conv f.toAmbientFun f.continuousOn_closure _ _ hα0 _ ⟨y, subset_closure hy⟩⟩
  rw [← DomainCkHolderSpace.iteratedFDeriv_toAmbientFun_eq (toCkAux hU_conv hα0 hα1 f) i hx]
  exact (hev.iteratedFDeriv ℝ i).eq_of_nhds

private lemma norm_toDomainCkHolder_le [BoundedSpace (closure (U : Set E))]
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) (f : DomainLogLipOneSpace U F) :
    ‖toCkAux hU_conv hα0 hα1 f‖ ≤
      logLipHolderBound α (diam (univ : Set (closure (U : Set E)))) * ‖f‖ := by
  set g := toCkAux hU_conv hα0 hα1 f; set D := diam (univ : Set (closure (U : Set E)))
  set K := nnLogLipNorm (f.fderivLogLip : closure (U : Set E) → E →L[ℝ] F) *
    (logLipHolderBound α D).toNNReal
  have hC0 : 0 ≤ logLipHolderBound α D := zero_le_one.trans (one_le_logLipHolderBound hα1 D)
  have h0 : ‖g.iteratedFDeriv 0‖ ≤ ‖f.toBoundedContinuousFunction‖ :=
    closure_bcf_norm_le_of_open _ (norm_nonneg _) fun x hx ↦ by
      have hi := iteratedFDeriv_ofContDiffOn hU_conv hα0 hα1 f 0 hx; simp only [Fin.val_zero] at hi
      rw [hi, iteratedFDeriv_zero_eq f hx, (continuousMultilinearCurryFin0 ℝ E F).symm.norm_map]
      exact f.toBoundedContinuousFunction.norm_coe_le_norm _
  have h1 : ‖g.iteratedFDeriv 1‖ ≤ ‖f.fderivLogLip.toBoundedContinuousFunction‖ :=
    closure_bcf_norm_le_of_open _ (norm_nonneg _) fun x hx ↦ by
      have hi := iteratedFDeriv_ofContDiffOn hU_conv hα0 hα1 f 1 hx; simp only [Fin.val_one] at hi
      rw [hi, iteratedFDeriv_one_eq f hx, (continuousMultilinearCurryFin1 ℝ E F).symm.norm_map,
        toFDeriv_def]
      exact f.fderivLogLip.toBoundedContinuousFunction.norm_coe_le_norm _
  have hhol : HolderWith K α (g.iteratedFDerivHolder : closure (U : Set E) → E [×1]→L[ℝ] F) := by
    intro y₁ y₂; have hcont := g.iteratedFDerivHolder.continuous
    have hdist : dist (g.iteratedFDerivHolder y₁) (g.iteratedFDerivHolder y₂) ≤
        (K : ℝ) * dist y₁ y₂ ^ (α : ℝ) := mem_of_dense_isClosed
      ((dense_open_in_closure (U : Set E)).prod (dense_open_in_closure (U : Set E)))
      (isClosed_le ((hcont.comp continuous_fst).dist (hcont.comp continuous_snd))
        (continuous_const.mul ((Real.continuous_rpow_const α.coe_nonneg).comp
          (continuous_fst.dist continuous_snd))))
      (fun p ⟨hx, hy⟩ ↦ by
        have hpt {z : E} (hz : z ∈ (U : Set E)) : g.iteratedFDerivHolder ⟨z, subset_closure hz⟩ =
            _root_.iteratedFDeriv ℝ 1 f.toAmbientFun z := by
          rw [← HolderSpace.toBoundedContinuousFunction_apply,
            g.toBoundedContinuousFunction_iteratedFDerivHolder]
          exact iteratedFDeriv_ofContDiffOn hU_conv hα0 hα1 f (Fin.last 1) hz
        change dist (g.iteratedFDerivHolder p.1) (g.iteratedFDerivHolder p.2) ≤
          (K : ℝ) * dist p.1 p.2 ^ (α : ℝ)
        rw [show p.1 = ⟨p.1.1, subset_closure hx⟩ from rfl,
          show p.2 = ⟨p.2.1, subset_closure hy⟩ from rfl, hpt hx, hpt hy,
          ← ENNReal.ofReal_le_ofReal_iff (mul_nonneg K.coe_nonneg (Real.rpow_nonneg dist_nonneg _)),
          ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg, Subtype.dist_eq]
        simpa only [Fin.val_last, edist_dist] using
          holderOnWith_iteratedFDeriv_one hα1 f p.1.1 hx p.2.1 hy) (y₁, y₂)
    rw [edist_dist, edist_dist]; refine (ENNReal.ofReal_le_ofReal hdist).trans_eq ?_
    rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg]
  have hhol' := NNReal.coe_le_coe.2 hhol.nnholderNorm_le
  dsimp [K] at hhol'; rw [max_eq_left hC0] at hhol'
  have hC1 : 1 ≤ logLipHolderBound α D := one_le_logLipHolderBound hα1 D
  rw [DomainCkHolderSpace.norm_eq, Fin.sum_univ_two, norm_eq_sum]
  change ‖g.iteratedFDeriv 0‖ + ‖g.iteratedFDeriv 1‖ +
      (nnHolderNorm α (g.iteratedFDerivHolder : closure (U : Set E) → E [×1]→L[ℝ] F) : ℝ) ≤ _
  nlinarith [norm_nonneg f.toBoundedContinuousFunction,
    norm_nonneg f.fderivLogLip.toBoundedContinuousFunction,
    NNReal.coe_nonneg (nnLogLipNorm (f.fderivLogLip : closure (U : Set E) → E →L[ℝ] F))]
end

variable (hU_bdd : Bornology.IsBounded (U : Set E)) (hU_conv : Convex ℝ (U : Set E))

/-- On bounded convex `U`, `DomainLogLipOneSpace U F →L[ℝ] DomainCkHolderSpace 1 α U F`. -/
def toDomainCkHolderSpaceL {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) :
    DomainLogLipOneSpace U F →L[ℝ] DomainCkHolderSpace 1 α U F :=
  let _ := DomainCkHolderSpace.boundedSpace_closure hU_bdd
  LinearMap.mkContinuous
    ⟨⟨fun f ↦ toCkAux hU_conv hα0 hα1 f,
      fun f g ↦ DomainCkHolderSpace.ext_on_open fun x hx ↦ by
        simp [toCkAux, DomainCkHolderSpace.ofContDiffOn_apply_closure hU_conv _
          (continuousOn_closure _), toAmbientFun_of_mem _ (subset_closure hx)]⟩,
      fun c f ↦ DomainCkHolderSpace.ext_on_open fun x hx ↦ by
        simp [toCkAux, DomainCkHolderSpace.ofContDiffOn_apply_closure hU_conv _
          (continuousOn_closure _), toAmbientFun_of_mem _ (subset_closure hx)]⟩
    (logLipHolderBound α (diam (univ : Set (closure (U : Set E)))))
    (norm_toDomainCkHolder_le hU_conv hα0 hα1)

theorem toDomainCkHolderSpaceL_def {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (f : DomainLogLipOneSpace U F) : toDomainCkHolderSpaceL hU_bdd hU_conv hα0 hα1 f =
      let _ := DomainCkHolderSpace.boundedSpace_closure hU_bdd
      DomainCkHolderSpace.ofContDiffOn hU_conv f.toAmbientFun (by simpa using f.contDiffOn)
        (bdd_iteratedFDeriv_le f) hα0 (holderOnWith_iteratedFDeriv_one hα1 f) := by rfl

@[simp] theorem toDomainCkHolderSpaceL_apply {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (f : DomainLogLipOneSpace U F) (x : closure (U : Set E)) :
    toDomainCkHolderSpaceL hU_bdd hU_conv hα0 hα1 f x = f x := by
  let _ := DomainCkHolderSpace.boundedSpace_closure hU_bdd
  rw [toDomainCkHolderSpaceL_def]; dsimp only
  rw [DomainCkHolderSpace.ofContDiffOn_apply_closure hU_conv _ f.continuousOn_closure]
  exact f.toAmbientFun_of_mem x.2

/-- On bounded convex `U`, `DomainLogLipOneSpace U F →L[ℝ] DomainCkHolderSpace 1 0 U F`. -/
def toDomainCkHolderSpaceZeroCLM :
    DomainLogLipOneSpace U F →L[ℝ] DomainCkHolderSpace 1 0 U F :=
  (DomainCkHolderSpace.inclusionExponentL hU_bdd (by norm_num : (0 : ℝ≥0) ≤ 1 / 2)).comp
    (toDomainCkHolderSpaceL hU_bdd hU_conv (by norm_num : (0 : ℝ≥0) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ≥0) < 1))

theorem toDomainCkHolderSpaceZeroCLM_def :
    toDomainCkHolderSpaceZeroCLM (U := U) (F := F) hU_bdd hU_conv =
      (DomainCkHolderSpace.inclusionExponentL hU_bdd (by norm_num : (0 : ℝ≥0) ≤ 1 / 2)).comp
        (toDomainCkHolderSpaceL hU_bdd hU_conv (by norm_num : (0 : ℝ≥0) < 1 / 2)
          (by norm_num : (1 / 2 : ℝ≥0) < 1)) := by rfl

@[simp] theorem toDomainCkHolderSpaceZeroCLM_apply (f : DomainLogLipOneSpace U F)
    (x : closure (U : Set E)) : toDomainCkHolderSpaceZeroCLM hU_bdd hU_conv f x = f x := by
  simp [toDomainCkHolderSpaceZeroCLM_def]
end ToCk
end HolderEmbeddings
end DomainLogLipOneSpace
end Domain

/-! ### Section 5: Positive and Negative Witnesses -/
section Witnesses

/-- Every nonempty metric space with nontrivial codomain admits a nonzero constant element. -/
theorem exists_const_mem_logLipSpace {X : Type*} {F : Type*} [MetricSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Nonempty X] [Nontrivial F] :
    ∃ f : LogLipSpace X F, f ≠ 0 ∧ ∀ x y : X, f x = f y := by
  obtain ⟨y, hy⟩ := exists_ne (0 : F)
  refine ⟨LogLipSpace.const y, fun h ↦ hy ?_, fun x y ↦ by simp⟩
  simpa using congrArg (fun g : LogLipSpace X F ↦ g (Classical.arbitrary X)) h

/-- Positive non-constant witness on `Metric.closedBall (0 : ℝ) 1` with `nnLogLipNorm ≤ 1`. -/
theorem exists_lipschitz_mem_logLipSpace :
    ∃ f : LogLipSpace (Metric.closedBall (0 : ℝ) 1) ℝ,
      (∀ x : Metric.closedBall (0 : ℝ) 1, f x = x.1) ∧
      nnLogLipNorm (f : Metric.closedBall (0 : ℝ) 1 → ℝ) ≤ 1 ∧
      f ⟨0, Metric.mem_closedBall_self zero_le_one⟩ ≠ f ⟨1, by simp [Metric.mem_closedBall]⟩ := by
  let g : Metric.closedBall (0 : ℝ) 1 →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup Subtype.val continuous_subtype_val 1
      fun x ↦ by simpa [Real.norm_eq_abs, dist_zero_right] using Metric.mem_closedBall.1 x.2
  have hbd : ∀ x y : Metric.closedBall (0 : ℝ) 1,
      ‖g x - g y‖ ≤ (1 : ℝ) * logLipWeight (dist x y) := fun x y ↦ by
    rw [one_mul]; change ‖x.1 - y.1‖ ≤ _
    rw [Real.norm_eq_abs, ← Real.dist_eq, ← Subtype.dist_eq]; exact le_logLipWeight dist_nonneg
  exact ⟨LogLipSpace.ofBoundedContinuousFunction g (memLogLip_of_forall hbd), fun _ ↦ rfl,
    nnLogLipNorm_le_of_forall fun x y ↦ by
      simpa [LogLipSpace.coe_toBoundedContinuousFunction] using hbd x y, by simp [g]⟩

/-- Positive witness in `DomainLogLipOneSpace`: `x ↦ x ^ 2` on `Metric.ball (0 : ℝ) 1`. -/
theorem exists_domainLogLipOneSpace_witness :
    let U : Opens ℝ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ f : DomainLogLipOneSpace U ℝ, (∀ x : closure (U : Set ℝ), f x = x.1 ^ 2) ∧
      (∀ x : closure (U : Set ℝ), f.toFDeriv x = (2 * x.1) • ContinuousLinearMap.id ℝ ℝ) ∧
      f ≠ 0 := by
  let U : Opens ℝ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  have hcl : ∀ x : closure (U : Set ℝ), |x.1| ≤ 1 := fun x ↦ by
    simpa [Real.norm_eq_abs, dist_zero_right] using Metric.mem_closedBall.1
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall x.2)
  let u : closure (U : Set ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ x.1 ^ 2) (continuous_subtype_val.pow 2) 1 fun x ↦ by
      rw [Real.norm_eq_abs, abs_pow, ← one_pow 2]; exact pow_le_pow_left₀ (abs_nonneg _) (hcl x) 2
  let du_bcf : closure (U : Set ℝ) →ᵇ (ℝ →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x ↦ (2 * x.1) • ContinuousLinearMap.id ℝ ℝ)
      ((continuous_const.mul continuous_subtype_val).smul continuous_const) 2 fun x ↦ by
        rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by norm_num)]; linarith [hcl x]
  have hdu_ll : MemLogLip (du_bcf : closure (U : Set ℝ) → ℝ →L[ℝ] ℝ) :=
    memLogLip_of_forall (C := 2) fun x y ↦ by
      have hsub : du_bcf x - du_bcf y = (2 * (x.1 - y.1)) • ContinuousLinearMap.id ℝ ℝ := by
        apply ContinuousLinearMap.ext; intro v; simp [du_bcf]; ring
      rw [hsub, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num), show |x.1 - y.1| = dist x y by rw [Subtype.dist_eq, Real.dist_eq]]
      exact mul_le_mul_of_nonneg_left (le_logLipWeight dist_nonneg) (by norm_num)
  let du := LogLipSpace.ofBoundedContinuousFunction du_bcf hdu_ll
  have hderiv : ∀ x : ℝ, ∀ hx : x ∈ (U : Set ℝ),
      HasFDerivAt (ckExtendZero U u) (du ⟨x, subset_closure hx⟩) x := fun x hx ↦
    ((hasDerivAt_pow 2 x).hasFDerivAt.congr_fderiv (by
      apply ContinuousLinearMap.ext; intro v
      dsimp [du]; rw [LogLipSpace.ofBoundedContinuousFunction_apply]; simp [du_bcf]; ring)
      ).congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.2 ⟨(U : Set ℝ),
        U.isOpen.mem_nhds hx, fun y hy ↦ by rw [ckExtendZero_of_mem U u (subset_closure hy)]; rfl⟩)
  refine ⟨DomainLogLipOneSpace.mkOfBoundedContinuous u du hderiv, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  intro h0
  have hpt := congrArg (fun g : DomainLogLipOneSpace U ℝ ↦
    g ⟨1 / 2, subset_closure (by simp [U, Metric.mem_ball]; norm_num)⟩) h0
  simp [u] at hpt

/-- Negative witness: `x ↦ Real.sqrt |x|` is not globally log-Lipschitz on closed unit ball. -/
theorem not_memLogLip_sqrt_abs_closedBall :
    ¬ MemLogLip (fun x : Metric.closedBall (0 : ℝ) 1 ↦ Real.sqrt |x.1|) := by
  intro h; obtain ⟨C, hC0, hC⟩ := memLogLip_iff_nonneg.mp h
  let t : ℝ := 4 * C + 4; let x : ℝ := Real.exp (-2 * t); have hx0 : 0 < x := Real.exp_pos _
  have hx_mem : x ∈ Metric.closedBall (0 : ℝ) 1 := by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hx0]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hbd := hC ⟨x, hx_mem⟩ ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hdist : dist (⟨x, hx_mem⟩ : Metric.closedBall (0 : ℝ) 1)
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩ = x := by
    rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hx0]
  have hsqrt : Real.sqrt x = Real.exp (-t) := by
    rw [show x = Real.exp (-t) * Real.exp (-t) by dsimp [x]; rw [← Real.exp_add]; congr 1; ring,
      Real.sqrt_mul_self (Real.exp_pos _).le]
  have hw : logLipWeight x = Real.exp (-2 * t) * (1 + 2 * t) := by
    rw [logLipWeight_def]; dsimp [x]; rw [Real.log_exp, abs_of_nonpos (by linarith)]; ring
  rw [hdist, abs_of_pos hx0] at hbd
  simp only [abs_zero, Real.sqrt_zero, sub_zero, Real.norm_eq_abs, hsqrt, hw,
    abs_of_pos (Real.exp_pos (-t))] at hbd
  rw [show Real.exp (-t) = Real.exp (-2 * t) * Real.exp t by
    rw [← Real.exp_add]; congr 1; ring, mul_left_comm] at hbd
  have hlin : Real.exp t ≤ C * (1 + 2 * t) := le_of_mul_le_mul_left hbd hx0
  have hsum : t ^ 2 / 2 ≤ Real.exp t := by
    have hs := Real.sum_le_exp_of_nonneg (show 0 ≤ t by linarith) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hs; linarith
  nlinarith

/-- Negative witness: `x ↦ Real.sqrt |x|` is not globally log-Lipschitz on `ℝ`. -/
theorem not_memLogLip_sqrt_abs : ¬ MemLogLip (fun x : ℝ ↦ Real.sqrt |x|) := by
  intro h; refine not_memLogLip_sqrt_abs_closedBall ?_
  obtain ⟨C, hC0, hC⟩ := memLogLip_iff_nonneg.mp h
  exact memLogLip_iff_nonneg.mpr ⟨C, hC0, fun x y ↦ by simpa [Subtype.dist_eq] using hC x.1 y.1⟩
end Witnesses
end LogLipschitz
