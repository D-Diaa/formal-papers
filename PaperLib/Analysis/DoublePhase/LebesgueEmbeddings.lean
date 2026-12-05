/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.DoublePhase.LebesgueSpace
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

import PaperLib.Analysis.DoublePhase.PowerFunctional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Embeddings, Completeness, Reflexivity, Separability, and Duality of Double-Phase $L^{\mathcal{H}}$

Continuous linear embeddings for the vector-valued Musielak–Orlicz double-phase Lebesgue space
`DoublePhase.DoublePhaseLp E μ p q a` into $L^p(\mu; E)$, $L^r(\mu; E)$ ($1 \le r \le p$), and
weighted $L^q(a\,\mathrm{d}\mu; E)$, the continuous inclusion from $L^q(\mu; E)$ for bounded $a$,
the product embedding proving completeness, reflexivity (for finite-dimensional `E`), and
separability, and the bounded nonlinear $(p, q)$-Laplace dual pairing functional.

## Main declarations
* `DoublePhase.DoublePhaseLp.toLpCLM`, `DoublePhase.DoublePhaseLp.toSubLpCLM`,
  `DoublePhase.DoublePhaseLp.toWeightedLpCLM`, `DoublePhase.DoublePhaseLp.ofLpQCLM`,
  `DoublePhase.DoublePhaseLp.lpModular_eq_add`,
  `DoublePhase.DoublePhaseLp.norm_le_norm_toLp_add_weighted`.
* `DoublePhase.DoublePhaseLp.productEmbedCLM`, `DoublePhase.DoublePhaseLp.instCompleteSpace`,
  `DoublePhase.DoublePhaseLp.surjective_inclusionInDoubleDual`,
  `DoublePhase.DoublePhaseLp.secondCountableTopology_of_isSeparable`,
  `DoublePhase.DoublePhaseLp.separableSpace_of_isSeparable`,
  `DoublePhase.DoublePhaseLp.instSecondCountableTopology`,
  `DoublePhase.DoublePhaseLp.instSeparableSpace`, `DoublePhase.DoublePhaseLp.dualPairingCLM`,
  `DoublePhase.DoublePhaseLp.norm_dualPairingCLM_le`, `DoublePhase.one_lt_norm_witnessOneIcc`.
-/

public section
noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace DoublePhase

/-! ### 1. Continuous linear embeddings, completeness, reflexivity, separability, and duality -/

namespace DoublePhaseLp
section Embeddings
variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
  {μ : Measure α} {p q : ℝ} {a : α → ℝ} [h : IsDoublePhase μ p q a]

private lemma ae_weightedMeasure {G : Type*} {f g : α → G} (hfg : f =ᵐ[μ] g) :
    f =ᵐ[weightedMeasure μ a] g := weightedMeasure_absolutelyContinuous μ a hfg

private lemma norm_lp_rpow_eq_integral {ν : Measure α} {r : ℝ} (hr : 0 < r)
    (w : Lp E (ENNReal.ofReal r) ν) : ‖w‖ ^ r = ∫ x, ‖(w : α → E) x‖ ^ r ∂ν := by
  simpa only [ENNReal.toReal_ofReal hr.le] using (Lp.integral_norm_rpow_eq_norm_rpow
    (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top w).symm

private def toLpFun (u : DoublePhaseLp E μ p q a) : Lp E (ENNReal.ofReal p) μ :=
  (memDoublePhaseLp_iff_memLp_and_weighted.mp (DoublePhaseLp.memDoublePhaseLp u)).1.toLp u

private def toWeightedLpFun (u : DoublePhaseLp E μ p q a) :
    Lp E (ENNReal.ofReal q) (weightedMeasure μ a) :=
  (memDoublePhaseLp_iff_memLp_and_weighted.mp (DoublePhaseLp.memDoublePhaseLp u)).2.toLp u

private def toSubLpFun [IsFiniteMeasure μ] (r : ℝ) (hrp : r ≤ p) (u : DoublePhaseLp E μ p q a) :
    Lp E (ENNReal.ofReal r) μ :=
  ((memDoublePhaseLp_iff_memLp_and_weighted.mp (DoublePhaseLp.memDoublePhaseLp u)).1.mono_exponent
    (ENNReal.ofReal_le_ofReal hrp)).toLp u

private lemma coeFn_toLpFun (u : DoublePhaseLp E μ p q a) : ⇑(toLpFun u) =ᵐ[μ] u :=
  MemLp.coeFn_toLp _

private lemma coeFn_toWeightedLpFun (u : DoublePhaseLp E μ p q a) :
    ⇑(toWeightedLpFun u) =ᵐ[weightedMeasure μ a] u := MemLp.coeFn_toLp _

private lemma coeFn_toSubLpFun [IsFiniteMeasure μ] (r : ℝ) (hrp : r ≤ p)
    (u : DoublePhaseLp E μ p q a) : ⇑(toSubLpFun r hrp u) =ᵐ[μ] u := MemLp.coeFn_toLp _

private lemma norm_toLpFun_rpow (u : DoublePhaseLp E μ p q a) :
    ‖toLpFun u‖ ^ p = ∫ x, ‖u x‖ ^ p ∂μ := by
  rw [norm_lp_rpow_eq_integral h.p_pos]
  exact integral_congr_ae ((coeFn_toLpFun u).mono fun _ hx ↦ congrArg (‖·‖ ^ p) hx)

private lemma norm_toWeightedLpFun_rpow (u : DoublePhaseLp E μ p q a) :
    ‖toWeightedLpFun u‖ ^ q = ∫ x, a x * ‖u x‖ ^ q ∂μ := by
  rw [norm_lp_rpow_eq_integral h.q_pos,
    integral_congr_ae ((coeFn_toWeightedLpFun u).mono fun _ hx ↦ congrArg (‖·‖ ^ q) hx),
    integral_weightedMeasure h.aemeasurable_weight h.weight_nonneg_ae]; simp only [smul_eq_mul]

private lemma le_of_rpow_le_rpow {x y r : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hle : x ^ r ≤ y ^ r) : x ≤ y := by
  have hm := Real.rpow_le_rpow (by positivity) hle (one_div_pos.mpr hr).le
  rwa [← Real.rpow_mul hx, ← Real.rpow_mul hy, mul_one_div_cancel hr.ne',
    Real.rpow_one, Real.rpow_one] at hm

private lemma norm_toLpFun_le [Fact (1 ≤ ENNReal.ofReal p)] (u : DoublePhaseLp E μ p q a) :
    ‖toLpFun u‖ ≤ ‖u‖ := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [show toLpFun (0 : DoublePhaseLp E μ p q a) = 0 from
      Lp.ext ((coeFn_toLpFun 0).trans (coeFn_zero.trans (Lp.coeFn_zero _ _ _).symm))]; simp
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hB : 0 ≤ (∫ x, a x * ‖u x‖ ^ q ∂μ) / ‖u‖ ^ q := div_nonneg (integral_nonneg_of_ae
    (h.weight_nonneg_ae.mono fun _ hx ↦ mul_nonneg hx (by positivity))) (by positivity)
  exact le_of_rpow_le_rpow h.p_pos (norm_nonneg _) hpos.le (by
    rw [norm_toLpFun_rpow]
    exact (div_le_one (Real.rpow_pos_of_pos hpos p)).mp (by linarith [parts_div_norm_eq_one hu]))

private lemma norm_toWeightedLpFun_le [Fact (1 ≤ ENNReal.ofReal q)] (u : DoublePhaseLp E μ p q a) :
    ‖toWeightedLpFun u‖ ≤ ‖u‖ := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [show toWeightedLpFun (0 : DoublePhaseLp E μ p q a) = 0 from Lp.ext
      ((coeFn_toWeightedLpFun 0).trans
        ((ae_weightedMeasure coeFn_zero).trans (Lp.coeFn_zero _ _ _).symm))]; simp
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hA : 0 ≤ (∫ x, ‖u x‖ ^ p ∂μ) / ‖u‖ ^ p :=
    div_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity)
  exact le_of_rpow_le_rpow h.q_pos (norm_nonneg _) hpos.le (by
    rw [norm_toWeightedLpFun_rpow]
    exact (div_le_one (Real.rpow_pos_of_pos hpos q)).mp (by linarith [parts_div_norm_eq_one hu]))

private lemma norm_le_add_toLpFun [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (u : DoublePhaseLp E μ p q a) : ‖u‖ ≤ ‖toLpFun u‖ + ‖toWeightedLpFun u‖ := by
  rcases eq_or_lt_of_le (add_nonneg (norm_nonneg (toLpFun u))
    (norm_nonneg (toWeightedLpFun u))) with hc0 | hc
  · have hN1 : ‖toLpFun u‖ = 0 := by
      linarith [norm_nonneg (toLpFun u), norm_nonneg (toWeightedLpFun u)]
    have hN2 : ‖toWeightedLpFun u‖ = 0 := by
      linarith [norm_nonneg (toLpFun u), norm_nonneg (toWeightedLpFun u)]
    have hm0 : lpModular u = 0 := by
      rw [lpModular_eq_add_parts, ← norm_toLpFun_rpow, ← norm_toWeightedLpFun_rpow, hN1, hN2,
        Real.zero_rpow h.p_pos.ne', Real.zero_rpow h.q_pos.ne', add_zero]
    rw [lpModular_eq_zero_iff.mp hm0, norm_zero]; positivity
  set N₁ := ‖toLpFun u‖; set N₂ := ‖toWeightedLpFun u‖
  rw [norm_le_iff_parts_le_one u hc, ← norm_toLpFun_rpow, ← norm_toWeightedLpFun_rpow,
    ← Real.div_rpow (norm_nonneg _) hc.le, ← Real.div_rpow (norm_nonneg _) hc.le]
  calc (N₁ / (N₁ + N₂)) ^ p + (N₂ / (N₁ + N₂)) ^ q
      ≤ N₁ / (N₁ + N₂) + N₂ / (N₁ + N₂) := add_le_add
        (Real.rpow_le_self_of_le_one (by positivity)
          (div_le_one_of_le₀ (by linarith [norm_nonneg (toWeightedLpFun u)]) hc.le) h.one_lt_p.le)
        (Real.rpow_le_self_of_le_one (by positivity)
          (div_le_one_of_le₀ (by linarith [norm_nonneg (toLpFun u)]) hc.le) h.one_lt_q.le)
    _ = 1 := by rw [← add_div, div_self hc.ne']

private def productEmbedAddHom :
    DoublePhaseLp E μ p q a →+
      Lp E (ENNReal.ofReal p) μ × Lp E (ENNReal.ofReal q) (weightedMeasure μ a) where
  toFun u := (toLpFun u, toWeightedLpFun u)
  map_zero' := Prod.ext
    (Lp.ext <| (coeFn_toLpFun 0).trans (coeFn_zero.trans (Lp.coeFn_zero _ _ _).symm))
    (Lp.ext <| (coeFn_toWeightedLpFun 0).trans
      ((ae_weightedMeasure coeFn_zero).trans (Lp.coeFn_zero _ _ _).symm))
  map_add' u v := Prod.ext
    (Lp.ext <| (coeFn_toLpFun (u + v)).trans ((coeFn_add u v).trans
      ((Lp.coeFn_add _ _).trans ((coeFn_toLpFun u).add (coeFn_toLpFun v))).symm))
    (Lp.ext <| (coeFn_toWeightedLpFun (u + v)).trans ((ae_weightedMeasure (coeFn_add u v)).trans
      ((Lp.coeFn_add _ _).trans ((coeFn_toWeightedLpFun u).add (coeFn_toWeightedLpFun v))).symm))

private lemma lipschitzWith_productEmbedAddHom [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] :
    LipschitzWith 1 (productEmbedAddHom (E := E) (μ := μ) (p := p) (q := q) (a := a)) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub productEmbedAddHom u v]
    exact max_le (norm_toLpFun_le (u - v)) (norm_toWeightedLpFun_le (u - v))

private lemma antilipschitzWith_productEmbedAddHom [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] :
    AntilipschitzWith 2 (productEmbedAddHom (E := E) (μ := μ) (p := p) (q := q) (a := a)) :=
  AntilipschitzWith.of_le_mul_dist fun u v ↦ by
    rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm, ← map_sub productEmbedAddHom u v]
    change ‖u - v‖ ≤ 2 * max ‖toLpFun (u - v)‖ ‖toWeightedLpFun (u - v)‖
    linarith [norm_le_add_toLpFun (u - v), le_max_left ‖toLpFun (u - v)‖ ‖toWeightedLpFun (u - v)‖,
      le_max_right ‖toLpFun (u - v)‖ ‖toWeightedLpFun (u - v)‖]

private lemma isClosed_range_productEmbedAddHom [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] :
    IsClosed (range (productEmbedAddHom (E := E) (μ := μ) (p := p) (q := q) (a := a))) := by
  rw [← isSeqClosed_iff_isClosed]; intro wSeq fg hmem hlim
  choose uSeq huSeq using hmem
  have hlim' : Tendsto (fun n ↦ productEmbedAddHom (uSeq n)) atTop (𝓝 fg) :=
    hlim.congr fun n ↦ (huSeq n).symm
  obtain ⟨φ₁, hφ₁, hae₁⟩ :=
    (tendstoInMeasure_of_tendsto_Lp ((continuous_fst.tendsto fg).comp hlim')).exists_seq_tendsto_ae
  have hae_u₁ : ∀ᵐ x ∂μ, Tendsto (fun k ↦ uSeq (φ₁ k) x) atTop (𝓝 (fg.1 x)) := by
    filter_upwards [hae₁, ae_all_iff.mpr fun k ↦ coeFn_toLpFun (uSeq (φ₁ k))] with _ hx hcoe
    exact hx.congr fun k ↦ hcoe k
  have hae_w₁ : ∀ᵐ x ∂weightedMeasure μ a, Tendsto (fun k ↦ uSeq (φ₁ k) x) atTop (𝓝 (fg.1 x)) :=
    weightedMeasure_absolutelyContinuous μ a hae_u₁
  obtain ⟨φ₂, hφ₂, hae₂⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((continuous_snd.tendsto fg).comp hlim').comp hφ₁.tendsto_atTop)).exists_seq_tendsto_ae
  have hae_eq : (fg.1 : α → E) =ᵐ[weightedMeasure μ a] (fg.2 : α → E) := by
    filter_upwards [hae_w₁, hae₂,
      ae_all_iff.mpr fun j ↦ coeFn_toWeightedLpFun (uSeq (φ₁ (φ₂ j)))] with _ hx₁ hx₂ hcoe
    exact tendsto_nhds_unique (hx₁.comp hφ₂.tendsto_atTop) (hx₂.congr fun j ↦ hcoe j)
  have hf_mem : MemDoublePhaseLp μ p q a fg.1 :=
    memDoublePhaseLp_iff_memLp_and_weighted.mpr ⟨Lp.memLp fg.1, (Lp.memLp fg.2).ae_eq hae_eq.symm⟩
  let u : DoublePhaseLp E μ p q a := hf_mem.toDoublePhaseLp fg.1
  exact ⟨u, Prod.ext (Lp.ext <| (coeFn_toLpFun u).trans (coeFn_toDoublePhaseLp hf_mem))
    (Lp.ext <| (coeFn_toWeightedLpFun u).trans
      ((ae_weightedMeasure (coeFn_toDoublePhaseLp hf_mem)).trans hae_eq))⟩

private lemma memDoublePhaseLp_of_lpQ [IsFiniteMeasure μ] (ha_bdd : ∃ M ≥ 0, ∀ᵐ x ∂μ, a x ≤ M)
    (f : Lp E (ENNReal.ofReal q) μ) : MemDoublePhaseLp μ p q a f := by
  let M : ℝ := ha_bdd.choose; have haM : ∀ᵐ x ∂μ, a x ≤ M := ha_bdd.choose_spec.2
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr h.q_pos).ne'
  refine memDoublePhaseLp_iff_memLp_and_weighted.mpr
    ⟨(Lp.memLp f).mono_exponent (ENNReal.ofReal_le_ofReal h.p_le_q), memLp_iff.mpr ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq0 ENNReal.ofReal_ne_top
    ((Lp.aestronglyMeasurable f).mono_ac (weightedMeasure_absolutelyContinuous μ a)),
    lintegral_weightedMeasure h.aemeasurable_weight]
  have hle : (∫⁻ x, ENNReal.ofReal (a x) * ‖(f : α → E) x‖ₑ ^ (ENNReal.ofReal q).toReal ∂μ) ≤
      ENNReal.ofReal M * ∫⁻ x, ‖(f : α → E) x‖ₑ ^ (ENNReal.ofReal q).toReal ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono_ae (haM.mono fun _ hx ↦
      mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hx) zero_le)
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq0 ENNReal.ofReal_ne_top
      (Lp.aestronglyMeasurable f)).mp (Lp.memLp f).eLpNorm_lt_top))

private def ofLpQFun [IsFiniteMeasure μ] (ha_bdd : ∃ M ≥ 0, ∀ᵐ x ∂μ, a x ≤ M)
    (f : Lp E (ENNReal.ofReal q) μ) : DoublePhaseLp E μ p q a :=
  (memDoublePhaseLp_of_lpQ ha_bdd f).toDoublePhaseLp f

private lemma coeFn_ofLpQFun [IsFiniteMeasure μ] (ha_bdd : ∃ M ≥ 0, ∀ᵐ x ∂μ, a x ≤ M)
    (f : Lp E (ENNReal.ofReal q) μ) : ⇑(ofLpQFun (p := p) ha_bdd f) =ᵐ[μ] f :=
  coeFn_toDoublePhaseLp _

section CLMEmbeddings
variable [NormedSpace ℝ E]

private def mkToLpLinear {ν : Measure α} {r : ℝ}
    (toFun : DoublePhaseLp E μ p q a → Lp E (ENNReal.ofReal r) ν)
    (hcoe : ∀ u, ⇑(toFun u) =ᵐ[ν] u) (hac : ν ≪ μ) :
    DoublePhaseLp E μ p q a →ₗ[ℝ] Lp E (ENNReal.ofReal r) ν where
  toFun := toFun
  map_add' u v := Lp.ext <| (hcoe (u + v)).trans ((hac.ae_eq (coeFn_add u v)).trans
    ((Lp.coeFn_add _ _).trans ((hcoe u).add (hcoe v))).symm)
  map_smul' c u := Lp.ext <| (hcoe (c • u)).trans ((hac.ae_eq (coeFn_smul c u)).trans
    ((Lp.coeFn_smul c _).trans ((hcoe u).const_smul c)).symm)

/-- Continuous linear embedding `DoublePhaseLp E μ p q a →L[ℝ] Lp E (ENNReal.ofReal p) μ`. -/
def toLpCLM [Fact (1 ≤ ENNReal.ofReal p)] :
    DoublePhaseLp E μ p q a →L[ℝ] Lp E (ENNReal.ofReal p) μ :=
  LinearMap.mkContinuous
    (mkToLpLinear toLpFun coeFn_toLpFun .rfl) 1 fun u ↦ by rw [one_mul]; exact norm_toLpFun_le u

theorem coeFn_toLpCLM [Fact (1 ≤ ENNReal.ofReal p)] (u : DoublePhaseLp E μ p q a) :
    ⇑(toLpCLM u) =ᵐ[μ] u := by exact coeFn_toLpFun u

theorem norm_toLpCLM_le [Fact (1 ≤ ENNReal.ofReal p)] (u : DoublePhaseLp E μ p q a) :
    ‖toLpCLM u‖ ≤ ‖u‖ := by exact norm_toLpFun_le u

theorem norm_toLpCLM_rpow [Fact (1 ≤ ENNReal.ofReal p)] (u : DoublePhaseLp E μ p q a) :
    ‖toLpCLM u‖ ^ p = ∫ x, ‖u x‖ ^ p ∂μ := by exact norm_toLpFun_rpow u

/-- Continuous linear embedding into `Lp E (ENNReal.ofReal r) μ` for `1 ≤ r ≤ p` when `μ` is a
finite measure. -/
def toSubLpCLM [IsFiniteMeasure μ] (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] (hr1 : 1 ≤ r)
    (hrp : r ≤ p) : DoublePhaseLp E μ p q a →L[ℝ] Lp E (ENNReal.ofReal r) μ := by
  let hfp : Fact (1 ≤ ENNReal.ofReal p) := h.fact_one_le_ofReal_p
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  refine LinearMap.mkContinuous (mkToLpLinear (toSubLpFun r hrp)
    (coeFn_toSubLpFun r hrp) .rfl) ((μ univ ^ (1 / r - 1 / p)).toReal) fun u ↦ ?_
  change ‖toSubLpFun r hrp u‖ ≤ (μ univ ^ (1 / r - 1 / p)).toReal * ‖u‖
  dsimp only [toSubLpFun]; rw [Lp.norm_toLp]
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hrp)
    (DoublePhaseLp.aestronglyMeasurable u)
  rw [ENNReal.toReal_ofReal hr_pos.le, ENNReal.toReal_ofReal h.p_pos.le,
    ← eLpNorm_congr_ae (p := ENNReal.ofReal p) (coeFn_toLpFun u)] at hle
  have hfin : μ univ ^ (1 / r - 1 / p) ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg
    (sub_nonneg.mpr (one_div_le_one_div_of_le hr_pos hrp)) (measure_ne_top μ univ)).ne
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (Lp.memLp (toLpFun u)).eLpNorm_ne_top hfin) hle
  rw [ENNReal.toReal_mul, ← Lp.norm_def (toLpFun u), mul_comm] at htr
  exact htr.trans (mul_le_mul_of_nonneg_left (norm_toLpFun_le u) ENNReal.toReal_nonneg)

theorem coeFn_toSubLpCLM [IsFiniteMeasure μ] (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)]
    (hr1 : 1 ≤ r) (hrp : r ≤ p) (u : DoublePhaseLp E μ p q a) :
    ⇑(toSubLpCLM r hr1 hrp u) =ᵐ[μ] u := by exact coeFn_toSubLpFun r hrp u

/-- Continuous linear embedding into `Lp E (ENNReal.ofReal q) (weightedMeasure μ a)`. -/
def toWeightedLpCLM [Fact (1 ≤ ENNReal.ofReal q)] :
    DoublePhaseLp E μ p q a →L[ℝ] Lp E (ENNReal.ofReal q) (weightedMeasure μ a) :=
  LinearMap.mkContinuous
    (mkToLpLinear toWeightedLpFun coeFn_toWeightedLpFun
      (weightedMeasure_absolutelyContinuous μ a)) 1
    fun u ↦ by rw [one_mul]; exact norm_toWeightedLpFun_le u

theorem coeFn_toWeightedLpCLM [Fact (1 ≤ ENNReal.ofReal q)] (u : DoublePhaseLp E μ p q a) :
    ⇑(toWeightedLpCLM u) =ᵐ[weightedMeasure μ a] u := by exact coeFn_toWeightedLpFun u

theorem norm_toWeightedLpCLM_le [Fact (1 ≤ ENNReal.ofReal q)] (u : DoublePhaseLp E μ p q a) :
    ‖toWeightedLpCLM u‖ ≤ ‖u‖ := by exact norm_toWeightedLpFun_le u

theorem norm_toWeightedLpCLM_rpow [Fact (1 ≤ ENNReal.ofReal q)] (u : DoublePhaseLp E μ p q a) :
    ‖toWeightedLpCLM u‖ ^ q = ∫ x, a x * ‖u x‖ ^ q ∂μ := by exact norm_toWeightedLpFun_rpow u

/-- Modular decomposition `lpModular u = ‖toLpCLM u‖ ^ p + ‖toWeightedLpCLM u‖ ^ q`. -/
theorem lpModular_eq_add [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (u : DoublePhaseLp E μ p q a) : lpModular u = ‖toLpCLM u‖ ^ p + ‖toWeightedLpCLM u‖ ^ q := by
  rw [lpModular_eq_add_parts, norm_toLpCLM_rpow, norm_toWeightedLpCLM_rpow]

/-- Two-sided norm equivalence `max ‖toLpCLM u‖ ‖toWeightedLpCLM u‖ ≤ ‖u‖ ≤ ‖toLpCLM u‖ +
‖toWeightedLpCLM u‖`. -/
theorem norm_le_norm_toLp_add_weighted [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (u : DoublePhaseLp E μ p q a) :
    max ‖toLpCLM u‖ ‖toWeightedLpCLM u‖ ≤ ‖u‖ ∧ ‖u‖ ≤ ‖toLpCLM u‖ + ‖toWeightedLpCLM u‖ :=
  ⟨max_le (norm_toLpCLM_le u) (norm_toWeightedLpCLM_le u), norm_le_add_toLpFun u⟩

/-- Continuous linear inclusion `Lp E (ENNReal.ofReal q) μ →L[ℝ] DoublePhaseLp E μ p q a` when `μ`
is a finite measure and `a` is essentially bounded above. -/
def ofLpQCLM [IsFiniteMeasure μ] [Fact (1 ≤ ENNReal.ofReal q)]
    (ha_bdd : ∃ M ≥ 0, ∀ᵐ x ∂μ, a x ≤ M) :
    Lp E (ENNReal.ofReal q) μ →L[ℝ] DoublePhaseLp E μ p q a := by
  let hfp : Fact (1 ≤ ENNReal.ofReal p) := h.fact_one_le_ofReal_p
  let M : ℝ := ha_bdd.choose; have hM0 : 0 ≤ M := ha_bdd.choose_spec.1
  have haM : ∀ᵐ x ∂μ, a x ≤ M := ha_bdd.choose_spec.2
  have hpq_e : ENNReal.ofReal p ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal h.p_le_q
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr h.q_pos).ne'
  set C₁ : ℝ := (μ univ ^ (1 / p - 1 / q)).toReal
  refine LinearMap.mkContinuous
    { toFun := ofLpQFun ha_bdd
      map_add' := fun f g ↦ ext <| (coeFn_ofLpQFun ha_bdd (f + g)).trans
        ((Lp.coeFn_add f g).trans ((coeFn_add _ _).trans
          ((coeFn_ofLpQFun ha_bdd f).add (coeFn_ofLpQFun ha_bdd g))).symm)
      map_smul' := fun c f ↦ ext <| (coeFn_ofLpQFun ha_bdd (c • f)).trans
        ((Lp.coeFn_smul c f).trans ((coeFn_smul c _).trans
          ((coeFn_ofLpQFun ha_bdd f).const_smul c)).symm) }
    (C₁ + M ^ (1 / q)) fun f ↦ ?_
  set u := ofLpQFun (p := p) ha_bdd f; change ‖u‖ ≤ (C₁ + M ^ (1 / q)) * ‖f‖
  have h1 : ‖toLpFun u‖ ≤ C₁ * ‖f‖ := by
    have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq_e (Lp.aestronglyMeasurable f)
    rw [ENNReal.toReal_ofReal h.p_pos.le, ENNReal.toReal_ofReal h.q_pos.le,
      ← eLpNorm_congr_ae (p := ENNReal.ofReal p)
        ((coeFn_toLpFun u).trans (coeFn_ofLpQFun ha_bdd f))] at hle
    have hfin : μ univ ^ (1 / p - 1 / q) ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg
      (sub_nonneg.mpr (one_div_le_one_div_of_le h.p_pos h.p_le_q)) (measure_ne_top μ univ)).ne
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.memLp f).eLpNorm_ne_top hfin) hle
    rwa [ENNReal.toReal_mul, ← Lp.norm_def (toLpFun u), ← Lp.norm_def f, mul_comm] at htr
  have h2 : ‖toWeightedLpFun u‖ ≤ M ^ (1 / q) * ‖f‖ := by
    have hfq_int : Integrable (fun x ↦ ‖(f : α → E) x‖ ^ q) μ := by
      simpa only [ENNReal.toReal_ofReal h.q_pos.le] using
        (Lp.memLp f).integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
    have hae_uf : (fun x ↦ a x * ‖u x‖ ^ q) =ᵐ[μ] fun x ↦ a x * ‖(f : α → E) x‖ ^ q :=
      (coeFn_ofLpQFun ha_bdd f).mono fun x hx ↦ by
        change a x * ‖(u : α → E) x‖ ^ q = a x * ‖(f : α → E) x‖ ^ q; rw [hx]
    refine le_of_rpow_le_rpow h.q_pos (norm_nonneg _) (by positivity) ?_
    rw [Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul hM0,
      one_div_mul_cancel h.q_pos.ne', Real.rpow_one, norm_toWeightedLpFun_rpow,
      integral_congr_ae hae_uf, norm_lp_rpow_eq_integral h.q_pos f, ← integral_const_mul]
    exact integral_mono_ae ((integrable_parts_of_mem (DoublePhaseLp.memDoublePhaseLp u)).2.congr
      hae_uf) (hfq_int.const_mul M)
      (haM.mono fun _ hx ↦ mul_le_mul_of_nonneg_right hx (by positivity))
  linarith [norm_le_add_toLpFun u]

theorem coeFn_ofLpQCLM [IsFiniteMeasure μ] [Fact (1 ≤ ENNReal.ofReal q)]
    (ha_bdd : ∃ M ≥ 0, ∀ᵐ x ∂μ, a x ≤ M) (f : Lp E (ENNReal.ofReal q) μ) :
    ⇑(ofLpQCLM (p := p) ha_bdd f) =ᵐ[μ] f := by exact coeFn_ofLpQFun ha_bdd f

/-- Continuous linear product embedding `u ↦ (toLpCLM u, toWeightedLpCLM u)`. -/
def productEmbedCLM [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    DoublePhaseLp E μ p q a →L[ℝ]
      Lp E (ENNReal.ofReal p) μ × Lp E (ENNReal.ofReal q) (weightedMeasure μ a) :=
  (toLpCLM (E := E) (μ := μ) (p := p) (q := q) (a := a)).prod
    (toWeightedLpCLM (E := E) (μ := μ) (p := p) (q := q) (a := a))

@[simp] theorem productEmbedCLM_apply [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (u : DoublePhaseLp E μ p q a) : productEmbedCLM u = (toLpCLM u, toWeightedLpCLM u) := by rfl

theorem lipschitzWith_productEmbedCLM [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    LipschitzWith 1 (productEmbedCLM (E := E) (μ := μ) (p := p) (q := q) (a := a)) := by
  exact lipschitzWith_productEmbedAddHom

theorem antilipschitzWith_productEmbedCLM [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] :
    AntilipschitzWith 2 (productEmbedCLM (E := E) (μ := μ) (p := p) (q := q) (a := a)) := by
  exact antilipschitzWith_productEmbedAddHom

theorem isClosed_range_productEmbedCLM [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] :
    IsClosed (range (productEmbedCLM (E := E) (μ := μ) (p := p) (q := q) (a := a))) := by
  exact isClosed_range_productEmbedAddHom

end CLMEmbeddings

/-- Riesz–Fischer completeness of `DoublePhaseLp E μ p q a` when `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (DoublePhaseLp E μ p q a) := by
  let hfp : Fact (1 ≤ ENNReal.ofReal p) := h.fact_one_le_ofReal_p
  let hfq : Fact (1 ≤ ENNReal.ofReal q) := h.fact_one_le_ofReal_q
  have hu : IsUniformInducing
      (productEmbedAddHom (E := E) (μ := μ) (p := p) (q := q) (a := a)) :=
    antilipschitzWith_productEmbedAddHom.isUniformInducing
      lipschitzWith_productEmbedAddHom.uniformContinuous
  exact (hu.rangeFactorization.completeSpace_congr rangeFactorization_surjective).mpr
    (completeSpace_coe_iff_isComplete.mpr isClosed_range_productEmbedAddHom.isComplete)

private lemma prod_surjective_inclusionInDoubleDual {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (X × Y)) := by
  intro Φ
  obtain ⟨x, hx⟩ := hX (Φ.comp ((ContinuousLinearMap.fst ℝ X Y).precomp ℝ))
  obtain ⟨y, hy⟩ := hY (Φ.comp ((ContinuousLinearMap.snd ℝ X Y).precomp ℝ))
  refine ⟨(x, y), ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hf : f = (f.comp (ContinuousLinearMap.inl ℝ X Y)).comp (ContinuousLinearMap.fst ℝ X Y) +
      (f.comp (ContinuousLinearMap.inr ℝ X Y)).comp (ContinuousLinearMap.snd ℝ X Y) :=
    ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp [← map_add]
  have h1 := congrArg (fun Ψ ↦ Ψ (f.comp (ContinuousLinearMap.inl ℝ X Y))) hx
  have h2 := congrArg (fun Ψ ↦ Ψ (f.comp (ContinuousLinearMap.inr ℝ X Y))) hy
  simp only [NormedSpace.dual_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply] at h1 h2
  rw [NormedSpace.dual_def]; conv_rhs => rw [hf]; rw [map_add, ← h1, ← h2, ← map_add]; simp

private lemma lp_surjective_inclusionInDoubleDual_finDim {ν : Measure α}
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (hr : 1 < r) (hr_top : r ≠ ⊤) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Lp E r ν)) := by
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] H := ((Module.finBasis ℝ E).equivFun.trans
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv
  let ELp : Lp E r ν ≃L[ℝ] Lp H r ν :=
    { toLinearMap := (e.toContinuousLinearMap.compLpL r ν).toLinearMap
      invFun := e.symm.toContinuousLinearMap.compLpL r ν
      left_inv := fun f ↦ Lp.ext <| by
        filter_upwards [e.symm.toContinuousLinearMap.coeFn_compLpL
          (e.toContinuousLinearMap.compLpL r ν f),
          e.toContinuousLinearMap.coeFn_compLpL f] with _ h₁ h₂
        exact h₁.trans ((congrArg e.symm h₂).trans (e.symm_apply_apply _))
      right_inv := fun g ↦ Lp.ext <| by
        filter_upwards [e.toContinuousLinearMap.coeFn_compLpL
          (e.symm.toContinuousLinearMap.compLpL r ν g),
          e.symm.toContinuousLinearMap.coeFn_compLpL g] with _ h₁ h₂
        exact h₁.trans ((congrArg e h₂).trans (e.apply_symm_apply _))
      continuous_toFun := (e.toContinuousLinearMap.compLpL r ν).continuous
      continuous_invFun := (e.symm.toContinuousLinearMap.compLpL r ν).continuous }
  exact ELp.surjective_inclusionInDoubleDual_iff.mpr
    (MeasureTheory.Lp.surjective_inclusionInDoubleDual hr hr_top)

/-- Reflexivity of `DoublePhaseLp E μ p q a` when `E` is finite-dimensional over `ℝ`. -/
theorem surjective_inclusionInDoubleDual [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (DoublePhaseLp E μ p q a)) := by
  let hfp : Fact (1 ≤ ENNReal.ofReal p) := h.fact_one_le_ofReal_p
  let hfq : Fact (1 ≤ ENNReal.ofReal q) := h.fact_one_le_ofReal_q
  let T := productEmbedCLM (E := E) (μ := μ) (p := p) (q := q) (a := a)
  let S : Submodule ℝ
      (Lp E (ENNReal.ofReal p) μ × Lp E (ENNReal.ofReal q) (weightedMeasure μ a)) :=
    LinearMap.range T.toLinearMap
  have hanti := antilipschitzWith_productEmbedCLM (E := E) (μ := μ) (p := p) (q := q) (a := a)
  let eLin : DoublePhaseLp E μ p q a ≃ₗ[ℝ] S :=
    LinearEquiv.ofInjective T.toLinearMap hanti.injective
  have hcont_inv : Continuous eLin.symm :=
    (LipschitzWith.of_dist_le_mul (K := 2) fun x y ↦ by
      have hb := hanti.le_mul_dist (eLin.symm x) (eLin.symm y)
      have hx : T (eLin.symm x) = x.1 := congrArg Subtype.val (eLin.apply_symm_apply x)
      have hy : T (eLin.symm y) = y.1 := congrArg Subtype.val (eLin.apply_symm_apply y)
      rwa [show productEmbedCLM (eLin.symm x) = T (eLin.symm x) from rfl,
        show productEmbedCLM (eLin.symm y) = T (eLin.symm y) from rfl, hx, hy] at hb).continuous
  let eCLM : DoublePhaseLp E μ p q a ≃L[ℝ] S :=
    { eLin with continuous_toFun := T.continuous.subtype_mk _, continuous_invFun := hcont_inv }
  have hp1 : 1 < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff h.p_pos).mpr h.one_lt_p
  have hq1 : 1 < ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff h.q_pos).mpr h.one_lt_q
  exact eCLM.surjective_inclusionInDoubleDual_iff.mpr
    (S.surjective_inclusionInDoubleDual isClosed_range_productEmbedCLM
      (prod_surjective_inclusionInDoubleDual
        (lp_surjective_inclusionInDoubleDual_finDim (E := E) (ν := μ) hp1 ENNReal.ofReal_ne_top)
        (lp_surjective_inclusionInDoubleDual_finDim (E := E) (ν := weightedMeasure μ a)
          hq1 ENNReal.ofReal_ne_top)))

/-- Second-countability when `μ` and `weightedMeasure μ a` are separable and `E` is separable. -/
theorem secondCountableTopology_of_isSeparable [IsSeparable μ]
    [IsSeparable (weightedMeasure μ a)] [SeparableSpace E] :
    SecondCountableTopology (DoublePhaseLp E μ p q a) := by
  let hfp : Fact (1 ≤ ENNReal.ofReal p) := h.fact_one_le_ofReal_p
  let hfq : Fact (1 ≤ ENNReal.ofReal q) := h.fact_one_le_ofReal_q
  let hp_top : Fact (ENNReal.ofReal p ≠ ⊤) := ⟨ENNReal.ofReal_ne_top⟩
  let hq_top : Fact (ENNReal.ofReal q ≠ ⊤) := ⟨ENNReal.ofReal_ne_top⟩
  exact (antilipschitzWith_productEmbedAddHom (E := E) (μ := μ) (p := p) (q := q) (a := a)
    |>.isUniformInducing lipschitzWith_productEmbedAddHom.uniformContinuous
    |>.isInducing.secondCountableTopology)

theorem separableSpace_of_isSeparable [IsSeparable μ] [IsSeparable (weightedMeasure μ a)]
    [SeparableSpace E] : SeparableSpace (DoublePhaseLp E μ p q a) := by
  have := secondCountableTopology_of_isSeparable (E := E) (μ := μ) (p := p) (q := q) (a := a)
  infer_instance

instance instSecondCountableTopology [MeasurableSpace.CountablyGenerated α] [SigmaFinite μ]
    [SeparableSpace E] : SecondCountableTopology (DoublePhaseLp E μ p q a) :=
  secondCountableTopology_of_isSeparable

instance instSeparableSpace [MeasurableSpace.CountablyGenerated α] [SigmaFinite μ]
    [SeparableSpace E] : SeparableSpace (DoublePhaseLp E μ p q a) := inferInstance

private lemma integrable_rpow_inner_lp {ν : Measure α} [InnerProductSpace ℝ E] {r : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)] (hr : 1 < r) (u v : Lp E (ENNReal.ofReal r) ν) :
    Integrable (fun x ↦ ‖(u : α → E) x‖ ^ (r - 2) * ⟪(u : α → E) x, (v : α → E) x⟫) ν ∧
      |∫ x, ‖(u : α → E) x‖ ^ (r - 2) * ⟪(u : α → E) x, (v : α → E) x⟫ ∂ν| ≤
        ‖u‖ ^ (r - 1) * ‖v‖ := by
  have hr0 : 0 < r := zero_lt_one.trans hr; have hr1 : 0 < r - 1 := sub_pos.mpr hr
  set r' : ℝ := r / (r - 1)
  have hconj : r'.HolderConjugate r := Real.holderConjugate_iff.mpr
    ⟨(one_lt_div hr1).mpr (by linarith), by dsimp only [r']; field_simp [hr0.ne', hr1.ne']; ring⟩
  let f : α → ℝ := fun x ↦ ‖rpowVec r ((u : α → E) x)‖
  let g : α → ℝ := fun x ↦ ‖(v : α → E) x‖
  have hf_eq : ∀ x, |f x| ^ r' = ‖(u : α → E) x‖ ^ r := fun x ↦ by
    dsimp only [f, r']; rw [abs_of_nonneg (norm_nonneg _), norm_rpowVec hr,
      ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hr1.ne']
  have hvec_m := (continuous_rpowVec hr).comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
  have hf_mem : MemLp f (ENNReal.ofReal r') ν := by
    refine memLp_iff.mpr ((eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr hconj.pos).ne' ENNReal.ofReal_ne_top hvec_m.norm).mpr ?_)
    have heq : (fun x ↦ ‖f x‖ₑ ^ (ENNReal.ofReal r').toReal) =
        fun x ↦ ‖(u : α → E) x‖ₑ ^ (ENNReal.ofReal r).toReal := by
      ext x; rw [ENNReal.toReal_ofReal hconj.pos.le, ENNReal.toReal_ofReal hr0.le, ← ofReal_norm,
        ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hconj.pos.le,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le, Real.norm_eq_abs, hf_eq]
    rw [heq]; exact (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable u)).mp
      (Lp.memLp u).eLpNorm_lt_top
  have hg_mem : MemLp g (ENNReal.ofReal r) ν := (Lp.memLp v).norm
  have hfg_int : Integrable (fun x ↦ f x * g x) ν := by
    let _ : ENNReal.HolderTriple (ENNReal.ofReal r') (ENNReal.ofReal r) 1 :=
      ⟨by rw [← ENNReal.ofReal_inv_of_pos hconj.pos, ← ENNReal.ofReal_inv_of_pos hr0,
        ← ENNReal.ofReal_add (inv_nonneg.mpr hconj.pos.le) (inv_nonneg.mpr hr0.le),
        hconj.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]⟩
    exact hf_mem.integrable_mul hg_mem
  have hpt : ∀ x, ‖‖(u : α → E) x‖ ^ (r - 2) * ⟪(u : α → E) x, (v : α → E) x⟫‖ ≤ f x * g x :=
    fun x ↦ by
      simpa only [f, g, rpowVec_apply, real_inner_smul_left, Real.norm_eq_abs] using
        abs_real_inner_le_norm (rpowVec r ((u : α → E) x)) ((v : α → E) x)
  have hint := hfg_int.mono' ((hvec_m.inner (Lp.aestronglyMeasurable v)).congr
    (.of_forall fun _ ↦ by simp [rpowVec_apply, real_inner_smul_left])) (.of_forall hpt)
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun _ ↦ norm_nonneg _) hf_mem hg_mem
  have hf_int : (∫ x, f x ^ r' ∂ν) ^ (1 / r') = ‖u‖ ^ (r - 1) := by
    have heq : (fun x ↦ f x ^ r') = fun x ↦ ‖(u : α → E) x‖ ^ r := by
      ext x; simpa [f, abs_of_nonneg (norm_nonneg _)] using hf_eq x
    rw [heq, ← norm_lp_rpow_eq_integral hr0 u, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; dsimp only [r']; field_simp [hr0.ne', hr1.ne']
  have hg_int : (∫ x, g x ^ r ∂ν) ^ (1 / r) = ‖v‖ := by
    dsimp only [g]; rw [← norm_lp_rpow_eq_integral hr0 v, ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel hr0.ne', Real.rpow_one]
  rw [hf_int, hg_int] at hhold
  exact ⟨hint, (abs_integral_le_integral_abs.trans
    (integral_mono hint.abs hfg_int fun x ↦ by simpa [Real.norm_eq_abs] using hpt x)).trans hhold⟩

private lemma dualPairing_integrable_and_le [InnerProductSpace ℝ E]
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (u φ : DoublePhaseLp E μ p q a) :
    Integrable (fun x ↦ (‖u x‖ ^ (p - 2) + a x * ‖u x‖ ^ (q - 2)) * ⟪u x, φ x⟫) μ ∧
      |∫ x, (‖u x‖ ^ (p - 2) + a x * ‖u x‖ ^ (q - 2)) * ⟪u x, φ x⟫ ∂μ| ≤
        (‖toLpFun u‖ ^ (p - 1) + ‖toWeightedLpFun u‖ ^ (q - 1)) * ‖φ‖ := by
  have hp_pair := integrable_rpow_inner_lp h.one_lt_p (toLpFun u) (toLpFun φ)
  have hq_pair := integrable_rpow_inner_lp h.one_lt_q (toWeightedLpFun u) (toWeightedLpFun φ)
  have hae_p : (fun x ↦ ‖(toLpFun u : α → E) x‖ ^ (p - 2) *
        ⟪(toLpFun u : α → E) x, (toLpFun φ : α → E) x⟫) =ᵐ[μ]
      fun x ↦ ‖u x‖ ^ (p - 2) * ⟪u x, φ x⟫ := by
    filter_upwards [coeFn_toLpFun u, coeFn_toLpFun φ] with _ hu hφ; simp [hu, hφ]
  have hae_q : (fun x ↦ ‖(toWeightedLpFun u : α → E) x‖ ^ (q - 2) *
        ⟪(toWeightedLpFun u : α → E) x, (toWeightedLpFun φ : α → E) x⟫)
      =ᵐ[weightedMeasure μ a] fun x ↦ ‖u x‖ ^ (q - 2) * ⟪u x, φ x⟫ := by
    filter_upwards [coeFn_toWeightedLpFun u, coeFn_toWeightedLpFun φ] with _ hu hφ; simp [hu, hφ]
  have hp_int := hp_pair.1.congr hae_p
  have hq_int_w : Integrable (fun x ↦ ‖u x‖ ^ (q - 2) * ⟪u x, φ x⟫)
      (μ.withDensity fun x ↦ ENNReal.ofReal (a x)) := by
    rw [← weightedMeasure_def]
    exact hq_pair.1.congr hae_q
  have hq_int : Integrable (fun x ↦ a x * ‖u x‖ ^ (q - 2) * ⟪u x, φ x⟫) μ :=
    ((integrable_withDensity_iff_integrable_smul₀' h.aemeasurable_weight.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hq_int_w).congr
      (h.weight_nonneg_ae.mono fun _ hx ↦ by
        dsimp only [smul_eq_mul]; rw [ENNReal.toReal_ofReal hx]; ring)
  have hsum_eq : (fun x ↦ ‖u x‖ ^ (p - 2) * ⟪u x, φ x⟫ + a x * ‖u x‖ ^ (q - 2) * ⟪u x, φ x⟫) =
      fun x ↦ (‖u x‖ ^ (p - 2) + a x * ‖u x‖ ^ (q - 2)) * ⟪u x, φ x⟫ := by ext x; ring
  refine ⟨(hp_int.add hq_int).congr (.of_forall fun x ↦ congrFun hsum_eq x), ?_⟩
  rw [← hsum_eq, integral_add hp_int hq_int]
  have hIp : |∫ x, ‖u x‖ ^ (p - 2) * ⟪u x, φ x⟫ ∂μ| ≤ ‖toLpFun u‖ ^ (p - 1) * ‖φ‖ := by
    rw [← integral_congr_ae hae_p]
    exact hp_pair.2.trans (mul_le_mul_of_nonneg_left (norm_toLpFun_le φ) (by positivity))
  have hIq : |∫ x, a x * ‖u x‖ ^ (q - 2) * ⟪u x, φ x⟫ ∂μ| ≤
      ‖toWeightedLpFun u‖ ^ (q - 1) * ‖φ‖ := by
    have hiw : ∫ x, a x * ‖u x‖ ^ (q - 2) * ⟪u x, φ x⟫ ∂μ =
        ∫ x, ‖(toWeightedLpFun u : α → E) x‖ ^ (q - 2) *
          ⟪(toWeightedLpFun u : α → E) x, (toWeightedLpFun φ : α → E) x⟫
            ∂weightedMeasure μ a := by
      rw [integral_congr_ae hae_q,
        integral_weightedMeasure h.aemeasurable_weight h.weight_nonneg_ae]
      exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only [smul_eq_mul]; ring)
    rw [hiw]
    exact hq_pair.2.trans (mul_le_mul_of_nonneg_left (norm_toWeightedLpFun_le φ) (by positivity))
  exact (abs_add_le _ _).trans (by linarith)

/-- Nonlinear `(p, q)`-Laplace dual pairing functional
`φ ↦ ∫ x, (‖u x‖ ^ (p - 2) + a x * ‖u x‖ ^ (q - 2)) * ⟪u x, φ x⟫ ∂μ` as an element of
`StrongDual ℝ (DoublePhaseLp E μ p q a)`. -/
def dualPairingCLM [InnerProductSpace ℝ E] (u : DoublePhaseLp E μ p q a) :
    StrongDual ℝ (DoublePhaseLp E μ p q a) := by
  let hfp : Fact (1 ≤ ENNReal.ofReal p) := h.fact_one_le_ofReal_p
  let hfq : Fact (1 ≤ ENNReal.ofReal q) := h.fact_one_le_ofReal_q
  exact LinearMap.mkContinuous
    { toFun := fun φ ↦ ∫ x, (‖u x‖ ^ (p - 2) + a x * ‖u x‖ ^ (q - 2)) * ⟪u x, φ x⟫ ∂μ
      map_add' := fun φ₁ φ₂ ↦ by
        have hae := (coeFn_add φ₁ φ₂).mono fun x hx ↦
          show (‖u x‖ ^ (p - 2) + a x * ‖u x‖ ^ (q - 2)) * ⟪u x, (φ₁ + φ₂) x⟫ =
            (‖u x‖ ^ (p - 2) + a x * ‖u x‖ ^ (q - 2)) * ⟪u x, φ₁ x⟫ +
              (‖u x‖ ^ (p - 2) + a x * ‖u x‖ ^ (q - 2)) * ⟪u x, φ₂ x⟫ by
            dsimp only [Pi.add_apply] at hx ⊢; rw [hx, inner_add_right, mul_add]
        rw [integral_congr_ae hae, integral_add (dualPairing_integrable_and_le u φ₁).1
          (dualPairing_integrable_and_le u φ₂).1]
      map_smul' := fun c φ ↦ by
        have hae := (coeFn_smul c φ).mono fun x hx ↦
          show (‖u x‖ ^ (p - 2) + a x * ‖u x‖ ^ (q - 2)) * ⟪u x, (c • φ) x⟫ =
            c * ((‖u x‖ ^ (p - 2) + a x * ‖u x‖ ^ (q - 2)) * ⟪u x, φ x⟫) by
            dsimp only [Pi.smul_apply] at hx ⊢; rw [hx, real_inner_smul_right]; ring
        rw [integral_congr_ae hae, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
    (‖toLpFun u‖ ^ (p - 1) + ‖toWeightedLpFun u‖ ^ (q - 1))
    (fun φ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      exact (dualPairing_integrable_and_le u φ).2)

@[simp, grind =]
theorem dualPairingCLM_apply [InnerProductSpace ℝ E] (u φ : DoublePhaseLp E μ p q a) :
    dualPairingCLM u φ = ∫ x, (‖u x‖ ^ (p - 2) + a x * ‖u x‖ ^ (q - 2)) * ⟪u x, φ x⟫ ∂μ := by
  rfl

/-- Operator-norm bound on `dualPairingCLM u` in terms of `toLpCLM u` and `toWeightedLpCLM u`. -/
theorem norm_dualPairingCLM_le [InnerProductSpace ℝ E] [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q)] (u : DoublePhaseLp E μ p q a) :
    ‖dualPairingCLM u‖ ≤ ‖toLpCLM u‖ ^ (p - 1) + ‖toWeightedLpCLM u‖ ^ (q - 1) :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦ by
    rw [dualPairingCLM_apply, Real.norm_eq_abs]; exact (dualPairing_integrable_and_le u φ).2

end Embeddings
end DoublePhaseLp

/-! ### 2. Non-degeneracy witness: norm > 1 and reflexivity on `[0, 1]` -/

section Witness

attribute [local instance] instIsDoublePhaseIccSq

/-- Non-degeneracy of `witnessOneIcc`: `1 < ‖witnessOneIcc‖` and `witnessOneIcc ≠ 0`, on a
complete, separable, reflexive Banach space. -/
theorem one_lt_norm_witnessOneIcc :
    1 < ‖witnessOneIcc‖ ∧ witnessOneIcc ≠ 0 ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ
        (DoublePhaseLp ℝ (volume.restrict (Icc (0 : ℝ) 1)) 2 3 (fun x : ℝ ↦ x ^ 2))) := by
  have hgt : 1 < ‖witnessOneIcc‖ := by
    rw [DoublePhaseLp.norm_gt_one_iff_modular_gt_one, lpModular_witnessOneIcc]; norm_num
  exact ⟨hgt, norm_pos_iff.mp (zero_lt_one.trans hgt),
    DoublePhaseLp.surjective_inclusionInDoubleDual⟩

end Witness

end DoublePhase
