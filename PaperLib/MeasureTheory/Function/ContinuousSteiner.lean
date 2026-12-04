/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Function.ContinuousSteiner1D
public import PaperLib.MeasureTheory.Function.Equimeasurable
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.MeasureTheory.Function.SchwarzRearrangement
public import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Basic

import PaperLib.MeasureTheory.Function.RieszRearrangement
import PaperLib.MeasureTheory.Function.SteinerFamilyConvergence
import PaperLib.MeasureTheory.Function.SymmetricRearrangement
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Integral.Lebesgue.Subsequence
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Ball

/-!
# Higher-Dimensional Brock Flow and Chained Continuous Rearrangement

Lifts one-dimensional continuous Steiner symmetrization (`ContinuousSteiner1D`) to
finite-dimensional real inner product spaces `E`, establishes Gaussian heat-kernel monotonicity,
and constructs the chained continuous rearrangement flow connecting `f` to
`schwarzRearrangement volume f` in `Lᵖ(E)` (`1 ≤ p < ∞`), unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions
* `PaperLib.MeasureTheory.gaussianHeatKernel`, `PaperLib.MeasureTheory.brockSet`,
  `PaperLib.MeasureTheory.brockSteinerFlow`, `PaperLib.MeasureTheory.brockSteinerIterate`,
  `PaperLib.MeasureTheory.chainParam`, `PaperLib.MeasureTheory.chainedSteinerFlow`.

## Main results
* Brock flow: `PaperLib.MeasureTheory.setOf_lt_brockSteinerFlow_ae`,
  `PaperLib.MeasureTheory.brockSteinerFlow_add`,
  `PaperLib.MeasureTheory.equimeasurable_brockSteinerFlow`,
  `PaperLib.MeasureTheory.eLpNorm_edist_brockSteinerFlow_le`,
  `PaperLib.MeasureTheory.tendsto_eLpNorm_toReal_sub_brockSteinerFlow`.
* Heat-kernel monotonicity:
  `PaperLib.MeasureTheory.lintegral_gaussianHeatKernel_brockSteinerFlow_ge`,
  `PaperLib.MeasureTheory.lintegral_gaussianHeatKernel_brockSteinerFlow_mono`.
* Chained flow: `PaperLib.MeasureTheory.exists_steiner_seq_tendsto_schwarzRearrangement`,
  `PaperLib.MeasureTheory.lintegral_gaussianHeatKernel_chainedSteinerFlow_mono`,
  `PaperLib.MeasureTheory.exists_chainedSteinerFlow_continuous`.

## References
* F. Brock, *Continuous Steiner-Symmetrization*, Math. Nachr. **172** (1995), 25–48
  (`doi:10.1002/mana.19951720104`); *Continuous rearrangement and symmetry of solutions of elliptic
  problems*, Proc. Indian Acad. Sci. Math. Sci. **110** (2000), 157–204
  (`doi:10.1007/bf02829490`).
* A. Baernstein II, *Symmetrization in Analysis*, Cambridge Univ. Press, 2019
  (`doi:10.1017/9781139020244`).
-/

noncomputable section
open Filter MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal RealInnerProductSpace symmDiff
namespace PaperLib.MeasureTheory
open ENNReal (ofReal ofReal_pos ofReal_ne_top ofReal_sub ofReal_toReal toReal_nonneg toReal_pos
  toReal_lt_toReal toReal_le_toReal ofReal_le_ofReal ofReal_lt_ofReal_iff_of_nonneg
  ofReal_lt_iff_lt_toReal edist_eq_max ofNat_ne_top top_sub rpow_lt_top_iff_of_pos top_rpow_of_pos
  continuous_ofReal measurable_ofReal add_thirds half_lt_self inv_pos div_pos half_pos rpow_pos
  sub_ne_top natCast_ne_top continuousAt_toReal tendsto_ofReal_atTop exists_inv_nat_lt
  lt_iff_exists_rat_btwn coe_lt_coe pow_pos tendsto_pow_atTop_nhds_zero_of_lt_one tendsto_nhds_zero
  tendsto_atTop_zero zero_rpow_of_pos rpow_le_rpow add_halves)
open SimpleFunc (eapprox eapprox_lt_top iSup_eapprox_apply tendsto_eapprox mem_range_self)
open Real (exp exp_pos exp_le_exp exp_add)
private abbrev NMS {α : Type*} [MeasurableSpace α] (s : Set α) (μ : Measure α) := NullMeasurableSet
  s μ
private abbrev AEM {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (f : α → β) (μ : Measure α)
  := AEMeasurable f μ
private abbrev FinLvl {α : Type*} [MeasurableSpace α] (f : α → ℝ≥0∞) (μ : Measure α) := ∀ c > 0, μ
  {y | c < f y} ≠ ∞
private abbrev lSec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e : E} (y : (ℝ ∙
  e)ᗮ) (S : Set E) := {s : ℝ | (y : E) + s • e ∈ S}
private abbrev eLpD {α : Type*} [MeasurableSpace α] (u v : α → ℝ≥0∞) (p : ℝ≥0∞) (μ : Measure α) :=
  eLpNorm (fun x ↦ edist (u x) (v x)) p μ
section Helpers
private lemma lim0_le {α : Type*} {l : Filter α} {f g : α → ℝ≥0∞} (hg : Tendsto g l (𝓝 0)) (hle : ∀ᶠ
  x in l, f x ≤ g x) : Tendsto f l (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
  tendsto_const_nhds hg (.of_forall fun _ ↦ bot_le) hle
private lemma eq0_lim {x : ℝ≥0∞} {f : ℕ → ℝ≥0∞} (hf : Tendsto f atTop (𝓝 0)) (hle : ∀ n, x ≤ f n) :
  x = 0 := le_zero_iff.1 (ge_of_tendsto hf (.of_forall hle))
private lemma tendsto_rpow0 {α : Type*} {l : Filter α} {F : α → ℝ≥0∞} {q : ℝ} (hq : 0 < q) (hF :
  Tendsto F l (𝓝 0)) : Tendsto (fun x ↦ F x ^ q) l (𝓝 0) := zero_rpow_of_pos hq ▸
  ((ENNReal.continuous_rpow_const (y := q)).tendsto 0).comp hF
private lemma edist_toReal_eq {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) : ‖a.toReal - b.toReal‖ₑ =
    edist a b := by
  rw [Real.eNorm_eq_ofReal_abs, edist_eq_max]; wlog h : a ≤ b generalizing a b
  · rw [abs_sub_comm, max_comm]; exact this hb ha (le_of_not_ge h)
  rw [tsub_eq_zero_of_le h, max_eq_right zero_le, abs_of_nonpos (sub_nonpos.2 <|
    (toReal_le_toReal ha hb).2 h), neg_sub, ofReal_sub _ toReal_nonneg, ofReal_toReal hb,
    ofReal_toReal ha]
private lemma en_tR_le (a b : ℝ≥0∞) : ‖a.toReal - b.toReal‖ₑ ≤ edist a b := by
  rcases eq_or_ne a ∞ with rfl | ha <;> rcases eq_or_ne b ∞ with rfl | hb <;>
    [simp; simp [edist_eq_max, top_sub, hb]; simp [edist_eq_max, top_sub, ha];
      exact (edist_toReal_eq ha hb).le]
private lemma sum0_lim {α ι : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s,
    Tendsto (f i) l (𝓝 0)) : Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; simpa using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma set0_iU {α : Type*} (g : α → ℝ≥0∞) :
    {x | 0 < g x} = ⋃ n : ℕ, {x | (n + 1 : ℝ≥0∞)⁻¹ < g x} := ext fun x ↦ by
  simp only [mem_ofPred_eq, mem_iUnion]
  refine ⟨fun hx ↦ ?_, fun ⟨_, hn⟩ ↦ (inv_pos.2 (by simp)).trans hn⟩
  rcases eq_or_ne (g x) ∞ with h | _; · exact ⟨0, by simp [h]⟩
  · obtain ⟨n, hn⟩ := exists_inv_nat_lt hx.ne'
    exact ⟨n, (ENNReal.inv_le_inv.2 (by exact_mod_cast Nat.le_succ n)).trans_lt hn⟩
section Meas
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
private lemma asm_edist {u v : α → ℝ≥0∞} (hu : AEM u μ) (hv : AEM v μ) : AEStronglyMeasurable (fun x
    ↦ edist (u x) (v x)) μ := by
  simp_rw [edist_eq_max]; exact ((hu.sub hv).max (hv.sub hu)).aestronglyMeasurable
private lemma eLpNorm_edist_eq {u v : α → ℝ≥0∞} (hu : AEM u μ) (hv : AEM v μ) {p : ℝ≥0∞} (hp : 1 ≤
    p) (hpt : p ≠ ∞) : eLpD u v p μ = (∫⁻ x, edist (u x) (v x) ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
  dsimp only [eLpD]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le hp).ne' hpt (asm_edist hu hv)]
  simp
private lemma l_ed_rpow {u v : α → ℝ≥0∞} (hu : AEM u μ) (hv : AEM v μ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt
    : p ≠ ∞) : (∫⁻ x, edist (u x) (v x) ^ p.toReal ∂μ) = eLpD u v p μ ^ p.toReal := by
  rw [eLpNorm_edist_eq hu hv hp hpt, one_div,
    ENNReal.rpow_inv_rpow (toReal_pos (zero_lt_one.trans_le hp).ne' hpt).ne']
private lemma eLp_tri {u : α → ℝ≥0∞} (v : α → ℝ≥0∞) {w : α → ℝ≥0∞} (hu : AEM u μ) (hw : AEM w μ) {p
    : ℝ≥0∞} (hp : 1 ≤ p) : eLpD u w p μ ≤ eLpD u v p μ + eLpD v w p μ :=
  (eLpNorm_mono_eNorm (asm_edist hu hw) fun _ ↦ by simpa using edist_triangle _ _ _).trans
    (eLpNorm_add_le (f := fun x ↦ edist (u x) (v x)) (g := fun x ↦ edist (v x) (w x)) hp)
private lemma aeEqRat {u v : α → ℝ≥0∞} (h : ∀ q : ℚ, 0 < q →
    {x | ofReal (q : ℝ) < u x} =ᵐ[μ] {x | ofReal (q : ℝ) < v x}) : u =ᵐ[μ] v :=
  have hae : ∀ᵐ x ∂μ, ∀ q : ℚ, 0 < q → (ofReal (q : ℝ) < u x ↔ ofReal (q : ℝ) < v x) :=
    ae_all_iff.2 fun q ↦ if hq : 0 < q then (h q hq).mono fun _ hx _ ↦ hx
      else .of_forall fun _ h ↦ absurd h hq
  let hs {a b : ℝ≥0∞} (hi : ∀ q : ℚ, 0 < q → ofReal (q : ℝ) < a → ofReal (q : ℝ) < b) : a ≤ b :=
    le_of_not_gt fun hlt ↦ let ⟨q, _, h1, h2⟩ := lt_iff_exists_rat_btwn.1 hlt
    h1.not_ge (hi q (Rat.cast_pos.1 (Real.toNNReal_pos.1 <| zero_le.trans_lt <|
      coe_lt_coe.1 <| zero_le.trans_lt h1)) h2).le
  hae.mono fun _ hx ↦ le_antisymm (hs fun q hq ↦ (hx q hq).1) (hs fun q hq ↦ (hx q hq).2)
private lemma fLvl_eLp {f : α → ℝ≥0∞} (hf : AEM f μ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) (hfp :
    eLpNorm f p μ < ∞) : FinLvl f μ ∧ (∀ᵐ x ∂μ, f x ≠ ∞) := by
  have hp0 := (zero_lt_one.trans_le hp).ne'; have hpr : 0 < p.toReal := toReal_pos hp0 hpt
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf.aestronglyMeasurable] at hfp
  have hint : (∫⁻ x, f x ^ p.toReal ∂μ) < ∞ := (rpow_lt_top_iff_of_pos (inv_pos.2 hpr)).1
    (by simpa only [one_div, eNorm_eq_self] using hfp)
  refine ⟨fun c hc ↦ ?_, (ae_lt_top' (hf.pow_const p.toReal) hint.ne).mono fun _ hx ht ↦
    hx.ne (by rw [ht, top_rpow_of_pos hpr])⟩
  rcases eq_or_ne c ∞ with rfl | hct; · simp
  · have hm : c ^ p.toReal * μ {y | c < f y} ≤ ∫⁻ x, f x ^ p.toReal ∂μ :=
      (mul_le_mul_right (measure_mono fun _ hy ↦ rpow_le_rpow (le_of_lt hy) hpr.le) _).trans
        (mul_meas_ge_le_lintegral₀ (hf.pow_const p.toReal) (c ^ p.toReal))
    exact fun ht ↦ (hm.trans_lt hint).ne (by rw [ht, ENNReal.mul_top (rpow_pos hc hct).ne'])
private lemma eLp_tR {u v : α → ℝ≥0∞} (hu : AEM u μ) (hv : AEM v μ) (p : ℝ≥0∞) : eLpNorm (fun x ↦ (u
  x).toReal - (v x).toReal) p μ ≤ eLpD u v p μ := eLpNorm_mono_eNorm (g := fun x ↦ edist (u x) (v
  x)) (hu.ennreal_toReal.sub hv.ennreal_toReal).aestronglyMeasurable fun _ ↦ (en_tR_le _ _).trans_eq
  (by simp)
private lemma eLp_tR_ed {u v f g : α → ℝ≥0∞} (hu : AEM u μ) (hv : AEM v μ) (hf : AEM f μ) (hft : ∀ᵐ
    x ∂μ, f x ≠ ∞) (hg : AEM g μ) (hgt : ∀ᵐ x ∂μ, g x ≠ ∞) {p : ℝ≥0∞} (hle : eLpD u v p μ ≤ eLpD f g
    p μ) : eLpNorm (fun x ↦ (u x).toReal - (v x).toReal) p μ ≤ eLpNorm (fun x ↦ (f x).toReal - (g
    x).toReal) p μ :=
  (eLp_tR hu hv p).trans <| hle.trans_eq <| eLpNorm_congr_eNorm_ae (asm_edist hf hg)
    (hf.ennreal_toReal.sub hg.ennreal_toReal).aestronglyMeasurable ((hft.and hgt).mono fun _
      ⟨hx, hy⟩ ↦ by simpa only [Pi.sub_apply, eNorm_eq_self] using (edist_toReal_eq hx hy).symm)
private lemma aeEq_iU {A B : ℕ → Set α} (h : ∀ n, A n =ᵐ[μ] B n) : (⋃ n, A n) =ᵐ[μ] (⋃ n, B n) :=
  let hm {U V : ℕ → Set α} (hUV : ∀ n, U n ≤ᵐ[μ] V n) : (⋃ n, U n) \ ⋃ n, V n =ᵐ[μ] ∅ :=
    ae_eq_empty.2 <| measure_mono_null (t := ⋃ n, U n \ V n) (fun _ hx ↦
      let ⟨n, hn⟩ := mem_iUnion.1 hx.1; mem_iUnion.2 ⟨n, hn, fun h ↦ hx.2 (mem_iUnion.2 ⟨n, h⟩)⟩)
      (measure_iUnion_null fun n ↦ ae_subset.1 (hUV n))
  ae_eq_set.2 ⟨ae_eq_empty.1 (hm fun n ↦ (h n).subset), ae_eq_empty.1 (hm fun n ↦ (h n).superset)⟩
end Meas
end Helpers
section BasicKernel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- The `d`-dimensional Gaussian heat kernel `G_s(x) = (4πs)^{-d/2} exp(-‖x‖² / (4s))` on `E`. -/
public def gaussianHeatKernel (s : ℝ) (x : E) : ℝ := (4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ)
  / 2) * Real.exp (-‖x‖ ^ 2 / (4 * s))
/-- Definitional unfolding of `PaperLib.MeasureTheory.gaussianHeatKernel`. -/
public theorem gaussianHeatKernel_def (s : ℝ) (x : E) : gaussianHeatKernel s x = (4 * Real.pi * s) ^
  (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * s)) := (rfl)
/-- Nonnegativity of `gaussianHeatKernel` for `0 < s`. -/
public theorem gaussianHeatKernel_nonneg {s : ℝ} (hs : 0 < s) (x : E) : 0 ≤ gaussianHeatKernel s x
  := gaussianHeatKernel_def s x ▸ mul_nonneg (Real.rpow_nonneg (by positivity) _) (exp_pos _).le
/-- Continuity of `gaussianHeatKernel s`. -/
@[fun_prop] public theorem continuous_gaussianHeatKernel (s : ℝ) : Continuous (gaussianHeatKernel s
  : E → ℝ) := continuous_const.mul (Real.continuous_exp.comp (((continuous_norm.pow
  2).neg).div_const _))
@[simp] public theorem gaussianHeatKernel_neg (s : ℝ) (x : E) :
    gaussianHeatKernel s (-x) = gaussianHeatKernel s x := by simp [gaussianHeatKernel_def, norm_neg]
/-- Radial monotonicity of `gaussianHeatKernel s` for `0 < s`. -/
public theorem gaussianHeatKernel_antitone {s : ℝ} (hs : 0 < s) {x y : E} (h : ‖x‖ ≤ ‖y‖) :
  gaussianHeatKernel s y ≤ gaussianHeatKernel s x := mul_le_mul_of_nonneg_left (exp_le_exp.2
  (div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ (norm_nonneg _) h 2)) (by positivity)))
  (Real.rpow_nonneg (by positivity) _)
end BasicKernel
/-! ### Orthogonal Cylinder Approximation and Higher-Dimensional Brock Set Flow -/
section Flow
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private abbrev CylTerm (e : E) := (ℝ ∙ e)ᗮ × ℝ × ℝ
private abbrev cIoo {e : E} (p : CylTerm e) := Ioo (p.2.1 - p.2.2) (p.2.1 + p.2.2)
private def cRg (e : E) (L : List (CylTerm e)) : Set ((ℝ ∙ e)ᗮ × ℝ) := ⋃ p ∈ L, ball p.1 p.2.2 ×ˢ
  cIoo p
private def cFb {e : E} (L : List (CylTerm e)) (m : Fin L.length → Bool) : Set ℝ := ⋃ i : Fin
  L.length, if m i then cIoo L[i] else ∅
private lemma cRg_slice (e : E) (L : List (CylTerm e)) (y : (ℝ ∙ e)ᗮ) : {s : ℝ | (y, s) ∈ cRg e L} =
    cFb L (by classical exact fun i ↦ decide (y ∈ ball L[i].1 L[i].2.2)) := by
  classical
  ext s; simp only [cRg, cFb, mem_ofPred_eq, mem_iUnion, mem_prod]
  exact ⟨fun ⟨p, hp, hy, hs⟩ ↦ let ⟨i, hi, hpi⟩ := List.mem_iff_getElem.1 hp
    ⟨⟨i, hi⟩, by simp [hpi ▸ hy, hpi ▸ hs]⟩, fun ⟨i, hi⟩ ↦ by
    simp only [mem_ite_empty_right, decide_eq_true_eq] at hi; exact ⟨L[i], List.getElem_mem _, hi⟩⟩
private lemma iFU_cFb {e : E} (L : List (CylTerm e)) (m : Fin L.length → Bool) : IsFinUnionIoo (cFb
    L m) := by
  have hS (S : Finset (Fin L.length)) : IsFinUnionIoo (⋃ i ∈ S, if m i then cIoo L[i] else ∅) := by
    classical
    induction S using Finset.induction_on with | empty => simp | @insert a S _ ih =>
      rw [Finset.set_biUnion_insert]; exact .union
        (by split_ifs <;> [exact isFinUnionIoo_Ioo _ _; exact isFinUnionIoo_empty]) ih
  simpa [cFb] using hS Finset.univ
private lemma m_cRg [MeasurableSpace E] [BorelSpace E] (e : E) (L : List (CylTerm e)) :
  MeasurableSet (cRg e L) := .biUnion (List.finite_toSet L).countable fun _ _ ↦
  measurableSet_ball.prod measurableSet_Ioo
private def bCR (t : ℝ≥0∞) (e : E) (L : List (CylTerm e)) : Set ((ℝ ∙ e)ᗮ × ℝ) := {p | p.2 ∈
  brockOpenFin t {s : ℝ | (p.1, s) ∈ cRg e L}}
private lemma m_bCR [MeasurableSpace E] [BorelSpace E] (t : ℝ≥0∞) (e : E) (L : List (CylTerm e)) :
    MeasurableSet (bCR t e L) := by
  classical
  let mask (y : (ℝ ∙ e)ᗮ) (i : Fin L.length) : Bool := decide (y ∈ ball L[i].1 L[i].2.2)
  let cBS (m : Fin L.length → Bool) : Set (ℝ ∙ e)ᗮ :=
    ⋂ i : Fin L.length, if m i then ball L[i].1 L[i].2.2 else (ball L[i].1 L[i].2.2)ᶜ
  have hcBS m y : y ∈ cBS m ↔ mask y = m := by
    simp only [cBS, mem_iInter, funext_iff, mask]; exact forall_congr' fun i ↦ by cases m i <;> simp
  rw [show bCR t e L = ⋃ m, cBS m ×ˢ brockOpenFin t (cFb L m) from ext fun ⟨y, _⟩ ↦ by
    simp only [bCR, mem_ofPred_eq, mem_iUnion, mem_prod, hcBS]
    exact ⟨fun h ↦ ⟨mask y, rfl, by rwa [← cRg_slice e L y]⟩, fun ⟨m, hm, h⟩ ↦ by
      rw [cRg_slice]; exact (congr_arg (fun k ↦ _ ∈ brockOpenFin t (cFb L k))
        (funext fun i ↦ by convert congrFun hm i)).mpr h⟩]
  exact .iUnion fun m ↦ .prod (.iInter fun _ ↦ by
    split_ifs <;> [exact measurableSet_ball; exact .compl measurableSet_ball])
    (measurableSet_brockOpenFin t _)
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
private lemma vol_line {e : E} (he : ‖e‖ = 1) {S : Set E} (hS : NMS S volume) : volume S = ∫⁻ y : (ℝ
  ∙ e)ᗮ, volume (lSec y S) := volume_eq_lintegral_volume_lineSection e he hS
private lemma lint_line {e : E} (he : ‖e‖ = 1) {u : E → ℝ≥0∞} (hu : AEM u volume) : (∫⁻ x, u x) = ∫⁻
  y : (ℝ ∙ e)ᗮ, ∫⁻ s : ℝ, u ((y : E) + s • e) := lintegral_eq_lintegral_lintegral_line e he hu
omit [FiniteDimensional ℝ E] in
private lemma ms_orth (e : E) (he : ‖e‖ = 1) {S : Set ((ℝ ∙ e)ᗮ × ℝ)} (hS : MeasurableSet S) :
  MeasurableSet (orthogonalLineEquiv e he '' S) := (orthogonalLineEquiv e he).image_eq_preimage_symm
  S ▸ hS.preimage (orthogonalLineEquiv e he).symm.continuous.measurable
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma lSec_orth {e : E} (he : ‖e‖ = 1) (S : Set ((ℝ ∙ e)ᗮ × ℝ)) (y : (ℝ ∙ e)ᗮ) :
    lSec y (orthogonalLineEquiv e he '' S) = {s : ℝ | (y, s) ∈ S} := ext fun s ↦ by
  change (y : E) + s • e ∈ orthogonalLineEquiv e he '' S ↔ _
  rw [← orthogonalLineEquiv_apply e he y s]
  exact (orthogonalLineEquiv e he).injective.mem_set_image
private lemma ex_cRg (e : E) (he : ‖e‖ = 1) {A : Set E} (hA : MeasurableSet A) (hAfin : volume A ≠
    ∞) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ L, volume (A ∆ (orthogonalLineEquiv e he '' cRg e L)) < ε := by
  have hε2 : (ε / 2) ≠ 0 := (half_pos hε.ne').ne'; let Φ := orthogonalLineEquiv e he
  obtain ⟨K, hKA, hKco, hKcl, hAK⟩ := hA.exists_isCompact_isClosed_sdiff_lt hAfin hε2
  obtain ⟨U, hKU, hUo, hUK⟩ := hKco.exists_isOpen_lt_add (μ := volume) hε2
  have hbox (p : (ℝ ∙ e)ᗮ × ℝ) : ∃ r > (0 : ℝ), p ∈ Φ ⁻¹' K → ball p.1 r ×ˢ Ioo (p.2 - r) (p.2 + r)
      ⊆ Φ ⁻¹' U := by
    by_cases hp : p ∈ Φ ⁻¹' K; swap; · exact ⟨1, one_pos, fun h ↦ absurd h hp⟩
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (hUo.preimage Φ.continuous) p (hKU hp)
    exact ⟨r, hr, fun _ q hq ↦ hb <| by
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
      exact ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
  choose r hr_pos hr_sub using hbox
  obtain ⟨t, ht_m, ht_c⟩ := (Φ.toHomeomorph.isCompact_preimage.mpr hKco).elim_nhds_subcover _
    fun p _ ↦ (isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨mem_ball_self (hr_pos p),
      sub_lt_self _ (hr_pos p), lt_add_of_pos_right _ (hr_pos p)⟩
  refine ⟨t.toList.map fun p ↦ ⟨p.1, p.2, r p⟩, (measure_mono fun x hx ↦ ?_).trans_lt
    ((measure_union_le _ _).trans_lt ((ENNReal.add_lt_add hAK (measure_sdiff_lt_of_lt_add
      hKcl.nullMeasurableSet hKU hKco.measure_lt_top.ne hUK)).trans_eq (add_halves ε)))⟩
  rcases hx with ⟨hxA, hxG⟩ | ⟨⟨q, hq, rfl⟩, hxA⟩
  · refine Or.inl ⟨hxA, fun hxK ↦ hxG ?_⟩; obtain ⟨p, hpt, hm⟩ := mem_iUnion₂.1
      (ht_c (by simpa using hxK : Φ.symm x ∈ Φ ⁻¹' K))
    exact ⟨Φ.symm x, mem_iUnion₂.2 ⟨⟨p.1, p.2, r p⟩, List.mem_map.2 ⟨p, Finset.mem_toList.2 hpt,
      rfl⟩, hm⟩, Φ.apply_symm_apply x⟩
  · obtain ⟨p, hpL, hqm⟩ := mem_iUnion₂.1 hq; obtain ⟨p₀, hp₀t, rfl⟩ := List.mem_map.1 hpL
    exact Or.inr ⟨hr_sub p₀ (ht_m p₀ (Finset.mem_toList.1 hp₀t)) hqm, fun hK ↦ hxA (hKA hK)⟩

/-- **Higher-dimensional Brock continuous Steiner symmetrization** of a finite-volume set `A`
along unit direction `e` at time `t : ℝ≥0∞`, built from orthogonal cylinders. -/
public def brockSet (e : E) (t : ℝ≥0∞) (A : Set E) : Set E := by
  classical
  exact if h : ‖e‖ = 1 ∧ NMS A volume ∧ volume A ≠ ∞ then
    let hs := h.2.1.exists_measurable_subset_ae_eq
    ⋂ N : ℕ, ⋃ n ≥ N, orthogonalLineEquiv e h.1 '' (bCR t e (ex_cRg e h.1 hs.choose_spec.2.1
      (measure_congr hs.choose_spec.2.2 ▸ h.2.2) (pow_pos (by norm_num : (0 : ℝ≥0∞) < 2⁻¹)
        n)).choose)
  else ∅

/-- `brockSet e t A` is unconditionally Borel measurable. -/
@[measurability] public theorem measurableSet_brockSet (e : E) (t : ℝ≥0∞) (A : Set E) :
    MeasurableSet (brockSet e t A) := by
  classical
  by_cases h : ‖e‖ = 1 ∧ NMS A volume ∧ volume A ≠ ∞
  · rw [brockSet, dite_eq_left h]
    exact .iInter fun _ ↦ .iUnion fun _ ↦ .iUnion fun _ ↦ ms_orth e h.1 (m_bCR t e _)
  · rw [brockSet, dite_eq_right h]; exact .empty
private lemma ms_bS (e : E) (t : ℝ≥0∞) (A : Set E) : MeasurableSet (brockSet e t A) :=
  measurableSet_brockSet e t A
private lemma ae_lineSection_brockSet_eq {e : E} (he : ‖e‖ = 1) (t : ℝ≥0∞) {A : Set E} (hA : NMS A
    volume) (hAfin : volume A ≠ ∞) : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, lSec y (brockSet e t A) =ᵐ[volume]
    brockSet1D t (lSec y A) := by
  classical
  let hs := hA.exists_measurable_subset_ae_eq; let A₀ := hs.choose
  have ⟨_, hA₀m, hA₀eq⟩ := hs.choose_spec; have hA₀f : volume A₀ ≠ ∞ := measure_congr hA₀eq ▸ hAfin
  let ex n := ex_cRg e he hA₀m hA₀f (pow_pos (by norm_num : (0 : ℝ≥0∞) < 2⁻¹) n)
  let L n := (ex n).choose; let G n := orthogonalLineEquiv e he '' cRg e (L n)
  let B n := orthogonalLineEquiv e he '' bCR t e (L n)
  have hGm n := ms_orth e he (m_cRg e (L n)); have hBm n := ms_orth e he (m_bCR t e (L n))
  have hAG n : volume (A₀ ∆ G n) < (2⁻¹ : ℝ≥0∞) ^ n := (ex n).choose_spec
  have hBeq : brockSet e t A = ⋂ N : ℕ, ⋃ n ≥ N, B n := by rw [brockSet, dite_eq_left ⟨he, hA,
    hAfin⟩]
  have hGf' n y : IsFinUnionIoo {s : ℝ | (y, s) ∈ cRg e (L n)} :=
    (cRg_slice e (L n) y).symm ▸ iFU_cFb (L n) _
  have hBc n : volume (B n ∆ B (n + 1)) ≤ 2 * (2⁻¹ : ℝ≥0∞) ^ n :=
    (show volume (B n ∆ B (n + 1)) ≤ volume (G n ∆ G (n + 1)) by
      rw [vol_line he ((hBm n).symmDiff (hBm _)).nullMeasurableSet, vol_line he ((hGm n).symmDiff
        (hGm _)).nullMeasurableSet]; refine lintegral_mono fun y ↦ ?_; change volume (lSec y
        (B n) ∆ lSec y (B (n + 1))) ≤ volume (lSec y (G n) ∆ lSec y (G (n + 1)))
      dsimp only [B, G]; simp_rw [lSec_orth he]; exact volume_symmDiff_brockOpenFin_le t
        (hGf' n y) (hGf' _ y)).trans <| (measure_symmDiff_le (G n) A₀ (G (n + 1))).trans <| by
      rw [symmDiff_comm (G n) A₀, two_mul]; exact add_le_add (hAG n).le ((hAG (n + 1)).le.trans
        (by rw [pow_succ]; exact mul_le_of_le_one_right' (by norm_num)))
  have hpow : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hBN : Tendsto (fun N ↦ volume (brockSet e t A ∆ B N)) atTop (𝓝 0) := lim0_le (g := fun N ↦ 4
    *
    (2⁻¹ : ℝ≥0∞) ^ N) (by simpa using ENNReal.Tendsto.const_mul hpow (Or.inr (by simp))) (.of_forall
    fun N ↦ (measure_mono fun x hx ↦ by
      rw [mem_symmDiff] at hx; by_contra hn; simp only [mem_iUnion, mem_symmDiff, not_exists] at hn
      have hc k : x ∈ B (N + k) ↔ x ∈ B N := Nat.rec Iff.rfl (fun k _ ↦ by
        have hnk := hn k; rw [← Nat.add_assoc N k 1]; tauto) k
      rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · obtain ⟨m, hNm, _⟩ := mem_iUnion₂.1 (mem_iInter.1 (hBeq ▸ hx1) N)
        exact hx2 ((hc (m - N)).1 (by rwa [Nat.add_sub_cancel' hNm]))
      · exact hx2 (hBeq ▸ mem_iInter.2 fun M ↦ mem_iUnion₂.2 ⟨N + M, le_add_self, (hc M).2 hx1⟩)
      ).trans ((measure_iUnion_le _).trans ((tsum_le_tsum fun k ↦ hBc (N + k)).trans_eq (by
        simp_rw [pow_add, ← mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
        rw [mul_right_comm]; norm_num))))
  obtain ⟨φ, -, hφ⟩ := exists_strictMono_ae_tendsto_zero_of_tendsto_lintegral (fun N ↦
    (aemeasurable_volume_lineSection e he ((ms_bS e t A).symmDiff (hBm N)).nullMeasurableSet).add
      (aemeasurable_volume_lineSection e he (hA₀m.symmDiff (hGm N)).nullMeasurableSet)) ((by
    simpa using hBN.add (lim0_le hpow (.of_forall fun n ↦ (hAG n).le)) : Tendsto (fun N ↦
      volume (brockSet e t A ∆ B N) + volume (A₀ ∆ G N)) atTop (𝓝 0)).congr fun N ↦ by
      rw [vol_line he ((ms_bS e t A).symmDiff (hBm N)).nullMeasurableSet, vol_line he (hA₀m.symmDiff
        (hGm N)).nullMeasurableSet, ← lintegral_add_left' (aemeasurable_volume_lineSection e he
        ((ms_bS e t A).symmDiff (hBm N)).nullMeasurableSet)]; rfl)
  filter_upwards [hφ, ae_nullMeasurableSet_lineSection e he hA, ae_volume_lineSection_lt_top e he hA
    hAfin, ae_lineSection_eq e he hA₀eq] with y hyl hnm hf heq
  refine measure_symmDiff_eq_zero_iff.1 (eq0_lim hyl fun j ↦ (measure_symmDiff_le _ (lSec y
    (B (φ j))) _).trans (add_le_add le_rfl ?_)); rw [lSec_orth he (bCR t e (L (φ j))) y]
  change volume (brockOpenFin t {s | (y, s) ∈ cRg e (L (φ j))} ∆ brockSet1D t (lSec y A)) ≤ _
  rw [measure_congr ((brockSet1D_eq_brockOpenFin_ae t (hGf' (φ j) y)).symm.symmDiff
    (brockSet1D_congr_ae t (hnm.congr heq.symm) ((measure_congr heq).symm ▸ hf).ne heq).symm)]
  exact (volume_symmDiff_brockSet1D_le t (hGf' (φ j) y).nullMeasurableSet (hGf' (φ j)
    y).volume_lt_top.ne (hnm.congr heq.symm) ((measure_congr heq).symm ▸ hf).ne).trans_eq
    (by rw [symmDiff_comm, ← lSec_orth he]; rfl)
private lemma ae_ls_brock {e : E} (he : ‖e‖ = 1) (t : ℝ≥0∞) {A : Set E} (hA : NMS A volume) (hAfin :
  volume A ≠ ∞) : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, lSec y (brockSet e t A) =ᵐ[volume] brockSet1D t (lSec y
  A) ∧ NMS (lSec y A) volume ∧ volume (lSec y A) < ∞ := ((ae_lineSection_brockSet_eq he t hA
  hAfin).and ((ae_nullMeasurableSet_lineSection e he hA).and (ae_volume_lineSection_lt_top e he hA
  hAfin)))
private lemma aeEqLS {e : E} (he : ‖e‖ = 1) {A B : Set E} (hAB : NMS (A ∆ B) volume) (hsec : ∀ᵐ y :
  (ℝ ∙ e)ᗮ ∂volume, lSec y A =ᵐ[volume] lSec y B) : A =ᵐ[volume] B := measure_symmDiff_eq_zero_iff.1
  ((volume_eq_zero_iff_ae_volume_lineSection_eq_zero e he hAB).2 (hsec.mono fun _ hy ↦
  measure_symmDiff_eq_zero_iff.2 hy))

/-- `brockSet` depends only on the Lebesgue a.e. equivalence class of `A`. -/
public theorem brockSet_congr_ae {e : E} (he : ‖e‖ = 1) (t : ℝ≥0∞) {A B : Set E} (hA :
    NullMeasurableSet A volume) (hAfin : volume A ≠ ∞) (hAB : A =ᵐ[volume] B) : brockSet e t A
    =ᵐ[volume] brockSet e t B :=
  aeEqLS he ((ms_bS e t A).symmDiff (ms_bS e t B)).nullMeasurableSet <| by
    filter_upwards [ae_ls_brock he t hA hAfin, ae_lineSection_brockSet_eq he t (hA.congr hAB)
      (measure_congr hAB ▸ hAfin), ae_lineSection_eq e he hAB] with y ⟨h1, hAm, hAfin_y⟩ h2 hABy
    exact h1.trans ((brockSet1D_congr_ae t hAm hAfin_y.ne hABy).trans h2.symm)
/-- `brockSet` preserves the empty set up to a null set. -/
public theorem brockSet_empty_ae (e : E) (t : ℝ≥0∞) : brockSet e t ∅ =ᵐ[volume] (∅ : Set E) := by
  by_cases he : ‖e‖ = 1
  · refine aeEqLS he ((ms_bS e t ∅).symmDiff .empty).nullMeasurableSet ?_
    filter_upwards [ae_lineSection_brockSet_eq he t nullMeasurableSet_empty (by simp)] with y hy
    rw [show lSec y ∅ = ∅ by simp [lSec]] at hy ⊢; exact hy.trans (by
      simpa only [brockOpenFin_empty] using brockSet1D_eq_brockOpenFin_ae t isFinUnionIoo_empty)
  · rw [brockSet, dite_eq_right (fun h ↦ he h.1)]
@[simp] public theorem volume_brockSet {e : E} (he : ‖e‖ = 1) (t : ℝ≥0∞) {A : Set E} (hA :
    NullMeasurableSet A volume) (hAfin : volume A ≠ ∞) : volume (brockSet e t A) = volume A := by
  rw [vol_line he (ms_bS e t A).nullMeasurableSet, vol_line he hA]; refine lintegral_congr_ae ?_
  filter_upwards [ae_ls_brock he t hA hAfin] with y ⟨hy, hnm, hfin⟩
  rw [measure_congr hy, volume_brockSet1D t hnm hfin.ne]
/-- At `t = 0`, `brockSet e 0 A` agrees almost everywhere with `A`. -/
public theorem brockSet_zero {e : E} (he : ‖e‖ = 1) {A : Set E} (hA : NullMeasurableSet A volume)
    (hAfin : volume A ≠ ∞) : brockSet e 0 A =ᵐ[volume] A :=
  aeEqLS he ((ms_bS e 0 A).nullMeasurableSet.symmDiff hA) <| by
    filter_upwards [ae_ls_brock he 0 hA hAfin] with y ⟨hy, hnm, hfin⟩
    exact hy.trans (brockSet1D_zero hnm hfin.ne)
/-- At `t = ∞`, `brockSet e ⊤ A` agrees almost everywhere with
`TauCeti.steinerSymmetrization e he A`. -/
public theorem brockSet_top {e : E} (he : ‖e‖ = 1) {A : Set E} (hA : NullMeasurableSet A volume)
    (hAfin : volume A ≠ ∞) : brockSet e ⊤ A =ᵐ[volume] steinerSymmetrization e he A :=
  aeEqLS he ((ms_bS e ⊤ A).nullMeasurableSet.symmDiff
    (nullMeasurableSet_steinerSymmetrization e he hA)) <| by
    filter_upwards [ae_ls_brock he ⊤ hA hAfin] with y ⟨hy, hnm, hfin⟩
    have heball : eball (0 : ℝ) (volume (lSec y A) / 2) =
        Ioo (-volume.real (lSec y A) / 2) (volume.real (lSec y A) / 2) := ext fun x ↦ by
      rw [mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, Measure.real, show volume
        (lSec y A) / 2 = ofReal ((volume (lSec y A)).toReal / 2) by rw [ENNReal.ofReal_div_of_pos
        two_pos, ENNReal.ofReal_ofNat, ofReal_toReal hfin.ne],
        ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg x), mem_Ioo, neg_div, abs_lt]
    dsimp only [lSec] at hy ⊢; rw [lineSection_steinerSymmetrization, heball]
    exact hy.trans (brockSet1D_top hnm hfin.ne)
/-- **One-sided `L¹`-nonexpansivity** of `brockSet`. -/
public theorem volume_sdiff_brockSet_le {e : E} (he : ‖e‖ = 1) (t : ℝ≥0∞) {A B : Set E} (hA :
    NullMeasurableSet A volume) (hAfin : volume A ≠ ∞) (hB : NullMeasurableSet B volume) (hBfin :
    volume B ≠ ∞) : volume (brockSet e t A \ brockSet e t B) ≤ volume (A \ B) := by
  rw [vol_line he ((ms_bS e t A).diff (ms_bS e t B)).nullMeasurableSet, vol_line he (hA.diff hB)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_ls_brock he t hA hAfin, ae_ls_brock he t hB hBfin] with
    y ⟨hAy, hAnm, hAfin_y⟩ ⟨hBy, hBnm, hBfin_y⟩
  change volume (lSec y (brockSet e t A) \ lSec y (brockSet e t B)) ≤ volume (lSec y A \ lSec y B)
  rw [measure_congr (hAy.diff hBy)]
  exact volume_sdiff_brockSet1D_le t hAnm hAfin_y.ne hBnm hBfin_y.ne
/-- **`L¹`-nonexpansivity** of `brockSet`. -/
public theorem volume_symmDiff_brockSet_le {e : E} (he : ‖e‖ = 1) (t : ℝ≥0∞) {A B : Set E} (hA :
    NullMeasurableSet A volume) (hAfin : volume A ≠ ∞) (hB : NullMeasurableSet B volume) (hBfin :
    volume B ≠ ∞) : volume (brockSet e t A ∆ brockSet e t B) ≤ volume (A ∆ B) := by
  rw [symmDiff_def, measure_union disjoint_sdiff_sdiff ((ms_bS e t B).diff (ms_bS e t A)),
    symmDiff_def, measure_union₀ (hB.diff hA) disjoint_sdiff_sdiff.aedisjoint]
  exact add_le_add (volume_sdiff_brockSet_le he t hA hAfin hB hBfin)
    (volume_sdiff_brockSet_le he t hB hBfin hA hAfin)
/-- **Almost-everywhere inclusion monotonicity** of `brockSet`. -/
public theorem brockSet_mono_ae {e : E} (he : ‖e‖ = 1) (t : ℝ≥0∞) {A B : Set E} (hA :
  NullMeasurableSet A volume) (hAfin : volume A ≠ ∞) (hB : NullMeasurableSet B volume) (hBfin :
  volume B ≠ ∞) (hAB : A ≤ᵐ[volume] B) : brockSet e t A ≤ᵐ[volume] brockSet e t B := ae_subset.2
  (le_zero_iff.1 ((volume_sdiff_brockSet_le he t hA hAfin hB hBfin).trans_eq (ae_subset.1 hAB)))
/-- **Semigroup property** of `brockSet`. -/
public theorem brockSet_add {e : E} (he : ‖e‖ = 1) (s t : ℝ≥0∞) {A : Set E} (hA : NullMeasurableSet
    A volume) (hAfin : volume A ≠ ∞) : brockSet e s (brockSet e t A) =ᵐ[volume] brockSet e (s + t) A
    := by
  have hBt : NMS (brockSet e t A) volume := (ms_bS e t A).nullMeasurableSet
  have hBt_fin : volume (brockSet e t A) ≠ ∞ := by rwa [volume_brockSet he t hA hAfin]
  refine aeEqLS he ((ms_bS e s _).symmDiff (ms_bS e (s + t) A)).nullMeasurableSet ?_
  filter_upwards [ae_lineSection_brockSet_eq he s hBt hBt_fin, ae_ls_brock he t hA hAfin,
    ae_lineSection_brockSet_eq he (s + t) hA hAfin] with y hsy ⟨hty, hnm, hfin⟩ hsty
  exact hsy.trans ((brockSet1D_congr_ae s ((measurableSet_brockSet1D t _).nullMeasurableSet.congr
    hty.symm) (by rw [measure_congr hty, volume_brockSet1D t hnm hfin.ne]; exact hfin.ne) hty).trans
    ((brockSet1D_add s t hnm hfin.ne).trans hsty.symm))

/-! ### Higher-Dimensional Functional Brock Flow (`brockSteinerFlow`) -/
/-- **Higher-dimensional Brock continuous Steiner flow** along direction `e : E` at time
`t : ℝ≥0∞` on `f : E → ℝ≥0∞`, built from rational superlevel sets of `brockSet`. -/
public def brockSteinerFlow (e : E) (t : ℝ≥0∞) (f : E → ℝ≥0∞) (x : E) : ℝ≥0∞ := by
  classical exact ⨆ (q : ℚ) (_ : 0 < q),
    (brockSet e t {y | ofReal (q : ℝ) < f y}).indicator (fun _ ↦ ofReal (q : ℝ)) x
/-- Definitional unfolding of `PaperLib.MeasureTheory.brockSteinerFlow`. -/
public theorem brockSteinerFlow_def (e : E) (t : ℝ≥0∞) (f : E → ℝ≥0∞) (x : E) : brockSteinerFlow e t
    f x = ⨆ (q : ℚ) (_ : 0 < q), (brockSet e t {y | ofReal (q : ℝ) < f y}).indicator (fun _ ↦ ofReal
    (q : ℝ)) x := by
  classical simp only [brockSteinerFlow]
/-- `brockSteinerFlow e t f` is unconditionally Borel measurable. -/
@[fun_prop] public theorem measurable_brockSteinerFlow (e : E) (t : ℝ≥0∞) (f : E → ℝ≥0∞) :
    Measurable (brockSteinerFlow e t f) := by
  rw [funext (brockSteinerFlow_def e t f)]
  exact .iSup fun _ ↦ .iSup fun _ ↦ measurable_const.indicator (ms_bS _ _ _)
private lemma ae_bF (e : E) (t : ℝ≥0∞) (f : E → ℝ≥0∞) : AEM (brockSteinerFlow e t f) volume :=
  (measurable_brockSteinerFlow e t f).aemeasurable
private lemma lt_bF_iff {e : E} {t c : ℝ≥0∞} {f : E → ℝ≥0∞} {x : E} : c < brockSteinerFlow e t f x ↔
    ∃ q : ℚ, 0 < q ∧ c < ofReal (q : ℝ) ∧ x ∈ brockSet e t {y | ofReal (q : ℝ) < f y} := by
  rw [brockSteinerFlow_def]; simp only [lt_iSup_iff, indicator]; exact ⟨fun ⟨q, hq, h⟩ ↦ by
    split_ifs at h with hx <;> [exact ⟨q, hq, h, hx⟩; exact (ENNReal.not_lt_zero h).elim],
    fun ⟨q, hq, hc, hx⟩ ↦ ⟨q, hq, by simp [hx, hc]⟩⟩
private lemma nmSet_lt {f : E → ℝ≥0∞} (hf : AEM f volume) (c : ℝ≥0∞) : NMS {y | c < f y} volume :=
  (measurableSet_lt measurable_const hf.measurable_mk).nullMeasurableSet.congr
    (hf.ae_eq_mk.symm.mono fun _ hy ↦ by dsimp; rw [hy])
private lemma finLvl_mk {f : E → ℝ≥0∞} (hf : AEM f volume) (hfin : FinLvl f volume) :
    FinLvl (hf.mk f) volume := fun c hc ↦ by
  rw [measure_congr (show {y | c < hf.mk f y} =ᵐ[volume] {y | c < f y} from
    hf.ae_eq_mk.symm.mono fun _ hx ↦ by dsimp; rw [hx])]; exact hfin c hc
private lemma aeLAF {e : E} (he : ‖e‖ = 1) {u : E → ℝ≥0∞} (hu : AEM u volume) (hufin : FinLvl u
    volume) : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, AEM (fun s : ℝ ↦ u ((y : E) + s • e)) volume ∧ FinLvl (fun s
    : ℝ ↦ u ((y : E) + s • e)) volume := by
  have hc := hu.comp_quasiMeasurePreserving
    (measurePreserving_orthogonalLineEquiv e he).quasiMeasurePreserving
  have hae := (Measure.ae_ae_of_ae_prod hc.ae_eq_mk).mono fun y hy ↦
    (hc.measurable_mk.comp (measurable_const.prodMk measurable_id)).aemeasurable.congr
      (hy.mono fun _ hs ↦ by simpa [orthogonalLineEquiv_apply] using hs.symm)
  have hq : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, ∀ q : ℚ, 0 < q →
      volume {s : ℝ | ofReal (q : ℝ) < u ((y : E) + s • e)} < ∞ := ae_all_iff.2 fun q ↦
    if hq : 0 < q then (ae_volume_lineSection_lt_top e he (nmSet_lt hu _) (hufin _ (ofReal_pos.2
      (Rat.cast_pos.2 hq)))
      ).mono fun _ hy _ ↦ hy else .of_forall fun _ h0 ↦ absurd h0 hq
  filter_upwards [hae, hq] with y h1 h2; refine ⟨h1, fun c hc ↦ ?_⟩
  rcases eq_or_ne c ∞ with rfl | hct; · simp
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (toReal_pos hc.ne' hct)
    exact ne_top_of_le_ne_top (h2 q (Rat.cast_pos.1 hq1)).ne
      (measure_mono fun _ hs ↦ (ofReal_toReal hct ▸ ofReal_le_ofReal hq2.le).trans_lt hs)
/-- **Superlevel-set characterization** of `brockSteinerFlow` (`0 < h`). -/
public theorem setOf_lt_brockSteinerFlow_ae {e : E} (he : ‖e‖ = 1) (t : ℝ≥0∞) {f : E → ℝ≥0∞} (hf :
    AEMeasurable f volume) (hfin : ∀ c > 0, volume {y | c < f y} ≠ ∞) {h : ℝ≥0∞} (hh : 0 < h) : {x |
    h < brockSteinerFlow e t f x} =ᵐ[volume] brockSet e t {y | h < f y} := by
  rcases eq_or_ne h ∞ with rfl | htop; · simpa [not_top_lt] using (brockSet_empty_ae e t).symm
  have hnm := nmSet_lt hf
  have hq_ae : ∀ᵐ x ∂volume, ∀ q : ℚ, (0 < q ∧ h < ofReal (q : ℝ)) →
      x ∈ brockSet e t {y | ofReal (q : ℝ) < f y} → x ∈ brockSet e t {y | h < f y} := ae_all_iff.2
        fun q : ℚ ↦
    if hq : 0 < q ∧ h < ofReal (q : ℝ) then (brockSet_mono_ae he t (hnm _) (hfin _ (hh.trans hq.2))
      (hnm h) (hfin h hh) (.of_forall fun _ hy ↦ hq.2.trans hy)).mono fun _ hx _ ↦ hx
    else .of_forall fun _ h0 ↦ (hq h0).elim
  let s (n : ℕ) := {y | h < f y} \ {y | ofReal (h.toReal + 1 / (n + 1 : ℝ)) < f y}
  have hlim := tendsto_measure_iInter_atTop (μ := (volume : Measure E)) (s := s)
    (fun n ↦ (hnm h).diff (hnm _)) (fun _ _ hmn _ hy ↦ ⟨hy.1, fun hc ↦ hy.2 <| (ofReal_le_ofReal
      (add_le_add_right (one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.2
      hmn) 1)) _)).trans_lt hc⟩) ⟨0, ne_top_of_le_ne_top (hfin h hh) (measure_mono sdiff_subset)⟩
  rw [show (⋂ n, s n) = ∅ from eq_empty_iff_forall_notMem.2 fun y hy ↦ by
    rw [mem_iInter] at hy; rcases eq_or_ne (f y) ∞ with hfy | hfy; · exact (hy 0).2 (by simp [hfy])
    · obtain ⟨n, _⟩ := exists_nat_one_div_lt (sub_pos.2 ((toReal_lt_toReal htop hfy).2 (hy 0).1))
      exact (hy n).2 ((ofReal_lt_iff_lt_toReal (by positivity) hfy).2 (by linarith)),
    measure_empty] at hlim
  refine ae_eq_set.2 ⟨ae_subset.1 (hq_ae.mono fun _ hx hm ↦
    let ⟨q, hq, hhq, hxq⟩ := lt_bF_iff.1 hm; hx q ⟨hq, hhq⟩ hxq), eq0_lim hlim fun n ↦ ?_⟩
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right h.toReal (by positivity :
    0 < 1 / (n + 1 : ℝ))); have hqp : 0 < q := Rat.cast_pos.1 (toReal_nonneg.trans_lt hq1)
  have hhq : h < ofReal (q : ℝ) := ofReal_toReal htop ▸ (ofReal_lt_ofReal_iff_of_nonneg
    toReal_nonneg).2 hq1
  exact ((measure_mono (sdiff_subset_sdiff_right fun _ hx ↦ lt_bF_iff.2 ⟨q, hqp, hhq, hx⟩)).trans
    (volume_sdiff_brockSet_le he t (hnm h) (hfin h hh) (hnm _) (hfin _ (hh.trans hhq)))).trans
    (measure_mono (sdiff_subset_sdiff_right fun _ hy ↦
      ((ofReal_lt_ofReal_iff_of_nonneg (Rat.cast_nonneg.2 hqp.le)).2 hq2).trans hy))
private lemma lt_bF_ae {e : E} (he : ‖e‖ = 1) (t : ℝ≥0∞) {f : E → ℝ≥0∞} (hf : AEM f volume) (hfin :
  FinLvl f volume) {h : ℝ≥0∞} (hh : 0 < h) : {x | h < brockSteinerFlow e t f x} =ᵐ[volume] brockSet
  e t {y | h < f y} := setOf_lt_brockSteinerFlow_ae he t hf hfin hh
/-- **1D line-slice characterization** of `brockSteinerFlow`. -/
public theorem ae_lineSection_brockSteinerFlow_eq {e : E} (he : ‖e‖ = 1) (t : ℝ≥0∞) {f : E → ℝ≥0∞}
    (hf : AEMeasurable f volume) (hfin : ∀ c > 0, volume {y | c < f y} ≠ ∞) : ∀ᵐ y : (ℝ ∙ e)ᗮ
    ∂volume, (fun u : ℝ ↦ brockSteinerFlow e t f ((y : E) + u • e)) =ᵐ[volume] brockFun1D t (fun s :
    ℝ ↦ f ((y : E) + s • e)) := by
  have hline := aeLAF he hf hfin; refine (ae_all_iff.2 fun q ↦ ?_).mono fun y hy ↦ aeEqRat hy
  by_cases hq : 0 < q
  · have hqp := ofReal_pos.2 (Rat.cast_pos.2 hq)
    filter_upwards [ae_lineSection_eq e he (lt_bF_ae he t hf hfin hqp),
      ae_lineSection_brockSet_eq he t (nmSet_lt hf _) (hfin _ hqp), hline] with y h1 h2 ⟨hfy,
        hfy_fin⟩ _
    exact h1.trans (h2.trans (setOf_lt_brockFun1D_ae t hfy hfy_fin hqp).symm)
  · exact .of_forall fun _ h0 ↦ absurd h0 hq
private abbrev srVol (f : E → ℝ≥0∞) := schwarzRearrangement volume f
private lemma ae_SRe (f : E → ℝ≥0∞) : AEM (srVol f) volume :=
  (measurable_schwarzRearrangement volume f).aemeasurable
private lemma ae_ls_flow {e : E} (he : ‖e‖ = 1) (t : ℝ≥0∞) {f : E → ℝ≥0∞} (hf : AEM f volume) (hfin
  : FinLvl f volume) : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, (fun u : ℝ ↦ brockSteinerFlow e t f ((y : E) + u •
  e)) =ᵐ[volume] brockFun1D t (fun s : ℝ ↦ f ((y : E) + s • e)) ∧ AEM (fun s : ℝ ↦ f ((y : E) + s •
  e)) volume ∧ FinLvl (fun s : ℝ ↦ f ((y : E) + s • e)) volume :=
  (ae_lineSection_brockSteinerFlow_eq he t hf hfin).and (aeLAF he hf hfin)
/-- `brockSteinerFlow` preserves almost-everywhere equality for functions vanishing at infinity. -/
public theorem brockSteinerFlow_congr_ae {e : E} (he : ‖e‖ = 1) (t : ℝ≥0∞) {f g : E → ℝ≥0∞} (hf :
    AEMeasurable f volume) (hfin : ∀ c > 0, volume {y | c < f y} ≠ ∞) (h : f =ᵐ[volume] g) :
    brockSteinerFlow e t f =ᵐ[volume] brockSteinerFlow e t g :=
  aeEqRat fun _ hq ↦ by
    let heq (c : ℝ≥0∞) : {y | c < f y} =ᵐ[volume] {y | c < g y} :=
      h.mono fun _ hy ↦ by dsimp; rw [hy]
    let hqp := ofReal_pos.2 (Rat.cast_pos.2 hq)
    exact (lt_bF_ae he t hf hfin hqp).trans <| (brockSet_congr_ae he t (nmSet_lt hf _) (hfin _ hqp)
      (heq _)).trans (lt_bF_ae he t (hf.congr h) (fun c hc ↦ measure_congr (heq c) ▸ hfin c hc)
        hqp).symm
/-- **Initial condition** of `brockSteinerFlow`: `brockSteinerFlow e 0 f =ᵐ[volume] f`. -/
public theorem brockSteinerFlow_zero {e : E} (he : ‖e‖ = 1) {f : E → ℝ≥0∞} (hf : AEMeasurable f
  volume) (hfin : ∀ c > 0, volume {y | c < f y} ≠ ∞) : brockSteinerFlow e 0 f =ᵐ[volume] f :=
  aeEqRat fun _ hq ↦ let hqp := ofReal_pos.2 (Rat.cast_pos.2 hq); (lt_bF_ae he 0 hf hfin hqp).trans
  (brockSet_zero he (nmSet_lt hf _) (hfin _ hqp))
/-- **Superlevel-set characterization at `t = ∞`**. -/
public theorem setOf_lt_brockSteinerFlow_top_ae {e : E} (he : ‖e‖ = 1) {f : E → ℝ≥0∞} (hf :
    AEMeasurable f volume) (hfin : ∀ c > 0, volume {y | c < f y} ≠ ∞) (s : ℝ≥0∞) : {x | s <
    brockSteinerFlow e ⊤ f x} =ᵐ[volume] steinerSymmetrization e he {y | s < f y} := by
  rcases eq_or_ne s 0 with rfl | hs0
  · have hu : steinerSymmetrization e he {y | (0 : ℝ≥0∞) < f y} = ⋃ n : ℕ, steinerSymmetrization e
      he {y | (n + 1 : ℝ≥0∞)⁻¹ < f y} := by
      ext x; simp_rw [mem_steinerSymmetrization_iff, mem_iUnion, mem_steinerSymmetrization_iff,
        mem_eball, edist_zero_right]
      have hm : Monotone fun n : ℕ ↦ {t : ℝ | 0 ≤ f (x + t • e) ∧ (n + 1 : ℝ≥0∞)⁻¹ < f (x + t • e)}
        := fun _ _ hmn _ ht ↦ ⟨ht.1, (ENNReal.inv_le_inv.2
          (by exact_mod_cast Nat.add_le_add_right hmn 1)).trans_lt ht.2⟩
      rw [show {t : ℝ | x + t • e ∈ {y | (0 : ℝ≥0∞) < f y}} = ⋃ n : ℕ,
        {t : ℝ | 0 ≤ f (x + t • e) ∧ (n + 1 : ℝ≥0∞)⁻¹ < f (x + t • e)} by
          simpa [mem_ofPred_eq] using set0_iU fun t ↦ f (x + t • e),
        hm.measure_iUnion, ENNReal.iSup_div, lt_iSup_iff]; simp
    rw [set0_iU, hu]; exact aeEq_iU fun n ↦ (lt_bF_ae he ⊤ hf hfin (inv_pos.2 (by simp))).trans
      (brockSet_top he (nmSet_lt hf _) (hfin _ (inv_pos.2 (by simp))))
  · exact (lt_bF_ae he ⊤ hf hfin hs0.bot_lt).trans (brockSet_top he (nmSet_lt hf s) (hfin s
      hs0.bot_lt))
private lemma bF_ind {e : E} (he : ‖e‖ = 1) (t : ℝ≥0∞) {A : Set E} (hA : NMS A volume) (hAfin :
    volume A ≠ ∞) : brockSteinerFlow e t (A.indicator 1) =ᵐ[volume] (brockSet e t A).indicator 1 :=
    by
  refine aeEqRat fun q hq ↦ (lt_bF_ae he t (aemeasurable_const.indicator₀ hA) (fun _ _ ↦
    ne_top_of_le_ne_top hAfin <| measure_mono fun y hy ↦ by by_contra hna; simp [hna] at hy)
    (ofReal_pos.2 (Rat.cast_pos.2 hq))).trans ?_
  change brockSet e t {y | ofReal (q : ℝ) < A.indicator 1 y} =ᵐ[volume]
    {x | ofReal (q : ℝ) < (brockSet e t A).indicator 1 x}
  by_cases hq1 : ofReal (q : ℝ) < 1
  · simp [show ∀ S : Set E, {y | ofReal (q : ℝ) < S.indicator 1 y} = S from
      fun S ↦ ext fun y ↦ by by_cases hy : y ∈ S <;> simp [hy, hq1]]
  · simp [show ∀ S : Set E, {y | ofReal (q : ℝ) < S.indicator 1 y} = ∅ from
      fun S ↦ ext fun y ↦ by by_cases hy : y ∈ S <;> simp [hy, hq1], brockSet_empty_ae e t]
/-- At `t = ∞` on `A.indicator 1`, `brockSteinerFlow` agrees a.e. with `(steinerSymmetrization e he
A).indicator 1`. -/
public theorem brockSteinerFlow_top_indicator {e : E} (he : ‖e‖ = 1) {A : Set E} (hA :
    NullMeasurableSet A volume) (hAfin : volume A ≠ ∞) : brockSteinerFlow e ⊤ (A.indicator 1)
    =ᵐ[volume] (steinerSymmetrization e he A).indicator 1 :=
  (bF_ind he ⊤ hA hAfin).trans <| (brockSet_top he hA hAfin).mono fun x h ↦ by
    by_cases hx : x ∈ brockSet e ⊤ A <;> [simp [hx, h.1 hx]; simp [hx, mt h.2 hx]]
/-- **Equimeasurability** of `brockSteinerFlow e t f` with `f`. -/
public theorem equimeasurable_brockSteinerFlow {e : E} (he : ‖e‖ = 1) (t : ℝ≥0∞) {f : E → ℝ≥0∞} (hf
    : AEMeasurable f volume) (hfin : ∀ c > 0, volume {y | c < f y} ≠ ∞) : Equimeasurable
    (brockSteinerFlow e t f) volume f volume := by
  have hpos {c : ℝ≥0∞} (hc : 0 < c) : volume {x | c < brockSteinerFlow e t f x} = volume {y | c < f
    y} := by
    rw [measure_congr (lt_bF_ae he t hf hfin hc)]; rcases eq_or_ne c ∞ with rfl | _
    · simp [measure_congr (brockSet_empty_ae e t)]
    · exact volume_brockSet he t (nmSet_lt hf c) (hfin c hc)
  rw [equimeasurable_iff]; intro c; rcases eq_or_ne c 0 with rfl | hc
  · have hm (g : E → ℝ≥0∞) : Monotone fun n : ℕ ↦ {x | (n + 1 : ℝ≥0∞)⁻¹ < g x} := fun _ _ hmn _ hx ↦
      (ENNReal.inv_le_inv.2 (by exact_mod_cast Nat.add_le_add_right hmn 1)).trans_lt hx
    rw [set0_iU, set0_iU, (hm _).measure_iUnion, (hm _).measure_iUnion]
    exact iSup_congr fun _ ↦ hpos (inv_pos.2 (by simp))
  · exact hpos hc.bot_lt
private lemma finLvl_bF {e : E} (he : ‖e‖ = 1) (t : ℝ≥0∞) {f : E → ℝ≥0∞} (hf : AEM f volume) (hfin :
  FinLvl f volume) : FinLvl (brockSteinerFlow e t f) volume := fun c hc ↦
  (equimeasurable_brockSteinerFlow he t hf hfin).measure_setOf_lt_eq c ▸ hfin c hc
@[simp] public theorem eLpNorm_brockSteinerFlow {e : E} (he : ‖e‖ = 1) (t : ℝ≥0∞) {f : E → ℝ≥0∞} (hf
  : AEMeasurable f volume) (hfin : ∀ c > 0, volume {y | c < f y} ≠ ∞) (p : ℝ≥0∞) : eLpNorm
  (brockSteinerFlow e t f) p volume = eLpNorm f p volume := (equimeasurable_brockSteinerFlow he t hf
  hfin).eLpNorm_eq (ae_bF e t f) hf p
/-- **Semigroup property** of `brockSteinerFlow`. -/
public theorem brockSteinerFlow_add {e : E} (he : ‖e‖ = 1) (s t : ℝ≥0∞) {f : E → ℝ≥0∞}
    (hf : AEMeasurable f volume) (hfin : ∀ c > 0, volume {y | c < f y} ≠ ∞) :
    brockSteinerFlow e s (brockSteinerFlow e t f) =ᵐ[volume] brockSteinerFlow e (s + t) f :=
  let hfin' := finLvl_bF he t hf hfin
  aeEqRat fun _ hq ↦ let hqp := ofReal_pos.2 (Rat.cast_pos.2 hq)
  (lt_bF_ae he s (ae_bF e t f) hfin' hqp).trans <| (brockSet_congr_ae he s
    (nmSet_lt (ae_bF e t f) _) (hfin' _ hqp) (lt_bF_ae he t hf hfin hqp)).trans <|
    (brockSet_add he s t (nmSet_lt hf _) (hfin _ hqp)).trans (lt_bF_ae he (s + t) hf hfin hqp).symm
/-- **`Lᵖ`-nonexpansivity** of `brockSteinerFlow` in extended distance (`1 ≤ p < ∞`). -/
public theorem eLpNorm_edist_brockSteinerFlow_le {e : E} (he : ‖e‖ = 1) (t : ℝ≥0∞) {f g : E → ℝ≥0∞}
    (hf : AEMeasurable f volume) (hfin : ∀ c > 0, volume {y | c < f y} ≠ ∞) (hg : AEMeasurable g
    volume) (hgfin : ∀ c > 0, volume {y | c < g y} ≠ ∞) {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    eLpNorm (fun x ↦ edist (brockSteinerFlow e t f x) (brockSteinerFlow e t g x)) p volume ≤ eLpNorm
    (fun x ↦ edist (f x) (g x)) p volume := by
  change eLpD (brockSteinerFlow e t f) (brockSteinerFlow e t g) p volume ≤ eLpD f g p volume
  rw [eLpNorm_edist_eq (ae_bF e t f) (ae_bF e t g) hp hptop, eLpNorm_edist_eq hf hg hp hptop]
  refine rpow_le_rpow ?_ (by positivity)
  rw [lint_line he ((asm_edist (ae_bF e t f) (ae_bF e t g)).aemeasurable.pow_const p.toReal),
    lint_line he ((asm_edist hf hg).aemeasurable.pow_const p.toReal)]; refine lintegral_mono_ae ?_
  filter_upwards [ae_ls_flow he t hf hfin, ae_ls_flow he t hg hgfin] with
    y ⟨hfy, hf_m, hf_f⟩ ⟨hgy, hg_m, hg_f⟩
  have h1d := rpow_le_rpow (eLpNorm_edist_brockFun1D_le t hf_m hf_f hg_m hg_f hp hptop)
    (toReal_pos (zero_lt_one.trans_le hp).ne' hptop).le
  change eLpD (brockFun1D t _) (brockFun1D t _) p volume ^ p.toReal ≤ eLpD _ _ p volume ^ _ at h1d
  rw [← l_ed_rpow (measurable_brockFun1D t _).aemeasurable (measurable_brockFun1D t _).aemeasurable
    hp hptop, ← l_ed_rpow hf_m hg_m hp hptop] at h1d
  exact (lintegral_congr_ae ((hfy.and hgy).mono fun _ ⟨h1, h2⟩ ↦ by
    dsimp only at h1 h2 ⊢; rw [h1, h2])).trans_le h1d
/-- **`Lᵖ`-nonexpansivity** of `brockSteinerFlow` for real differences (`1 ≤ p < ∞`). -/
public theorem eLpNorm_toReal_sub_brockSteinerFlow_le {e : E} (he : ‖e‖ = 1) (t : ℝ≥0∞) {f g : E →
  ℝ≥0∞} (hf : AEMeasurable f volume) (hfin : ∀ c > 0, volume {y | c < f y} ≠ ∞) (hf_top : ∀ᵐ x
  ∂volume, f x ≠ ∞) (hg : AEMeasurable g volume) (hgfin : ∀ c > 0, volume {y | c < g y} ≠ ∞) (hg_top
  : ∀ᵐ x ∂volume, g x ≠ ∞) {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) : eLpNorm (fun x ↦
  (brockSteinerFlow e t f x).toReal - (brockSteinerFlow e t g x).toReal) p volume ≤ eLpNorm (fun x ↦
  (f x).toReal - (g x).toReal) p volume := eLp_tR_ed (ae_bF e t f) (ae_bF e t g) hf hf_top hg hg_top
  (eLpNorm_edist_brockSteinerFlow_le he t hf hfin hg hgfin hp hptop)
private lemma lintegral_rpow_ne_top {f : E → ℝ≥0∞} (hf : AEM f volume) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt
    : p ≠ ∞) (hfp : eLpNorm f p volume < ∞) : (∫⁻ x, f x ^ p.toReal) ≠ ∞ := by
  have hpr := toReal_pos (zero_lt_one.trans_le hp).ne' hpt
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le hp).ne' hpt
    hf.aestronglyMeasurable] at hfp
  exact ((rpow_lt_top_iff_of_pos (one_div_pos.2 hpr)).1 (by simpa [one_div] using hfp)).ne
private lemma ex_eap {f : E → ℝ≥0∞} (hf : AEM f volume) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) (hfp :
    eLpNorm f p volume < ∞) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ n, FinLvl (eapprox (hf.mk f) n) volume ∧
    eLpD (hf.mk f) (eapprox (hf.mk f) n) p volume < ε := by
  obtain ⟨hfin, hf_top⟩ := fLvl_eLp hf hp hpt hfp; set F := hf.mk f
  have hFm : Measurable F := hf.measurable_mk; have hFf := finLvl_mk hf hfin
  have hpr := toReal_pos (zero_lt_one.trans_le hp).ne' hpt
  have hg_le n x : eapprox F n x ≤ F x :=
    iSup_eapprox_apply hFm x ▸ le_iSup (fun k ↦ (eapprox F k : E → ℝ≥0∞) x) n
  have hed n x : edist (F x) (eapprox F n x) = F x - eapprox F n x := by
    rw [edist_eq_max, tsub_eq_zero_of_le (hg_le n x), max_eq_left zero_le]
  have hlim := tendsto_lintegral_of_dominated_convergence'
    (F := fun n x ↦ edist (F x) (eapprox F n x) ^ p.toReal) (f := fun _ ↦ 0)
    (fun x ↦ F x ^ p.toReal) (fun n ↦ (asm_edist hFm.aemeasurable
      (eapprox F n).measurable.aemeasurable).aemeasurable.pow_const p.toReal)
    (fun n ↦ .of_forall fun x ↦ by dsimp only; rw [hed n x]; exact rpow_le_rpow tsub_le_self hpr.le)
    (lintegral_rpow_ne_top hFm.aemeasurable hp hpt (by rwa [eLpNorm_congr_ae hf.ae_eq_mk.symm]))
    ((hf_top.and hf.ae_eq_mk).mono fun x ⟨hFx, h2⟩ ↦ tendsto_rpow0 hpr <|
      (tsub_self (F x) ▸ ENNReal.Tendsto.sub tendsto_const_nhds (tendsto_eapprox hFm x)
        (Or.inl (h2 ▸ hFx))).congr fun n ↦ (hed n x).symm)
  obtain ⟨n, hn⟩ := (((tendsto_rpow0 (one_div_pos.2 hpr) (by simpa using hlim)).congr fun n ↦
    (eLpNorm_edist_eq hFm.aemeasurable (eapprox F n).measurable.aemeasurable hp hpt).symm
    ).eventually (Iio_mem_nhds hε)).exists
  exact ⟨n, fun c hc ↦ ne_top_of_le_ne_top (hFf c hc)
    (measure_mono fun y hy ↦ lt_of_lt_of_le hy (hg_le n y)), hn⟩

/-- **`Lᵖ`-continuity in time** of `brockSteinerFlow` in extended distance (`1 ≤ p < ∞`). -/
public theorem tendsto_eLpNorm_edist_brockSteinerFlow {e : E} (he : ‖e‖ = 1) (t₀ : ℝ≥0∞) {f : E →
    ℝ≥0∞} {p : ℝ≥0∞} (hf : AEMeasurable f volume) (hp : 1 ≤ p) (hptop : p ≠ ∞) (hfp : eLpNorm f p
    volume < ∞) : Tendsto (fun t ↦ eLpNorm (fun x ↦ edist (brockSteinerFlow e t f x)
    (brockSteinerFlow e t₀ f x)) p volume) (𝓝 t₀) (𝓝 0) := by
  obtain ⟨hfin, _⟩ := fLvl_eLp hf hp hptop hfp; set F := hf.mk f
  have hFm : Measurable F := hf.measurable_mk; have hFf := finLvl_mk hf hfin
  suffices hFc : Tendsto (fun t ↦ eLpD (brockSteinerFlow e t F) (brockSteinerFlow e t₀ F) p volume)
    (𝓝 t₀) (𝓝 0) from
    hFc.congr fun t ↦ eLpNorm_congr_eNorm_ae (asm_edist (ae_bF e t F) (ae_bF e t₀ F))
      (asm_edist (ae_bF e t f) (ae_bF e t₀ f)) (((brockSteinerFlow_congr_ae he t hf hfin
      hf.ae_eq_mk).and (brockSteinerFlow_congr_ae he t₀ hf hfin hf.ae_eq_mk)).mono fun _
      ⟨h1, h2⟩ ↦ by dsimp; rw [h1, h2])
  have hp0 := (zero_lt_one.trans_le hp).ne'; have hpr := toReal_pos hp0 hptop
  have hm_add : Measurable fun q : (ℝ ∙ e)ᗮ × ℝ ↦ (q.1 : E) + q.2 • e :=
    (continuous_subtype_val.comp continuous_fst).measurable.add (continuous_snd.smul
      continuous_const).measurable
  let g (y : (ℝ ∙ e)ᗮ) : ℝ≥0∞ := ∫⁻ s : ℝ, F ((y : E) + s • e) ^ p.toReal
  have hg_m : Measurable g := ((hFm.comp hm_add).pow_const p.toReal).lintegral_prod_right'
  have hg_int : (∫⁻ y : (ℝ ∙ e)ᗮ, g y) ≠ ∞ := by
    rw [← lint_line he (hFm.pow_const _).aemeasurable]
    exact lintegral_rpow_ne_top hFm.aemeasurable hp hptop
      (by rwa [eLpNorm_congr_ae hf.ae_eq_mk.symm])
  rw [tendsto_iff_seq_tendsto]; intro u hu
  let I n (y : (ℝ ∙ e)ᗮ) :=
    ∫⁻ s : ℝ, edist (brockSteinerFlow e (u n) F ((y : E) + s • e)) (brockSteinerFlow e t₀ F ((y : E)
      + s • e)) ^ p.toReal
  have hI_eq n : eLpD (brockSteinerFlow e (u n) F) (brockSteinerFlow e t₀ F) p volume = (∫⁻ y, I n
    y) ^ (1 / p.toReal) := by
    rw [eLpNorm_edist_eq (ae_bF e (u n) F) (ae_bF e t₀ F) hp hptop,
      lint_line he ((asm_edist (ae_bF e (u n) F) (ae_bF e t₀ F)).aemeasurable.pow_const p.toReal)]
  dsimp only [Function.comp_def]; simp_rw [hI_eq]; refine tendsto_rpow0 (one_div_pos.2 hpr) ?_
  have hI_m n : Measurable (I n) := by
    dsimp only [I]; simp_rw [edist_eq_max]
    exact (((((measurable_brockSteinerFlow e (u n) F).comp hm_add).sub
      ((measurable_brockSteinerFlow e t₀ F).comp hm_add)).max (((measurable_brockSteinerFlow e t₀
        F).comp hm_add).sub
        ((measurable_brockSteinerFlow e (u n) F).comp hm_add))).pow_const
          p.toReal).lintegral_prod_right'
  have hbdd n : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, I n y ≤ 2 * g y := by
    filter_upwards [ae_lineSection_brockSteinerFlow_eq he (u n) hFm.aemeasurable hFf,
      ae_ls_flow he t₀ hFm.aemeasurable hFf] with y hy1 ⟨hy2, hym, hyf⟩
    let Fy (s : ℝ) := F ((y : E) + s • e)
    have hpow (t : ℝ≥0∞) : (∫⁻ s, brockFun1D t Fy s ^ p.toReal) = g y := by
      have h := congrArg (· ^ p.toReal) (eLpNorm_brockFun1D t hym hyf p)
      rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (measurable_brockFun1D t
        _).aestronglyMeasurable, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
        hym.aestronglyMeasurable, one_div, ENNReal.rpow_inv_rpow hpr.ne',
        ENNReal.rpow_inv_rpow hpr.ne'] at h
    have hI_eq' : I n y = ∫⁻ s, edist (brockFun1D (u n) Fy s) (brockFun1D t₀ Fy s) ^ p.toReal :=
      lintegral_congr_ae ((hy1.and hy2).mono fun _ ⟨h1, h2⟩ ↦ by dsimp at h1 h2 ⊢; rw [h1, h2])
    refine hI_eq'.trans_le ((lintegral_mono (g := fun s ↦
        brockFun1D (u n) Fy s ^ p.toReal + brockFun1D t₀ Fy s ^ p.toReal) fun s ↦ ?_).trans_eq
      (by rw [lintegral_add_left (measurable_brockFun1D _ _ |>.pow_const _), hpow, hpow, two_mul]))
    rw [edist_eq_max]; rcases le_total (brockFun1D (u n) Fy s) (brockFun1D t₀ Fy s) with h | h
    · exact (rpow_le_rpow (max_le (tsub_eq_zero_of_le h ▸ zero_le) tsub_le_self)
        hpr.le).trans le_add_self
    · exact (rpow_le_rpow (max_le tsub_le_self (tsub_eq_zero_of_le h ▸ zero_le))
        hpr.le).trans le_self_add
  have hae : ∀ᵐ y : (ℝ ∙ e)ᗮ ∂volume, Tendsto (fun n ↦ I n y) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.2 fun n ↦ ae_lineSection_brockSteinerFlow_eq he (u n)
      hFm.aemeasurable hFf, ae_ls_flow he t₀ hFm.aemeasurable hFf,
      ae_lt_top' hg_m.aemeasurable hg_int] with y hy1 ⟨hy2, hym, _⟩ hgy
    have hmem : MemLp (fun s : ℝ ↦ F ((y : E) + s • e)) p volume := by
      rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hym.aestronglyMeasurable]
      simpa only [eNorm_eq_self] using ENNReal.rpow_lt_top_of_nonneg (by positivity) hgy.ne
    refine (tendsto_rpow0 hpr ((tendsto_eLpNorm_edist_brockFun1D t₀ hmem hp hptop).comp hu)).congr
      fun n ↦ ?_; dsimp only [Function.comp_def, I]
    rw [← l_ed_rpow (measurable_brockFun1D (u n) _).aemeasurable
      (measurable_brockFun1D t₀ _).aemeasurable hp hptop]
    exact lintegral_congr_ae (((hy1 n).and hy2).mono fun _ ⟨h1, h2⟩ ↦ by dsimp only at h1 h2 ⊢; rw
      [h1, h2])
  simpa only [lintegral_const, zero_mul] using tendsto_lintegral_of_dominated_convergence'
    (fun y ↦ 2 * g y) (fun n ↦ (hI_m n).aemeasurable) hbdd
    (by rw [lintegral_const_mul _ hg_m]; exact ENNReal.mul_ne_top (by simp) hg_int) hae

/-- **`L¹`-continuity in time** of `brockSet` on `[0, ∞]`. -/
public theorem tendsto_volume_symmDiff_brockSet {e : E} (he : ‖e‖ = 1) (t₀ : ℝ≥0∞) {A : Set E} (hA :
    NullMeasurableSet A volume) (hAfin : volume A ≠ ∞) : Tendsto (fun t ↦ volume (brockSet e t A ∆
    brockSet e t₀ A)) (𝓝 t₀) (𝓝 0) := by
  have h1m : AEM (A.indicator (1 : E → ℝ≥0∞)) volume := aemeasurable_const.indicator₀ hA
  have h1 : eLpNorm (A.indicator (1 : E → ℝ≥0∞)) 1 volume < ∞ := by
    rw [eLpNorm_one_eq_lintegral_eNorm h1m.aestronglyMeasurable]; simp_rw [eNorm_eq_self]
    rw [lintegral_indicator₀ hA]; simp [hAfin.lt_top]
  refine (tendsto_eLpNorm_edist_brockSteinerFlow he t₀ h1m le_rfl (by simp) h1).congr fun t ↦ ?_
  rw [eLpNorm_one_eq_lintegral_eNorm (asm_edist (ae_bF e t _) (ae_bF e t₀ _))]
  simp_rw [eNorm_eq_self]
  rw [lintegral_congr_ae (((bF_ind he t hA hAfin).and (bF_ind he t₀ hA hAfin)).mono fun x ⟨hx, hx₀⟩
    ↦ by
    dsimp; rw [hx, hx₀]
    by_cases h1 : x ∈ brockSet e t A <;> by_cases h2 : x ∈ brockSet e t₀ A <;> simp [h1, h2,
      mem_symmDiff] :
    (fun x ↦ edist (brockSteinerFlow e t (A.indicator 1) x) (brockSteinerFlow e t₀ (A.indicator 1)
      x)) =ᵐ[volume]
      (brockSet e t A ∆ brockSet e t₀ A).indicator 1),
    lintegral_indicator₀ ((ms_bS e t A).symmDiff (ms_bS e t₀ A)).nullMeasurableSet]; simp
/-- **`Lᵖ`-continuity in time** of `brockSteinerFlow` for real differences (`1 ≤ p < ∞`). -/
public theorem tendsto_eLpNorm_toReal_sub_brockSteinerFlow {e : E} (he : ‖e‖ = 1) (t₀ : ℝ≥0∞) {f : E
  → ℝ≥0∞} {p : ℝ≥0∞} (hf : AEMeasurable f volume) (hp : 1 ≤ p) (hptop : p ≠ ∞) (hfp : eLpNorm f p
  volume < ∞) : Tendsto (fun t ↦ eLpNorm (fun x ↦ (brockSteinerFlow e t f x).toReal -
  (brockSteinerFlow e t₀ f x).toReal) p volume) (𝓝 t₀) (𝓝 0) := lim0_le
  (tendsto_eLpNorm_edist_brockSteinerFlow he t₀ hf hp hptop hfp) (.of_forall fun t ↦ eLp_tR (ae_bF e
  t f) (ae_bF e t₀ f) p)
/-- **Centered balls are fixed** by `brockSet e t` for every unit direction `e` and time `t`. -/
public theorem brockSet_ball_zero {e : E} (he : ‖e‖ = 1) (t : ℝ≥0∞) (R : ℝ) : brockSet e t (ball (0
  : E) R) =ᵐ[volume] ball (0 : E) R := have hb := measurableSet_ball (x := (0 : E)) (ε := R)
  |>.nullMeasurableSet; have htop : brockSet e ⊤ (ball (0 : E) R) =ᵐ[volume] ball (0 : E) R :=
  (brockSet_top he hb measure_ball_lt_top.ne).trans (by rw [steinerSymmetrization_ball_zero]);
  (brockSet_congr_ae he t hb measure_ball_lt_top.ne htop.symm).trans ((brockSet_add he t ⊤ hb
  measure_ball_lt_top.ne).trans (by rw [add_top]; exact htop))
/-- **Schwarz rearrangements are fixed** by `brockSteinerFlow e t`. -/
public theorem brockSteinerFlow_schwarzRearrangement_ae {e : E} (he : ‖e‖ = 1) (t : ℝ≥0∞) {f : E →
    ℝ≥0∞} (hfin : ∀ c > 0, volume {y | c < f y} ≠ ∞) : brockSteinerFlow e t (schwarzRearrangement
    volume f) =ᵐ[volume] schwarzRearrangement volume f := by
  have hnt : Nontrivial E := ⟨⟨e, 0, fun h ↦ by simp [h] at he⟩⟩
  refine aeEqRat fun q hq ↦ ?_; have hqp := ofReal_pos.2 (Rat.cast_pos.2 hq)
  refine (lt_bF_ae he t (ae_SRe f) (fun c hc ↦ by
    rw [addHaar_setOf_lt_schwarzRearrangement]; exact hfin c hc) hqp).trans ?_
  obtain ⟨R, -, hR⟩ := (volume : Measure E).exists_nonneg_addHaar_ball_eq (hfin _ hqp)
  rw [show {y : E | ofReal (q : ℝ) < srVol f y} = ball (0 : E) R by
    rw [setOf_lt_schwarzRearrangement, ← symmetrizedBall_def,
      symmetrizedBall_eq_ball_of_measure_ball_eq volume hR]]
  exact brockSet_ball_zero he t R
/-! ### Gaussian Heat-Kernel Monotonicity -/
private lemma l_gHK_cgr (s : ℝ) {u v : E → ℝ≥0∞} (huv : u =ᵐ[volume] v) : (∫⁻ x : E, ∫⁻ y : E,
    ofReal (gaussianHeatKernel s (x - y)) * u x * u y) = ∫⁻ x : E, ∫⁻ y : E, ofReal
    (gaussianHeatKernel s (x - y)) * v x * v y :=
  lintegral_congr_ae <| huv.mono fun _ hx ↦ lintegral_congr_ae <| huv.mono fun _ hy ↦ by dsimp; rw
    [hx, hy]
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma l_gHK_pt {s : ℝ} (hs : 0 < s) {e : E} (he : ‖e‖ = 1) (y₁ y₂ : (ℝ ∙ e)ᗮ) (x₁ x₂ : ℝ) (a
    b : ℝ≥0∞) : ofReal (gaussianHeatKernel s (((y₁ : E) + x₁ • e) - ((y₂ : E) + x₂ • e))) * a * b =
    ofReal ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖(y₁ - y₂ : (ℝ ∙ e)ᗮ)‖ ^ 2 /
    (4 * s))) * (a * ofReal (exp (-(x₁ - x₂) ^ 2 / (4 * s))) * b) := by
  have hn : ‖((y₁ : E) + x₁ • e) - ((y₂ : E) + x₂ • e)‖ ^ 2 =
      ‖(y₁ - y₂ : (ℝ ∙ e)ᗮ)‖ ^ 2 + (x₁ - x₂) ^ 2 := by
    rw [show ((y₁ : E) + x₁ • e) - ((y₂ : E) + x₂ • e) = ((y₁ - y₂ : (ℝ ∙ e)ᗮ) : E) +
      (x₁ - x₂) • e from by rw [Submodule.coe_sub, sub_smul]; abel, norm_add_smul_sq e he]
  rw [gaussianHeatKernel_def, hn, neg_add, add_div, exp_add, ← mul_assoc,
    ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by positivity) _) (exp_pos _).le)]; ring
private lemma l_conv_split {e : E} (he : ‖e‖ = 1) {K u : E → ℝ≥0∞} (hK : Measurable K) (hu :
    Measurable u) : (∫⁻ x : E, ∫⁻ y : E, K (x - y) * u x * u y) = ∫⁻ y₁ : (ℝ ∙ e)ᗮ, ∫⁻ y₂ : (ℝ ∙
    e)ᗮ, ∫⁻ x₁ : ℝ, ∫⁻ x₂ : ℝ, K (((y₁ : E) + x₁ • e) - ((y₂ : E) + x₂ • e)) * u ((y₁ : E) + x₁ • e)
    * u ((y₂ : E) + x₂ • e) := by
  have hm0 : Measurable fun p : E × E ↦ K (p.1 - p.2) * u p.1 * u p.2 :=
    ((hK.comp (measurable_fst.sub measurable_snd)).mul (hu.comp measurable_fst)).mul
      (hu.comp measurable_snd)
  rw [lint_line he hm0.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun y₁ ↦ ?_
  have h1 : Measurable fun p : (ℝ × (ℝ ∙ e)ᗮ) × ℝ ↦ (y₁ : E) + p.1.1 • e :=
    measurable_const.add ((measurable_fst.comp measurable_fst).smul_const e)
  have h2 : Measurable fun p : (ℝ × (ℝ ∙ e)ᗮ) × ℝ ↦ (p.1.2 : E) + p.2 • e :=
    (continuous_subtype_val.measurable.comp (measurable_snd.comp measurable_fst)).add
      (measurable_snd.smul_const e)
  have hm1 (x₁ : ℝ) : Measurable fun y : E ↦
      K (((y₁ : E) + x₁ • e) - y) * u ((y₁ : E) + x₁ • e) * u y :=
    ((hK.comp (measurable_const.sub measurable_id)).mul measurable_const).mul hu
  rw [lintegral_congr fun x₁ ↦ lint_line he (hm1 x₁).aemeasurable]
  exact lintegral_lintegral_swap ((((hK.comp (h1.sub h2)).mul (hu.comp h1)).mul
    (hu.comp h2)).lintegral_prod_right').aemeasurable
private lemma l_gHK_split {s : ℝ} (hs : 0 < s) {e : E} (he : ‖e‖ = 1) {u : E → ℝ≥0∞} (hu :
    Measurable u) : (∫⁻ x : E, ∫⁻ y : E, ofReal (gaussianHeatKernel s (x - y)) * u x * u y) = ∫⁻ y₁
    : (ℝ ∙ e)ᗮ, ∫⁻ y₂ : (ℝ ∙ e)ᗮ, ofReal ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp
    (-‖(y₁ - y₂ : (ℝ ∙ e)ᗮ)‖ ^ 2 / (4 * s))) * ∫⁻ x₁ : ℝ, ∫⁻ x₂ : ℝ, u ((y₁ : E) + x₁ • e) * ofReal
    (exp (-(x₁ - x₂) ^ 2 / (4 * s))) * u ((y₂ : E) + x₂ • e) := by
  rw [l_conv_split he (K := fun z ↦ ofReal (gaussianHeatKernel s z))
    (measurable_ofReal.comp (continuous_gaussianHeatKernel s).measurable) hu]
  refine lintegral_congr fun y₁ ↦ lintegral_congr fun y₂ ↦ ?_
  let C : ℝ≥0∞ := ofReal ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    exp (-‖(y₁ - y₂ : (ℝ ∙ e)ᗮ)‖ ^ 2 / (4 * s)))
  let g (x₁ x₂ : ℝ) : ℝ≥0∞ :=
    u ((y₁ : E) + x₁ • e) * ofReal (exp (-(x₁ - x₂) ^ 2 / (4 * s))) * u ((y₂ : E) + x₂ • e)
  rw [show (∫⁻ x₁ : ℝ, ∫⁻ x₂ : ℝ, ofReal (gaussianHeatKernel s (((y₁ : E) + x₁ • e) - ((y₂ : E) + x₂
    • e))) *
      u ((y₁ : E) + x₁ • e) * u ((y₂ : E) + x₂ • e)) = ∫⁻ x₁ : ℝ, ∫⁻ x₂ : ℝ, C * g x₁ x₂ from
    lintegral_congr fun _ ↦ lintegral_congr fun _ ↦ l_gHK_pt hs he y₁ y₂ _ _ _ _]
  simp_rw [show ∀ x₁ : ℝ, (∫⁻ x₂ : ℝ, C * g x₁ x₂) = C * ∫⁻ x₂ : ℝ, g x₁ x₂ from
    fun x₁ ↦ lintegral_const_mul' C (g x₁) ofReal_ne_top]
  exact lintegral_const_mul' C (fun x₁ ↦ ∫⁻ x₂ : ℝ, g x₁ x₂) ofReal_ne_top

/-- **Gaussian heat-kernel monotonicity along `brockSteinerFlow`**. -/
public theorem lintegral_gaussianHeatKernel_brockSteinerFlow_ge {s : ℝ} (hs : 0 < s) {e : E} (he :
    ‖e‖ = 1) (t : ℝ≥0∞) {f : E → ℝ≥0∞} (hf : AEMeasurable f volume) (hfin : ∀ c > 0, volume {y | c <
    f y} ≠ ∞) : ∫⁻ x : E, ∫⁻ y : E, ofReal (gaussianHeatKernel s (x - y)) * f x * f y ≤ ∫⁻ x : E, ∫⁻
    y : E, ofReal (gaussianHeatKernel s (x - y)) * brockSteinerFlow e t f x * brockSteinerFlow e t f
    y := by
  let K₁ (r : ℝ) : ℝ≥0∞ := ofReal (exp (-r ^ 2 / (4 * s)))
  have hKm : Measurable K₁ := measurable_ofReal.comp
    (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const _)).measurable
  have hKa : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → K₁ b ≤ K₁ a := fun _ _ ha hab ↦ ofReal_le_ofReal
    (exp_le_exp.2 (div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ ha hab 2))
      (by positivity)))
  let F₀ := hf.mk f; have hFm : Measurable F₀ := hf.measurable_mk; have hFf := finLvl_mk hf hfin
  rw [l_gHK_cgr s hf.ae_eq_mk, l_gHK_cgr s (brockSteinerFlow_congr_ae he t hf hfin hf.ae_eq_mk),
    l_gHK_split hs he hFm, l_gHK_split hs he (measurable_brockSteinerFlow e t F₀)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_ls_flow he t hFm.aemeasurable hFf] with y₁ ⟨hy₁, h1m, h1f⟩
  refine lintegral_mono_ae ?_
  filter_upwards [ae_ls_flow he t hFm.aemeasurable hFf] with y₂ ⟨hy₂, h2m, h2f⟩
  refine mul_le_mul_right ((lintegral_kernel_brockFun1D_ge t h1m h1f h2m h2f hKm
    (fun z ↦ by simp [K₁]) hKa).trans_eq ?_) _
  exact lintegral_congr_ae <| hy₁.mono fun _ h1 ↦ lintegral_congr_ae <| hy₂.mono fun _ h2 ↦ by
    dsimp only [K₁]; rw [show brockSteinerFlow e t F₀ ((y₁ : E) + _ • e) = _ from h1,
      show brockSteinerFlow e t F₀ ((y₂ : E) + _ • e) = _ from h2]

/-- **Time monotonicity of Gaussian heat-kernel pairing along `brockSteinerFlow`**. -/
public theorem lintegral_gaussianHeatKernel_brockSteinerFlow_mono {s : ℝ} (hs : 0 < s) {e : E} (he :
    ‖e‖ = 1) {t₁ t₂ : ℝ≥0∞} (ht : t₁ ≤ t₂) {f : E → ℝ≥0∞} (hf : AEMeasurable f volume) (hfin : ∀ c >
    0, volume {y | c < f y} ≠ ∞) : ∫⁻ x : E, ∫⁻ y : E, ofReal (gaussianHeatKernel s (x - y)) *
    brockSteinerFlow e t₁ f x * brockSteinerFlow e t₁ f y ≤ ∫⁻ x : E, ∫⁻ y : E, ofReal
    (gaussianHeatKernel s (x - y)) * brockSteinerFlow e t₂ f x * brockSteinerFlow e t₂ f y := by
  have hs' := brockSteinerFlow_add he (t₂ - t₁) t₁ hf hfin; rw [tsub_add_cancel_of_le ht] at hs'
  rw [l_gHK_cgr s hs'.symm]; exact lintegral_gaussianHeatKernel_brockSteinerFlow_ge hs he (t₂ - t₁)
    (ae_bF e t₁ f) (finLvl_bF he t₁ hf hfin)
/-! ### Bucur–Henrot Chained Continuous Rearrangement Flow -/
/-- `n`-fold composition of full Steiner symmetrizations `brockSteinerFlow (e k) ⊤`. -/
public def brockSteinerIterate (e : ℕ → E) (f : E → ℝ≥0∞) : ℕ → E → ℝ≥0∞
  | 0 => f | n + 1 => brockSteinerFlow (e n) ⊤ (brockSteinerIterate e f n)
@[simp] public theorem brockSteinerIterate_zero (e : ℕ → E) (f : E → ℝ≥0∞) : brockSteinerIterate e f
  0 = f := (rfl)
@[simp] public theorem brockSteinerIterate_succ (e : ℕ → E) (f : E → ℝ≥0∞) (n : ℕ) :
  brockSteinerIterate e f (n + 1) = brockSteinerFlow (e n) ⊤ (brockSteinerIterate e f n) := (rfl)
/-- `brockSteinerIterate e f n` is `AEMeasurable` whenever `f` is `AEMeasurable`. -/
public theorem aemeasurable_brockSteinerIterate (e : ℕ → E) {f : E → ℝ≥0∞}
    (hf : AEMeasurable f volume) : ∀ n, AEMeasurable (brockSteinerIterate e f n) volume
  | 0 => hf | _ + 1 => (measurable_brockSteinerFlow _ _ _).aemeasurable
private lemma ae_bIt (e : ℕ → E) {f : E → ℝ≥0∞} (hf : AEM f volume) (n : ℕ) : AEM
  (brockSteinerIterate e f n) volume := aemeasurable_brockSteinerIterate e hf n
/-- `brockSteinerIterate e f n` is Borel measurable whenever `f` is Borel measurable. -/
@[fun_prop] public theorem measurable_brockSteinerIterate (e : ℕ → E) {f : E → ℝ≥0∞} (hf :
    Measurable f) :
    ∀ n, Measurable (brockSteinerIterate e f n)
  | 0 => hf | _ + 1 => measurable_brockSteinerFlow _ _ _
/-- `brockSteinerIterate` preserves almost-everywhere equality. -/
public theorem brockSteinerIterate_congr_ae {e : ℕ → E} (he : ∀ k, ‖e k‖ = 1) {f g : E → ℝ≥0∞}
    (hf : AEMeasurable f volume) (hfin : ∀ c > 0, volume {y | c < f y} ≠ ∞)
    (h : f =ᵐ[volume] g) (n : ℕ) : brockSteinerIterate e f n =ᵐ[volume] brockSteinerIterate e g n :=
  let hfn k : FinLvl (brockSteinerIterate e f k) volume :=
    Nat.rec hfin (fun k ih ↦ finLvl_bF (he k) ⊤ (ae_bIt e hf k) ih) k
  Nat.rec h (fun n ih ↦ brockSteinerFlow_congr_ae (he n) ⊤ (ae_bIt e hf n) (hfn n) ih) n
/-- **Equimeasurability** of `brockSteinerIterate e f n` with `f`. -/
public theorem equimeasurable_brockSteinerIterate {e : ℕ → E} (he : ∀ k, ‖e k‖ = 1) {f : E → ℝ≥0∞}
  (hf : AEMeasurable f volume) (hfin : ∀ c > 0, volume {y | c < f y} ≠ ∞) (n : ℕ) : Equimeasurable
  (brockSteinerIterate e f n) volume f volume := Nat.rec (.refl f volume) (fun n ih ↦
  (equimeasurable_brockSteinerFlow (he n) ⊤ (ae_bIt e hf n) fun c hc ↦ ih.measure_setOf_lt_eq c ▸
  hfin c hc).trans ih) n
private lemma finLvl_bIt {e : ℕ → E} (he : ∀ k, ‖e k‖ = 1) {f : E → ℝ≥0∞} (hf : AEM f volume) (hfin
  : FinLvl f volume) (n : ℕ) : FinLvl (brockSteinerIterate e f n) volume := fun c hc ↦
  (equimeasurable_brockSteinerIterate he hf hfin n).measure_setOf_lt_eq c ▸ hfin c hc
@[simp] public theorem eLpNorm_brockSteinerIterate {e : ℕ → E} (he : ∀ k, ‖e k‖ = 1) {f : E → ℝ≥0∞}
  (hf : AEMeasurable f volume) (hfin : ∀ c > 0, volume {y | c < f y} ≠ ∞) (n : ℕ) (p : ℝ≥0∞) :
  eLpNorm (brockSteinerIterate e f n) p volume = eLpNorm f p volume :=
  (equimeasurable_brockSteinerIterate he hf hfin n).eLpNorm_eq (ae_bIt e hf n) hf p
/-- **`Lᵖ`-nonexpansivity** of `brockSteinerIterate` in extended distance (`1 ≤ p < ∞`). -/
public theorem eLpNorm_edist_brockSteinerIterate_le {e : ℕ → E} (he : ∀ k, ‖e k‖ = 1) {f g : E →
  ℝ≥0∞} (hf : AEMeasurable f volume) (hfin : ∀ c > 0, volume {y | c < f y} ≠ ∞) (hg : AEMeasurable g
  volume) (hgfin : ∀ c > 0, volume {y | c < g y} ≠ ∞) (n : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠
  ∞) : eLpNorm (fun x ↦ edist (brockSteinerIterate e f n x) (brockSteinerIterate e g n x)) p volume
  ≤ eLpNorm (fun x ↦ edist (f x) (g x)) p volume := Nat.rec le_rfl (fun n ih ↦
  (eLpNorm_edist_brockSteinerFlow_le (he n) ⊤ (ae_bIt e hf n) (finLvl_bIt he hf hfin n) (ae_bIt e hg
  n) (finLvl_bIt he hg hgfin n) hp hptop).trans ih) n
/-- **`Lᵖ`-nonexpansivity** of `brockSteinerIterate` for real-valued differences (`1 ≤ p < ∞`). -/
public theorem eLpNorm_toReal_sub_brockSteinerIterate_le {e : ℕ → E} (he : ∀ k, ‖e k‖ = 1) {f g : E
  → ℝ≥0∞} (hf : AEMeasurable f volume) (hfin : ∀ c > 0, volume {y | c < f y} ≠ ∞) (hf_top : ∀ᵐ x
  ∂volume, f x ≠ ∞) (hg : AEMeasurable g volume) (hgfin : ∀ c > 0, volume {y | c < g y} ≠ ∞) (hg_top
  : ∀ᵐ x ∂volume, g x ≠ ∞) (n : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) : eLpNorm (fun x ↦
  (brockSteinerIterate e f n x).toReal - (brockSteinerIterate e g n x).toReal) p volume ≤ eLpNorm
  (fun x ↦ (f x).toReal - (g x).toReal) p volume := eLp_tR_ed (ae_bIt e hf n) (ae_bIt e hg n) hf
  hf_top hg hg_top (eLpNorm_edist_brockSteinerIterate_le he hf hfin hg hgfin n hp hptop)
private lemma eLp_edist_cgr {u₁ v₁ u₂ v₂ : E → ℝ≥0∞} (hu₁ : AEM u₁ volume) (hv₁ : AEM v₁ volume)
    (hu₂ : AEM u₂ volume) (hv₂ : AEM v₂ volume) (h : ∀ᵐ x ∂volume, edist (u₁ x) (v₁ x) = edist (u₂
    x) (v₂ x)) (p : ℝ≥0∞) : eLpD u₁ v₁ p volume = eLpD u₂ v₂ p volume :=
  eLpNorm_congr_eNorm_ae (asm_edist hu₁ hv₁) (asm_edist hu₂ hv₂) (h.mono fun _ hx ↦ by rw [hx])
private lemma eLp_it_SR {e : ℕ → E} (he : ∀ k, ‖e k‖ = 1) {f : E → ℝ≥0∞} (hf : AEM f volume) (hfin :
    FinLvl f volume) (n : ℕ) (t : ℝ≥0∞) {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) : eLpD
    (brockSteinerFlow (e n) t (brockSteinerIterate e f n)) (srVol f) p volume ≤ eLpD
    (brockSteinerIterate e f n) (srVol f) p volume := by
  have hf_fin : FinLvl (srVol f) volume := fun c hc ↦
    (addHaar_setOf_lt_schwarzRearrangement volume f c).symm ▸ hfin c hc
  rw [eLp_edist_cgr (ae_bF (e n) t (brockSteinerIterate e f n)) (ae_SRe f) (ae_bF (e n) t
    (brockSteinerIterate e f n))
    (ae_bF (e n) t (srVol f)) ((brockSteinerFlow_schwarzRearrangement_ae (he n) t hfin).mono
      fun _ hx ↦ by rw [hx]) p]
  exact eLpNorm_edist_brockSteinerFlow_le (he n) t (ae_bIt e hf n) (finLvl_bIt he hf hfin n)
    (ae_SRe f) hf_fin hp hptop
/-- **Monotone decrease of `Lᵖ`-distance to `f*`** along `brockSteinerIterate`. -/
public theorem antitone_eLpNorm_edist_brockSteinerIterate_schwarzRearrangement {e : ℕ → E} (he : ∀
  k, ‖e k‖ = 1) {f : E → ℝ≥0∞} (hf : AEMeasurable f volume) (hfin : ∀ c > 0, volume {y | c < f y} ≠
  ∞) {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) : Antitone fun n ↦ eLpNorm (fun x ↦ edist
  (brockSteinerIterate e f n x) (schwarzRearrangement volume f x)) p volume :=
  antitone_nat_of_succ_le fun n ↦ eLp_it_SR he hf hfin n ⊤ hp hptop
/-- **Monotonicity of Gaussian heat-kernel pairing** along `brockSteinerIterate`. -/
public theorem lintegral_gaussianHeatKernel_brockSteinerIterate_mono {s : ℝ} (hs : 0 < s) {e : ℕ →
    E} (he : ∀ k, ‖e k‖ = 1) {f : E → ℝ≥0∞} (hf : AEMeasurable f volume) (hfin : ∀ c > 0, volume {y
    | c < f y} ≠ ∞) {m n : ℕ} (hmn : m ≤ n) : ∫⁻ x : E, ∫⁻ y : E, ofReal (gaussianHeatKernel s (x -
    y)) * brockSteinerIterate e f m x * brockSteinerIterate e f m y ≤ ∫⁻ x : E, ∫⁻ y : E, ofReal
    (gaussianHeatKernel s (x - y)) * brockSteinerIterate e f n x * brockSteinerIterate e f n y := by
  induction hmn with
  | refl => rfl
  | @step k _ ih => exact ih.trans (lintegral_gaussianHeatKernel_brockSteinerFlow_ge hs (he k) ⊤
      (ae_bIt e hf k) (finLvl_bIt he hf hfin k))
private lemma sr_eq_eqm {f g : E → ℝ≥0∞} (h : Equimeasurable g volume f volume) : srVol g = srVol f
    :=
  funext fun _ ↦ by simp_rw [schwarzRearrangement_def, h.measure_setOf_lt_eq]
private lemma bIt_cgr_seq {e₁ e₂ : ℕ → E} (f : E → ℝ≥0∞) :
    ∀ {n : ℕ}, (∀ k < n, e₁ k = e₂ k) → brockSteinerIterate e₁ f n = brockSteinerIterate e₂ f n
  | 0, _ => rfl
  | n + 1, h => by rw [brockSteinerIterate_succ, brockSteinerIterate_succ, h n n.lt_succ_self,
      bIt_cgr_seq f fun k hk ↦ h k (hk.trans n.lt_succ_self)]
private def spliceDir (e₁ : ℕ → E) (N : ℕ) (e₂ : ℕ → E) (k : ℕ) : E := if k < N then e₁ k else e₂ (k
  - N)
private lemma bIt_add_splice (e₁ : ℕ → E) (N : ℕ) (e₂ : ℕ → E) (f : E → ℝ≥0∞) :
    ∀ m : ℕ, brockSteinerIterate (spliceDir e₁ N e₂) f (N + m) = brockSteinerIterate e₂
      (brockSteinerIterate e₁ f N) m
  | 0 => bIt_cgr_seq f fun _ hk ↦ by rw [Nat.add_zero] at hk; simp [spliceDir, hk]
  | m + 1 => by simp [← add_assoc, bIt_add_splice e₁ N e₂ f m, spliceDir]
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] in
private lemma lt_sum {m : ℕ} {B : Fin m → Set E} (hB : Antitone B) (d : Fin m → ℝ≥0∞) (s : ℝ≥0∞) (T
    : Finset (Fin m)) (hT : ∀ i, i ∈ T ↔ s < ∑ j ∈ Finset.Iic i, d j) : (∀ h : T.Nonempty, {x | s <
    ∑ i : Fin m, (B i).indicator (fun _ ↦ d i) x} = B (T.min' h)) ∧ (¬ T.Nonempty → {x | s < ∑ i :
    Fin m, (B i).indicator (fun _ ↦ d i) x} = ∅) := by
  classical
  have hs x : ∑ i, (B i).indicator (fun _ ↦ d i) x = ∑ j ∈ Finset.univ.filter (x ∈ B ·), d j := by
    simp_rw [indicator_apply, ← Finset.sum_filter (p := fun j ↦ x ∈ B j)]
  have hex {x : E} (hx : s < ∑ i, (B i).indicator (fun _ ↦ d i) x) : ∃ i ∈ T, x ∈ B i := by
    let I := Finset.univ.filter fun j : Fin m ↦ x ∈ B j
    have hIne : I.Nonempty := by_contra fun h ↦ by
      rw [Finset.not_nonempty_iff_eq_empty] at h; rw [hs] at hx; simp [I, h] at hx
    have hIe : I = Finset.Iic (I.max' hIne) := Finset.ext fun j ↦ by
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
      exact ⟨fun hj ↦ Finset.le_max' I j (by simpa [I] using hj),
        fun hji ↦ hB hji (Finset.mem_filter.1 (I.max'_mem hIne)).2⟩
    exact ⟨I.max' hIne, (hT _).2 (by rwa [← hIe, ← hs]), (Finset.mem_filter.1 (I.max'_mem hIne)).2⟩
  refine ⟨fun h ↦ ext fun x ↦ ⟨fun hx ↦ let ⟨i, hi, hxi⟩ := hex hx; hB (T.min'_le i hi) hxi,
    fun hx ↦ ((hT _).1 (T.min'_mem h)).trans_le (hs x ▸ Finset.sum_le_sum_of_subset fun j hj ↦
      Finset.mem_filter.2 ⟨Finset.mem_univ j, hB (Finset.mem_Iic.1 hj) hx⟩)⟩,
    fun hne ↦ eq_empty_iff_forall_notMem.2 fun _ hx ↦ let ⟨i, hi, _⟩ := hex hx; hne ⟨i, hi⟩⟩
private lemma aem_ind_sum {m : ℕ} {B : Fin m → Set E} (hB : ∀ i, NMS (B i) volume) (d : Fin m →
  ℝ≥0∞) : AEM (fun x ↦ ∑ i : Fin m, (B i).indicator (fun _ ↦ d i) x) volume :=
  Finset.aemeasurable_fun_sum _ fun i _ ↦ aemeasurable_const.indicator₀ (hB i)
private lemma finLvl_ind_sum {m : ℕ} {C : Fin m → Set E} (hC : Antitone C)
    (hCf : ∀ i, volume (C i) ≠ ∞) (d : Fin m → ℝ≥0∞) :
    FinLvl (fun y ↦ ∑ i : Fin m, (C i).indicator (fun _ ↦ d i) y) volume := fun c _ ↦ by
  classical
  let T := Finset.univ.filter fun i : Fin m ↦ c < ∑ j ∈ Finset.Iic i, d j
  by_cases hT : T.Nonempty <;> [exact (lt_sum hC d c T fun _ ↦ by simp [T]).1 hT ▸
    hCf (T.min' hT); simp [(lt_sum hC d c T fun _ ↦ by simp [T]).2 hT]]
private lemma bIt_sum_anti {e : ℕ → E} (he : ∀ k, ‖e k‖ = 1) {m : ℕ} {A : Fin m → Set E} (hA :
    Antitone A) (hAm : ∀ i, NMS (A i) volume) (hAfin : ∀ i, volume (A i) ≠ ∞) (d : Fin m → ℝ≥0∞) (N
    : ℕ) : brockSteinerIterate e (fun x ↦ ∑ i : Fin m, (A i).indicator (fun _ ↦ d i) x) N =ᵐ[volume]
    fun x ↦ ∑ i : Fin m, (iterateSteinerSymmetrization e he (A i) N).indicator (fun _ ↦ d i) x := by
  classical
  induction N with | zero => simp | succ N ih =>
    let B i := iterateSteinerSymmetrization e he (A i) N
    have hBm i := nullMeasurableSet_iterateSteinerSymmetrization e he (hAm i) N
    have hB : Antitone B := fun _ _ hij ↦ iterateSteinerSymmetrization_mono e he N (hA hij)
    have hBf i := (volume_iterateSteinerSymmetrization e he (hAm i) N).symm ▸ hAfin i
    have hS : Antitone fun i ↦ steinerSymmetrization (e N) (he N) (B i) :=
      fun _ _ hij ↦ steinerSymmetrization_mono (e N) (he N) (hB hij)
    simp_rw [iterateSteinerSymmetrization_succ]
    refine (brockSteinerFlow_congr_ae (he N) ⊤ (ae_bIt e (aem_ind_sum hAm d) N)
      (finLvl_bIt he (aem_ind_sum hAm d) (finLvl_ind_sum hA hAfin d) N) ih).trans
      (aeEqRat fun q hq ↦ ?_)
    have hqp := ofReal_pos.2 (Rat.cast_pos.2 hq)
    refine (lt_bF_ae (he N) ⊤ (aem_ind_sum hBm d) (finLvl_ind_sum hB hBf d) hqp).trans
      ((brockSet_top (he N) (nmSet_lt (aem_ind_sum hBm d) _) (finLvl_ind_sum hB hBf d _ hqp)).trans
        ?_)
    let T := Finset.univ.filter fun i : Fin m ↦ ofReal (q : ℝ) < ∑ j ∈ Finset.Iic i, d j
    have hTi i : i ∈ T ↔ ofReal (q : ℝ) < ∑ j ∈ Finset.Iic i, d j := by simp [T]
    by_cases hT : T.Nonempty <;> [rw [(lt_sum hB d _ T hTi).1 hT, (lt_sum hS d _ T hTi).1 hT];
      rw [(lt_sum hB d _ T hTi).2 hT, (lt_sum hS d _ T hTi).2 hT, steinerSymmetrization_empty]]
private lemma SRe_sum_anti {m : ℕ} {A : Fin m → Set E} (hA : Antitone A) (d : Fin m → ℝ≥0∞) {r : Fin
    m → ℝ} (hr : ∀ i, volume (ball (0 : E) (r i)) = volume (A i)) : srVol (fun x ↦ ∑ i : Fin m, (A
    i).indicator (fun _ ↦ d i) x) = fun x ↦ ∑ i : Fin m, (ball (0 : E) (r i)).indicator (fun _ ↦ d
    i) x := by
  classical
  have hb i : ball (0 : E) (r i) = symmetrizedBall volume (A i) :=
    (symmetrizedBall_eq_ball_of_measure_ball_eq volume (hr i)).symm
  have hS : Antitone fun i ↦ ball (0 : E) (r i) :=
    fun _ _ hij ↦ by simp_rw [hb]; exact symmetrizedBall_mono volume (hA hij)
  ext x; refine eq_of_forall_lt_iff fun s ↦ ?_; rw [lt_schwarzRearrangement_iff,
    ← mem_symmetrizedBall_iff]
  change x ∈ symmetrizedBall volume {y | s < ∑ i : Fin m, (A i).indicator (fun _ ↦ d i) y} ↔
    x ∈ {y | s < ∑ i : Fin m, (ball (0 : E) (r i)).indicator (fun _ ↦ d i) y}
  let T := Finset.univ.filter fun i : Fin m ↦ s < ∑ j ∈ Finset.Iic i, d j
  have hTi i : i ∈ T ↔ s < ∑ j ∈ Finset.Iic i, d j := by simp [T]
  by_cases hT : T.Nonempty <;> [rw [(lt_sum hA d s T hTi).1 hT, (lt_sum hS d s T hTi).1 hT,
    hb (T.min' hT)]; (rw [(lt_sum hA d s T hTi).2 hT, (lt_sum hS d s T hTi).2 hT]; simp)]
private lemma ed_sum_le {ι : Type*} (s : Finset ι) (u v : ι → ℝ≥0∞) : edist (∑ i ∈ s, u i) (∑ i ∈ s,
    v i) ≤ ∑ i ∈ s, edist (u i) (v i) := by
  classical
  have hsub (x₁ x₂ y₁ y₂ : ℝ≥0∞) : (x₁ + x₂) - (y₁ + y₂) ≤ (x₁ - y₁) + (x₂ - y₂) :=
    tsub_le_iff_right.2 ((add_le_add (le_tsub_add (a := y₁))
      (le_tsub_add (a := y₂))).trans_eq (add_add_add_comm ..))
  have hed (x₁ x₂ y₁ y₂ : ℝ≥0∞) : edist (x₁ + x₂) (y₁ + y₂) ≤ edist x₁ y₁ + edist x₂ y₂ := by
    simp_rw [edist_eq_max]; exact max_le ((hsub ..).trans (add_le_add (le_max_left ..)
      (le_max_left ..))) ((hsub ..).trans (add_le_add (le_max_right ..) (le_max_right ..)))
  induction s using Finset.induction_on with | empty => simp | @insert a _ ha ih =>
    simp_rw [Finset.sum_insert ha]; exact (hed ..).trans (add_le_add le_rfl ih)
private lemma eLp_ind_const {S : Set E} (hS : NMS S volume) (c : ℝ≥0∞) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt
    : p ≠ ∞) : eLpNorm (S.indicator (fun _ ↦ c)) p volume = c * volume S ^ (1 / p.toReal) := by
  have hpr : 0 < p.toReal := toReal_pos (zero_lt_one.trans_le hp).ne' hpt
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le hp).ne' hpt
    (aemeasurable_const.indicator₀
    hS).aestronglyMeasurable, show (∫⁻ x, ‖S.indicator (fun _ ↦ c) x‖ₑ ^ p.toReal) = c ^ p.toReal
      * volume S from by rw [show (fun x ↦ ‖S.indicator (fun _ ↦ c) x‖ₑ ^ p.toReal) = S.indicator
        (fun _ ↦ c ^ p.toReal) from funext fun x ↦ by by_cases hx : x ∈ S <;> simp [hx,
        zero_rpow_of_pos hpr], lintegral_indicator₀ hS, setLIntegral_const],
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div, ENNReal.rpow_rpow_inv hpr.ne']
private lemma ex_blk [Nontrivial E] (g : SimpleFunc E ℝ≥0∞) (hgfin : FinLvl g volume) (hg_top : ∀ y,
    g y < ∞) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ (e : ℕ → E) (_ : ∀ k,
    ‖e k‖ = 1) (N : ℕ), 1 ≤ N ∧ eLpD (brockSteinerIterate e g N) (srVol g) p volume < ε := by
  classical
  let S := g.range.erase 0; let m := S.card; let iso := S.orderIsoOfFin rfl
  let val (i : Fin m) : ℝ≥0∞ := (iso i).1; have hvm : StrictMono val := fun _ _ h ↦ iso.strictMono h
  have hvp i : 0 < val i := ((Finset.mem_erase.1 (iso i).2).1).bot_lt
  have hvt i : val i < ∞ := let ⟨x, hx⟩ := g.mem_range.1 (Finset.mem_erase.1 (iso i).2).2
    by dsimp only [val]; rw [← hx]; exact hg_top x
  let A (i : Fin m) : Set E := {y | val i ≤ g y}
  have hAa : Antitone A := fun _ _ h _ hy ↦ (hvm.monotone h).trans hy
  have hAm i : NMS (A i) volume := (g.measurable measurableSet_Ici).nullMeasurableSet
  have hAf i : volume (A i) ≠ ∞ := ne_top_of_le_ne_top (hgfin _ (half_pos (hvp i).ne'))
    (measure_mono fun _ hy ↦ (half_lt_self (hvp i).ne' (hvt i).ne).trans_le hy)
  let d (i : Fin m) : ℝ≥0∞ := if i.1 = 0 then val i else val i - val ⟨i.1 - 1, by omega⟩
  have hsum (k : ℕ) (hk : k < m) : ∑ j ∈ Finset.Iic (⟨k, hk⟩ : Fin m), d j = val ⟨k, hk⟩ := by
    induction k with
    | zero => rw [show Finset.Iic (⟨0, hk⟩ : Fin m) = {⟨0, hk⟩} from
        Finset.ext fun x ↦ by simp [Fin.le_def, Fin.ext_iff], Finset.sum_singleton]; simp [d]
    | succ k ih =>
      rw [show Finset.Iic (⟨k + 1, hk⟩ : Fin m) = insert ⟨k + 1, hk⟩ (Finset.Iic ⟨k, by omega⟩)
        from by ext; simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_def]; omega,
        Finset.sum_insert (by simp [Fin.le_def]), ih (Nat.lt_of_succ_lt hk)]
      simpa [d] using tsub_add_cancel_of_le (hvm.monotone (by simp [Fin.le_def]))
  have hg_eq : (g : E → ℝ≥0∞) = fun x ↦ ∑ i : Fin m, (A i).indicator (fun _ ↦ d i) x :=
    funext fun x ↦ by
      by_cases hgx : g x = 0
      · rw [hgx]; exact (Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem
          (by dsimp [A]; rw [hgx]; exact (hvp i).not_ge) _).symm
      · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, val i₀ = g x :=
          ⟨iso.symm ⟨g x, Finset.mem_erase.2 ⟨hgx, mem_range_self g x⟩⟩, by simp [val]⟩
        rw [show (∑ i : Fin m, (A i).indicator (fun _ ↦ d i) x) = ∑ i ∈ Finset.Iic i₀, d i from by
          simp_rw [indicator_apply, ← Finset.sum_filter]; exact Finset.sum_congr (Finset.ext fun i ↦
            by simp [A, ← hi₀, hvm.le_iff_le]) fun _ _ ↦ rfl, hsum i₀.1 i₀.2, hi₀]
  obtain ⟨r, hr, e, he, hlim⟩ := exists_tendsto_volume_iterateSteinerSymmetrization_fin hAm hAf
  have hpr : 0 < p.toReal := toReal_pos (zero_lt_one.trans_le hp).ne' hpt
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((sum0_lim Finset.univ fun i _ ↦ by
    have hd : d i ≠ ∞ := by dsimp [d]; split_ifs <;> [exact (hvt _).ne; exact sub_ne_top (hvt _).ne]
    simpa using ENNReal.Tendsto.const_mul (tendsto_rpow0 (one_div_pos.2 hpr) (hlim i))
      (Or.inr hd)).eventually (Iio_mem_nhds hε))
  simp_rw [← one_div] at hM; let N := max M 1; refine ⟨e, he, N, le_max_right M 1, ?_⟩
  have hBm i := nullMeasurableSet_iterateSteinerSymmetrization e he (hAm i) N
  have hCm (i : Fin m) : NMS (ball (0 : E) (r i)) volume := measurableSet_ball.nullMeasurableSet
  rw [eLp_edist_cgr (ae_bIt e g.measurable.aemeasurable N) (ae_SRe g) (aem_ind_sum hBm d)
    (aem_ind_sum hCm d) (((hg_eq ▸ bIt_sum_anti he hAa hAm hAf d N)).mono fun _ hx ↦ by
      rw [hx, hg_eq, SRe_sum_anti hAa d hr]) p]
  refine ((eLpNorm_mono_eNorm (asm_edist (aem_ind_sum hBm d) (aem_ind_sum hCm d)) fun x ↦
    (ed_sum_le Finset.univ _ _).trans <| by
      simp only [eNorm_eq_self, Finset.sum_apply]; refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases h1 : x ∈ iterateSteinerSymmetrization e he (A i) N <;>
        by_cases h2 : x ∈ ball (0 : E) (r i) <;> simp [h1, h2, mem_symmDiff, edist_comm]).trans
    ((eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun i _ ↦ (eLp_ind_const ((hBm i).symmDiff
      (hCm i)) (d i) hp hpt).le))).trans_lt (hM N (le_max_left M 1))
private lemma ex_fSB [Nontrivial E] {f : E → ℝ≥0∞} (hf : AEM f volume) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt
    : p ≠ ∞) (hfp : eLpNorm f p volume < ∞) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ (e : ℕ → E) (_ : ∀ k, ‖e k‖
    = 1) (N : ℕ), 1 ≤ N ∧ eLpD (brockSteinerIterate e f N) (srVol f) p volume < ε := by
  obtain ⟨hfin, _⟩ := fLvl_eLp hf hp hpt hfp; set F := hf.mk f
  have hFm : Measurable F := hf.measurable_mk; have hFf := finLvl_mk hf hfin
  have hε3 : 0 < ε / 3 := div_pos hε.ne' ofNat_ne_top
  obtain ⟨n, hgf, hn⟩ := ex_eap hf hp hpt hfp hε3; let gn := eapprox F n
  obtain ⟨e, he, N, hN1, hN⟩ := ex_blk gn hgf (fun y ↦ eapprox_lt_top F n y) hp hpt hε3
  have h1 : eLpD (brockSteinerIterate e f N) (brockSteinerIterate e gn N) p volume < ε / 3 := by
    rw [eLp_edist_cgr (ae_bIt e hf N) (ae_bIt e gn.measurable.aemeasurable N) (ae_bIt e
      hFm.aemeasurable
      N) (ae_bIt e gn.measurable.aemeasurable N) ((brockSteinerIterate_congr_ae he hf hfin
      hf.ae_eq_mk N).mono fun _ hx ↦ by rw [hx]) p]
    exact (eLpNorm_edist_brockSteinerIterate_le he hFm.aemeasurable hFf gn.measurable.aemeasurable
      hgf N hp hpt).trans_lt hn
  have h2 : eLpD (srVol gn) (srVol f) p volume < ε / 3 := by
    dsimp only [srVol]; rw [schwarzRearrangement_congr_ae volume hf.ae_eq_mk]
    exact (eLpNorm_edist_schwarzRearrangement_le volume gn.measurable.aemeasurable hFm.aemeasurable
      hp).trans_lt ((eLpNorm_congr_eNorm_ae (asm_edist gn.measurable.aemeasurable hFm.aemeasurable)
      (asm_edist hFm.aemeasurable gn.measurable.aemeasurable) (.of_forall fun _ ↦ by
        simp [edist_comm])).trans_lt hn)
  exact ⟨e, he, N, hN1, ((eLp_tri (brockSteinerIterate e gn N) (ae_bIt e hf N) (ae_SRe f) hp).trans
    (add_le_add le_rfl (eLp_tri (srVol gn) (ae_bIt e gn.measurable.aemeasurable N) (ae_SRe f)
    hp))).trans_lt ((ENNReal.add_lt_add h1 (ENNReal.add_lt_add hN h2)).trans_eq (by rw [← add_assoc,
    ENNReal.add_thirds ε]))⟩

/-- **Existence of an `Lᵖ`-convergent Steiner sequence** (extended distance, `1 ≤ p < ∞`). -/
public theorem exists_steiner_seq_tendsto_edist_schwarzRearrangement [Nontrivial E] {f : E → ℝ≥0∞}
    (hf : AEMeasurable f volume) {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) (hfp : eLpNorm f p volume <
    ∞) : ∃ (e : ℕ → E) (_ : ∀ k, ‖e k‖ = 1), Tendsto (fun n ↦ eLpNorm (fun x ↦ edist
    (brockSteinerIterate e f n x) (schwarzRearrangement volume f x)) p volume) atTop (𝓝 0) := by
  classical
  obtain ⟨hfin, _⟩ := fLvl_eLp hf hp hptop hfp
  let State (k : ℕ) := { q : (ℕ → E) × ℕ // (∀ j, ‖q.1 j‖ = 1) ∧ k + 1 ≤ q.2 ∧
    eLpD (brockSteinerIterate q.1 f q.2) (srVol f) p volume < (k + 1 : ℝ≥0∞)⁻¹ }
  have hstep k (s : State k) : ∃ s' : State (k + 1),
      (∀ j < s.1.2, s'.1.1 j = s.1.1 j) ∧ s.1.2 + 1 ≤ s'.1.2 := by
    obtain ⟨e', he', M, hM, hbd'⟩ := ex_fSB (ae_bIt s.1.1 hf s.1.2) hp hptop
      (by rwa [eLpNorm_brockSteinerIterate s.2.1 hf hfin s.1.2 p]) (inv_pos.2 (natCast_ne_top (k + 1
        + 1)))
    refine ⟨⟨(spliceDir s.1.1 s.1.2 e', s.1.2 + M), fun j ↦ by dsimp [spliceDir]; split_ifs <;>
      simp [s.2.1, he'], by have := s.2.2.1; omega, ?_⟩, fun j hj ↦ by simp [spliceDir, hj],
      Nat.add_le_add_left hM s.1.2⟩
    rw [bIt_add_splice]
    simp_rw [← sr_eq_eqm (equimeasurable_brockSteinerIterate s.2.1 hf hfin s.1.2)]; simpa using hbd'
  have hex0 := ex_fSB hf hp hptop hfp zero_lt_one
  let S : (k : ℕ) → State k := Nat.rec ⟨(hex0.choose, hex0.choose_spec.choose_spec.choose),
    hex0.choose_spec.choose, hex0.choose_spec.choose_spec.choose_spec.1,
    by simpa using hex0.choose_spec.choose_spec.choose_spec.2⟩ fun k s ↦ (hstep k s).choose
  have hSm {a b : ℕ} (hab : a ≤ b) : (S a).1.2 ≤ (S b).1.2 := by induction hab with
    | refl => rfl | @step r _ ih => exact ih.trans (Nat.le_of_succ_le (hstep r (S r)).choose_spec.2)
  have hSeq (j k m : ℕ) (hjk : j < (S k).1.2) (hkm : k ≤ m) : (S m).1.1 j = (S k).1.1 j := by
    induction hkm with | refl => rfl | @step m hm ih =>
      rw [(hstep m (S m)).choose_spec.1 j (hjk.trans_le (hSm hm)), ih]
  refine ⟨fun j ↦ (S j).1.1 j, fun j ↦ (S j).2.1 j, tendsto_atTop_zero.2 fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_inv_nat_lt hε.ne'; refine ⟨(S k).1.2, fun n hn ↦ ?_⟩
  have h1 := antitone_eLpNorm_edist_brockSteinerIterate_schwarzRearrangement
    (fun j ↦ (S j).2.1 j) hf hfin hp hptop hn; dsimp only at h1
  rw [show brockSteinerIterate (fun j ↦ (S j).1.1 j) f (S k).1.2 = brockSteinerIterate (S k).1.1 f
    (S k).1.2 from bIt_cgr_seq f
    fun j hj ↦ by rcases le_total k j with h | h <;> [exact hSeq j k j hj h;
      exact (hSeq j j k (by have := (S j).2.2.1; omega) h).symm]] at h1
  exact (h1.trans_lt ((S k).2.2.2.trans_le ((ENNReal.inv_le_inv.2 le_self_add).trans hk.le))).le
/-- **Existence of an `Lᵖ`-convergent Steiner direction sequence** (`1 ≤ p < ∞`). -/
public theorem exists_steiner_seq_tendsto_schwarzRearrangement [Nontrivial E] {f : E → ℝ≥0∞} (hf :
  AEMeasurable f volume) {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) (hfp : eLpNorm f p volume < ∞) : ∃
  (e : ℕ → E) (_ : ∀ k, ‖e k‖ = 1), Tendsto (fun n ↦ eLpNorm (fun x ↦ (brockSteinerIterate e f n
  x).toReal - (schwarzRearrangement volume f x).toReal) p volume) atTop (𝓝 0) :=
  let ⟨e, he, hlim⟩ := exists_steiner_seq_tendsto_edist_schwarzRearrangement hf hp hptop hfp
  ⟨e, he, lim0_le hlim (.of_forall fun n ↦ eLp_tR (ae_bIt e hf n) (ae_SRe f) p)⟩
/-- Time-reparametrization `φ_n(τ) = exp((τ - n)/(n + 1 - τ)) - 1` from `[n, n+1]` to `[0, ∞]`. -/
public def chainParam (n : ℕ) (τ : ℝ) : ℝ≥0∞ := if τ ≤ n then 0 else if (n + 1 : ℝ) ≤ τ then ∞ else
  ofReal (exp ((τ - n) / (n + 1 - τ)) - 1)
@[simp] public theorem chainParam_of_le (n : ℕ) {τ : ℝ} (hτ : τ ≤ n) : chainParam n τ = 0 := by
  simp [chainParam, hτ]
@[simp] public theorem chainParam_of_ge (n : ℕ) {τ : ℝ} (hτ : (n + 1 : ℝ) ≤ τ) : chainParam n τ = ⊤
    := by
  simp [chainParam, hτ, show ¬τ ≤ n by linarith]
/-- Monotonicity of `chainParam n` on `ℝ`. -/
public theorem monotone_chainParam (n : ℕ) : Monotone (chainParam n) := fun a b hab ↦ by
  simp only [chainParam]; split_ifs <;> try first | exact zero_le | exact le_top | linarith
  refine ofReal_le_ofReal (sub_le_sub_right (exp_le_exp.2 ?_) 1)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
/-- Continuity of `chainParam n : ℝ → ℝ≥0∞` on all of `ℝ`. -/
@[fun_prop] public theorem continuous_chainParam (n : ℕ) : Continuous (chainParam n) := by
  let g (τ : ℝ) : ℝ≥0∞ := ofReal (exp ((τ - n) / (n + 1 - τ)) - 1)
  have hg (τ : ℝ) (hτ : τ < n + 1) : ContinuousAt g τ := continuous_ofReal.continuousAt.comp
    ((Real.continuous_exp.continuousAt.comp ((continuousAt_id.sub continuousAt_const).div
      (continuousAt_const.sub continuousAt_id) (by dsimp; linarith))).sub continuousAt_const)
  rw [continuous_iff_continuousAt]; intro τ; rcases lt_trichotomy τ n with hτ | rfl | hτ
  · exact continuousAt_const.congr
      ((eventually_lt_nhds hτ).mono fun _ h ↦ (chainParam_of_le n h.le).symm)
  · rw [ContinuousAt, chainParam_of_le n le_rfl, ← nhdsLE_sup_nhdsGE, tendsto_sup]
    refine ⟨tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hx ↦
      (chainParam_of_le n (mem_Iic.1 hx)).symm), (((by simp [g] : g n = 0) ▸
      (hg n (by linarith)).tendsto).mono_left nhdsWithin_le_nhds).congr'
      (mem_of_superset (Ico_mem_nhdsGE (by linarith : (n : ℝ) < n + 1)) fun x hx ↦ by
        by_cases hxn : x ≤ n <;> simp [chainParam, hxn, hx.2.not_ge, g,
          show x ≤ n → x = n from fun h ↦ le_antisymm h hx.1])⟩
  · rcases lt_trichotomy τ (n + 1) with hτ1 | rfl | hτ1
    · exact (hg τ hτ1).congr <| mem_of_superset (Ioo_mem_nhds hτ hτ1) fun _ h ↦ by
        simp [chainParam, h.1.not_ge, h.2.not_ge, g]
    · rw [ContinuousAt, chainParam_of_ge n le_rfl, ← nhdsLT_sup_nhdsGE, tendsto_sup]
      have hnum : Tendsto (fun τ : ℝ ↦ τ - n) (𝓝[<] (n + 1 : ℝ)) (𝓝 1) := by
        convert ((continuous_sub_right (n : ℝ)).tendsto (n + 1)).mono_left nhdsWithin_le_nhds; ring
      have hden1 : Tendsto (fun τ : ℝ ↦ (n + 1 : ℝ) - τ) (𝓝[<] (n + 1 : ℝ)) (𝓝 0) := by
        convert ((continuous_sub_left ((n : ℝ) + 1)).tendsto (n + 1)).mono_left nhdsWithin_le_nhds
        ring
      have hden := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hden1,
        eventually_nhdsWithin_of_forall fun _ h ↦ sub_pos.2 (mem_Iio.1 h)⟩)
      refine ⟨(tendsto_ofReal_atTop.comp ((Real.tendsto_exp_atTop.comp (by
        simpa only [div_eq_mul_inv] using hnum.pos_mul_atTop zero_lt_one hden)).atTop_add
        (tendsto_const_nhds (x := (-1 : ℝ))))).congr' (mem_of_superset (Ioo_mem_nhdsLT
        (by linarith : (n : ℝ) < n + 1)) fun _ h ↦ by
          simp [chainParam, h.1.not_ge, h.2.not_ge, sub_eq_add_neg, div_eq_mul_inv]),
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hx ↦
          (chainParam_of_ge n (mem_Ici.1 hx)).symm)⟩
    · exact continuousAt_const.congr
        ((eventually_gt_nhds hτ1).mono fun _ h ↦ (chainParam_of_ge n h.le).symm)

/-- **Bucur–Henrot chained continuous Steiner flow** along `e : ℕ → E`, ending at `f*` at `⊤`. -/
public def chainedSteinerFlow (e : ℕ → E) (f : E → ℝ≥0∞) (τ : ℝ≥0∞) : E → ℝ≥0∞ := if τ = ∞ then
  srVol f else brockSteinerFlow (e ⌊τ.toReal⌋₊) (chainParam ⌊τ.toReal⌋₊ τ.toReal)
  (brockSteinerIterate e f ⌊τ.toReal⌋₊)
/-- Definitional unfolding of `PaperLib.MeasureTheory.chainedSteinerFlow`. -/
public theorem chainedSteinerFlow_def (e : ℕ → E) (f : E → ℝ≥0∞) (τ : ℝ≥0∞) : chainedSteinerFlow e f
  τ = if τ = ∞ then schwarzRearrangement volume f else brockSteinerFlow (e ⌊τ.toReal⌋₊) (chainParam
  ⌊τ.toReal⌋₊ τ.toReal) (brockSteinerIterate e f ⌊τ.toReal⌋₊) := (rfl)
@[simp] public theorem chainedSteinerFlow_top (e : ℕ → E) (f : E → ℝ≥0∞) :
    chainedSteinerFlow e f ⊤ = schwarzRearrangement volume f := by simp [chainedSteinerFlow_def]
/-- `chainedSteinerFlow e f τ` is Borel measurable for every `τ : ℝ≥0∞`. -/
@[fun_prop] public theorem measurable_chainedSteinerFlow (e : ℕ → E) (f : E → ℝ≥0∞) (τ : ℝ≥0∞) :
    Measurable (chainedSteinerFlow e f τ) := by
  rw [chainedSteinerFlow_def]
  split_ifs
  · exact measurable_schwarzRearrangement volume f
  · exact measurable_brockSteinerFlow _ _ _
private lemma ae_cSF (e : ℕ → E) (f : E → ℝ≥0∞) (τ : ℝ≥0∞) : AEM (chainedSteinerFlow e f τ) volume
  := (measurable_chainedSteinerFlow e f τ).aemeasurable
/-- At `n : ℕ`, `chainedSteinerFlow e f n =ᵐ[volume] brockSteinerIterate e f n`. -/
public theorem chainedSteinerFlow_nat {e : ℕ → E} (he : ∀ k, ‖e k‖ = 1) {f : E → ℝ≥0∞} (hf :
    AEMeasurable f volume) (hfin : ∀ c > 0, volume {y | c < f y} ≠ ∞) (n : ℕ) : chainedSteinerFlow e
    f n =ᵐ[volume] brockSteinerIterate e f n := by
  simp only [chainedSteinerFlow_def, natCast_ne_top n, ↓reduceIte, ENNReal.toReal_natCast,
    Nat.floor_natCast,
    chainParam_of_le n le_rfl]
  exact brockSteinerFlow_zero (he n) (ae_bIt e hf n) (finLvl_bIt he hf hfin n)
/-- Initial condition: `chainedSteinerFlow e f 0 =ᵐ[volume] f`. -/
public theorem chainedSteinerFlow_zero {e : ℕ → E} (he : ∀ k, ‖e k‖ = 1) {f : E → ℝ≥0∞}
    (hf : AEMeasurable f volume) (hfin : ∀ c > 0, volume {y | c < f y} ≠ ∞) :
    chainedSteinerFlow e f 0 =ᵐ[volume] f := by simpa using chainedSteinerFlow_nat he hf hfin 0
/-- **Equimeasurability** of `chainedSteinerFlow e f τ` with `f` for every `τ : ℝ≥0∞`. -/
public theorem equimeasurable_chainedSteinerFlow {e : ℕ → E} (he : ∀ k, ‖e k‖ = 1) {f : E → ℝ≥0∞}
    (hf : AEMeasurable f volume) (hfin : ∀ c > 0, volume {y | c < f y} ≠ ∞) (τ : ℝ≥0∞) :
    Equimeasurable (chainedSteinerFlow e f τ) volume f volume := by
  rw [chainedSteinerFlow_def]; split_ifs
  · exact equimeasurable_iff.2 fun c ↦ addHaar_setOf_lt_schwarzRearrangement volume f c
  · set n := ⌊τ.toReal⌋₊
    exact (equimeasurable_brockSteinerFlow (he n) _ (ae_bIt e hf n) (finLvl_bIt he hf hfin n)).trans
      (equimeasurable_brockSteinerIterate he hf hfin n)
@[simp] public theorem eLpNorm_chainedSteinerFlow {e : ℕ → E} (he : ∀ k, ‖e k‖ = 1) {f : E → ℝ≥0∞}
  (hf : AEMeasurable f volume) (hfin : ∀ c > 0, volume {y | c < f y} ≠ ∞) (τ p : ℝ≥0∞) : eLpNorm
  (chainedSteinerFlow e f τ) p volume = eLpNorm f p volume := (equimeasurable_chainedSteinerFlow he
  hf hfin τ).eLpNorm_eq (ae_cSF e f τ) hf p
/-- **`Lᵖ`-nonexpansivity** of `chainedSteinerFlow` in extended distance (`1 ≤ p < ∞`). -/
public theorem eLpNorm_edist_chainedSteinerFlow_le {e : ℕ → E} (he : ∀ k, ‖e k‖ = 1) {f g : E →
    ℝ≥0∞} (hf : AEMeasurable f volume) (hfin : ∀ c > 0, volume {y | c < f y} ≠ ∞) (hg : AEMeasurable
    g volume) (hgfin : ∀ c > 0, volume {y | c < g y} ≠ ∞) (τ : ℝ≥0∞) {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop
    : p ≠ ∞) : eLpNorm (fun x ↦ edist (chainedSteinerFlow e f τ x) (chainedSteinerFlow e g τ x)) p
    volume ≤ eLpNorm (fun x ↦ edist (f x) (g x)) p volume := by
  rw [chainedSteinerFlow_def, chainedSteinerFlow_def]; split_ifs
  · exact eLpNorm_edist_schwarzRearrangement_le volume hf hg hp
  · set n := ⌊τ.toReal⌋₊
    exact (eLpNorm_edist_brockSteinerFlow_le (he n) _ (ae_bIt e hf n) (finLvl_bIt he hf hfin n)
      (ae_bIt e hg n) (finLvl_bIt he hg hgfin n) hp hptop).trans
      (eLpNorm_edist_brockSteinerIterate_le he hf hfin hg hgfin n hp hptop)
/-- **`Lᵖ`-nonexpansivity** of `chainedSteinerFlow` for real differences (`1 ≤ p < ∞`). -/
public theorem eLpNorm_toReal_sub_chainedSteinerFlow_le {e : ℕ → E} (he : ∀ k, ‖e k‖ = 1) {f g : E →
  ℝ≥0∞} (hf : AEMeasurable f volume) (hfin : ∀ c > 0, volume {y | c < f y} ≠ ∞) (hf_top : ∀ᵐ x
  ∂volume, f x ≠ ∞) (hg : AEMeasurable g volume) (hgfin : ∀ c > 0, volume {y | c < g y} ≠ ∞) (hg_top
  : ∀ᵐ x ∂volume, g x ≠ ∞) (τ : ℝ≥0∞) {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) : eLpNorm (fun x ↦
  (chainedSteinerFlow e f τ x).toReal - (chainedSteinerFlow e g τ x).toReal) p volume ≤ eLpNorm (fun
  x ↦ (f x).toReal - (g x).toReal) p volume := eLp_tR_ed (ae_cSF e f τ) (ae_cSF e g τ) hf hf_top hg
  hg_top (eLpNorm_edist_chainedSteinerFlow_le he hf hfin hg hgfin τ hp hptop)

/-- **Gaussian heat-kernel monotonicity** along `chainedSteinerFlow` for all `τ₁ ≤ τ₂ ≤ ∞`. -/
public theorem lintegral_gaussianHeatKernel_chainedSteinerFlow_mono {s : ℝ} (hs : 0 < s) {e : ℕ → E}
    (he : ∀ k, ‖e k‖ = 1) {f : E → ℝ≥0∞} (hf : AEMeasurable f volume) (hfin : ∀ c > 0, volume {y | c
    < f y} ≠ ∞) {τ₁ τ₂ : ℝ≥0∞} (hτ : τ₁ ≤ τ₂) : ∫⁻ x : E, ∫⁻ y : E, ofReal (gaussianHeatKernel s (x
    - y)) * chainedSteinerFlow e f τ₁ x * chainedSteinerFlow e f τ₁ y ≤ ∫⁻ x : E, ∫⁻ y : E, ofReal
    (gaussianHeatKernel s (x - y)) * chainedSteinerFlow e f τ₂ x * chainedSteinerFlow e f τ₂ y := by
  have hnt : Nontrivial E := ⟨⟨e 0, 0, fun h ↦ by have h1 := he 0; simp [h] at h1⟩⟩
  rcases eq_or_ne τ₂ ∞ with rfl | hτ₂
  · rw [chainedSteinerFlow_top]
    have hr := lintegral_riesz_le_schwarzRearrangement
      (g := fun z : E ↦ ofReal (gaussianHeatKernel s z)) (ae_cSF e f τ₁)
      (measurable_ofReal.comp (continuous_gaussianHeatKernel s).measurable).aemeasurable
      (ae_cSF e f τ₁)
    have hsr := schwarzRearrangement_eq_of_radial_antitone
      (continuous_gaussianHeatKernel (E := E) s) (fun _ _ h ↦ gaussianHeatKernel_antitone hs h)
    simp_rw [sr_eq_eqm (equimeasurable_chainedSteinerFlow he hf hfin τ₁), hsr] at hr
    convert hr using 1 <;> exact lintegral_congr fun _ ↦ lintegral_congr fun _ ↦ by ring
  · have hτ₁ : τ₁ ≠ ∞ := (lt_of_le_of_lt hτ (lt_top_iff_ne_top.2 hτ₂)).ne
    have htr : τ₁.toReal ≤ τ₂.toReal := (toReal_le_toReal hτ₁ hτ₂).2 hτ
    simp only [chainedSteinerFlow_def, hτ₁, hτ₂, ↓reduceIte]; set n₁ := ⌊τ₁.toReal⌋₊
    set n₂ := ⌊τ₂.toReal⌋₊
    rcases eq_or_lt_of_le (Nat.floor_mono htr) with hn_eq | hn_lt
    · dsimp only [n₁, n₂]; rw [← hn_eq]; exact lintegral_gaussianHeatKernel_brockSteinerFlow_mono
        hs (he _) (monotone_chainParam _ htr) (ae_bIt e hf _) (finLvl_bIt he hf hfin _)
    · exact (lintegral_gaussianHeatKernel_brockSteinerFlow_mono hs (he n₁) (le_top :
        chainParam n₁ τ₁.toReal ≤ ⊤) (ae_bIt e hf n₁) (finLvl_bIt he hf hfin n₁)).trans
        ((lintegral_gaussianHeatKernel_brockSteinerIterate_mono hs he hf hfin
        (Nat.succ_le_of_lt hn_lt)).trans (lintegral_gaussianHeatKernel_brockSteinerFlow_ge hs
        (he n₂) (chainParam n₂ τ₂.toReal) (ae_bIt e hf n₂) (finLvl_bIt he hf hfin n₂)))
private lemma tendsto_cSF_of_it {e : ℕ → E} (he : ∀ k, ‖e k‖ = 1) {f : E → ℝ≥0∞} (hf : AEM f volume)
    (hfin : FinLvl f volume) {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) (hfp : eLpNorm f p volume < ∞)
    (hlim : Tendsto (fun n ↦ eLpD (brockSteinerIterate e f n) (srVol f) p volume) atTop (𝓝 0)) (τ₀ :
    ℝ≥0∞) : Tendsto (fun τ ↦ eLpD (chainedSteinerFlow e f τ) (chainedSteinerFlow e f τ₀) p volume)
    (𝓝 τ₀) (𝓝 0) := by
  have fl_eq (k : ℕ) {τ : ℝ≥0∞} (hk : (k : ℝ≥0∞) ≤ τ) (hk1 : τ < ((k + 1 : ℕ) : ℝ≥0∞)) :
      ⌊τ.toReal⌋₊ = k := by
    have h1 := (toReal_le_toReal (natCast_ne_top k) (ne_top_of_lt hk1)).2 hk
    have h2 := (toReal_lt_toReal (ne_top_of_lt hk1) (natCast_ne_top (k + 1))).2 hk1
    rw [ENNReal.toReal_natCast] at h1 h2
    exact (Nat.floor_eq_iff toReal_nonneg).2 ⟨h1, by simpa [Nat.cast_add, Nat.cast_one] using h2⟩
  rcases eq_or_ne τ₀ ∞ with rfl | hτ₀
  · rw [tendsto_nhds_zero]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds hε))
    filter_upwards [Ioi_mem_nhds (ENNReal.natCast_lt_top N)] with τ hτ
    rcases eq_or_ne τ ∞ with rfl | hτt; · simp [eLpD]
    · rw [chainedSteinerFlow_def, ite_eq_right hτt]
      exact ((eLp_it_SR he hf hfin ⌊τ.toReal⌋₊ _ hp hptop).trans
        (antitone_eLpNorm_edist_brockSteinerIterate_schwarzRearrangement he hf hfin hp hptop
        (Nat.le_floor <| by simpa using ((toReal_lt_toReal (natCast_ne_top N)
        hτt).2 hτ).le))).trans_lt (hN N le_rfl) |>.le
  · obtain ⟨n, hn_eq⟩ : ∃ n : ℕ, ⌊τ₀.toReal⌋₊ = n := ⟨_, rfl⟩
    have hcat k (hfk : ⌊τ₀.toReal⌋₊ = k) l (hl : l ≤ 𝓝 τ₀)
        (hev : ∀ᶠ τ in l, (k : ℝ≥0∞) ≤ τ ∧ τ < ((k + 1 : ℕ) : ℝ≥0∞)) :
        Tendsto (fun τ ↦ eLpD (chainedSteinerFlow e f τ) (chainedSteinerFlow e f τ₀) p volume) l (𝓝
          0) :=
      ((tendsto_eLpNorm_edist_brockSteinerFlow (he k) (chainParam k τ₀.toReal) (ae_bIt e hf k) hp
        hptop (by rwa [eLpNorm_brockSteinerIterate he hf hfin])
        ).comp (((continuous_chainParam k).continuousAt.tendsto.comp
        (continuousAt_toReal hτ₀).tendsto).mono_left hl)).congr' (hev.mono fun τ ⟨h1, h2⟩ ↦ by
        simp [chainedSteinerFlow_def, ne_top_of_lt h2, hτ₀, fl_eq k h1 h2, hfk])
    rcases lt_or_eq_of_le (hn_eq ▸ Nat.floor_le toReal_nonneg) with hlt | heq
    · exact hcat n hn_eq (𝓝 τ₀) le_rfl (mem_of_superset (Ioo_mem_nhds
        (by rw [← toReal_lt_toReal (natCast_ne_top n) hτ₀]; simpa using hlt)
        (by rw [← toReal_lt_toReal hτ₀ (natCast_ne_top (n + 1))]
            simpa [Nat.cast_add] using hn_eq ▸ Nat.lt_floor_add_one τ₀.toReal))
        fun _ h ↦ ⟨h.1.le, h.2⟩)
    · have hτ_eq : τ₀ = (n : ℝ≥0∞) := by rw [← ofReal_toReal hτ₀, ← heq]; simp
      have hright := hcat n hn_eq (𝓝[≥] τ₀) nhdsWithin_le_nhds (mem_of_superset (Ico_mem_nhdsGE
        (hτ_eq ▸ by exact_mod_cast Nat.lt_succ_self n : τ₀ < ((n + 1 : ℕ) : ℝ≥0∞)))
        fun _ h ↦ ⟨hτ_eq ▸ h.1, h.2⟩)
      cases n with
      | zero =>
        simp only [Nat.cast_zero] at hτ_eq; rw [← nhdsLE_sup_nhdsGE, tendsto_sup]
        exact ⟨tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ h ↦ by
          simp [eLpD, hτ_eq, le_zero_iff.1 (hτ_eq ▸ mem_Iic.1 h)]), hright⟩
      | succ m =>
        have hτ' : τ₀ = ((m + 1 : ℕ) : ℝ≥0∞) := hτ_eq; rw [← nhdsLT_sup_nhdsGE, tendsto_sup]
        refine ⟨((tendsto_eLpNorm_edist_brockSteinerFlow (he m) ⊤ (ae_bIt e hf m) hp hptop (by rwa
          [eLpNorm_brockSteinerIterate he hf hfin])).comp
          ((chainParam_of_ge m (by simp : (m + 1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ)) ▸
          ((continuous_chainParam m).continuousAt (x := ((m + 1 : ℕ) : ℝ))).tendsto).comp ((by
          simpa only [hτ', ENNReal.toReal_natCast] using (continuousAt_toReal (natCast_ne_top
          (m + 1))).tendsto : Tendsto ENNReal.toReal (𝓝 τ₀) (𝓝 ((m + 1 : ℕ) : ℝ))).mono_left
          nhdsWithin_le_nhds))).congr' (mem_of_superset (Ioo_mem_nhdsLT
            (by rw [hτ']; exact_mod_cast Nat.lt_succ_self m : ((m : ℕ) : ℝ≥0∞) < τ₀))
            fun τ hτ ↦ ?_), hright⟩
        refine eLp_edist_cgr (ae_bF _ _ _) (ae_bF _ _ _) (ae_cSF e f τ) (ae_cSF e f τ₀) ((hτ' ▸
          chainedSteinerFlow_nat he hf hfin (m + 1)).symm.mono fun _ hx ↦ ?_) p
        dsimp
        rw [chainedSteinerFlow_def, ite_eq_right (ne_top_of_lt hτ.2), fl_eq m hτ.1.le (hτ' ▸ hτ.2),
          ← brockSteinerIterate_succ, hx]
/-- **Chained continuous Steiner rearrangement flow** in `Lᵖ(E)` (`1 ≤ p < ∞`). -/
public theorem exists_chainedSteinerFlow_continuous [Nontrivial E] {f : E → ℝ≥0∞} (hf : AEMeasurable
  f volume) {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞) (hfp : eLpNorm f p volume < ∞) : ∃ (e : ℕ → E)
  (_ : ∀ k, ‖e k‖ = 1), chainedSteinerFlow e f 0 =ᵐ[volume] f ∧ chainedSteinerFlow e f ⊤ =
  schwarzRearrangement volume f ∧ (∀ τ, Equimeasurable (chainedSteinerFlow e f τ) volume f volume) ∧
  (∀ τ, eLpNorm (chainedSteinerFlow e f τ) p volume = eLpNorm f p volume) ∧ (∀ τ₀ : ℝ≥0∞, Tendsto
  (fun τ ↦ eLpNorm (fun x ↦ (chainedSteinerFlow e f τ x).toReal - (chainedSteinerFlow e f τ₀
  x).toReal) p volume) (𝓝 τ₀) (𝓝 0)) ∧ (∀ {s : ℝ}, 0 < s → ∀ {τ₁ τ₂ : ℝ≥0∞}, τ₁ ≤ τ₂ → ∫⁻ x : E, ∫⁻
  y : E, ofReal (gaussianHeatKernel s (x - y)) * chainedSteinerFlow e f τ₁ x * chainedSteinerFlow e
  f τ₁ y ≤ ∫⁻ x : E, ∫⁻ y : E, ofReal (gaussianHeatKernel s (x - y)) * chainedSteinerFlow e f τ₂ x *
  chainedSteinerFlow e f τ₂ y) :=
  let ⟨hfin, _⟩ := fLvl_eLp hf hp hptop hfp
  let ⟨e, he, hlim⟩ := exists_steiner_seq_tendsto_edist_schwarzRearrangement hf hp hptop hfp
  ⟨e, he, chainedSteinerFlow_zero he hf hfin, chainedSteinerFlow_top e f,
    equimeasurable_chainedSteinerFlow he hf hfin,
    fun τ ↦ eLpNorm_chainedSteinerFlow he hf hfin τ p,
    fun τ₀ ↦ lim0_le (tendsto_cSF_of_it he hf hfin hp hptop hfp hlim τ₀)
      (.of_forall fun τ ↦ eLp_tR (ae_cSF e f τ) (ae_cSF e f τ₀) p),
    fun {s} hs {τ₁ τ₂} hτ ↦ lintegral_gaussianHeatKernel_chainedSteinerFlow_mono
      (s := s) (τ₁ := τ₁) (τ₂ := τ₂) hs he hf hfin hτ⟩
-- Non-vacuity check on `ℝ`: shifted unit ball `(ball (2 : ℝ) 1).indicator 1`.
example : ∃ (f : ℝ → ℝ≥0∞) (e : ℕ → ℝ), Measurable f ∧ 0 < eLpNorm f 2 volume ∧
    eLpNorm f 2 volume < ∞ ∧ (∀ k, ‖e k‖ = 1) ∧ ¬ (f =ᵐ[volume] schwarzRearrangement volume f) ∧
    chainedSteinerFlow e f 0 =ᵐ[volume] f ∧
    chainedSteinerFlow e f ⊤ = schwarzRearrangement volume f := by
  let f : ℝ → ℝ≥0∞ := (ball (2 : ℝ) 1).indicator 1
  have hfm : Measurable f := measurable_const.indicator measurableSet_ball
  have hlt : volume (ball (2 : ℝ) 1) ≠ ∞ := measure_ball_lt_top.ne
  have hnq := eLp_ind_const (measurableSet_ball (x := (2 : ℝ)) (ε := 1)).nullMeasurableSet
    (1 : ℝ≥0∞) (p := 2) (by norm_num) (by simp)
  have hfin : eLpNorm f 2 volume < ∞ := hnq ▸ by
    simpa using ENNReal.rpow_lt_top_of_nonneg (y := 1 / (2 : ℝ≥0∞).toReal) (by positivity) hlt
  have hpos : 0 < eLpNorm f 2 volume := hnq ▸ by
    simpa using rpow_pos (measure_ball_pos volume (2 : ℝ) one_pos) hlt
  obtain ⟨e, he, h0, htop, _, _, _, _⟩ :=
    exists_chainedSteinerFlow_continuous (p := 2) hfm.aemeasurable (by norm_num) (by simp) hfin
  refine ⟨f, e, hfm, hpos, hfin, he, fun hae ↦ (measure_ball_pos volume (2 : ℝ) one_pos).ne' ?_, h0,
    htop⟩
  have hdisj : Disjoint (ball (2 : ℝ) 1) (ball (0 : ℝ) 1) := Set.disjoint_left.2 fun y h1 h2 ↦ by
    rw [Real.ball_eq_Ioo] at h1 h2; linarith [h1.1, h2.2]
  have hsr : srVol f = (ball (0 : ℝ) 1).indicator 1 := by
    change schwarzRearrangement volume ((ball (2 : ℝ) 1).indicator fun _ ↦ 1) =
      (ball (0 : ℝ) 1).indicator fun _ ↦ 1
    rw [schwarzRearrangement_indicator, ← symmetrizedBall_def,
      symmetrizedBall_eq_ball_of_measure_ball_eq volume
        (Measure.addHaar_ball_center volume (2 : ℝ) 1).symm]
  rw [show ball (2 : ℝ) 1 = {x | ¬ x ∉ ball (2 : ℝ) 1} by ext; simp]
  exact ae_iff.1 (hae.mono fun x hx hm ↦ by
    have hx' : f x = (ball (0 : ℝ) 1).indicator 1 x := hsr ▸ hx
    simp [f, hm, hdisj.notMem_of_mem_left hm] at hx')
end Flow
end PaperLib.MeasureTheory
