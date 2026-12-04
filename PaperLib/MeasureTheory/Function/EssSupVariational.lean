module

public import PaperLib.MeasureTheory.Function.FamilyEssSup

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Probability.ConditionalProbability

/-!
# Upward-Directed Attainment, Variational Representation, and Limiting $L^n$ Norms

Extending `PaperLib.MeasureTheory.Function.FamilyEssSup`, this module establishes three
measure-theoretic results for essential suprema:

1. **Upward-directed monotone sequence attainment**
   (`MeasureTheory.exists_monotone_seq_tendsto_ae_familyEssSupEReal`): if a nonempty family
   `𝒰 : Set (Ω → EReal)` of `μ`-a.e. measurable functions on a $\sigma$-finite measure space
   is upward-directed up to `μ`-null sets (`∀ U ∈ 𝒰, ∀ V ∈ 𝒰, ∃ W ∈ 𝒰, max U V ≤ᵐ[μ] W`),
   then a `μ`-a.e. nondecreasing sequence in `𝒰` converges `μ`-almost everywhere to
   `familyEssSupEReal μ 𝒰`.
2. **Extended-real integral and variational representation** (`MeasureTheory.eIntegral`,
   `MeasureTheory.sSup_eIntegral_absCont_eq_essSup`): extended-real integral pairing positive and
   negative Lebesgue integrals in `EReal` (with `⊤ - ⊤ = ⊥`), evaluation on `f - I`
   (`MeasureTheory.eIntegral_coe_sub_coe`), order bounds (`MeasureTheory.eIntegral_le_essSup`),
   and supremum representations over absolutely continuous probability measures for `EReal`-valued,
   bounded real-valued (`MeasureTheory.sSup_integral_absCont_eq_essSup`), and penalized
   (`MeasureTheory.sSup_sub_lintegral_absCont_eq_essSup`) functions.
3. **Limiting $L^n$-norm identity** (`MeasureTheory.tendsto_rpow_lintegral_pow_eq_essSup`,
   `MeasureTheory.tendsto_rpow_integral_pow_eq_essSup`): convergence of $(n+1)$-th power means to
   `essSup` on finite measure spaces (including $\mu = 0$ in `ℝ≥0∞`) and its real-valued
   corollary.

## Main declarations

* `MeasureTheory.exists_monotone_seq_tendsto_ae_familyEssSupEReal`.
* `MeasureTheory.eIntegral`, `MeasureTheory.eIntegral_def`,
  `MeasureTheory.eIntegral_congr_ae`, `MeasureTheory.eIntegral_coe_sub_coe`,
  `MeasureTheory.eIntegral_coe`, `MeasureTheory.eIntegral_le_of_ae_le`,
  `MeasureTheory.le_eIntegral_of_ae_le`, `MeasureTheory.eIntegral_le_essSup`,
  `MeasureTheory.sSup_eIntegral_absCont_eq_essSup`,
  `MeasureTheory.sSup_integral_absCont_eq_essSup`,
  `MeasureTheory.sSup_sub_lintegral_absCont_eq_essSup`.
* `MeasureTheory.tendsto_rpow_lintegral_pow_eq_essSup`,
  `MeasureTheory.tendsto_rpow_integral_pow_eq_essSup`.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Upward-Directed Monotone Sequence Attainment -/

section MonotoneAttainment

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Upward-directed monotone sequence attainment** (Föllmer–Schied, Appendix A): if `𝒰` is
upward-directed up to `μ`-a.e. dominance (`∀ U ∈ 𝒰, ∀ V ∈ 𝒰, ∃ W ∈ 𝒰, max U V ≤ᵐ[μ] W`), then
there exists a `μ`-a.e. nondecreasing sequence `u : ℕ → Ω → EReal` in `𝒰` that is `μ`-almost
everywhere monotone and converges `μ`-almost everywhere to `familyEssSupEReal μ 𝒰`. -/
theorem exists_monotone_seq_tendsto_ae_familyEssSupEReal [SigmaFinite μ] {𝒰 : Set (Ω → EReal)}
    (h𝒰_ne : 𝒰.Nonempty) (h𝒰_meas : ∀ U ∈ 𝒰, AEMeasurable U μ)
    (hdir : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, ∃ W ∈ 𝒰, (fun ω ↦ max (U ω) (V ω)) ≤ᵐ[μ] W) :
    ∃ u : ℕ → Ω → EReal, (∀ n, u n ∈ 𝒰) ∧ (∀ n, u n ≤ᵐ[μ] u (n + 1)) ∧
      ∀ᵐ ω ∂μ, Monotone (fun n ↦ u n ω) ∧
        Tendsto (fun n ↦ u n ω) atTop (𝓝 (familyEssSupEReal μ 𝒰 ω)) := by
  classical
  obtain ⟨v, hv_mem, _, hv_tend⟩ :=
    exists_seq_iSup_ae_eq_familyEssSupEReal (μ := μ) h𝒰_ne h𝒰_meas
  have hstep : ∀ (U : {W : Ω → EReal // W ∈ 𝒰}) (n : ℕ),
      ∃ W : {W : Ω → EReal // W ∈ 𝒰}, (fun ω ↦ max (U.1 ω) (v (n + 1) ω)) ≤ᵐ[μ] W.1 := by
    intro U n
    obtain ⟨W, hW_mem, hW_le⟩ := hdir U.1 U.2 (v (n + 1)) (hv_mem (n + 1))
    exact ⟨⟨W, hW_mem⟩, hW_le⟩
  choose step hstep using hstep
  let seq : ℕ → {W : Ω → EReal // W ∈ 𝒰} := Nat.rec ⟨v 0, hv_mem 0⟩ fun n prev ↦ step prev n
  let u : ℕ → Ω → EReal := fun n ↦ (seq n).1
  have hu_mem : ∀ n, u n ∈ 𝒰 := fun n ↦ (seq n).2
  have hu_succ : ∀ n, u n ≤ᵐ[μ] u (n + 1) := fun n ↦ by
    filter_upwards [hstep (seq n) n] with ω hω
    exact (le_max_left _ _).trans hω
  have hv_le_u : ∀ n, v n ≤ᵐ[μ] u n := by
    intro n
    cases n with
    | zero => exact ae_of_all _ fun _ ↦ le_rfl
    | succ n =>
      filter_upwards [hstep (seq n) n] with ω hω
      exact (le_max_right _ _).trans hω
  have hu_le_ess : ∀ n, u n ≤ᵐ[μ] familyEssSupEReal μ 𝒰 := fun n ↦
    ae_le_familyEssSupEReal h𝒰_meas (hu_mem n)
  refine ⟨u, hu_mem, hu_succ, ?_⟩
  filter_upwards [ae_all_iff.mpr hu_succ, ae_all_iff.mpr hv_le_u, ae_all_iff.mpr hu_le_ess,
    hv_tend] with ω hω_succ hω_vu hω_ess hω_tend
  have hω_mono : Monotone (fun n ↦ u n ω) := monotone_nat_of_le_succ hω_succ
  refine ⟨hω_mono, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hω_tend tendsto_const_nhds (fun n ↦ ?_)
    (fun n ↦ hω_ess n)
  refine Finset.sup'_le Finset.nonempty_range_add_one _ fun j hj ↦ ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  exact (hω_vu j).trans (hω_mono hj_le)

end MonotoneAttainment

/-! ### 2. Extended-Real Integral and Variational Representation -/

section Variational

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Extended-real integral of `g : Ω → EReal` with respect to `μ`, defined as the difference
of the Lebesgue integrals of its positive and negative parts in `EReal`. Following `EReal`
subtraction, when both integrals are `⊤` this evaluates to `⊤ - ⊤ = ⊥`. -/
noncomputable def eIntegral (μ : Measure Ω) (g : Ω → EReal) : EReal :=
  ((∫⁻ ω, (g ω).toENNReal ∂μ : ℝ≥0∞) : EReal) -
    ((∫⁻ ω, (-g ω).toENNReal ∂μ : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `MeasureTheory.eIntegral`. -/
theorem eIntegral_def (μ : Measure Ω) (g : Ω → EReal) :
    eIntegral μ g =
      ((∫⁻ ω, (g ω).toENNReal ∂μ : ℝ≥0∞) : EReal) -
        ((∫⁻ ω, (-g ω).toENNReal ∂μ : ℝ≥0∞) : EReal) := by simp only [eIntegral]

/-- `MeasureTheory.eIntegral` is invariant under `μ`-a.e. equality. -/
theorem eIntegral_congr_ae {g₁ g₂ : Ω → EReal} (h : g₁ =ᵐ[μ] g₂) :
    eIntegral μ g₁ = eIntegral μ g₂ := by
  have hpos : (fun ω ↦ (g₁ ω).toENNReal) =ᵐ[μ] fun ω ↦ (g₂ ω).toENNReal :=
    h.mono fun _ hω ↦ congrArg EReal.toENNReal hω
  have hneg : (fun ω ↦ (-g₁ ω).toENNReal) =ᵐ[μ] fun ω ↦ (-g₂ ω).toENNReal :=
    h.mono fun _ hω ↦ congrArg (fun x : EReal ↦ (-x).toENNReal) hω
  simp only [eIntegral_def, lintegral_congr_ae hpos, lintegral_congr_ae hneg]

private lemma eIntegral_coe_sub_coe_pointwise (x : ℝ) (y : ℝ≥0∞) :
    ((x : EReal) - (y : EReal)).toENNReal + (ENNReal.ofReal (-x) + y) =
      (-((x : EReal) - (y : EReal))).toENNReal + ENNReal.ofReal x := by
  induction y with
  | top => simp [EReal.sub_top]
  | coe r =>
    have hsub : (x : EReal) - ((r : ℝ≥0∞) : EReal) = ((x - (r : ℝ) : ℝ) : EReal) := by
      rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub]
    rw [hsub, ← EReal.coe_neg, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal,
      show (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) from ENNReal.ofReal_coe_nnreal.symm]
    rcases lt_or_ge x 0 with hx | hx
    · rw [ENNReal.ofReal_of_nonpos hx.le, add_zero,
        ENNReal.ofReal_of_nonpos (sub_nonpos.mpr (hx.le.trans r.coe_nonneg)), zero_add,
        ← ENNReal.ofReal_add (neg_nonneg.mpr hx.le) r.coe_nonneg]
      congr 1; ring
    · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hx), zero_add]
      rcases le_or_gt (r : ℝ) x with hrx | hrx
      · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (sub_nonneg.mpr hrx)), zero_add,
          ← ENNReal.ofReal_add (sub_nonneg.mpr hrx) r.coe_nonneg, sub_add_cancel]
      · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hrx.le), zero_add,
          ← ENNReal.ofReal_add (neg_nonneg.mpr (sub_nonpos.mpr hrx.le)) hx]
        congr 1; ring

/-- Evaluation of `MeasureTheory.eIntegral` on `ω ↦ (f ω : EReal) - (I ω : EReal)` for an
integrable real function `f` and an `AEMeasurable` `ℝ≥0∞`-valued penalty `I`:
`eIntegral μ (fun ω ↦ (f ω : EReal) - (I ω : EReal))` equals
`((∫ ω, f ω ∂μ : ℝ) : EReal) - ((∫⁻ ω, I ω ∂μ : ℝ≥0∞) : EReal)`. -/
theorem eIntegral_coe_sub_coe {f : Ω → ℝ} {I : Ω → ℝ≥0∞}
    (hf : Integrable f μ) (hI : AEMeasurable I μ) :
    eIntegral μ (fun ω ↦ (f ω : EReal) - (I ω : EReal)) =
      ((∫ ω, f ω ∂μ : ℝ) : EReal) - ((∫⁻ ω, I ω ∂μ : ℝ≥0∞) : EReal) := by
  let g : Ω → EReal := fun ω ↦ (f ω : EReal) - (I ω : EReal)
  have hf_meas : AEMeasurable f μ := hf.aestronglyMeasurable.aemeasurable
  have hg_meas : AEMeasurable g μ := hf_meas.coe_real_ereal.sub hI.coe_ereal_ennreal
  have hpos_meas : AEMeasurable (fun ω ↦ (g ω).toENNReal) μ := hg_meas.ereal_toENNReal
  have hneg_meas : AEMeasurable (fun ω ↦ (-g ω).toENNReal) μ :=
    (continuous_neg.measurable.comp_aemeasurable hg_meas).ereal_toENNReal
  have hofN_meas : AEMeasurable (fun ω ↦ ENNReal.ofReal (-f ω)) μ := hf_meas.neg.ennreal_ofReal
  set A := ∫⁻ ω, (g ω).toENNReal ∂μ
  set B := ∫⁻ ω, (-g ω).toENNReal ∂μ
  set P := ∫⁻ ω, ENNReal.ofReal (f ω) ∂μ
  set N := ∫⁻ ω, ENNReal.ofReal (-f ω) ∂μ
  set L := ∫⁻ ω, I ω ∂μ
  have hP_lt : P < ⊤ := (lintegral_mono fun ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt
    hf.hasFiniteIntegral
  have hN_lt : N < ⊤ := (lintegral_mono fun ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (neg_le_abs _)).trans_lt
    hf.hasFiniteIntegral
  have hA_le_P : A ≤ P := lintegral_mono fun ω ↦ by
    rw [EReal.toENNReal_sub (EReal.coe_ennreal_nonneg _), EReal.real_coe_toENNReal]
    exact tsub_le_self
  have hA_lt : A < ⊤ := hA_le_P.trans_lt hP_lt
  have h_sum_eq : A + (N + L) = B + P := by
    have hfun : (fun ω ↦ (g ω).toENNReal + (ENNReal.ofReal (-f ω) + I ω)) =
        fun ω ↦ (-g ω).toENNReal + ENNReal.ofReal (f ω) :=
      funext fun ω ↦ eIntegral_coe_sub_coe_pointwise (f ω) (I ω)
    have h1 := lintegral_add_left' hpos_meas (fun ω ↦ ENNReal.ofReal (-f ω) + I ω)
    have h2 := lintegral_add_left' hofN_meas I
    have h3 := lintegral_add_left' hneg_meas (fun ω ↦ ENNReal.ofReal (f ω))
    dsimp only [A, B, P, N, L]
    rw [← h2, ← h1, hfun, h3]
  have hint_eq : ∫ ω, f ω ∂μ = P.toReal - N.toReal :=
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf
  rw [eIntegral_def]
  change (A : EReal) - (B : EReal) = ((∫ ω, f ω ∂μ : ℝ) : EReal) - (L : EReal)
  rcases eq_or_ne L ⊤ with hL | hL
  · have hB_top : B = ⊤ := by
      by_contra hB
      exact (ENNReal.add_lt_top.mpr ⟨Ne.lt_top hB, hP_lt⟩).ne
        (by rw [← h_sum_eq, hL, add_top, add_top])
    rw [hB_top, hL, EReal.coe_ennreal_top, EReal.sub_top, EReal.sub_top]
  · have hL_lt : L < ⊤ := Ne.lt_top hL
    have hB_lt : B < ⊤ := by
      have hB_le : B ≤ B + P := le_self_add
      rw [← h_sum_eq] at hB_le
      exact hB_le.trans_lt (ENNReal.add_lt_top.mpr ⟨hA_lt, ENNReal.add_lt_top.mpr ⟨hN_lt, hL_lt⟩⟩)
    rw [← EReal.coe_ennreal_toReal hA_lt.ne, ← EReal.coe_ennreal_toReal hB_lt.ne,
      ← EReal.coe_ennreal_toReal hL_lt.ne, hint_eq]
    norm_cast
    have h_real : A.toReal + (N.toReal + L.toReal) = B.toReal + P.toReal := by
      rw [← ENNReal.toReal_add hN_lt.ne hL_lt.ne,
        ← ENNReal.toReal_add hA_lt.ne (ENNReal.add_lt_top.mpr ⟨hN_lt, hL_lt⟩).ne,
        h_sum_eq, ENNReal.toReal_add hB_lt.ne hP_lt.ne]
    linarith

/-- Evaluation of `MeasureTheory.eIntegral` on an integrable real-valued function coerced to
`EReal`. -/
theorem eIntegral_coe {f : Ω → ℝ} (hf : Integrable f μ) :
    eIntegral μ (fun ω ↦ (f ω : EReal)) = ((∫ ω, f ω ∂μ : ℝ) : EReal) := by
  simpa using eIntegral_coe_sub_coe hf (measurable_const (a := (0 : ℝ≥0∞))).aemeasurable

private lemma eIntegral_le_pointwise {x : EReal} {c : ℝ} (hx : x ≤ (c : EReal)) :
    x.toENNReal + (ENNReal.ofReal (-c) + ((c : EReal) - x).toENNReal) =
      ENNReal.ofReal c + (-x).toENNReal := by
  cases x with
  | bot => simp
  | top => exact False.elim (not_le_of_gt (EReal.coe_lt_top c) hx)
  | coe r =>
    have hrc : r ≤ c := EReal.coe_le_coe_iff.mp hx
    rw [← EReal.coe_sub, ← EReal.coe_neg, EReal.real_coe_toENNReal,
      EReal.real_coe_toENNReal, EReal.real_coe_toENNReal]
    rcases lt_or_ge r 0 with hr0 | hr0 <;> rcases lt_or_ge c 0 with hc0 | hc0
    · rw [ENNReal.ofReal_of_nonpos hr0.le, ENNReal.ofReal_of_nonpos hc0.le, zero_add, zero_add,
        ← ENNReal.ofReal_add (neg_nonneg.mpr hc0.le) (sub_nonneg.mpr hrc)]
      congr 1; ring
    · rw [ENNReal.ofReal_of_nonpos hr0.le, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hc0),
        zero_add, zero_add, ← ENNReal.ofReal_add hc0 (neg_nonneg.mpr hr0.le), sub_eq_add_neg]
    · exact False.elim (not_lt.mpr (hr0.trans hrc) hc0)
    · rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hr0),
        ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hc0), zero_add, add_zero,
        ← ENNReal.ofReal_add hr0 (sub_nonneg.mpr hrc)]
      congr 1; ring

/-- If `g ≤ᵐ[μ] (c : EReal)` on a probability space `(Ω, μ)`, then
`eIntegral μ g ≤ (c : EReal)`. -/
theorem eIntegral_le_of_ae_le [IsProbabilityMeasure μ] {g : Ω → EReal}
    (hg : AEMeasurable g μ) {c : ℝ} (hc : ∀ᵐ ω ∂μ, g ω ≤ (c : EReal)) :
    eIntegral μ g ≤ (c : EReal) := by
  have hpos_meas : AEMeasurable (fun ω ↦ (g ω).toENNReal) μ := hg.ereal_toENNReal
  set A := ∫⁻ ω, (g ω).toENNReal ∂μ
  set B := ∫⁻ ω, (-g ω).toENNReal ∂μ
  set H := ∫⁻ ω, ((c : EReal) - g ω).toENNReal ∂μ
  have hA_le : A ≤ ENNReal.ofReal c := by
    have hle : (fun ω ↦ (g ω).toENNReal) ≤ᵐ[μ] fun _ ↦ ENNReal.ofReal c := by
      filter_upwards [hc] with ω hω
      simpa only [EReal.real_coe_toENNReal] using EReal.toENNReal_le_toENNReal hω
    exact (lintegral_mono_ae hle).trans_eq (by simp [measure_univ])
  have hA_lt : A < ⊤ := hA_le.trans_lt ENNReal.ofReal_lt_top
  rw [eIntegral_def]
  change (A : EReal) - (B : EReal) ≤ (c : EReal)
  rcases eq_or_ne B ⊤ with hB | hB
  · rw [hB, EReal.coe_ennreal_top, EReal.sub_top]; exact bot_le
  · have hB_lt : B < ⊤ := Ne.lt_top hB
    have h_ae_eq :
        (fun ω ↦ (g ω).toENNReal + (ENNReal.ofReal (-c) + ((c : EReal) - g ω).toENNReal)) =ᵐ[μ]
          fun ω ↦ ENNReal.ofReal c + (-g ω).toENNReal :=
      hc.mono fun _ hω ↦ eIntegral_le_pointwise hω
    have h_int_eq : A + (ENNReal.ofReal (-c) + H) = ENNReal.ofReal c + B := by
      have hc1 : AEMeasurable (fun _ : Ω ↦ ENNReal.ofReal (-c)) μ := aemeasurable_const
      have hc2 : AEMeasurable (fun _ : Ω ↦ ENNReal.ofReal c) μ := aemeasurable_const
      have h1 := lintegral_add_left' hpos_meas
        (fun ω ↦ ENNReal.ofReal (-c) + ((c : EReal) - g ω).toENNReal)
      have h2 := lintegral_add_left' hc1 (fun ω ↦ ((c : EReal) - g ω).toENNReal)
      have h3 := lintegral_add_left' hc2 (fun ω ↦ (-g ω).toENNReal)
      simp only [lintegral_const, measure_univ, mul_one] at h2 h3
      dsimp only [A, B, H]
      rw [← h2, ← h1, lintegral_congr_ae h_ae_eq, ← h3]
    have hH_lt : H < ⊤ := by
      have h_le : H ≤ A + (ENNReal.ofReal (-c) + H) :=
        (le_add_self : H ≤ ENNReal.ofReal (-c) + H).trans le_add_self
      rw [h_int_eq] at h_le
      exact h_le.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hB_lt⟩)
    rw [← EReal.coe_ennreal_toReal hA_lt.ne, ← EReal.coe_ennreal_toReal hB_lt.ne, ← EReal.coe_sub]
    refine EReal.coe_le_coe_iff.mpr ?_
    have h_real : A.toReal + ((ENNReal.ofReal (-c)).toReal + H.toReal) =
        (ENNReal.ofReal c).toReal + B.toReal := by
      rw [← ENNReal.toReal_add ENNReal.ofReal_ne_top hH_lt.ne,
        ← ENNReal.toReal_add hA_lt.ne
          (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hH_lt⟩).ne,
        h_int_eq, ENNReal.toReal_add ENNReal.ofReal_ne_top hB_lt.ne]
    have hc_decomp : (ENNReal.ofReal c).toReal - (ENNReal.ofReal (-c)).toReal = c := by
      rw [ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
      rcases le_total c 0 with h | h <;> simp [h]
    linarith [ENNReal.toReal_nonneg (a := H)]

/-- If `(c : EReal) ≤ᵐ[μ] g` on a probability space `(Ω, μ)`, then
`(c : EReal) ≤ eIntegral μ g`. -/
theorem le_eIntegral_of_ae_le [IsProbabilityMeasure μ] {g : Ω → EReal}
    (hg : AEMeasurable g μ) {c : ℝ} (hc : ∀ᵐ ω ∂μ, (c : EReal) ≤ g ω) :
    (c : EReal) ≤ eIntegral μ g := by
  have hneg_le : ∀ᵐ ω ∂μ, -g ω ≤ (-c : EReal) := hc.mono fun _ hω ↦ EReal.neg_le_neg_iff.mpr hω
  have h_upper := eIntegral_le_of_ae_le (continuous_neg.measurable.comp_aemeasurable hg) hneg_le
  have h_le_neg : (c : EReal) ≤ -eIntegral μ (fun ω ↦ -g ω) := by
    simpa only [← EReal.coe_neg, neg_neg] using EReal.le_neg_of_le_neg h_upper
  set B := ∫⁻ ω, (-g ω).toENNReal ∂μ
  have hB_le : B ≤ ENNReal.ofReal (-c) := by
    have hle : (fun ω ↦ (-g ω).toENNReal) ≤ᵐ[μ] fun _ ↦ ENNReal.ofReal (-c) := by
      filter_upwards [hneg_le] with ω hω
      simpa only [← EReal.coe_neg, EReal.real_coe_toENNReal] using EReal.toENNReal_le_toENNReal hω
    exact (lintegral_mono_ae hle).trans_eq (by simp [measure_univ])
  have hB_ne_top : (B : EReal) ≠ ⊤ := EReal.coe_ennreal_eq_top_iff.not.mpr
    (hB_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hneg_eq : -eIntegral μ (fun ω ↦ -g ω) = eIntegral μ g := by
    rw [eIntegral_def, eIntegral_def]
    simp only [neg_neg]
    rw [EReal.neg_sub (Or.inl (EReal.coe_ennreal_ne_bot _)) (Or.inl hB_ne_top),
      sub_eq_add_neg, add_comm]
  exact hneg_eq ▸ h_le_neg

/-- On any probability space `(Ω, μ)`, `eIntegral μ g ≤ essSup g μ` for every `μ`-a.e. measurable
`g : Ω → EReal`. -/
theorem eIntegral_le_essSup [IsProbabilityMeasure μ] {g : Ω → EReal}
    (hg : AEMeasurable g μ) : eIntegral μ g ≤ essSup g μ := by
  cases h_ess : essSup g μ with
  | top => exact le_top
  | bot =>
    have hle : ∀ᵐ ω ∂μ, g ω ≤ ⊥ := h_ess ▸ ae_le_essSup
    have hpos : (fun ω ↦ (g ω).toENNReal) =ᵐ[μ] fun _ ↦ 0 :=
      hle.mono fun _ hω ↦ by dsimp only; rw [le_bot_iff.mp hω, EReal.toENNReal_bot]
    have hneg : (fun ω ↦ (-g ω).toENNReal) =ᵐ[μ] fun _ ↦ ⊤ :=
      hle.mono fun _ hω ↦ by dsimp only; rw [le_bot_iff.mp hω]; simp
    rw [eIntegral_def, lintegral_congr_ae hpos, lintegral_congr_ae hneg]
    simp [measure_univ]
  | coe c => exact eIntegral_le_of_ae_le hg (h_ess ▸ ae_le_essSup)

/-- **Variational representation of `essSup` for extended-real functions**: on a probability space
`(Ω, μ)`, if `g : Ω → EReal` is `μ`-a.e. measurable and bounded above `μ`-a.e. by a real constant
`M`, then `essSup g μ` equals the supremum of `eIntegral ν g` over all probability measures
`ν ≪ μ`. -/
theorem sSup_eIntegral_absCont_eq_essSup [IsProbabilityMeasure μ] {g : Ω → EReal}
    (hg : AEMeasurable g μ) (hM : ∃ M : ℝ, ∀ᵐ ω ∂μ, g ω ≤ (M : EReal)) :
    sSup {eIntegral ν g | (ν : Measure Ω) (_ : IsProbabilityMeasure ν) (_ : ν ≪ μ)} =
      essSup g μ := by
  obtain ⟨M, hM_le⟩ := hM
  have hess_lt_top : essSup g μ < ⊤ :=
    (essSup_le_of_ae_le (M : EReal) hM_le).trans_lt (EReal.coe_lt_top M)
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨ν, hν_prob, hνμ, rfl⟩
    have h_ess_lt : essSup g ν < ⊤ := (essSup_mono_measure hνμ).trans_lt hess_lt_top
    cases h_ess : essSup g ν with
    | top => exact absurd h_ess h_ess_lt.ne
    | bot => exact (eIntegral_le_essSup (hg.mono_ac hνμ)).trans (essSup_mono_measure hνμ)
    | coe c =>
      exact (eIntegral_le_of_ae_le (hg.mono_ac hνμ) (h_ess ▸ ae_le_essSup)).trans
        (h_ess ▸ essSup_mono_measure hνμ)
  · refine le_of_forall_lt fun a ha ↦ ?_
    obtain ⟨r, har, hr_ess⟩ : ∃ r : ℝ, a < (r : EReal) ∧ (r : EReal) < essSup g μ :=
      EReal.exists_between_coe_real ha
    let g' : Ω → EReal := hg.mk g
    have hg_eq : g =ᵐ[μ] g' := hg.ae_eq_mk
    let A : Set Ω := {ω | (r : EReal) < g' ω}
    have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hg.measurable_mk
    have hA_ne : μ A ≠ 0 := by
      intro hA0
      have hg'_le : ∀ᵐ ω ∂μ, g' ω ≤ (r : EReal) := by
        rw [ae_iff]; simpa [A, not_le] using hA0
      exact hr_ess.not_ge (essSup_le_of_ae_le (r : EReal)
        (by filter_upwards [hg_eq, hg'_le] with ω h1 h2; exact h1 ▸ h2))
    let ν : Measure Ω := ProbabilityTheory.cond μ A
    have hν_prob : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure hA_ne
    have hνμ : ν ≪ μ := ProbabilityTheory.cond_absolutelyContinuous
    have hν_ge : ∀ᵐ ω ∂ν, (r : EReal) ≤ g ω := by
      filter_upwards [ProbabilityTheory.ae_cond_mem hA_meas, hνμ hg_eq] with ω hω h_eq
      exact h_eq.symm ▸ (mem_ofPred_eq.mp hω).le
    exact har.trans_le ((le_eIntegral_of_ae_le (hg.mono_ac hνμ) hν_ge).trans
      (le_sSup ⟨ν, hν_prob, hνμ, rfl⟩))

private lemma memLp_top_bounds {f : Ω → ℝ} (hf : MemLp f ∞ μ) :
    (∀ᵐ ω ∂μ, f ω ≤ (eLpNormEssSup f μ).toReal) ∧
      (∀ᵐ ω ∂μ, -(eLpNormEssSup f μ).toReal ≤ f ω) := by
  have htop : eLpNormEssSup f μ ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact hf.eLpNorm_ne_top
  have hnorm : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ (eLpNormEssSup f μ).toReal := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup f μ] with ω hω
    rw [Real.eNorm_eq_ofReal_abs] at hω
    exact (ENNReal.ofReal_le_iff_le_toReal htop).mp hω
  exact ⟨hnorm.mono fun _ h ↦ (le_abs_self _).trans h,
    hnorm.mono fun _ h ↦ neg_le_of_abs_le h⟩

private lemma memLp_top_mono_ac {f : Ω → ℝ} {ν : Measure Ω} (hf : MemLp f ∞ μ) (hνμ : ν ≪ μ) :
    MemLp f ∞ ν := by
  rw [memLp_iff, eLpNorm_exponent_top (hf.aestronglyMeasurable.mono_ac hνμ)]
  exact (eLpNormEssSup_mono_measure f hνμ).trans_lt
    (by rw [← eLpNorm_exponent_top hf.aestronglyMeasurable]; exact hf.eLpNorm_lt_top)

private lemma coe_sSup_eq_sSup_image {S : Set ℝ} (hS_ne : S.Nonempty) {C : ℝ}
    (hS_upper : ∀ y ∈ S, y ≤ C) :
    ((sSup S : ℝ) : EReal) = sSup (Real.toEReal '' S) := by
  have hS_bdd : BddAbove S := ⟨C, hS_upper⟩
  refine le_antisymm ?_ (sSup_le <| by
    rintro _ ⟨y, hy, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (le_csSup hS_bdd hy))
  have h_mem : ∀ y ∈ S, (y : EReal) ≤ sSup (Real.toEReal '' S) := fun y hy ↦
    le_sSup ⟨y, hy, rfl⟩
  have h_ne_top : sSup (Real.toEReal '' S) ≠ ⊤ :=
    ((sSup_le <| by
      rintro _ ⟨y, hy, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (hS_upper y hy)).trans_lt (EReal.coe_lt_top C)).ne
  have h_ne_bot : sSup (Real.toEReal '' S) ≠ ⊥ := by
    obtain ⟨y₀, hy₀⟩ := hS_ne
    exact ((EReal.bot_lt_coe y₀).trans_le (h_mem y₀ hy₀)).ne'
  rw [← EReal.coe_toReal h_ne_top h_ne_bot]
  refine EReal.coe_le_coe_iff.mpr (csSup_le hS_ne fun y hy ↦ ?_)
  have h_le := h_mem y hy
  rw [← EReal.coe_toReal h_ne_top h_ne_bot] at h_le
  exact EReal.coe_le_coe_iff.mp h_le

private lemma essSup_coe_real_ereal [NeZero μ] {f : Ω → ℝ} {C : ℝ}
    (hC_le : ∀ᵐ ω ∂μ, f ω ≤ C) (hC_ge : ∀ᵐ ω ∂μ, -C ≤ f ω) :
    essSup (fun ω ↦ (f ω : EReal)) μ = ((essSup f μ : ℝ) : EReal) := by
  let g : Ω → EReal := fun ω ↦ (f ω : EReal)
  have hb : IsBoundedUnder (· ≤ ·) (ae μ) f := ⟨C, hC_le⟩
  have h_cobdd : IsCoboundedUnder (· ≤ ·) (ae μ) f := by
    refine ⟨-C, fun b hfb ↦ ?_⟩
    obtain ⟨ω, h1, h2⟩ := (hC_ge.and hfb).exists
    exact h1.trans h2
  have h_g_le : essSup g μ ≤ ((essSup f μ : ℝ) : EReal) :=
    essSup_le_of_ae_le ((essSup f μ : ℝ) : EReal)
      ((ae_le_essSup hb).mono fun _ h ↦ EReal.coe_le_coe_iff.mpr h)
  have h_g_ge : (-C : EReal) ≤ essSup g μ := by
    rw [← essSup_const' (-C : EReal) (μ := μ)]
    exact essSup_mono_ae (hC_ge.mono fun _ h ↦ EReal.coe_le_coe_iff.mpr h)
  have hg_ne_top : essSup g μ ≠ ⊤ :=
    ((essSup_le_of_ae_le (C : EReal) (hC_le.mono fun _ h ↦ EReal.coe_le_coe_iff.mpr h)).trans_lt
      (EReal.coe_lt_top C)).ne
  have hg_ne_bot : essSup g μ ≠ ⊥ := ((EReal.bot_lt_coe (-C)).trans_le h_g_ge).ne'
  have hf_le_g : essSup f μ ≤ (essSup g μ).toReal := by
    refine essSup_le_of_ae_le (essSup g μ).toReal ?_ h_cobdd
    filter_upwards [ae_le_essSup (f := g) (μ := μ)] with ω hω
    rw [← EReal.coe_toReal hg_ne_top hg_ne_bot] at hω
    exact EReal.coe_le_coe_iff.mp hω
  refine le_antisymm h_g_le ?_
  rw [← EReal.coe_toReal hg_ne_top hg_ne_bot]
  exact EReal.coe_le_coe_iff.mpr hf_le_g

/-- **Variational representation of `essSup` for bounded real-valued functions**: on a probability
space `(Ω, μ)`, if `f : Ω → ℝ` lies in `L^∞(μ)`, then `essSup f μ` equals the supremum of
`∫ ω, f ω ∂ν` over all probability measures `ν ≪ μ`. -/
theorem sSup_integral_absCont_eq_essSup [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : MemLp f ∞ μ) :
    sSup {∫ ω, f ω ∂ν | (ν : Measure Ω) (_ : IsProbabilityMeasure ν) (_ : ν ≪ μ)} =
      essSup f μ := by
  set C : ℝ := (eLpNormEssSup f μ).toReal
  obtain ⟨hC_le, hC_ge⟩ := memLp_top_bounds hf
  let g : Ω → EReal := fun ω ↦ (f ω : EReal)
  have hg_meas : AEMeasurable g μ := hf.aestronglyMeasurable.aemeasurable.coe_real_ereal
  have hM : ∃ M : ℝ, ∀ᵐ ω ∂μ, g ω ≤ (M : EReal) :=
    ⟨C, hC_le.mono fun _ h ↦ EReal.coe_le_coe_iff.mpr h⟩
  let Sℝ : Set ℝ :=
    {∫ ω, f ω ∂ν | (ν : Measure Ω) (_ : IsProbabilityMeasure ν) (_ : ν ≪ μ)}
  let SE : Set EReal :=
    {eIntegral ν g | (ν : Measure Ω) (_ : IsProbabilityMeasure ν) (_ : ν ≪ μ)}
  have hf_int_ac : ∀ ν : Measure Ω, IsProbabilityMeasure ν → ν ≪ μ → Integrable f ν :=
    fun ν _ hνμ ↦ (memLp_top_mono_ac hf hνμ).integrable le_top
  have hSℝ_ne : Sℝ.Nonempty :=
    ⟨∫ ω, f ω ∂μ, μ, inferInstance, Measure.AbsolutelyContinuous.rfl, rfl⟩
  have hSℝ_upper : ∀ y ∈ Sℝ, y ≤ C := by
    rintro _ ⟨ν, hν_prob, hνμ, rfl⟩
    simpa [measure_univ] using
      integral_mono_ae (hf_int_ac ν hν_prob hνμ) (integrable_const C) (hνμ hC_le)
  have hSE_eq : SE = Real.toEReal '' Sℝ := by
    ext x
    constructor
    · rintro ⟨ν, hν_prob, hνμ, rfl⟩
      exact ⟨∫ ω, f ω ∂ν, ⟨ν, hν_prob, hνμ, rfl⟩, (eIntegral_coe (hf_int_ac ν hν_prob hνμ)).symm⟩
    · rintro ⟨y, ⟨ν, hν_prob, hνμ, rfl⟩, rfl⟩
      exact ⟨ν, hν_prob, hνμ, eIntegral_coe (hf_int_ac ν hν_prob hνμ)⟩
  have h_sSup_coe : ((sSup Sℝ : ℝ) : EReal) = sSup SE := by
    rw [hSE_eq]
    exact coe_sSup_eq_sSup_image hSℝ_ne hSℝ_upper
  exact EReal.coe_eq_coe_iff.mp (h_sSup_coe.trans
    ((sSup_eIntegral_absCont_eq_essSup hg_meas hM).trans (essSup_coe_real_ereal hC_le hC_ge)))

/-- **Penalized variational representation of `essSup`**: on a probability space `(Ω, μ)`, for
`f ∈ L^∞(μ)` and an `AEMeasurable` penalty `I : Ω → ℝ≥0∞`,
`sSup {((∫ ω, f ω ∂ν : ℝ) : EReal) - ((∫⁻ ω, I ω ∂ν : ℝ≥0∞) : EReal) | ν ≪ μ}` equals
`essSup (fun ω ↦ (f ω : EReal) - (I ω : EReal)) μ`. -/
theorem sSup_sub_lintegral_absCont_eq_essSup [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : MemLp f ∞ μ) {I : Ω → ℝ≥0∞} (hI : AEMeasurable I μ) :
    sSup {((∫ ω, f ω ∂ν : ℝ) : EReal) - ((∫⁻ ω, I ω ∂ν : ℝ≥0∞) : EReal) |
      (ν : Measure Ω) (_ : IsProbabilityMeasure ν) (_ : ν ≪ μ)} =
      essSup (fun ω ↦ (f ω : EReal) - (I ω : EReal)) μ := by
  set C : ℝ := (eLpNormEssSup f μ).toReal
  have hC_le : ∀ᵐ ω ∂μ, f ω ≤ C := (memLp_top_bounds hf).1
  let g : Ω → EReal := fun ω ↦ (f ω : EReal) - (I ω : EReal)
  have hg_meas : AEMeasurable g μ :=
    hf.aestronglyMeasurable.aemeasurable.coe_real_ereal.sub hI.coe_ereal_ennreal
  have hM : ∃ M : ℝ, ∀ᵐ ω ∂μ, g ω ≤ (M : EReal) := by
    refine ⟨C, hC_le.mono fun ω hω ↦ ?_⟩
    calc
      (f ω : EReal) - (I ω : EReal) ≤ (f ω : EReal) - 0 :=
        EReal.sub_le_sub le_rfl (EReal.coe_ennreal_nonneg _)
      _ = (f ω : EReal) := sub_zero _
      _ ≤ (C : EReal) := EReal.coe_le_coe_iff.mpr hω
  have hset : {((∫ ω, f ω ∂ν : ℝ) : EReal) - ((∫⁻ ω, I ω ∂ν : ℝ≥0∞) : EReal) |
      (ν : Measure Ω) (_ : IsProbabilityMeasure ν) (_ : ν ≪ μ)} =
      {eIntegral ν g | (ν : Measure Ω) (_ : IsProbabilityMeasure ν) (_ : ν ≪ μ)} := by
    ext x
    constructor <;> rintro ⟨ν, hν_prob, hνμ, rfl⟩
    · exact ⟨ν, hν_prob, hνμ,
        eIntegral_coe_sub_coe ((memLp_top_mono_ac hf hνμ).integrable le_top) (hI.mono_ac hνμ)⟩
    · exact ⟨ν, hν_prob, hνμ,
        (eIntegral_coe_sub_coe ((memLp_top_mono_ac hf hνμ).integrable le_top)
          (hI.mono_ac hνμ)).symm⟩
  rw [hset]
  exact sSup_eIntegral_absCont_eq_essSup hg_meas hM

end Variational

/-! ### 3. Limiting $L^n$-Norm Identity -/

section LpNormEssSup

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private lemma tendsto_ennreal_rpow_one_div_add_one {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc_top : c ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ c ^ (1 / (n + 1 : ℝ))) atTop (𝓝 1) := by
  lift c to ℝ≥0 using hc_top
  have hc0' : c ≠ 0 := by simpa using hc0
  have h_nn : Tendsto (fun n : ℕ ↦ c ^ (1 / (n + 1 : ℝ))) atTop (𝓝 (c ^ (0 : ℝ))) :=
    (NNReal.continuousAt_rpow (.inl hc0')).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat)
  rw [NNReal.rpow_zero] at h_nn
  refine (ENNReal.continuous_coe.continuousAt.tendsto.comp h_nn).congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [ENNReal.coe_rpow_of_nonneg c (by positivity)]

private lemma ennreal_mul_pow_rpow_one_div (x m : ℝ≥0∞) (n : ℕ) :
    (x ^ (n + 1) * m) ^ (1 / (n + 1 : ℝ)) = x * m ^ (1 / (n + 1 : ℝ)) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul, Nat.cast_add, Nat.cast_one,
    mul_one_div_cancel (by positivity : (n : ℝ) + 1 ≠ 0), ENNReal.rpow_one]

/-- **Limiting $L^n$-norm identity for `ℝ≥0∞`-valued functions**: on any finite measure space
`(Ω, μ)` (including `μ = 0`), for any `μ`-a.e. measurable `f : Ω → ℝ≥0∞`, the $(n+1)$-th power
means `(∫⁻ ω, f ω ^ (n + 1) ∂μ) ^ (1 / (n + 1 : ℝ))` converge to `essSup f μ` as `n → ∞`. -/
theorem tendsto_rpow_lintegral_pow_eq_essSup [IsFiniteMeasure μ] {f : Ω → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    Tendsto (fun n : ℕ ↦ (∫⁻ ω, f ω ^ (n + 1) ∂μ) ^ (1 / (n + 1 : ℝ))) atTop
      (𝓝 (essSup f μ)) := by
  by_cases hμ : μ = 0
  · subst hμ
    simp only [essSup_measure_zero, lintegral_zero_measure]
    have h0 : (fun n : ℕ ↦ (0 : ℝ≥0∞) ^ (1 / (n + 1 : ℝ))) = fun _ ↦ 0 := funext fun n ↦
      ENNReal.zero_rpow_of_pos (by positivity)
    rw [h0]
    exact tendsto_const_nhds
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨c, hac, hc_ess⟩ := exists_between ha
    have hc_top : c ≠ ⊤ := (hc_ess.trans_le le_top).ne
    let f' : Ω → ℝ≥0∞ := hf.mk f
    have hf_eq : f =ᵐ[μ] f' := hf.ae_eq_mk
    let A : Set Ω := {ω | c < f' ω}
    have hA_ne : μ A ≠ 0 := by
      intro hA0
      have hg'_le : ∀ᵐ ω ∂μ, f' ω ≤ c := by rw [ae_iff]; simpa [A, not_le] using hA0
      exact hc_ess.not_ge (essSup_le_of_ae_le c
        (by filter_upwards [hf_eq, hg'_le] with ω h1 h2; exact h1 ▸ h2))
    have h_lower : ∀ n : ℕ, c * (μ A) ^ (1 / (n + 1 : ℝ)) ≤
        (∫⁻ ω, f ω ^ (n + 1) ∂μ) ^ (1 / (n + 1 : ℝ)) := fun n ↦ by
      have h_int : c ^ (n + 1) * μ A ≤ ∫⁻ ω, f ω ^ (n + 1) ∂μ := calc
        c ^ (n + 1) * μ A = ∫⁻ _ in A, c ^ (n + 1) ∂μ := (setLIntegral_const A _).symm
        _ ≤ ∫⁻ ω in A, f' ω ^ (n + 1) ∂μ :=
          setLIntegral_mono (hf.measurable_mk.pow_const (n + 1))
            fun ω hω ↦ pow_le_pow_left' (mem_ofPred_eq.mp hω).le (n + 1)
        _ ≤ ∫⁻ ω, f' ω ^ (n + 1) ∂μ := setLIntegral_le_lintegral _ _
        _ = ∫⁻ ω, f ω ^ (n + 1) ∂μ :=
          lintegral_congr_ae (hf_eq.mono fun _ hω ↦ by dsimp only; rw [hω])
      simpa only [ennreal_mul_pow_rpow_one_div] using
        ENNReal.rpow_le_rpow h_int (by positivity : (0 : ℝ) ≤ 1 / (n + 1 : ℝ))
    have h_lim := ENNReal.Tendsto.const_mul
      (tendsto_ennreal_rpow_one_div_add_one hA_ne (measure_ne_top μ A)) (Or.inr hc_top)
    rw [mul_one] at h_lim
    exact (h_lim.eventually (eventually_gt_nhds hac)).mono fun n hn ↦ hn.trans_le (h_lower n)
  · intro b hb
    have hess_top : essSup f μ ≠ ⊤ := (hb.trans_le le_top).ne
    have h_upper : ∀ n : ℕ, (∫⁻ ω, f ω ^ (n + 1) ∂μ) ^ (1 / (n + 1 : ℝ)) ≤
        essSup f μ * (μ univ) ^ (1 / (n + 1 : ℝ)) := fun n ↦ by
      have h_int : ∫⁻ ω, f ω ^ (n + 1) ∂μ ≤ (essSup f μ) ^ (n + 1) * μ univ :=
        (lintegral_mono_ae ((ENNReal.ae_le_essSup f).mono fun _ hω ↦
          pow_le_pow_left' hω (n + 1))).trans_eq (lintegral_const _)
      simpa only [ennreal_mul_pow_rpow_one_div] using
        ENNReal.rpow_le_rpow h_int (by positivity : (0 : ℝ) ≤ 1 / (n + 1 : ℝ))
    have h_lim := ENNReal.Tendsto.const_mul (tendsto_ennreal_rpow_one_div_add_one
      (Measure.measure_univ_ne_zero.mpr hμ) (measure_ne_top μ univ)) (Or.inr hess_top)
    rw [mul_one] at h_lim
    exact (h_lim.eventually (eventually_lt_nhds hb)).mono fun n hn ↦ (h_upper n).trans_lt hn

/-- **Limiting $L^n$-norm identity for nonnegative bounded real-valued functions**: on any
nontrivial finite measure space `(Ω, μ)`, if `f : Ω → ℝ` is `μ`-a.e. nonnegative and lies in
`L^∞(μ)`, then `(∫ ω, f ω ^ (n + 1) ∂μ) ^ (1 / (n + 1 : ℝ))` converges to `essSup f μ` as
`n → ∞`. -/
theorem tendsto_rpow_integral_pow_eq_essSup [IsFiniteMeasure μ] [NeZero μ] {f : Ω → ℝ}
    (hf_nonneg : ∀ᵐ ω ∂μ, 0 ≤ f ω) (hf : MemLp f ∞ μ) :
    Tendsto (fun n : ℕ ↦ (∫ ω, f ω ^ (n + 1) ∂μ) ^ (1 / (n + 1 : ℝ))) atTop
      (𝓝 (essSup f μ)) := by
  set C : ℝ := (eLpNormEssSup f μ).toReal
  obtain ⟨hC_le, hC_ge⟩ := memLp_top_bounds hf
  have h_bdd : IsBoundedUnder (· ≤ ·) (ae μ) f := ⟨C, hC_le⟩
  have h_cobdd : IsCoboundedUnder (· ≤ ·) (ae μ) f := by
    refine ⟨-C, fun b hb ↦ ?_⟩
    obtain ⟨ω, h1, h2⟩ := (hC_ge.and hb).exists
    exact h1.trans h2
  have h_ess_nn : 0 ≤ essSup f μ := by
    obtain ⟨ω, h1, h2⟩ := (hf_nonneg.and (ae_le_essSup h_bdd)).exists
    exact h1.trans h2
  let g : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (f ω)
  have h_tend_enn := tendsto_rpow_lintegral_pow_eq_essSup
    hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [← ENNReal.ofReal_essSup h_cobdd h_bdd] at h_tend_enn
  have h_toReal := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h_tend_enn
  rw [ENNReal.toReal_ofReal h_ess_nn] at h_toReal
  refine h_toReal.congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  have h_int_eq : ∫ ω, f ω ^ (n + 1) ∂μ = (∫⁻ ω, g ω ^ (n + 1) ∂μ).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (hf_nonneg.mono fun _ h ↦ pow_nonneg h _)
      (hf.aestronglyMeasurable.pow (n + 1))]
    congr 1
    exact lintegral_congr_ae (hf_nonneg.mono fun _ hω ↦ ENNReal.ofReal_pow hω (n + 1))
  rw [h_int_eq, ENNReal.toReal_rpow]

end LpNormEssSup

end MeasureTheory
