module

public import PaperLib.MeasureTheory.Function.Lp.Dual

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Köthe / Hölder Multiplier Duality for `Lᵖ(μ)` Spaces

Let `(α, μ)` be a `σ`-finite measure space, let `𝕜` be `ℝ` or `ℂ` (`[RCLike 𝕜]`), and let
`q, q' ∈ [1, ∞]` be Hölder conjugate exponents (`1 / q + 1 / q' = 1`). By Hölder's inequality,
every `lam ∈ L^{q'}(μ)` defines a pointwise multiplier `f ↦ f * lam` mapping `L^q(μ)` into `L¹(μ)`.

Conversely, suppose `lam : α → 𝕜` multiplies every `f ∈ L^q(μ)` into an integrable function
`f * lam ∈ L¹(μ)`. On an arbitrary measure space and for every `1 ≤ q ≤ ∞`, extracting almost
everywhere convergent subsequences from `L^q`- and `L¹`-convergent sequences shows that the
multiplication map `f ↦ f * lam` has sequentially closed graph in `L^q(μ) × L¹(μ)`. By the Banach
closed graph theorem, it upgrades to a continuous linear operator
`MeasureTheory.mulRightL1CLM : Lp 𝕜 q μ →L[𝕜] Lp 𝕜 1 μ`.

When `μ` is `σ`-finite:
* For `1 ≤ q < ∞`, composing `MeasureTheory.mulRightL1CLM` with the Bochner integral
  `L¹(μ) →L[𝕜] 𝕜` produces a continuous linear functional `Φ ∈ (L^q(μ))*` satisfying
  `Φ f = ∫ x, f x * lam x ∂μ`. Applying `MeasureTheory.Lp.dualEquivOfHolderConjugate` yields a
  representing density `h ∈ L^{q'}(μ)` whose set integrals agree with those of `lam` on all
  finite-measure measurable sets, forcing `lam =ᵐ[μ] h` and hence `MemLp lam q' μ` with operator
  norm `‖mulRightL1CLM h‖ = (eLpNorm lam q' μ).toReal`.
* For `q = ∞` (`q' = 1`), testing against the constant function `1 ∈ L^∞(μ)` yields
  `Integrable lam μ` and hence `MemLp lam 1 μ` directly, even though `(L^∞(μ))*` strictly contains
  `L¹(μ)` on infinite spaces.

In particular, on a finite measure space `(α, μ)`, `MemLp lam q' μ` is equivalent to
`MemLp lam 1 μ` together with integrability of `f * lam` for all `f ∈ L^q(μ)`, and for a class
`lam : Lp 𝕜 1 μ`, membership `(lam : α →ₘ[μ] 𝕜) ∈ Lp 𝕜 q' μ` is equivalent to integrability of
`f * lam` for all `f : Lp 𝕜 q μ`.

## Main declarations

* `MeasureTheory.integrable_mul_of_memLp_conj`: Hölder integrability of `f * lam` for
  `MemLp lam q' μ` and `MemLp f q μ`.
* `MeasureTheory.mulRightL1LinearMap`, `MeasureTheory.mulRightL1LinearMap_def`,
  `MeasureTheory.coeFn_mulRightL1LinearMap`, `MeasureTheory.continuous_mulRightL1LinearMap`,
  `MeasureTheory.mulRightL1CLM`, `MeasureTheory.mulRightL1CLM_def`,
  `MeasureTheory.coe_mulRightL1CLM`, `MeasureTheory.coeFn_mulRightL1CLM`,
  `MeasureTheory.integral_mulRightL1CLM`:
  the bounded linear multiplication operator `Lp 𝕜 q μ →L[𝕜] Lp 𝕜 1 μ` obtained via the closed
  graph theorem.
* `MeasureTheory.memLp_conj_of_forall_integrable_mul`,
  `MeasureTheory.memLp_conj_of_forall_lintegral_enorm_mul_lt_top`,
  `MeasureTheory.norm_mulRightL1CLM`:
  Köthe multiplier converse `MemLp lam q' μ` on `σ`-finite measure spaces for all Hölder conjugate
  pairs `q, q' ∈ [1, ∞]` and isometric identity `‖mulRightL1CLM h‖ = (eLpNorm lam q' μ).toReal`.
* `MeasureTheory.memLp_conj_iff_forall_integrable_mul_of_sigmaFinite`,
  `MeasureTheory.memLp_conj_iff_forall_integrable_mul`,
  `MeasureTheory.mem_Lp_conj_iff_forall_integrable_mul`,
  `MeasureTheory.mem_Lp_conj_iff_forall_memLp_integrable_mul`:
  two-sided characterizations of `MemLp lam q' μ` and `(lam : α →ₘ[μ] 𝕜) ∈ Lp 𝕜 q' μ` on
  `σ`-finite and finite measure spaces.
* `MeasureTheory.mulRightL1CLM_restrict_Icc_witness`,
  `MeasureTheory.exists_memLp_two_not_integrable_mul_rpow_Ioc`,
  `MeasureTheory.not_memLp_one_const_volume_witness`,
  `MeasureTheory.exists_not_memLp_of_forall_integrable_mul_top_measure`:
  concrete non-degenerate interval witness (`‖M_x‖ = √(1/3)` on `[0, 1]`), singular power
  sharpness witness `x^(-1/2) ∈ L¹(0, 1] \ L²(0, 1]`, and sharpness counterexamples for finite
  measure and `σ`-finiteness.
-/

@[expose] public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Hölder Integrability of Products -/

section HolderIntegrable

/-- If `lam ∈ L^{q'}(μ)` and `f ∈ L^q(μ)` for Hölder conjugate exponents `q` and `q'`, then the
pointwise product `x ↦ f x * lam x` is `μ`-integrable. -/
theorem integrable_mul_of_memLp_conj {α 𝕜 : Type*} [NormedRing 𝕜] [MeasurableSpace α]
    {μ : Measure α} {q q' : ℝ≥0∞} [q.HolderConjugate q'] {lam f : α → 𝕜}
    (hlam : MemLp lam q' μ) (hf : MemLp f q μ) :
    Integrable (fun x ↦ f x * lam x) μ :=
  hf.integrable_mul hlam

end HolderIntegrable

/-! ### Closed-Graph Boundedness of Pointwise Multiplication `L^q(μ) → L¹(μ)` -/

section ClosedGraphMultiplier

section LinearMap

variable {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] {μ : Measure α}
  {q : ℝ≥0∞} {lam : α → 𝕜}

/-- Linear map `Lp 𝕜 q μ →ₗ[𝕜] Lp 𝕜 1 μ` sending `f` to the `L¹(μ)` equivalence class of
`x ↦ f x * lam x` when pointwise multiplication by `lam` maps `L^q(μ)` into `L¹(μ)`. -/
def mulRightL1LinearMap
    (h : ∀ f : α → 𝕜, MemLp f q μ → Integrable (fun x ↦ f x * lam x) μ) :
    Lp 𝕜 q μ →ₗ[𝕜] Lp 𝕜 1 μ where
  toFun f := (memLp_one_iff_integrable.mpr (h f (Lp.memLp f))).toLp (fun x ↦ (f : α → 𝕜) x * lam x)
  map_add' f₁ f₂ := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    filter_upwards [Lp.coeFn_add f₁ f₂] with x hx
    simp only [Pi.add_apply, hx, add_mul]
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    filter_upwards [Lp.coeFn_smul c f] with x hx
    simp only [Pi.smul_apply, hx, smul_eq_mul, mul_assoc]

/-- Definitional evaluation of `mulRightL1LinearMap`. -/
theorem mulRightL1LinearMap_def
    (h : ∀ f : α → 𝕜, MemLp f q μ → Integrable (fun x ↦ f x * lam x) μ) (f : Lp 𝕜 q μ) :
    mulRightL1LinearMap h f =
      (memLp_one_iff_integrable.mpr (h f (Lp.memLp f))).toLp (fun x ↦ (f : α → 𝕜) x * lam x) :=
  rfl

/-- `mulRightL1LinearMap h f` agrees `μ`-almost everywhere with `x ↦ f x * lam x`. -/
theorem coeFn_mulRightL1LinearMap
    (h : ∀ f : α → 𝕜, MemLp f q μ → Integrable (fun x ↦ f x * lam x) μ) (f : Lp 𝕜 q μ) :
    (mulRightL1LinearMap h f : α → 𝕜) =ᵐ[μ] fun x ↦ f x * lam x :=
  (memLp_one_iff_integrable.mpr (h f (Lp.memLp f))).coeFn_toLp

end LinearMap

section ContinuousLinearMap

variable {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] {μ : Measure α}
  {q : ℝ≥0∞} [Fact (1 ≤ q)] {lam : α → 𝕜}

/-- Pointwise multiplication `mulRightL1LinearMap h : Lp 𝕜 q μ →ₗ[𝕜] Lp 𝕜 1 μ` is continuous by
the sequential Banach closed graph theorem. -/
theorem continuous_mulRightL1LinearMap
    (h : ∀ f : α → 𝕜, MemLp f q μ → Integrable (fun x ↦ f x * lam x) μ) :
    Continuous (mulRightL1LinearMap h) := by
  refine LinearMap.continuous_of_seq_closed_graph _ fun u f g hu hMu ↦ ?_
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hMu.comp hφ_mono.tendsto_atTop)).exists_seq_tendsto_ae
  have hsub_ae : ∀ᵐ x ∂μ, ∀ k : ℕ,
      (mulRightL1LinearMap h (u (φ (ψ k))) : α → 𝕜) x = (u (φ (ψ k)) : α → 𝕜) x * lam x :=
    ae_all_iff.mpr fun k ↦ coeFn_mulRightL1LinearMap h (u (φ (ψ k)))
  refine Lp.ext ?_
  filter_upwards [hφ_ae, hψ_ae, hsub_ae, coeFn_mulRightL1LinearMap h f] with x hxu hxMu hxk hxf
  have hlim_mul : Tendsto (fun k ↦ (u (φ (ψ k)) : α → 𝕜) x * lam x) atTop (𝓝 (f x * lam x)) :=
    (hxu.comp hψ_mono.tendsto_atTop).mul_const (lam x)
  have hlim_g : Tendsto (fun k ↦ (u (φ (ψ k)) : α → 𝕜) x * lam x) atTop (𝓝 (g x)) := by
    simpa only [Function.comp_apply, hxk] using hxMu
  exact (tendsto_nhds_unique hlim_g hlim_mul).trans hxf.symm

/-- Continuous linear multiplication operator `Lp 𝕜 q μ →L[𝕜] Lp 𝕜 1 μ` sending `f` to `f * lam`,
constructed from pointwise integrability via the Banach closed graph theorem. -/
def mulRightL1CLM
    (h : ∀ f : α → 𝕜, MemLp f q μ → Integrable (fun x ↦ f x * lam x) μ) :
    Lp 𝕜 q μ →L[𝕜] Lp 𝕜 1 μ where
  toLinearMap := mulRightL1LinearMap h
  cont := continuous_mulRightL1LinearMap h

/-- Definitional unfolding of `mulRightL1CLM`. -/
theorem mulRightL1CLM_def
    (h : ∀ f : α → 𝕜, MemLp f q μ → Integrable (fun x ↦ f x * lam x) μ) :
    mulRightL1CLM h = ⟨mulRightL1LinearMap h, continuous_mulRightL1LinearMap h⟩ :=
  rfl

@[simp, grind =]
theorem coe_mulRightL1CLM
    (h : ∀ f : α → 𝕜, MemLp f q μ → Integrable (fun x ↦ f x * lam x) μ) :
    (mulRightL1CLM h : Lp 𝕜 q μ →ₗ[𝕜] Lp 𝕜 1 μ) = mulRightL1LinearMap h :=
  rfl

/-- `mulRightL1CLM h f` agrees `μ`-almost everywhere with `x ↦ f x * lam x`. -/
theorem coeFn_mulRightL1CLM
    (h : ∀ f : α → 𝕜, MemLp f q μ → Integrable (fun x ↦ f x * lam x) μ) (f : Lp 𝕜 q μ) :
    (mulRightL1CLM h f : α → 𝕜) =ᵐ[μ] fun x ↦ f x * lam x :=
  coeFn_mulRightL1LinearMap h f

/-- The Bochner integral of `mulRightL1CLM h f` equals `∫ x, f x * lam x ∂μ`. -/
@[simp, grind =]
theorem integral_mulRightL1CLM
    (h : ∀ f : α → 𝕜, MemLp f q μ → Integrable (fun x ↦ f x * lam x) μ) (f : Lp 𝕜 q μ) :
    ∫ x, mulRightL1CLM h f x ∂μ = ∫ x, f x * lam x ∂μ :=
  integral_congr_ae (coeFn_mulRightL1CLM h f)

end ContinuousLinearMap

end ClosedGraphMultiplier

/-! ### Köthe Multiplier Duality on `σ`-Finite and Finite Measure Spaces -/

section MultiplierDuality

variable {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] {μ : Measure α}

/-- **Köthe / Hölder multiplier duality (converse)**: on a `σ`-finite measure space, if `q` and
`q'` are Hölder conjugate exponents in `[1, ∞]` and `lam : α → 𝕜` multiplies every `f ∈ L^q(μ)`
into an integrable function `f * lam ∈ L¹(μ)`, then `lam ∈ L^{q'}(μ)`. -/
theorem memLp_conj_of_forall_integrable_mul [SigmaFinite μ] {q q' : ℝ≥0∞} [q.HolderConjugate q']
    {lam : α → 𝕜} (h : ∀ f : α → 𝕜, MemLp f q μ → Integrable (fun x ↦ f x * lam x) μ) :
    MemLp lam q' μ := by
  rcases eq_or_ne q ∞ with rfl | hq_top
  · obtain rfl : q' = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q').mp rfl
    have h1 : Integrable (fun x ↦ (1 : 𝕜) * lam x) μ := h (fun _ ↦ 1) (memLp_top_const 1)
    simpa only [one_mul, memLp_one_iff_integrable] using h1
  · have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q q'⟩
    have : Fact (1 ≤ q') := ⟨ENNReal.HolderConjugate.one_le q' q⟩
    let M : Lp 𝕜 q μ →L[𝕜] Lp 𝕜 1 μ := mulRightL1CLM h
    let Φ : StrongDual 𝕜 (Lp 𝕜 q μ) := (L1.integralCLM' 𝕜).comp M
    have hΦ_apply (f : Lp 𝕜 q μ) : Φ f = ∫ x, f x * lam x ∂μ := by
      change L1.integralCLM' 𝕜 (M f) = ∫ x, f x * lam x ∂μ
      rw [← L1.integral_eq' 𝕜 (M f), L1.integral_eq_integral, integral_mulRightL1CLM]
    let h_rep : Lp 𝕜 q' μ := (Lp.dualEquivOfHolderConjugate 𝕜 μ q' q hq_top).symm Φ
    have h_pair (f : Lp 𝕜 q μ) : ∫ x, h_rep x * f x ∂μ = ∫ x, f x * lam x ∂μ := by
      rw [← hΦ_apply f]
      exact Lp.integral_dualEquivOfHolderConjugate_symm_mul hq_top Φ f
    have hlam_int_fin : ∀ s, MeasurableSet s → μ s < ∞ → IntegrableOn lam s μ := by
      intro s hs hμs
      have hind : MemLp (s.indicator fun _ ↦ (1 : 𝕜)) q μ :=
        memLp_indicator_const q hs.nullMeasurableSet 1 (Or.inr hμs.ne)
      have hint := h _ hind
      have heq : (fun x ↦ s.indicator (fun _ ↦ (1 : 𝕜)) x * lam x) = s.indicator lam := by
        ext x
        by_cases hxs : x ∈ s <;> simp [hxs]
      rwa [heq, integrable_indicator_iff hs] at hint
    have hrep_int_fin : ∀ s, MeasurableSet s → μ s < ∞ → IntegrableOn h_rep s μ := by
      intro s hs hμs
      have hind : MemLp (s.indicator fun _ ↦ (1 : 𝕜)) q μ :=
        memLp_indicator_const q hs.nullMeasurableSet 1 (Or.inr hμs.ne)
      have hint := integrable_mul_of_memLp_conj (Lp.memLp h_rep) hind
      have heq : (fun x ↦ s.indicator (fun _ ↦ (1 : 𝕜)) x * (h_rep : α → 𝕜) x) =
          s.indicator h_rep := by
        ext x
        by_cases hxs : x ∈ s <;> simp [hxs]
      rwa [heq, integrable_indicator_iff hs] at hint
    have hset_eq : ∀ s, MeasurableSet s → μ s < ∞ →
        ∫ x in s, lam x ∂μ = ∫ x in s, h_rep x ∂μ := by
      intro s hs hμs
      let ind : Lp 𝕜 q μ := indicatorConstLp q hs hμs.ne (1 : 𝕜)
      have h1 : ∫ x, h_rep x * ind x ∂μ = ∫ x in s, h_rep x ∂μ := by
        have hp := Lp.toDual_indicatorConstLp (q' := q) h_rep hs hμs.ne (1 : 𝕜)
        rwa [Lp.toDual_apply, mul_one] at hp
      have h2 : ∫ x, ind x * lam x ∂μ = ∫ x in s, lam x ∂μ := by
        rw [← integral_indicator hs]
        refine integral_congr_ae ?_
        filter_upwards [indicatorConstLp_coeFn (p := q) (hs := hs) (hμs := hμs.ne) (c := (1 : 𝕜))]
          with x hx
        dsimp only [ind]
        rw [hx]
        by_cases hxs : x ∈ s <;> simp [hxs]
      exact h2.symm.trans ((h_pair ind).symm.trans h1)
    have hae : lam =ᵐ[μ] h_rep :=
      ae_eq_of_forall_setIntegral_eq_of_sigmaFinite hlam_int_fin hrep_int_fin hset_eq
    exact (Lp.memLp h_rep).ae_eq hae.symm

/-- Variant of `memLp_conj_of_forall_integrable_mul` assuming `AEStronglyMeasurable lam μ` and
finiteness of the lower Lebesgue integral `∫⁻ x, ‖f x * lam x‖ₑ ∂μ < ∞` for all `f ∈ L^q(μ)`. -/
theorem memLp_conj_of_forall_lintegral_enorm_mul_lt_top [SigmaFinite μ] {q q' : ℝ≥0∞}
    [q.HolderConjugate q'] {lam : α → 𝕜} (hlam_meas : AEStronglyMeasurable lam μ)
    (h : ∀ f : α → 𝕜, MemLp f q μ → ∫⁻ x, ‖f x * lam x‖ₑ ∂μ < ∞) :
    MemLp lam q' μ :=
  memLp_conj_of_forall_integrable_mul fun f hf ↦
    ⟨hf.aestronglyMeasurable.mul hlam_meas, h f hf⟩

/-- On a `σ`-finite measure space, the operator norm of `mulRightL1CLM h : Lp 𝕜 q μ →L[𝕜] Lp 𝕜 1 μ`
equals the `L^{q'}(μ)` norm `(eLpNorm lam q' μ).toReal` of the multiplier `lam`. -/
theorem norm_mulRightL1CLM [SigmaFinite μ] {q q' : ℝ≥0∞} [Fact (1 ≤ q)] [q.HolderConjugate q']
    {lam : α → 𝕜} (h : ∀ f : α → 𝕜, MemLp f q μ → Integrable (fun x ↦ f x * lam x) μ) :
    ‖mulRightL1CLM h‖ = (eLpNorm lam q' μ).toReal := by
  have hlam : MemLp lam q' μ := memLp_conj_of_forall_integrable_mul h
  have : Fact (1 ≤ q') := ⟨ENNReal.HolderConjugate.one_le q' q⟩
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun f ↦ ?_
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_mulRightL1CLM h f), mul_comm,
      ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hlam.eLpNorm_lt_top.ne) ?_
    simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (· * ·) 1 continuous_mul
      (ae_of_all _ fun x ↦ by simp) zero_lt_one
  · rw [← Lp.norm_toLp lam hlam, Lp.norm_def]
    have hlow : eLpNorm (hlam.toLp lam) q' μ ≤ ‖mulRightL1CLM h‖ₑ := by
      refine (Lp.memLp (hlam.toLp lam)).eLpNorm_le_of_forall_enorm_integral_mul_le (q' := q)
        fun σ hσ ↦ ?_
      have heq : ∫ x, (hlam.toLp lam : α → 𝕜) x * σ x ∂μ =
          ∫ x, mulRightL1CLM h (hσ.toLp σ) x ∂μ := by
        rw [integral_mulRightL1CLM]
        refine integral_congr_ae ?_
        filter_upwards [hlam.coeFn_toLp, hσ.coeFn_toLp] with x hxlam hxσ
        rw [hxlam, hxσ, mul_comm]
      calc ‖∫ x, (hlam.toLp lam : α → 𝕜) x * σ x ∂μ‖ₑ
          = ‖∫ x, mulRightL1CLM h (hσ.toLp σ) x ∂μ‖ₑ := by rw [heq]
        _ ≤ eLpNorm (mulRightL1CLM h (hσ.toLp σ)) 1 μ :=
            (eNorm_integral_le_lintegral_eNorm _).trans lintegral_eNorm_le_eLpNorm_one
        _ = ‖mulRightL1CLM h (hσ.toLp σ)‖ₑ := (Lp.eNorm_def _).symm
        _ ≤ ‖mulRightL1CLM h‖ₑ * ‖hσ.toLp σ‖ₑ := (mulRightL1CLM h).le_opENorm _
        _ = ‖mulRightL1CLM h‖ₑ * eLpNorm σ q μ := by
            rw [Lp.eNorm_def, eLpNorm_congr_ae hσ.coeFn_toLp]
    have hle := ENNReal.toReal_mono (eNorm_ne_top (x := mulRightL1CLM h)) hlow
    simpa only [toReal_eNorm, eLpNorm_congr_ae hlam.coeFn_toLp] using hle

/-- Two-sided Köthe multiplier characterization on a `σ`-finite measure space: `lam ∈ L^{q'}(μ)` if
and only if `f * lam` is `μ`-integrable for every `f ∈ L^q(μ)`. -/
theorem memLp_conj_iff_forall_integrable_mul_of_sigmaFinite [SigmaFinite μ] {q q' : ℝ≥0∞}
    [q.HolderConjugate q'] {lam : α → 𝕜} :
    MemLp lam q' μ ↔ ∀ f : α → 𝕜, MemLp f q μ → Integrable (fun x ↦ f x * lam x) μ :=
  ⟨fun hlam _ hf ↦ integrable_mul_of_memLp_conj hlam hf, memLp_conj_of_forall_integrable_mul⟩

/-- Two-sided Köthe / Hölder multiplier characterization on a finite measure space: for Hölder
conjugate exponents `q, q' ∈ [1, ∞]`, `lam ∈ L^{q'}(μ)` if and only if `lam ∈ L¹(μ)` and `f * lam`
is `μ`-integrable for every `f ∈ L^q(μ)`. -/
theorem memLp_conj_iff_forall_integrable_mul [IsFiniteMeasure μ] {q q' : ℝ≥0∞}
    [q.HolderConjugate q'] {lam : α → 𝕜} :
    MemLp lam q' μ ↔
      MemLp lam 1 μ ∧ ∀ f : α → 𝕜, MemLp f q μ → Integrable (fun x ↦ f x * lam x) μ :=
  ⟨fun hlam ↦ ⟨hlam.mono_exponent (ENNReal.HolderConjugate.one_le q' q),
      fun _ hf ↦ integrable_mul_of_memLp_conj hlam hf⟩,
    fun h ↦ memLp_conj_of_forall_integrable_mul h.2⟩

/-- `Lp`-space Köthe multiplier characterization on a `σ`-finite measure space: an `L¹(μ)` class
`lam : Lp 𝕜 1 μ` belongs to the subgroup `Lp 𝕜 q' μ` if and only if `f * lam` is `μ`-integrable for
every `f : Lp 𝕜 q μ`. -/
theorem mem_Lp_conj_iff_forall_integrable_mul [SigmaFinite μ] {q q' : ℝ≥0∞}
    [q.HolderConjugate q'] (lam : Lp 𝕜 1 μ) :
    (lam : α →ₘ[μ] 𝕜) ∈ Lp 𝕜 q' μ ↔
      ∀ f : Lp 𝕜 q μ, Integrable (fun x ↦ f x * lam x) μ := by
  rw [Lp.mem_Lp_iff_memLp, memLp_conj_iff_forall_integrable_mul_of_sigmaFinite (q := q)]
  refine ⟨fun h f ↦ h f (Lp.memLp f), fun h f hf ↦ ?_⟩
  refine (h (hf.toLp f)).congr ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

/-- `Lp`-space Köthe multiplier characterization against `MemLp` test functions: an `L¹(μ)` class
`lam : Lp 𝕜 1 μ` belongs to `Lp 𝕜 q' μ` if and only if `f * lam` is `μ`-integrable for every
`f : α → 𝕜` satisfying `MemLp f q μ`. -/
theorem mem_Lp_conj_iff_forall_memLp_integrable_mul [SigmaFinite μ] {q q' : ℝ≥0∞}
    [q.HolderConjugate q'] (lam : Lp 𝕜 1 μ) :
    (lam : α →ₘ[μ] 𝕜) ∈ Lp 𝕜 q' μ ↔
      ∀ f : α → 𝕜, MemLp f q μ → Integrable (fun x ↦ f x * lam x) μ := by
  rw [Lp.mem_Lp_iff_memLp, memLp_conj_iff_forall_integrable_mul_of_sigmaFinite (q := q)]

end MultiplierDuality

/-! ### Concrete Non-Degenerate Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Concrete finite-measure interval witness: on `[0, 1]` with restricted Lebesgue measure, the
non-constant multiplier `lam(x) = x` belongs to `L²([0, 1])`, multiplies every `f ∈ L²([0, 1])`
into `L¹([0, 1])`, and defines a bounded multiplication operator `L²([0, 1]) →L[ℝ] L¹([0, 1])` of
exact operator norm `√(1 / 3)`. -/
theorem mulRightL1CLM_restrict_Icc_witness :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let lam : ℝ → ℝ := fun x ↦ x
    ∃ h : ∀ f : ℝ → ℝ, MemLp f 2 μ → Integrable (fun x ↦ f x * lam x) μ,
      MemLp lam 2 μ ∧ ‖mulRightL1CLM h‖ = Real.sqrt (1 / 3) := by
  intro μ lam
  have hμ_fin : IsFiniteMeasure μ := by
    have : Fact (volume (Icc (0 : ℝ) 1) < ∞) := ⟨measure_Icc_lt_top⟩
    infer_instance
  have hlam : MemLp lam 2 μ := by
    refine (memLp_top_of_bound measurable_id'.aestronglyMeasurable 1 ?_).mono_exponent le_top
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  refine ⟨fun _ hf ↦ integrable_mul_of_memLp_conj hlam hf, hlam, ?_⟩
  rw [norm_mulRightL1CLM (q' := 2)]
  have h_eLp : eLpNorm lam 2 μ = ENNReal.ofReal (Real.sqrt (1 / 3)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hlam.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div]
    have hlint : ∫⁻ x, ‖lam x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (1 / 3) := by
      have hint : Integrable (fun x : ℝ ↦ x ^ 2) μ := by
        refine (memLp_top_of_bound (measurable_id'.pow_const 2).aestronglyMeasurable 1
          ?_).integrable le_top
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
        nlinarith [hx.1, hx.2]
      have h_eq : ∫⁻ x, ‖lam x‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (∫ x, x ^ 2 ∂μ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ sq_nonneg x)]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx.1, ← Real.rpow_two,
          ENNReal.ofReal_rpow_of_nonneg hx.1 zero_le_two]
      have h_int_sq : ∫ x in (0 : ℝ)..1, x ^ 2 = 1 / 3 := by
        have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x := by
          intro x _
          simpa [show (3 : ℝ) ≠ 0 by norm_num] using (hasDerivAt_pow 3 x).div_const (3 : ℝ)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((continuous_pow 2).intervalIntegrable 0 1)]
        norm_num
      rw [h_eq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        h_int_sq]
    rw [hlint, Real.sqrt_eq_rpow, one_div (2 : ℝ),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  rw [h_eLp, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- Singular power sharpness witness on `(0, 1]`: for `μ = volume.restrict (Ioc 0 1)`, the
function `lam(x) = x ^ (-1 / 2)` belongs to `L¹(μ)` (`lam₁ : Lp ℝ 1 μ`), does not belong to
`L²(μ)`, and therefore fails to multiply every `f ∈ L²(μ)` into an integrable product. -/
theorem exists_memLp_two_not_integrable_mul_rpow_Ioc :
    let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
    let lam : ℝ → ℝ := fun x ↦ x ^ (-(1 / 2 : ℝ))
    MemLp lam 1 μ ∧ ¬ MemLp lam 2 μ ∧
      ∃ f : ℝ → ℝ, MemLp f 2 μ ∧ ¬ Integrable (fun x ↦ f x * lam x) μ := by
  intro μ lam
  have hlam1_int : IntegrableOn lam (Ioc (0 : ℝ) 1) volume := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff
      zero_lt_one]
    norm_num
  have hlam1 : MemLp lam 1 μ := memLp_one_iff_integrable.mpr hlam1_int
  have hnot_lam2 : ¬ MemLp lam 2 μ := by
    intro hlam2
    have hprod : IntegrableOn (fun x ↦ lam x * lam x) (Ioc (0 : ℝ) 1) volume :=
      integrable_mul_of_memLp_conj hlam2 hlam2
    rw [integrableOn_Ioc_iff_integrableOn_Ioo] at hprod
    have hrpow : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioo (0 : ℝ) 1) volume := by
      refine hprod.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
      dsimp only [lam]
      rw [← Real.rpow_add hx.1]
      norm_num
    have hlt : (-1 : ℝ) < -1 := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hrpow
    linarith
  refine ⟨hlam1, hnot_lam2, ?_⟩
  by_contra! hall
  exact hnot_lam2 (memLp_conj_of_forall_integrable_mul (q := 2) hall)

/-- Sharpness of `[IsFiniteMeasure μ]` in `memLp_conj_iff_forall_integrable_mul`: on `(ℝ, volume)`
with `q = 1` and `q' = ∞`, the constant function `1` belongs to `L^∞(volume)` and multiplies every
`f ∈ L¹(volume)` into `L¹(volume)`, yet does not belong to `L¹(volume)`. -/
theorem not_memLp_one_const_volume_witness :
    MemLp (fun _ : ℝ ↦ (1 : ℝ)) ∞ volume ∧
      (∀ f : ℝ → ℝ, MemLp f 1 volume → Integrable (fun x ↦ f x * 1) volume) ∧
      ¬ MemLp (fun _ : ℝ ↦ (1 : ℝ)) 1 volume := by
  refine ⟨memLp_top_const 1, fun f hf ↦ ?_, ?_⟩
  · simpa only [mul_one, ← memLp_one_iff_integrable] using hf
  · intro h1
    have hvol0 : (volume : Measure ℝ) ≠ 0 := fun h0 ↦ by
      have hIcc := congrArg (fun m : Measure ℝ ↦ m (Icc (0 : ℝ) 1)) h0
      simp at hIcc
    have htop := h1.eLpNorm_lt_top
    rw [eLpNorm_const (c := (1 : ℝ)) one_ne_zero hvol0] at htop
    simp at htop

/-- Sharpness of `[SigmaFinite μ]` in `memLp_conj_of_forall_integrable_mul`: on
`(Unit, ∞ • dirac ())`, every `f ∈ L²(μ)` vanishes everywhere, so `lam = 1` trivially multiplies
every `f ∈ L²(μ)` into `L¹(μ)`, yet `lam ∉ L²(μ)`. -/
theorem exists_not_memLp_of_forall_integrable_mul_top_measure :
    let μ : Measure Unit := ∞ • Measure.dirac ()
    let lam : Unit → ℝ := fun _ ↦ 1
    AEStronglyMeasurable lam μ ∧
      (∀ f : Unit → ℝ, MemLp f 2 μ → Integrable (fun x ↦ f x * lam x) μ) ∧
      ¬ MemLp lam 2 μ := by
  intro μ lam
  have htop_univ : μ univ = ∞ := by
    simp [μ]
  have hμ0 : μ ≠ 0 := fun h0 ↦ by simp [h0] at htop_univ
  have hnot_mem : ¬ MemLp lam 2 μ := by
    intro hmem
    have hlt := hmem.eLpNorm_lt_top
    rw [eLpNorm_const (c := (1 : ℝ)) two_ne_zero hμ0] at hlt
    simp [htop_univ] at hlt
  refine ⟨aestronglyMeasurable_const, fun f hf ↦ ?_, hnot_mem⟩
  have hf0 : f () = 0 := by
    by_contra hne
    have hfc : f = fun _ ↦ f () := funext fun u ↦ by cases u; rfl
    have hlt := hf.eLpNorm_lt_top
    rw [hfc, eLpNorm_const (c := f ()) two_ne_zero hμ0] at hlt
    simp [htop_univ, hne] at hlt
  have hprod0 : (fun x ↦ f x * lam x) = 0 := funext fun u ↦ by cases u; simp [hf0]
  rw [hprod0]
  exact integrable_zero _ _ _

end Witnesses

end MeasureTheory

end
