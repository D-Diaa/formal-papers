module

public import PaperLib.Analysis.CoronaCauchyBeltrami.AhlforsBersBeurling

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Complex.Pompeiu.Pointwise

/-!
# Neumann Series Principal Beltrami Maps and `L^∞` / Almost-Everywhere Stability

This module develops the compactly supported Beltrami Neumann-series solver on `L^p(ℂ)`
(`2 < p < ∞`) on top of `PaperLib.Analysis.CoronaCauchyBeltrami.AhlforsBersBeurling`:

- `mulBeltramiCLM`: bounded multiplication operator `M_μ : Lp ℂ p volume →L[ℂ] Lp ℂ p volume` of
  norm `≤ k` for `IsGlobalBeltramiCoeff k μ`.
- `beltramiNeumannInv`: the Neumann inverse `(I - M_μ ∘ B_p)⁻¹` via `Units.oneSub` whenever
  `k * ‖B_p‖ < 1`, with operator norm `≤ (1 - k * ‖B_p‖)⁻¹`.
- `beltramiDensity` and `principalBeltramiMap`: the compactly supported density
  `h_μ = 1_{B(0, R)} * (I - M_μ B_p)⁻¹ μ` and principal map `F^μ(z) = z + T(h_μ)(z)`.
- Quantitative `L^p` bounds (`eLpNorm_beltramiDensity_le`), `L^∞` resolvent Lipschitz continuity
  (`eLpNorm_beltramiDensity_sub_le`), and stability under bounded almost-everywhere convergence
  (`tendsto_beltramiDensity_of_ae_tendsto`, `tendstoUniformly_principalBeltramiMap_of_ae_tendsto`).
-/

@[expose] public section

namespace Complex.AhlforsBers

open MeasureTheory Metric Set Filter Topology Function ContinuousLinearMap
open scoped ENNReal NNReal Real ComplexConjugate

/-- Multiplication by a global `k`-Beltrami coefficient preserves `L^p(ℂ)`. -/
theorem memLp_mul_beltrami {p : ℝ≥0∞} {k : ℝ} {μ : ℂ → ℂ}
    (hμ : IsGlobalBeltramiCoeff k μ) {u : ℂ → ℂ} (hu : MemLp u p volume) :
    MemLp (fun z ↦ μ z * u z) p volume :=
  hμ.memLp_top.fun_mul hu

/-- Bounded multiplication operator `M_μ : Lp ℂ p volume →L[ℂ] Lp ℂ p volume` for a global
`k`-Beltrami coefficient `μ`, with operator norm `≤ k`. -/
noncomputable def mulBeltramiCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℝ} {μ : ℂ → ℂ}
    (hμ : IsGlobalBeltramiCoeff k μ) :
    Lp ℂ p (volume : Measure ℂ) →L[ℂ] Lp ℂ p (volume : Measure ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_mul_beltrami hμ (Lp.memLp u)).toLp (fun z ↦ μ z * u z)
      map_add' := fun u v ↦ by
        apply Lp.ext
        filter_upwards [(memLp_mul_beltrami hμ (Lp.memLp (u + v))).coeFn_toLp,
          Lp.coeFn_add ((memLp_mul_beltrami hμ (Lp.memLp u)).toLp (fun z ↦ μ z * u z))
            ((memLp_mul_beltrami hμ (Lp.memLp v)).toLp (fun z ↦ μ z * v z)),
          (memLp_mul_beltrami hμ (Lp.memLp u)).coeFn_toLp,
          (memLp_mul_beltrami hμ (Lp.memLp v)).coeFn_toLp,
          Lp.coeFn_add u v] with z h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c u ↦ by
        apply Lp.ext
        filter_upwards [(memLp_mul_beltrami hμ (Lp.memLp (c • u))).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mul_beltrami hμ (Lp.memLp u)).toLp (fun z ↦ μ z * u z)),
          (memLp_mul_beltrami hμ (Lp.memLp u)).coeFn_toLp,
          Lp.coeFn_smul c u] with z h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]
        ring }
    k (fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def]
      have hle : eLpNorm (fun z ↦ μ z * u z) p volume ≤
          ENNReal.ofReal k * eLpNorm u p volume := by
        calc eLpNorm (fun z ↦ μ z * u z) p volume
            ≤ eLpNorm (k • (u : ℂ → ℂ)) p volume := by
              refine eLpNorm_mono_ae
                (hμ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)) ?_
              filter_upwards [hμ.ae_norm_le] with z hz
              rw [Pi.smul_apply, norm_mul, norm_smul,
                Real.norm_of_nonneg hμ.isBeltramiCoeff.nonneg]
              exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
          _ = ENNReal.ofReal k * eLpNorm u p volume := by
              rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hμ.isBeltramiCoeff.nonneg]
      have hfin : ENNReal.ofReal k * eLpNorm u p volume ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp u).eLpNorm_lt_top.ne
      have hr := ENNReal.toReal_mono hfin hle
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hμ.isBeltramiCoeff.nonneg] at hr)

/-- Representative of `mulBeltramiCLM hμ u` equals `z ↦ μ z * u z` almost everywhere. -/
theorem coeFn_mulBeltramiCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℝ} {μ : ℂ → ℂ}
    (hμ : IsGlobalBeltramiCoeff k μ) (u : Lp ℂ p (volume : Measure ℂ)) :
    (mulBeltramiCLM hμ u : ℂ → ℂ) =ᵐ[volume] fun z ↦ μ z * u z :=
  (memLp_mul_beltrami hμ (Lp.memLp u)).coeFn_toLp

/-- Operator norm bound `‖mulBeltramiCLM hμ‖ ≤ k`. -/
theorem norm_mulBeltramiCLM_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℝ} {μ : ℂ → ℂ}
    (hμ : IsGlobalBeltramiCoeff k μ) :
    ‖mulBeltramiCLM (p := p) hμ‖ ≤ k :=
  LinearMap.mkContinuous_norm_le _ hμ.isBeltramiCoeff.nonneg _

/-- The Beltrami operator `T_μ = M_μ ∘ B_p` on `Lp ℂ p volume` has norm `≤ k * ‖B_p‖ < 1`. -/
theorem norm_mulBeltrami_comp_beurlingLp_lt_one {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ⊤) {k : ℝ} {μ : ℂ → ℂ} (hμ : IsGlobalBeltramiCoeff k μ)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ < 1) :
    ‖(mulBeltramiCLM (p := p) hμ).comp (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top)‖ < 1 := by
  calc ‖(mulBeltramiCLM (p := p) hμ).comp (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top)‖
      ≤ ‖mulBeltramiCLM (p := p) hμ‖ * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ :=
        mul_le_mul_of_nonneg_right (norm_mulBeltramiCLM_le hμ) (norm_nonneg _)
    _ < 1 := hcontr

/-- The Neumann inverse `(I - M_μ ∘ B_p)⁻¹` on `Lp ℂ p volume`. -/
noncomputable def beltramiNeumannInv {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {k : ℝ} {μ : ℂ → ℂ} (hμ : IsGlobalBeltramiCoeff k μ)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ < 1) :
    Lp ℂ p (volume : Measure ℂ) →L[ℂ] Lp ℂ p (volume : Measure ℂ) :=
  ((Units.oneSub ((mulBeltramiCLM (p := p) hμ).comp (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top))
    (norm_mulBeltrami_comp_beurlingLp_lt_one hp1 hp_top hμ hcontr))⁻¹ :
      (Lp ℂ p (volume : Measure ℂ) →L[ℂ] Lp ℂ p (volume : Measure ℂ))ˣ)

/-- Left inverse identity `(I - M_μ B_p) ∘ (I - M_μ B_p)⁻¹ = I`. -/
theorem one_sub_comp_beltramiNeumannInv {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {k : ℝ} {μ : ℂ → ℂ} (hμ : IsGlobalBeltramiCoeff k μ)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ < 1)
    (u : Lp ℂ p (volume : Measure ℂ)) :
    beltramiNeumannInv hp1 hp_top hμ hcontr u -
      mulBeltramiCLM hμ (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top
        (beltramiNeumannInv hp1 hp_top hμ hcontr u)) = u := by
  let T := (mulBeltramiCLM (p := p) hμ).comp (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top)
  let hT := norm_mulBeltrami_comp_beurlingLp_lt_one hp1 hp_top hμ hcontr
  have hmul : (1 - T) *
      ((Units.oneSub T hT)⁻¹ :
        (Lp ℂ p (volume : Measure ℂ) →L[ℂ] Lp ℂ p (volume : Measure ℂ))ˣ).val = 1 :=
    (Units.oneSub T hT).mul_inv
  have happ := congrArg (fun L : Lp ℂ p (volume : Measure ℂ) →L[ℂ]
      Lp ℂ p (volume : Measure ℂ) ↦ L u) hmul
  simpa [beltramiNeumannInv, T, mul_apply_eq_comp] using happ

/-- Right inverse identity `(I - M_μ B_p)⁻¹ ∘ (I - M_μ B_p) = I`. -/
theorem beltramiNeumannInv_comp_one_sub {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {k : ℝ} {μ : ℂ → ℂ} (hμ : IsGlobalBeltramiCoeff k μ)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ < 1)
    (u : Lp ℂ p (volume : Measure ℂ)) :
    beltramiNeumannInv hp1 hp_top hμ hcontr
      (u - mulBeltramiCLM hμ (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top u)) = u := by
  let T := (mulBeltramiCLM (p := p) hμ).comp (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top)
  let hT := norm_mulBeltrami_comp_beurlingLp_lt_one hp1 hp_top hμ hcontr
  have hmul : ((Units.oneSub T hT)⁻¹ :
      (Lp ℂ p (volume : Measure ℂ) →L[ℂ] Lp ℂ p (volume : Measure ℂ))ˣ).val * (1 - T) = 1 :=
    (Units.oneSub T hT).inv_mul
  have happ := congrArg (fun L : Lp ℂ p (volume : Measure ℂ) →L[ℂ]
      Lp ℂ p (volume : Measure ℂ) ↦ L u) hmul
  simpa [beltramiNeumannInv, T, mul_apply_eq_comp] using happ

/-- Operator norm bound `‖(I - M_μ B_p)⁻¹‖ ≤ (1 - k * ‖B_p‖)⁻¹`. -/
theorem norm_beltramiNeumannInv_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {k : ℝ} {μ : ℂ → ℂ} (hμ : IsGlobalBeltramiCoeff k μ)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ < 1) :
    ‖beltramiNeumannInv hp1 hp_top hμ hcontr‖ ≤
      (1 - k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖)⁻¹ := by
  let T := (mulBeltramiCLM (p := p) hμ).comp (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top)
  let hT := norm_mulBeltrami_comp_beurlingLp_lt_one hp1 hp_top hμ hcontr
  have hT_le : ‖T‖ ≤ k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mulBeltramiCLM_le hμ) (norm_nonneg _))
  have hinv_le : ‖((Units.oneSub T hT)⁻¹ :
      (Lp ℂ p (volume : Measure ℂ) →L[ℂ] Lp ℂ p (volume : Measure ℂ))ˣ).val‖ ≤ (1 - ‖T‖)⁻¹ := by
    change ‖∑' n : ℕ, T ^ n‖ ≤ (1 - ‖T‖)⁻¹
    have h1 : ‖(1 : Lp ℂ p (volume : Measure ℂ) →L[ℂ] Lp ℂ p (volume : Measure ℂ))‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    linarith [tsum_geometric_le_of_norm_lt_one T hT]
  exact hinv_le.trans (inv_anti₀ (sub_pos.2 hcontr) (sub_le_sub_left hT_le 1))

/-- Compactly supported global `k`-Beltrami coefficient lies in `L^p(ℂ)`. -/
theorem memLp_of_isGlobalBeltramiCoeff_support {p : ℝ≥0∞} {k : ℝ} {μ : ℂ → ℂ} {R : ℝ}
    (hμ : IsGlobalBeltramiCoeff k μ) (hsupp : support μ ⊆ closedBall 0 R) :
    MemLp μ p volume := by
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have hm : NullMeasurableSet (closedBall (0 : ℂ) R) volume :=
    (isClosed_closedBall (x := (0 : ℂ)) (ε := R)).measurableSet.nullMeasurableSet
  have h : MemLp ((closedBall (0 : ℂ) R).indicator μ) p volume :=
    (memLp_indicator_iff_restrict hm).2 ((hμ.memLp_top.restrict _).mono_exponent le_top)
  rwa [indicator_eq_self.2 hsupp] at h

/-- The canonical compactly supported `L^p` density `h_μ = 1_{B(0, R)} * (I - M_μ B_p)⁻¹ μ`. -/
noncomputable def beltramiDensity {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {k : ℝ} {μ : ℂ → ℂ} {R : ℝ} (hμ : IsGlobalBeltramiCoeff k μ)
    (hsupp : support μ ⊆ closedBall 0 R)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ < 1) : ℂ → ℂ :=
  (closedBall (0 : ℂ) R).indicator
    (beltramiNeumannInv hp1 hp_top hμ hcontr
      ((memLp_of_isGlobalBeltramiCoeff_support hμ hsupp).toLp μ) : ℂ → ℂ)

/-- Pointwise support of `beltramiDensity` is contained in `closedBall 0 R`. -/
theorem support_beltramiDensity_subset {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {k : ℝ} {μ : ℂ → ℂ} {R : ℝ} (hμ : IsGlobalBeltramiCoeff k μ)
    (hsupp : support μ ⊆ closedBall 0 R)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ < 1) :
    support (beltramiDensity hp1 hp_top hμ hsupp hcontr) ⊆ closedBall 0 R :=
  fun _ hz ↦ by by_contra hnot; exact hz (indicator_of_notMem hnot _)

/-- `beltramiDensity` agrees almost everywhere with `(I - M_μ B_p)⁻¹ μ`. -/
theorem beltramiDensity_ae_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {k : ℝ} {μ : ℂ → ℂ} {R : ℝ} (hμ : IsGlobalBeltramiCoeff k μ)
    (hsupp : support μ ⊆ closedBall 0 R)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ < 1) :
    beltramiDensity hp1 hp_top hμ hsupp hcontr =ᵐ[volume]
      (beltramiNeumannInv hp1 hp_top hμ hcontr
        ((memLp_of_isGlobalBeltramiCoeff_support hμ hsupp).toLp μ) : ℂ → ℂ) := by
  set h := beltramiNeumannInv hp1 hp_top hμ hcontr
    ((memLp_of_isGlobalBeltramiCoeff_support hμ hsupp).toLp μ)
  have heq := one_sub_comp_beltramiNeumannInv hp1 hp_top hμ hcontr
    ((memLp_of_isGlobalBeltramiCoeff_support hμ hsupp).toLp μ)
  have hae : (h : ℂ → ℂ) =ᵐ[volume] fun z ↦
      μ z * (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top h : ℂ → ℂ) z + μ z := by
    have h1 : (((h - mulBeltramiCLM hμ (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top h)) :
          Lp ℂ p volume) : ℂ → ℂ) =ᵐ[volume]
        ((memLp_of_isGlobalBeltramiCoeff_support (p := p) hμ hsupp).toLp μ : ℂ → ℂ) := by
      rw [heq]
    filter_upwards [h1, Lp.coeFn_sub h (mulBeltramiCLM hμ
        (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top h)),
      coeFn_mulBeltramiCLM hμ (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top h),
      (memLp_of_isGlobalBeltramiCoeff_support (p := p) hμ hsupp).coeFn_toLp]
      with z hz1 hz2 hz3 hz4
    have hsub : (h : ℂ → ℂ) z - μ z * (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top h : ℂ → ℂ) z =
        μ z := by
      rw [← hz3, ← Pi.sub_apply, ← hz2, hz1, hz4]
    linear_combination hsub
  filter_upwards [hae] with z hz
  dsimp only [beltramiDensity]
  by_cases hmem : z ∈ closedBall (0 : ℂ) R
  · rw [indicator_of_mem hmem]
  · rw [indicator_of_notMem hmem, hz, notMem_support.1 fun hf ↦ hmem (hsupp hf), zero_mul, zero_add]

/-- `beltramiDensity` belongs to `L^p(ℂ)`. -/
theorem memLp_beltramiDensity {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {k : ℝ} {μ : ℂ → ℂ} {R : ℝ} (hμ : IsGlobalBeltramiCoeff k μ)
    (hsupp : support μ ⊆ closedBall 0 R)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ < 1) :
    MemLp (beltramiDensity hp1 hp_top hμ hsupp hcontr) p volume :=
  (Lp.memLp _).ae_eq (beltramiDensity_ae_eq hp1 hp_top hμ hsupp hcontr).symm

/-- Almost-everywhere Beltrami equation for `beltramiDensity`:
`h_μ = μ * (B_p h_μ + 1)` a.e. on `ℂ`. -/
theorem beltramiDensity_ae_eq_mul_beurling_add_one {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ⊤) {k : ℝ} {μ : ℂ → ℂ} {R : ℝ} (hμ : IsGlobalBeltramiCoeff k μ)
    (hsupp : support μ ⊆ closedBall 0 R)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ < 1) :
    let h := beltramiDensity hp1 hp_top hμ hsupp hcontr
    let hh := memLp_beltramiDensity hp1 hp_top hμ hsupp hcontr
    h =ᵐ[volume] fun z ↦
      μ z * ((TauCeti.beurlingLp (F := ℂ) p hp1 hp_top (hh.toLp h) : ℂ → ℂ) z + 1) := by
  dsimp only
  set h := beltramiDensity hp1 hp_top hμ hsupp hcontr
  set hh := memLp_beltramiDensity hp1 hp_top hμ hsupp hcontr
  set H := beltramiNeumannInv hp1 hp_top hμ hcontr
    ((memLp_of_isGlobalBeltramiCoeff_support hμ hsupp).toLp μ)
  have htoLp : hh.toLp h = H :=
    Lp.ext (hh.coeFn_toLp.trans (beltramiDensity_ae_eq hp1 hp_top hμ hsupp hcontr))
  have heq := one_sub_comp_beltramiNeumannInv hp1 hp_top hμ hcontr
    ((memLp_of_isGlobalBeltramiCoeff_support (p := p) hμ hsupp).toLp μ)
  have h1 : (((H - mulBeltramiCLM hμ (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top H)) :
        Lp ℂ p volume) : ℂ → ℂ) =ᵐ[volume]
      ((memLp_of_isGlobalBeltramiCoeff_support (p := p) hμ hsupp).toLp μ : ℂ → ℂ) := by
    rw [show H - mulBeltramiCLM hμ (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top H) =
      (memLp_of_isGlobalBeltramiCoeff_support (p := p) hμ hsupp).toLp μ from heq]
  filter_upwards [beltramiDensity_ae_eq hp1 hp_top hμ hsupp hcontr, h1,
    Lp.coeFn_sub H (mulBeltramiCLM hμ (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top H)),
    coeFn_mulBeltramiCLM hμ (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top H),
    (memLp_of_isGlobalBeltramiCoeff_support (p := p) hμ hsupp).coeFn_toLp]
    with z hz0 hz1 hz2 hz3 hz4
  rw [htoLp, hz0]
  have hsub : (H : ℂ → ℂ) z - μ z * (TauCeti.beurlingLp (F := ℂ) p hp1 hp_top H : ℂ → ℂ) z =
      μ z := by
    rw [← hz3, ← Pi.sub_apply, ← hz2, hz1, hz4]
  linear_combination hsub

/-- Quantitative `L^p` norm bound for `beltramiDensity` in terms of `‖μ‖_∞ ≤ δ₀`. -/
theorem eLpNorm_beltramiDensity_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {k : ℝ} {μ : ℂ → ℂ} {R : ℝ} (hμ : IsGlobalBeltramiCoeff k μ)
    (hsupp : support μ ⊆ closedBall 0 R)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ < 1)
    {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀) (hμ_le : ∀ᵐ z ∂volume, ‖μ z‖ ≤ δ₀) :
    (eLpNorm (beltramiDensity hp1 hp_top hμ hsupp hcontr) p volume).toReal ≤
      (1 - k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖)⁻¹ *
        (δ₀ * ((volume (closedBall (0 : ℂ) R)) ^ (p⁻¹.toReal)).toReal) := by
  set H := beltramiNeumannInv hp1 hp_top hμ hcontr
    ((memLp_of_isGlobalBeltramiCoeff_support hμ hsupp).toLp μ)
  have hnorm_eq : (eLpNorm (beltramiDensity hp1 hp_top hμ hsupp hcontr) p volume).toReal = ‖H‖ := by
    rw [eLpNorm_congr_ae (beltramiDensity_ae_eq hp1 hp_top hμ hsupp hcontr), Lp.norm_def]
  rw [hnorm_eq]
  have hμ_norm : ‖(memLp_of_isGlobalBeltramiCoeff_support (p := p) hμ hsupp).toLp μ‖ ≤
      δ₀ * ((volume (closedBall (0 : ℂ) R)) ^ (p⁻¹.toReal)).toReal := by
    rw [Lp.norm_toLp]
    have h1 : eLpNorm μ p volume ≤
        ENNReal.ofReal δ₀ * volume (closedBall (0 : ℂ) R) ^ (p⁻¹.toReal) := by
      have h_eq : (closedBall (0 : ℂ) R).indicator μ = μ := indicator_eq_self.2 hsupp
      have hm : NullMeasurableSet (closedBall (0 : ℂ) R) volume :=
        (isClosed_closedBall (x := (0 : ℂ)) (ε := R)).measurableSet.nullMeasurableSet
      rw [← h_eq, eLpNorm_indicator_eq_eLpNorm_restrict hm]
      calc eLpNorm μ p (volume.restrict (closedBall 0 R))
          ≤ eLpNorm (fun _ : ℂ ↦ δ₀) p (volume.restrict (closedBall 0 R)) :=
            eLpNorm_mono_ae_real hμ.aestronglyMeasurable.restrict (ae_restrict_of_ae hμ_le)
        _ = ENNReal.ofReal δ₀ * volume (closedBall (0 : ℂ) R) ^ (p⁻¹.toReal) := by
            rw [eLpNorm_const' _ (zero_lt_one.trans hp1).ne' hp_top,
              Measure.restrict_apply_univ, Real.eNorm_eq_ofReal hδ₀, one_div, ENNReal.toReal_inv]
    have hfin : ENNReal.ofReal δ₀ * volume (closedBall (0 : ℂ) R) ^ (p⁻¹.toReal) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg measure_closedBall_lt_top.ne)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ₀] using ENNReal.toReal_mono hfin h1
  calc ‖H‖ ≤ ‖beltramiNeumannInv hp1 hp_top hμ hcontr‖ *
          ‖(memLp_of_isGlobalBeltramiCoeff_support (p := p) hμ hsupp).toLp μ‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (1 - k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖)⁻¹ *
          (δ₀ * ((volume (closedBall (0 : ℂ) R)) ^ (p⁻¹.toReal)).toReal) :=
        mul_le_mul (norm_beltramiNeumannInv_le hp1 hp_top hμ hcontr) hμ_norm (norm_nonneg _)
          (inv_nonneg.2 (sub_pos.2 hcontr).le)

/-- **Principal Beltrami map** `F^μ(z) = z + T(h_μ)(z)` for a compactly supported `k`-Beltrami
coefficient `μ`. -/
noncomputable def principalBeltramiMap {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {k : ℝ} {μ : ℂ → ℂ} {R : ℝ} (hμ : IsGlobalBeltramiCoeff k μ)
    (hsupp : support μ ⊆ closedBall 0 R)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ < 1) (z : ℂ) : ℂ :=
  z + TauCeti.cauchyTransform (beltramiDensity hp1 hp_top hμ hsupp hcontr) z

/-- Unfolding lemma for `principalBeltramiMap`. -/
@[simp]
theorem principalBeltramiMap_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {k : ℝ} {μ : ℂ → ℂ} {R : ℝ} (hμ : IsGlobalBeltramiCoeff k μ)
    (hsupp : support μ ⊆ closedBall 0 R)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ < 1) (z : ℂ) :
    principalBeltramiMap hp1 hp_top hμ hsupp hcontr z =
      z + TauCeti.cauchyTransform (beltramiDensity hp1 hp_top hμ hsupp hcontr) z := rfl

/-- **Resolvent `L^∞` Lipschitz estimate for `beltramiDensity`**: for two compactly supported
`k`-Beltrami coefficients supported in `closedBall 0 R` with `‖μ₁ - μ₂‖_∞ ≤ δ`,
`‖h_{μ₁} - h_{μ₂}‖_{L^p} ≤ C(k, p, R) * δ`. -/
theorem eLpNorm_beltramiDensity_sub_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {k : ℝ} {μ₁ μ₂ : ℂ → ℂ} {R : ℝ}
    (hμ₁ : IsGlobalBeltramiCoeff k μ₁) (hμ₂ : IsGlobalBeltramiCoeff k μ₂)
    (hsupp₁ : support μ₁ ⊆ closedBall 0 R) (hsupp₂ : support μ₂ ⊆ closedBall 0 R)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ < 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hdiff : eLpNorm (μ₁ - μ₂) ⊤ volume ≤ ENNReal.ofReal δ) :
    let h₁ := beltramiDensity hp1 hp_top hμ₁ hsupp₁ hcontr
    let h₂ := beltramiDensity hp1 hp_top hμ₂ hsupp₂ hcontr
    let C₀ := (1 - k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖)⁻¹
    let V := ((volume (closedBall (0 : ℂ) R)) ^ (p⁻¹.toReal)).toReal
    (eLpNorm (h₁ - h₂) p volume).toReal ≤
      C₀ * (1 + ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ * C₀ * k) * V * δ := by
  dsimp only
  set h₁ := beltramiDensity hp1 hp_top hμ₁ hsupp₁ hcontr
  set h₂ := beltramiDensity hp1 hp_top hμ₂ hsupp₂ hcontr
  set H₁ := beltramiNeumannInv hp1 hp_top hμ₁ hcontr
    ((memLp_of_isGlobalBeltramiCoeff_support hμ₁ hsupp₁).toLp μ₁)
  set H₂ := beltramiNeumannInv hp1 hp_top hμ₂ hcontr
    ((memLp_of_isGlobalBeltramiCoeff_support hμ₂ hsupp₂).toLp μ₂)
  let B := TauCeti.beurlingLp (F := ℂ) p hp1 hp_top
  let C₀ := (1 - k * ‖B‖)⁻¹
  let V := ((volume (closedBall (0 : ℂ) R)) ^ (p⁻¹.toReal)).toReal
  have hae_diff : ∀ᵐ z ∂volume, ‖μ₁ z - μ₂ z‖ ≤ δ := by
    rw [eLpNorm_exponent_top (hμ₁.aestronglyMeasurable.sub hμ₂.aestronglyMeasurable)] at hdiff
    have h1 := ae_le_eLpNormEssSup (f := μ₁ - μ₂) (μ := volume)
    filter_upwards [h1] with z hz
    have h2 : ‖μ₁ z - μ₂ z‖ₑ ≤ ENNReal.ofReal δ := hz.trans hdiff
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hδ] at h2
  let rhs_fn : ℂ → ℂ := fun z ↦ (μ₁ z - μ₂ z) * (1 + (B H₂ : ℂ → ℂ) z)
  have h1_mem : MemLp (fun z ↦ μ₁ z - μ₂ z) p volume :=
    (memLp_of_isGlobalBeltramiCoeff_support hμ₁ hsupp₁).sub
      (memLp_of_isGlobalBeltramiCoeff_support hμ₂ hsupp₂)
  have h2_mem : MemLp (fun z ↦ (μ₁ z - μ₂ z) * (B H₂ : ℂ → ℂ) z) p volume := by
    have htop : MemLp (μ₁ - μ₂) ⊤ volume :=
      memLp_top_of_bound (hμ₁.aestronglyMeasurable.sub hμ₂.aestronglyMeasurable) δ hae_diff
    exact htop.fun_mul (Lp.memLp (B H₂))
  have hrhs_mem : MemLp rhs_fn p volume := by
    have : rhs_fn = (fun z ↦ μ₁ z - μ₂ z) + fun z ↦ (μ₁ z - μ₂ z) * (B H₂ : ℂ → ℂ) z := by
      funext z; simp [rhs_fn, mul_add]
    rw [this]; exact h1_mem.add h2_mem
  have hres : (H₁ - H₂) - mulBeltramiCLM hμ₁ (B (H₁ - H₂)) = hrhs_mem.toLp rhs_fn := by
    apply Lp.ext
    have he1 : H₁ - mulBeltramiCLM hμ₁ (B H₁) =
        (memLp_of_isGlobalBeltramiCoeff_support (p := p) hμ₁ hsupp₁).toLp μ₁ :=
      one_sub_comp_beltramiNeumannInv hp1 hp_top hμ₁ hcontr
        ((memLp_of_isGlobalBeltramiCoeff_support hμ₁ hsupp₁).toLp μ₁)
    have he2 : H₂ - mulBeltramiCLM hμ₂ (B H₂) =
        (memLp_of_isGlobalBeltramiCoeff_support (p := p) hμ₂ hsupp₂).toLp μ₂ :=
      one_sub_comp_beltramiNeumannInv hp1 hp_top hμ₂ hcontr
        ((memLp_of_isGlobalBeltramiCoeff_support hμ₂ hsupp₂).toLp μ₂)
    have hH1 : (((H₁ - mulBeltramiCLM hμ₁ (B H₁)) : Lp ℂ p volume) : ℂ → ℂ) =ᵐ[volume] μ₁ := by
      rw [he1]
      exact (memLp_of_isGlobalBeltramiCoeff_support hμ₁ hsupp₁).coeFn_toLp
    have hH2 : (((H₂ - mulBeltramiCLM hμ₂ (B H₂)) : Lp ℂ p volume) : ℂ → ℂ) =ᵐ[volume] μ₂ := by
      rw [he2]
      exact (memLp_of_isGlobalBeltramiCoeff_support hμ₂ hsupp₂).coeFn_toLp
    filter_upwards [Lp.coeFn_sub (H₁ - H₂) (mulBeltramiCLM hμ₁ (B (H₁ - H₂))),
      Lp.coeFn_sub H₁ H₂, coeFn_mulBeltramiCLM hμ₁ (B (H₁ - H₂)),
      show (B (H₁ - H₂) : ℂ → ℂ) =ᵐ[volume] fun z ↦ (B H₁ : ℂ → ℂ) z - (B H₂ : ℂ → ℂ) z from by
        rw [map_sub]; exact Lp.coeFn_sub (B H₁) (B H₂),
      hH1, hH2, Lp.coeFn_sub H₁ (mulBeltramiCLM hμ₁ (B H₁)),
      Lp.coeFn_sub H₂ (mulBeltramiCLM hμ₂ (B H₂)),
      coeFn_mulBeltramiCLM hμ₁ (B H₁), coeFn_mulBeltramiCLM hμ₂ (B H₂),
      hrhs_mem.coeFn_toLp] with z ha hb hc hd he hf hg hh hi hj hk
    rw [ha, Pi.sub_apply, hb, Pi.sub_apply, hc, hd, hk]
    have e1 : (H₁ : ℂ → ℂ) z - μ₁ z * (B H₁ : ℂ → ℂ) z = μ₁ z := by
      rw [← hi, ← Pi.sub_apply, ← hg, he]
    have e2 : (H₂ : ℂ → ℂ) z - μ₂ z * (B H₂ : ℂ → ℂ) z = μ₂ z := by
      rw [← hj, ← Pi.sub_apply, ← hh, hf]
    dsimp only [rhs_fn]
    linear_combination e1 - e2
  have hinv_eq : H₁ - H₂ = beltramiNeumannInv hp1 hp_top hμ₁ hcontr (hrhs_mem.toLp rhs_fn) := by
    rw [← hres, beltramiNeumannInv_comp_one_sub]
  have hnorm_eq : (eLpNorm (h₁ - h₂) p volume).toReal = ‖H₁ - H₂‖ := by
    rw [Lp.norm_def]
    refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
    filter_upwards [beltramiDensity_ae_eq hp1 hp_top hμ₁ hsupp₁ hcontr,
      beltramiDensity_ae_eq hp1 hp_top hμ₂ hsupp₂ hcontr, Lp.coeFn_sub H₁ H₂] with z h1 h2 h3
    rw [Pi.sub_apply, h3, Pi.sub_apply]
    exact congrArg₂ (· - ·) h1 h2
  rw [hnorm_eq, hinv_eq]
  have hrhs_bound : ‖hrhs_mem.toLp rhs_fn‖ ≤ δ * V + δ * (‖B‖ * (C₀ * (k * V))) := by
    have hsplit : hrhs_mem.toLp rhs_fn = h1_mem.toLp (fun z ↦ μ₁ z - μ₂ z) +
        h2_mem.toLp (fun z ↦ (μ₁ z - μ₂ z) * (B H₂ : ℂ → ℂ) z) := by
      apply Lp.ext
      filter_upwards [hrhs_mem.coeFn_toLp,
        Lp.coeFn_add (h1_mem.toLp (fun z ↦ μ₁ z - μ₂ z))
          (h2_mem.toLp (fun z ↦ (μ₁ z - μ₂ z) * (B H₂ : ℂ → ℂ) z)),
        h1_mem.coeFn_toLp, h2_mem.coeFn_toLp] with z h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, h3, h4]; dsimp [rhs_fn]; ring
    rw [hsplit]
    have hb1 : ‖h1_mem.toLp (fun z ↦ μ₁ z - μ₂ z)‖ ≤ δ * V := by
      rw [Lp.norm_toLp]
      have hsub : support (fun z ↦ μ₁ z - μ₂ z) ⊆ closedBall 0 R := by
        intro z hz; by_contra hnot; apply hz
        dsimp only
        rw [notMem_support.1 fun h ↦ hnot (hsupp₁ h), notMem_support.1 fun h ↦ hnot (hsupp₂ h),
          sub_self]
      have hle : eLpNorm (fun z ↦ μ₁ z - μ₂ z) p volume ≤
          ENNReal.ofReal δ * volume (closedBall (0 : ℂ) R) ^ (p⁻¹.toReal) := by
        have h_eq : (closedBall (0 : ℂ) R).indicator (fun z ↦ μ₁ z - μ₂ z) =
            fun z ↦ μ₁ z - μ₂ z := indicator_eq_self.2 hsub
        have hm : NullMeasurableSet (closedBall (0 : ℂ) R) volume :=
          (isClosed_closedBall (x := (0 : ℂ)) (ε := R)).measurableSet.nullMeasurableSet
        rw [← h_eq, eLpNorm_indicator_eq_eLpNorm_restrict hm]
        calc eLpNorm (fun z ↦ μ₁ z - μ₂ z) p (volume.restrict (closedBall 0 R))
            ≤ eLpNorm (fun _ : ℂ ↦ δ) p (volume.restrict (closedBall 0 R)) :=
              eLpNorm_mono_ae_real
                (hμ₁.aestronglyMeasurable.sub hμ₂.aestronglyMeasurable).restrict
                (ae_restrict_of_ae hae_diff)
          _ = ENNReal.ofReal δ * volume (closedBall (0 : ℂ) R) ^ (p⁻¹.toReal) := by
              rw [eLpNorm_const' _ (zero_lt_one.trans hp1).ne' hp_top,
                Measure.restrict_apply_univ, Real.eNorm_eq_ofReal hδ, one_div, ENNReal.toReal_inv]
      have hfin : ENNReal.ofReal δ * volume (closedBall (0 : ℂ) R) ^ (p⁻¹.toReal) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg measure_closedBall_lt_top.ne)
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ] using ENNReal.toReal_mono hfin hle
    have hb2 : ‖h2_mem.toLp (fun z ↦ (μ₁ z - μ₂ z) * (B H₂ : ℂ → ℂ) z)‖ ≤
        δ * (‖B‖ * (C₀ * (k * V))) := by
      have hle : eLpNorm (fun z ↦ (μ₁ z - μ₂ z) * (B H₂ : ℂ → ℂ) z) p volume ≤
          ENNReal.ofReal δ * eLpNorm (B H₂) p volume := by
        calc eLpNorm (fun z ↦ (μ₁ z - μ₂ z) * (B H₂ : ℂ → ℂ) z) p volume
            ≤ eLpNorm (δ • (B H₂ : ℂ → ℂ)) p volume := by
              refine eLpNorm_mono_ae
                ((hμ₁.aestronglyMeasurable.sub hμ₂.aestronglyMeasurable).mul
                  (Lp.aestronglyMeasurable (B H₂))) ?_
              filter_upwards [hae_diff] with z hz
              rw [Pi.smul_apply, norm_mul, norm_smul, Real.norm_of_nonneg hδ]
              exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
          _ = ENNReal.ofReal δ * eLpNorm (B H₂) p volume := by
              rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hδ]
      have hfin : ENNReal.ofReal δ * eLpNorm (B H₂) p volume ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp (B H₂)).eLpNorm_lt_top.ne
      have hr : ‖h2_mem.toLp (fun z ↦ (μ₁ z - μ₂ z) * (B H₂ : ℂ → ℂ) z)‖ ≤ δ * ‖B H₂‖ := by
        rw [Lp.norm_toLp, Lp.norm_def]
        simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ] using ENNReal.toReal_mono hfin hle
      have hH2_norm : ‖H₂‖ ≤ C₀ * (k * V) := by
        have h := eLpNorm_beltramiDensity_le hp1 hp_top hμ₂ hsupp₂ hcontr
          hμ₂.isBeltramiCoeff.nonneg hμ₂.ae_norm_le
        rwa [eLpNorm_congr_ae (beltramiDensity_ae_eq hp1 hp_top hμ₂ hsupp₂ hcontr),
          ← Lp.norm_def] at h
      calc ‖h2_mem.toLp (fun z ↦ (μ₁ z - μ₂ z) * (B H₂ : ℂ → ℂ) z)‖
          ≤ δ * ‖B H₂‖ := hr
        _ ≤ δ * (‖B‖ * ‖H₂‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm B H₂) hδ
        _ ≤ δ * (‖B‖ * (C₀ * (k * V))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH2_norm (norm_nonneg _)) hδ
    exact (norm_add_le _ _).trans (add_le_add hb1 hb2)
  have hC₀_nn : 0 ≤ C₀ := inv_nonneg.2 (sub_pos.2 hcontr).le
  calc ‖beltramiNeumannInv hp1 hp_top hμ₁ hcontr (hrhs_mem.toLp rhs_fn)‖
      ≤ ‖beltramiNeumannInv hp1 hp_top hμ₁ hcontr‖ * ‖hrhs_mem.toLp rhs_fn‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ C₀ * (δ * V + δ * (‖B‖ * (C₀ * (k * V)))) :=
        mul_le_mul (norm_beltramiNeumannInv_le hp1 hp_top hμ₁ hcontr) hrhs_bound
          (norm_nonneg _) hC₀_nn
    _ = C₀ * (1 + ‖B‖ * C₀ * k) * V * δ := by ring

/-- **Stability under bounded almost-everywhere convergence**: if `μ_n → μ` a.e. with
`‖μ_n‖_∞ ≤ k` and `supp μ_n, supp μ ⊆ closedBall 0 R`, then
`beltramiDensity μ_n → beltramiDensity μ` in `L^p(ℂ)`. -/
theorem tendsto_beltramiDensity_of_ae_tendsto {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ⊤) {k : ℝ} {μn : ℕ → ℂ → ℂ} {μ : ℂ → ℂ} {R : ℝ}
    (hμn : ∀ n, IsGlobalBeltramiCoeff k (μn n)) (hμ : IsGlobalBeltramiCoeff k μ)
    (hsuppn : ∀ n, support (μn n) ⊆ closedBall 0 R) (hsupp : support μ ⊆ closedBall 0 R)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) p hp1 hp_top‖ < 1)
    (hae : ∀ᵐ z ∂volume, Tendsto (fun n ↦ μn n z) atTop (𝓝 (μ z))) :
    Tendsto (fun n ↦ eLpNorm (beltramiDensity hp1 hp_top (hμn n) (hsuppn n) hcontr -
        beltramiDensity hp1 hp_top hμ hsupp hcontr) p volume) atTop (𝓝 0) := by
  let B := TauCeti.beurlingLp (F := ℂ) p hp1 hp_top
  let C₀ := (1 - k * ‖B‖)⁻¹
  set H := beltramiNeumannInv hp1 hp_top hμ hcontr
    ((memLp_of_isGlobalBeltramiCoeff_support hμ hsupp).toLp μ)
  set Hn := fun n ↦ beltramiNeumannInv hp1 hp_top (hμn n) hcontr
    ((memLp_of_isGlobalBeltramiCoeff_support (hμn n) (hsuppn n)).toLp (μn n))
  let gn : ℕ → ℂ → ℂ := fun n z ↦ (μn n z - μ z) * (1 + (B H : ℂ → ℂ) z)
  have hgn_mem : ∀ n, MemLp (gn n) p volume := fun n ↦ by
    have h1 : MemLp (fun z ↦ μn n z - μ z) p volume :=
      (memLp_of_isGlobalBeltramiCoeff_support (hμn n) (hsuppn n)).sub
        (memLp_of_isGlobalBeltramiCoeff_support hμ hsupp)
    have h2 : MemLp (fun z ↦ (μn n z - μ z) * (B H : ℂ → ℂ) z) p volume :=
      ((hμn n).memLp_top.sub hμ.memLp_top).fun_mul (Lp.memLp (B H))
    have : gn n = (fun z ↦ μn n z - μ z) + fun z ↦ (μn n z - μ z) * (B H : ℂ → ℂ) z := by
      funext z; simp [gn, mul_add]
    rw [this]; exact h1.add h2
  have hgn_lim : Tendsto (fun n ↦ eLpNorm (gn n) p volume) atTop (𝓝 0) := by
    let bound : ℂ → ℝ := fun z ↦
      ‖(2 * k : ℝ)‖ * (‖(closedBall (0 : ℂ) R).indicator (fun _ : ℂ ↦ (1 : ℂ)) z‖ +
        ‖(B H : ℂ → ℂ) z‖)
    have hbound_mem : MemLp bound p volume := by
      have hind : MemLp (fun z ↦ ‖(closedBall (0 : ℂ) R).indicator (fun _ : ℂ ↦ (1 : ℂ)) z‖)
          p volume :=
        (memLp_indicator_const p isClosed_closedBall.measurableSet.nullMeasurableSet (1 : ℂ)
          (.inr measure_closedBall_lt_top.ne)).norm
      exact (hind.add (Lp.memLp (B H)).norm).const_mul _
    have hbound : ∀ n, ∀ᵐ z ∂volume, ‖gn n z‖ ≤ bound z := fun n ↦ by
      filter_upwards [(hμn n).ae_norm_le, hμ.ae_norm_le] with z h1 h2
      dsimp only [bound]
      by_cases hz : z ∈ closedBall (0 : ℂ) R
      · have hdiff_le : ‖μn n z - μ z‖ ≤ 2 * k := (norm_sub_le _ _).trans (by linarith)
        rw [indicator_of_mem hz, norm_one,
          Real.norm_of_nonneg (by linarith [hμ.isBeltramiCoeff.nonneg])]
        calc ‖gn n z‖ = ‖μn n z - μ z‖ * ‖1 + (B H : ℂ → ℂ) z‖ := norm_mul _ _
          _ ≤ (2 * k) * (1 + ‖(B H : ℂ → ℂ) z‖) :=
              mul_le_mul hdiff_le ((norm_add_le _ _).trans_eq (by rw [norm_one]))
                (norm_nonneg _) (by linarith [hμ.isBeltramiCoeff.nonneg])
      · have hzero : μn n z - μ z = 0 := by
          rw [notMem_support.1 fun h ↦ hz (hsuppn n h), notMem_support.1 fun h ↦ hz (hsupp h),
            sub_self]
        simp only [gn, hzero, zero_mul, norm_zero]
        positivity
    have hpt : ∀ᵐ z ∂volume, Tendsto (fun n ↦ gn n z) atTop (𝓝 0) := by
      filter_upwards [hae] with z hz
      have := (hz.sub (tendsto_const_nhds (x := μ z))).mul_const (1 + (B H : ℂ → ℂ) z)
      simpa [gn] using this
    exact tendsto_eLpNorm_zero_of_dominated_convergence hp1.le hp_top bound hbound_mem
      (fun n ↦ (hgn_mem n).aestronglyMeasurable) hbound hpt
  have hres : ∀ n, Hn n - H =
      beltramiNeumannInv hp1 hp_top (hμn n) hcontr ((hgn_mem n).toLp (gn n)) := by
    intro n
    have heq : (Hn n - H) - mulBeltramiCLM (hμn n) (B (Hn n - H)) = (hgn_mem n).toLp (gn n) := by
      apply Lp.ext
      have he1 : Hn n - mulBeltramiCLM (hμn n) (B (Hn n)) =
          (memLp_of_isGlobalBeltramiCoeff_support (p := p) (hμn n) (hsuppn n)).toLp (μn n) :=
        one_sub_comp_beltramiNeumannInv hp1 hp_top (hμn n) hcontr
          ((memLp_of_isGlobalBeltramiCoeff_support (hμn n) (hsuppn n)).toLp (μn n))
      have he2 : H - mulBeltramiCLM hμ (B H) =
          (memLp_of_isGlobalBeltramiCoeff_support (p := p) hμ hsupp).toLp μ :=
        one_sub_comp_beltramiNeumannInv hp1 hp_top hμ hcontr
          ((memLp_of_isGlobalBeltramiCoeff_support hμ hsupp).toLp μ)
      have hH1 : (((Hn n - mulBeltramiCLM (hμn n) (B (Hn n))) : Lp ℂ p volume) : ℂ → ℂ)
          =ᵐ[volume] μn n := by
        rw [he1]
        exact (memLp_of_isGlobalBeltramiCoeff_support (hμn n) (hsuppn n)).coeFn_toLp
      have hH2 : (((H - mulBeltramiCLM hμ (B H)) : Lp ℂ p volume) : ℂ → ℂ) =ᵐ[volume] μ := by
        rw [he2]
        exact (memLp_of_isGlobalBeltramiCoeff_support hμ hsupp).coeFn_toLp
      filter_upwards [Lp.coeFn_sub (Hn n - H) (mulBeltramiCLM (hμn n) (B (Hn n - H))),
        Lp.coeFn_sub (Hn n) H, coeFn_mulBeltramiCLM (hμn n) (B (Hn n - H)),
        show (B (Hn n - H) : ℂ → ℂ) =ᵐ[volume]
            fun z ↦ (B (Hn n) : ℂ → ℂ) z - (B H : ℂ → ℂ) z from by
          rw [map_sub]; exact Lp.coeFn_sub (B (Hn n)) (B H),
        hH1, hH2, Lp.coeFn_sub (Hn n) (mulBeltramiCLM (hμn n) (B (Hn n))),
        Lp.coeFn_sub H (mulBeltramiCLM hμ (B H)),
        coeFn_mulBeltramiCLM (hμn n) (B (Hn n)), coeFn_mulBeltramiCLM hμ (B H),
        (hgn_mem n).coeFn_toLp] with z ha hb hc hd he hf hg hh hi hj hk
      rw [ha, Pi.sub_apply, hb, Pi.sub_apply, hc, hd, hk]
      have e1 : (Hn n : ℂ → ℂ) z - μn n z * (B (Hn n) : ℂ → ℂ) z = μn n z := by
        rw [← hi, ← Pi.sub_apply, ← hg, he]
      have e2 : (H : ℂ → ℂ) z - μ z * (B H : ℂ → ℂ) z = μ z := by
        rw [← hj, ← Pi.sub_apply, ← hh, hf]
      dsimp only [gn]
      linear_combination e1 - e2
    rw [← heq, beltramiNeumannInv_comp_one_sub]
  have hC₀_nn : 0 ≤ C₀ := inv_nonneg.2 (sub_pos.2 hcontr).le
  have hbound_eLp : ∀ n,
      eLpNorm (beltramiDensity hp1 hp_top (hμn n) (hsuppn n) hcontr -
        beltramiDensity hp1 hp_top hμ hsupp hcontr) p volume ≤
      ENNReal.ofReal C₀ * eLpNorm (gn n) p volume := fun n ↦ by
    have hcongr : eLpNorm (beltramiDensity hp1 hp_top (hμn n) (hsuppn n) hcontr -
        beltramiDensity hp1 hp_top hμ hsupp hcontr) p volume = eLpNorm (Hn n - H) p volume := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [beltramiDensity_ae_eq hp1 hp_top (hμn n) (hsuppn n) hcontr,
        beltramiDensity_ae_eq hp1 hp_top hμ hsupp hcontr, Lp.coeFn_sub (Hn n) H] with z h1 h2 h3
      rw [Pi.sub_apply, h3, Pi.sub_apply]
      exact congrArg₂ (· - ·) h1 h2
    rw [hcongr, ← Lp.eNorm_def, hres n, ← ofReal_norm]
    have hnorm : ‖beltramiNeumannInv hp1 hp_top (hμn n) hcontr ((hgn_mem n).toLp (gn n))‖ ≤
        C₀ * (eLpNorm (gn n) p volume).toReal := by
      calc ‖beltramiNeumannInv hp1 hp_top (hμn n) hcontr ((hgn_mem n).toLp (gn n))‖
          ≤ ‖beltramiNeumannInv hp1 hp_top (hμn n) hcontr‖ * ‖(hgn_mem n).toLp (gn n)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ C₀ * (eLpNorm (gn n) p volume).toReal := by
            rw [Lp.norm_toLp]
            exact mul_le_mul_of_nonneg_right
              (norm_beltramiNeumannInv_le hp1 hp_top (hμn n) hcontr) ENNReal.toReal_nonneg
    calc ENNReal.ofReal ‖beltramiNeumannInv hp1 hp_top (hμn n) hcontr ((hgn_mem n).toLp (gn n))‖
        ≤ ENNReal.ofReal (C₀ * (eLpNorm (gn n) p volume).toReal) := ENNReal.ofReal_le_ofReal hnorm
      _ = ENNReal.ofReal C₀ * ENNReal.ofReal (eLpNorm (gn n) p volume).toReal :=
          ENNReal.ofReal_mul hC₀_nn
      _ = ENNReal.ofReal C₀ * eLpNorm (gn n) p volume := by
          rw [ENNReal.ofReal_toReal (hgn_mem n).eLpNorm_lt_top.ne]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul hgn_lim (.inr ENNReal.ofReal_ne_top))
    (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall hbound_eLp)

/-- Uniform convergence `principalBeltramiMap μ_n → principalBeltramiMap μ` on `ℂ` under bounded
almost-everywhere convergence `μ_n → μ` with uniform compact support. -/
theorem tendstoUniformly_principalBeltramiMap_of_ae_tendsto {p : ℝ≥0} (hp2 : (2 : ℝ≥0) < p)
    [Fact (1 ≤ (p : ℝ≥0∞))] {k : ℝ} {μn : ℕ → ℂ → ℂ} {μ : ℂ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hμn : ∀ n, IsGlobalBeltramiCoeff k (μn n)) (hμ : IsGlobalBeltramiCoeff k μ)
    (hsuppn : ∀ n, support (μn n) ⊆ closedBall 0 R) (hsupp : support μ ⊆ closedBall 0 R)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1)
    (hae : ∀ᵐ z ∂volume, Tendsto (fun n ↦ μn n z) atTop (𝓝 (μ z))) :
    TendstoUniformly
      (fun n ↦ principalBeltramiMap (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top
        (hμn n) (hsuppn n) hcontr)
      (principalBeltramiMap (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top hμ hsupp hcontr)
      atTop := by
  have hp1 : (1 : ℝ≥0∞) < (p : ℝ≥0∞) := one_lt_coe_of_two_lt hp2
  obtain ⟨M, _, hsup⟩ := exists_sup_bound_cauchyTransform hp2 hR
  have hlim := tendsto_beltramiDensity_of_ae_tendsto hp1 ENNReal.coe_ne_top hμn hμ hsuppn hsupp
    hcontr hae
  have hlim_real : Tendsto (fun n ↦ M * (eLpNorm (beltramiDensity hp1 ENNReal.coe_ne_top (hμn n)
      (hsuppn n) hcontr - beltramiDensity hp1 ENNReal.coe_ne_top hμ hsupp hcontr)
      (p : ℝ≥0∞) volume).toReal) atTop (𝓝 0) := by
    have ht : Tendsto (fun n ↦ (eLpNorm (beltramiDensity hp1 ENNReal.coe_ne_top (hμn n)
        (hsuppn n) hcontr - beltramiDensity hp1 ENNReal.coe_ne_top hμ hsupp hcontr)
        (p : ℝ≥0∞) volume).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
    simpa using tendsto_const_nhds.mul ht
  have : (p : ℝ≥0∞).HolderConjugate (ENNReal.conjExponent (p : ℝ≥0∞)) :=
    ENNReal.HolderConjugate.conjExponent hp1.le
  have hq2 : ENNReal.conjExponent (p : ℝ≥0∞) < 2 := conjExponent_lt_two_of_two_lt hp2
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hlim_real.eventually (gt_mem_nhds hε)] with n hn z
  rw [dist_eq_norm, norm_sub_rev]
  set d₁ := beltramiDensity hp1 ENNReal.coe_ne_top (hμn n) (hsuppn n) hcontr
  set d₂ := beltramiDensity hp1 ENNReal.coe_ne_top hμ hsupp hcontr
  have hd₁ := memLp_beltramiDensity hp1 ENNReal.coe_ne_top (hμn n) (hsuppn n) hcontr
  have hd₂ := memLp_beltramiDensity hp1 ENNReal.coe_ne_top hμ hsupp hcontr
  have hi1 := TauCeti.integrable_sub_inv_smul_of_memLp hq2 hd₁
    (support_beltramiDensity_subset hp1 ENNReal.coe_ne_top (hμn n) (hsuppn n) hcontr) z
  have hi2 := TauCeti.integrable_sub_inv_smul_of_memLp hq2 hd₂
    (support_beltramiDensity_subset hp1 ENNReal.coe_ne_top hμ hsupp hcontr) z
  have hdiff_eq : principalBeltramiMap hp1 ENNReal.coe_ne_top (hμn n) (hsuppn n) hcontr z -
      principalBeltramiMap hp1 ENNReal.coe_ne_top hμ hsupp hcontr z =
      TauCeti.cauchyTransform (d₁ - d₂) z := by
    rw [principalBeltramiMap_apply, principalBeltramiMap_apply, add_sub_add_left_eq_sub,
      TauCeti.cauchyTransform_apply, TauCeti.cauchyTransform_apply, TauCeti.cauchyTransform_apply,
      ← smul_sub, ← integral_sub hi1 hi2]
    congr 1; congr 1 with w; simp only [smul_eq_mul, Pi.sub_apply]; ring
  rw [hdiff_eq]
  have hsupp_d : support (d₁ - d₂) ⊆ closedBall 0 R := by
    intro w hw; by_contra hnot; apply hw
    simp only [Pi.sub_apply, sub_eq_zero]
    dsimp only [d₁, d₂]
    rw [notMem_support.1 fun hf ↦ hnot (support_beltramiDensity_subset hp1 ENNReal.coe_ne_top
          (hμn n) (hsuppn n) hcontr hf),
        notMem_support.1 fun hf ↦ hnot (support_beltramiDensity_subset hp1 ENNReal.coe_ne_top
          hμ hsupp hcontr hf)]
  exact (hsup (d₁ - d₂) (hd₁.sub hd₂) hsupp_d z).trans_lt hn

end Complex.AhlforsBers
