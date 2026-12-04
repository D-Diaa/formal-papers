module

public import PaperLib.Probability.StochasticCalculus.TimeChangedMeasure
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Measurability

/-!
# Conditional Gaussian–Poisson Laws and Second Moments of Time-Changed Lévy Measures

Computes the conditional characteristic functional, first and second conditional moments, and
unconditional `L²` norms of a time-changed Lévy martingale random measure `μ`:

1. **Compound Gaussian–Poisson distribution (`ProbabilityTheory.gaussPoissonLaw`)**:
   - Law `(poissonMeasure h).bind (fun n ↦ gaussianReal (n - h) b)` with characteristic
     function `charFun_gaussPoissonLaw`, zero mean `integral_id_gaussPoissonLaw`, and variance
     `b + h` (`integral_sq_gaussPoissonLaw`).
   - Conditional characteristic functional disintegration `integral_eq_of_condCharFun`.
2. **Conditional and unconditional `L²` moments (`ProbabilityTheory.IsTimeChangedLevyMeasure`)**:
   - `memLp_two`: `μ Δ ∈ L²(P)` whenever `(P ⊗ Λ)(Ω × Δ) < ∞`.
   - `condExp_ae_eq_zero`: `𝔼[μ Δ | ℱ^Λ] = 0` `P`-a.s.
   - `condExp_sq_ae_eq`: `𝔼[(μ Δ)² | ℱ^Λ] = Λ(Δ).toReal` `P`-a.s.
   - `integral_sq_eq`: `𝔼[(μ Δ)²] = (P ⊗ Λ)(Ω × Δ).toReal`.

## Main declarations

* `ProbabilityTheory.gaussPoissonLaw`, `ProbabilityTheory.gaussPoissonLaw_def`,
  `ProbabilityTheory.isProbabilityMeasure_gaussPoissonLaw`,
  `ProbabilityTheory.measurable_gaussPoissonLaw`,
  `ProbabilityTheory.charFun_gaussPoissonLaw`,
  `ProbabilityTheory.integral_id_gaussPoissonLaw`,
  `ProbabilityTheory.integral_sq_gaussPoissonLaw`,
  `ProbabilityTheory.integral_eq_of_condCharFun`
* `ProbabilityTheory.IsTimeChangedLevyMeasure.memLp_two`,
  `ProbabilityTheory.IsTimeChangedLevyMeasure.condExp_ae_eq_zero`,
  `ProbabilityTheory.IsTimeChangedLevyMeasure.condExp_sq_ae_eq`,
  `ProbabilityTheory.IsTimeChangedLevyMeasure.integral_sq_eq`
-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasurableSpace MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Gaussian–Poisson law and conditional moments -/

section GaussPoisson

/-- The distribution on `ℝ` of an independent sum `G + (N - h)`, where `G ~ 𝒩(0, b)` and
`N ~ Po(h)`. -/
def gaussPoissonLaw (b h : ℝ≥0) : Measure ℝ :=
  (poissonMeasure h).bind fun n : ℕ ↦ gaussianReal ((n : ℝ) - (h : ℝ)) b

theorem gaussPoissonLaw_def (b h : ℝ≥0) :
    gaussPoissonLaw b h =
      (poissonMeasure h).bind fun n : ℕ ↦ gaussianReal ((n : ℝ) - (h : ℝ)) b := rfl

/-- `gaussPoissonLaw b h` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_gaussPoissonLaw (b h : ℝ≥0) :
    IsProbabilityMeasure (gaussPoissonLaw b h) :=
  ⟨by rw [gaussPoissonLaw_def, Measure.bind_apply MeasurableSet.univ
        Measurable.of_discrete.aemeasurable]
      simp⟩

/-- `gaussPoissonLaw b h` depends measurably on `(b, h) : ℝ≥0 × ℝ≥0`. -/
theorem measurable_gaussPoissonLaw :
    Measurable (fun p : ℝ≥0 × ℝ≥0 ↦ gaussPoissonLaw p.1 p.2) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have happly (p : ℝ≥0 × ℝ≥0) :
      gaussPoissonLaw p.1 p.2 s =
        ∑' n : ℕ, poissonMeasure p.2 {n} * gaussianReal ((n : ℝ) - (p.2 : ℝ)) p.1 s := by
    rw [gaussPoissonLaw_def, Measure.bind_apply hs Measurable.of_discrete.aemeasurable,
      lintegral_countable']
    refine tsum_congr fun n ↦ ?_
    rw [mul_comm]
  simp_rw [happly]
  refine Measurable.tsum fun n ↦ Measurable.mul ?_ ?_
  · exact (Measure.measurable_coe (measurableSet_singleton n)).comp
      (TauCeti.Probability.measurable_poissonMeasure.comp measurable_snd)
  · have harg : Measurable (fun p : ℝ≥0 × ℝ≥0 ↦ ((n : ℝ) - (p.2 : ℝ), p.1)) :=
      (measurable_const.sub (measurable_subtype_coe.comp measurable_snd)).prodMk measurable_fst
    exact (Measure.measurable_coe hs).comp (measurable_gaussianReal.comp harg)

/-- Characteristic function of `gaussPoissonLaw b h`. -/
theorem charFun_gaussPoissonLaw (b h : ℝ≥0) (u : ℝ) :
    charFun (gaussPoissonLaw b h) u =
      Complex.exp (-(1 / 2 : ℂ) * (u : ℂ) ^ 2 * (b : ℂ) +
        (Complex.exp (Complex.I * (u : ℂ)) - 1 - Complex.I * (u : ℂ)) * (h : ℂ)) := by
  have hint_exp : Integrable (fun y : ℝ ↦ Complex.exp ((u : ℂ) * (y : ℂ) * Complex.I))
      (gaussPoissonLaw b h) := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun y ↦ ?_)
    have : (u : ℂ) * (y : ℂ) * Complex.I = ((u * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [charFun_apply_real, gaussPoissonLaw_def,
    Measure.integral_bind Measurable.of_discrete.aemeasurable hint_exp]
  have hgauss_int (n : ℕ) :
      ∫ y : ℝ, Complex.exp ((u : ℂ) * (y : ℂ) * Complex.I) ∂
        (gaussianReal ((n : ℝ) - (h : ℝ)) b) =
      Complex.exp (-(1 / 2 : ℂ) * (u : ℂ) ^ 2 * (b : ℂ) -
        (u : ℂ) * (h : ℂ) * Complex.I) *
        Complex.exp ((u : ℂ) * (n : ℂ) * Complex.I) := by
    have h1 := ProbabilityTheory.charFun_gaussianReal
      (μ := (n : ℝ) - (h : ℝ)) (v := b) u
    rw [charFun_apply_real] at h1
    rw [h1, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hgauss_int, integral_const_mul]
  have hcharP : ∫ n : ℕ, Complex.exp ((u : ℂ) * (n : ℂ) * Complex.I) ∂(poissonMeasure h) =
      Complex.exp ((h : ℂ) * (Complex.exp ((u : ℂ) * Complex.I) - 1)) := by
    have h1 := ProbabilityTheory.charFun_map_cast_poissonMeasure h u
    rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)] at h1
    exact h1
  rw [hcharP, ← Complex.exp_add]
  congr 1
  field_simp
  ring

private lemma integral_sq_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal m v) = m ^ 2 + (v : ℝ) := by
  have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal m v) := memLp_id_gaussianReal 2
  have hvar := ProbabilityTheory.variance_id_gaussianReal (μ := m) (v := v)
  rw [variance_eq_sub hmem] at hvar
  dsimp only [id, Pi.pow_apply] at hvar
  rw [integral_id_gaussianReal] at hvar
  linarith

private lemma lintegral_sq_gaussPoissonLaw (b h : ℝ≥0) :
    ∫⁻ y : ℝ, ENNReal.ofReal (y ^ 2) ∂(gaussPoissonLaw b h) =
      ENNReal.ofReal ((b : ℝ) + (h : ℝ)) := by
  rw [gaussPoissonLaw_def, Measure.lintegral_bind Measurable.of_discrete.aemeasurable
    (by fun_prop)]
  have hinner (n : ℕ) :
      ∫⁻ y : ℝ, ENNReal.ofReal (y ^ 2) ∂(gaussianReal ((n : ℝ) - (h : ℝ)) b) =
        ENNReal.ofReal (((n : ℝ) - (h : ℝ)) ^ 2 + (b : ℝ)) := by
    have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal ((n : ℝ) - (h : ℝ)) b) :=
      memLp_id_gaussianReal 2
    have hsq := hmem.integrable_sq
    dsimp only [id] at hsq
    rw [← ofReal_integral_eq_lintegral_ofReal hsq
      (Filter.Eventually.of_forall fun y ↦ sq_nonneg y), integral_sq_gaussianReal]
  simp_rw [hinner]
  have hpois_mem : MemLp (id : ℝ → ℝ) 2 (Po(ℝ, h)) :=
    TauCeti.Probability.memLp_id_map_cast_poissonMeasure h 2
  have hint_nat : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure h) := by
    have h1 := hpois_mem.integrable one_le_two
    rwa [integrable_map_measure h1.aestronglyMeasurable (by fun_prop)] at h1
  have hint_nat_sq : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) (poissonMeasure h) := by
    have h1 := hpois_mem.integrable_sq
    rwa [integrable_map_measure h1.aestronglyMeasurable (by fun_prop)] at h1
  have hint_poly : Integrable (fun n : ℕ ↦ ((n : ℝ) - (h : ℝ)) ^ 2 + (b : ℝ))
      (poissonMeasure h) := by
    have hrew : (fun n : ℕ ↦ ((n : ℝ) - (h : ℝ)) ^ 2 + (b : ℝ)) =
        fun n : ℕ ↦ (n : ℝ) ^ 2 - (2 * (h : ℝ)) * (n : ℝ) + ((h : ℝ) ^ 2 + (b : ℝ)) := by
      ext n; ring
    rw [hrew]
    exact (hint_nat_sq.sub (hint_nat.const_mul _)).add (integrable_const _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_poly
    (Filter.Eventually.of_forall fun n ↦ by positivity)]
  congr 1
  have hvarP := TauCeti.Probability.variance_natCast_poissonMeasure h
  have hmemP : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (poissonMeasure h) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr hint_nat_sq
  rw [variance_eq_sub hmemP, TauCeti.Probability.integral_natCast_poissonMeasure] at hvarP
  dsimp only [Pi.pow_apply] at hvarP
  have hrew : (fun n : ℕ ↦ ((n : ℝ) - (h : ℝ)) ^ 2 + (b : ℝ)) =
      fun n : ℕ ↦ ((n : ℝ) ^ 2 - 2 * (h : ℝ) * (n : ℝ)) + ((h : ℝ) ^ 2 + (b : ℝ)) := by
    ext n; ring
  rw [hrew, integral_add (f := fun n : ℕ ↦ (n : ℝ) ^ 2 - 2 * (h : ℝ) * (n : ℝ))
      (g := fun _ : ℕ ↦ (h : ℝ) ^ 2 + (b : ℝ))
      (hint_nat_sq.sub (hint_nat.const_mul _)) (integrable_const _),
    integral_sub (f := fun n : ℕ ↦ (n : ℝ) ^ 2) (g := fun n : ℕ ↦ 2 * (h : ℝ) * (n : ℝ))
      hint_nat_sq (hint_nat.const_mul _),
    integral_const_mul, TauCeti.Probability.integral_natCast_poissonMeasure,
    integral_const, probReal_univ, one_smul]
  linarith

private lemma memLp_id_gaussPoissonLaw (b h : ℝ≥0) :
    MemLp (id : ℝ → ℝ) 2 (gaussPoissonLaw b h) := by
  refine (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr ⟨by fun_prop, ?_⟩
  dsimp only [id]
  have hpt : (fun y : ℝ ↦ ‖y ^ 2‖ₑ) = fun y : ℝ ↦ ENNReal.ofReal (y ^ 2) := by
    ext y
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg y)]
  rw [HasFiniteIntegral, hpt, lintegral_sq_gaussPoissonLaw]
  exact ENNReal.ofReal_lt_top

/-- Mean of `gaussPoissonLaw b h` is `0`. -/
theorem integral_id_gaussPoissonLaw (b h : ℝ≥0) :
    ∫ y : ℝ, y ∂(gaussPoissonLaw b h) = 0 := by
  have hint := (memLp_id_gaussPoissonLaw b h).integrable one_le_two
  change ∫ y : ℝ, id y ∂(gaussPoissonLaw b h) = 0
  rw [gaussPoissonLaw_def, Measure.integral_bind Measurable.of_discrete.aemeasurable hint]
  simp_rw [id, integral_id_gaussianReal]
  have hpois_mem : MemLp (id : ℝ → ℝ) 2 (Po(ℝ, h)) :=
    TauCeti.Probability.memLp_id_map_cast_poissonMeasure h 2
  have hint_nat : Integrable (fun n : ℕ ↦ (n : ℝ)) (poissonMeasure h) := by
    have h1 := hpois_mem.integrable one_le_two
    rwa [integrable_map_measure h1.aestronglyMeasurable (by fun_prop)] at h1
  rw [integral_sub hint_nat (integrable_const _),
    TauCeti.Probability.integral_natCast_poissonMeasure,
    integral_const, probReal_univ, one_smul, sub_self]

/-- Second moment of `gaussPoissonLaw b h` is `b + h`. -/
theorem integral_sq_gaussPoissonLaw (b h : ℝ≥0) :
    ∫ y : ℝ, y ^ 2 ∂(gaussPoissonLaw b h) = (b : ℝ) + (h : ℝ) := by
  have hint := (memLp_id_gaussPoissonLaw b h).integrable_sq
  have h1 := ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun y ↦ sq_nonneg y)
  dsimp only [id] at h1
  rw [lintegral_sq_gaussPoissonLaw] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun y ↦ sq_nonneg y) (by positivity)).mp h1

private lemma measurable_tsum_of {α : Type*} {m : MeasurableSpace α} {f : ℕ → α → ℝ≥0∞}
    (hf : ∀ i, Measurable[m] (f i)) : Measurable[m] (fun a ↦ ∑' i, f i a) :=
  Measurable.tsum hf

private instance sigmaFinite_finAppend {m M : ℕ} (μ₁ : Fin m → Measure ℝ)
    (μ₂ : Fin M → Measure ℝ) [h₁ : ∀ k, SigmaFinite (μ₁ k)] [h₂ : ∀ i, SigmaFinite (μ₂ i)]
    (idx : Fin (m + M)) : SigmaFinite (Fin.append μ₁ μ₂ idx) :=
  Fin.addCases (fun k ↦ by simpa using h₁ k) (fun i ↦ by simpa using h₂ i) idx

/-- Disintegrates a bounded `m₀`-conditioned observable of an `ℝⁿ`-valued random vector
against a product of conditional probability kernels given its conditional characteristic
functional. -/
theorem integral_eq_of_condCharFun {Ω : Type*} (m₀ : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm₀ : m₀ ≤ mΩ)
    {n : ℕ} (X : Fin n → Ω → ℝ) (hX : ∀ k, Measurable (X k))
    (κ : Fin n → Ω → Measure ℝ) (hκ_meas : ∀ k, Measurable[m₀] (κ k))
    (hκ_prob : ∀ k ω, IsProbabilityMeasure (κ k ω))
    (hchar : ∀ (F : Set Ω), MeasurableSet[m₀] F → ∀ (u : Fin n → ℝ),
      ∫ ω in F, Complex.exp (Complex.I * ∑ k, (u k : ℂ) * (X k ω : ℂ)) ∂P =
        ∫ ω in F, ∏ k, charFun (κ k ω) (u k) ∂P)
    {F : Set Ω} (hF : MeasurableSet[m₀] F)
    (Ψ : (Fin n → ℝ) → ℝ) (hΨ_meas : Measurable Ψ)
    (hΨ_bdd : ∃ C : ℝ, ∀ v : Fin n → ℝ, |Ψ v| ≤ C) :
    ∃ H : Ω → ℝ, AEStronglyMeasurable H P ∧
      (∀ ω, H ω = ∫ v : Fin n → ℝ, Ψ v ∂(Measure.pi fun k ↦ κ k ω)) ∧
      ∫ ω in F, Ψ (fun k ↦ X k ω) ∂P = ∫ ω in F, H ω ∂P := by
  classical
  let Kpi : Ω → Measure (Fin n → ℝ) := fun ω ↦ Measure.pi (fun k ↦ κ k ω)
  have hKpi_prob : ∀ ω, IsProbabilityMeasure (Kpi ω) :=
    fun ω ↦ Measure.pi.instIsProbabilityMeasure _
  have hKpi_meas : Measurable[m₀] Kpi := by
    refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
    have hpi_sys : IsPiSystem (Set.pi Set.univ '' Set.pi Set.univ
        fun _ : Fin n ↦ {s : Set ℝ | MeasurableSet s}) := by
      rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩ _
      refine ⟨fun k ↦ B₁ k ∩ B₂ k, ?_, ?_⟩
      · intro k _
        have h1 : MeasurableSet (B₁ k) := hB₁ k trivial
        have h2 : MeasurableSet (B₂ k) := hB₂ k trivial
        exact h1.inter h2
      · ext v
        simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, forall_true_left]
        exact forall_and
    refine MeasurableSpace.induction_on_inter (m := MeasurableSpace.pi)
      (C := fun S _ ↦ Measurable[m₀] (fun ω ↦ Kpi ω S))
      generateFrom_pi.symm hpi_sys (by simp)
      (by
        rintro _ ⟨B, hB, rfl⟩
        have happly : (fun ω ↦ Kpi ω (Set.univ.pi B)) = fun ω ↦ ∏ k, κ k ω (B k) := by
          ext ω; exact Measure.pi_pi _ B
        rw [happly]
        exact Finset.measurable_prod Finset.univ fun k _ ↦
          (Measure.measurable_coe (hB k trivial)).comp (hκ_meas k))
      (by
        intro T hT hTm
        have hcompl : (fun ω ↦ Kpi ω Tᶜ) = fun ω ↦ 1 - Kpi ω T := by
          ext ω; exact prob_compl_eq_one_sub hT
        rw [hcompl]
        exact measurable_const.sub hTm)
      (by
        intro f hf_disj hf_meas hf_ind
        have hunion : (fun ω ↦ Kpi ω (⋃ i, f i)) = fun ω ↦ ∑' i, Kpi ω (f i) := by
          ext ω; exact measure_iUnion hf_disj hf_meas
        rw [hunion]
        exact measurable_tsum_of hf_ind) S hS
  let toE : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := WithLp.toLp 2
  have htoE_meas : Measurable toE :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable
  let KE : Ω → Measure (EuclideanSpace ℝ (Fin n)) := fun ω ↦ (Kpi ω).map toE
  have hKE_prob : ∀ ω, IsProbabilityMeasure (KE ω) := fun ω ↦
    ⟨by rw [Measure.map_apply htoE_meas MeasurableSet.univ]; simp⟩
  have hKE_meas : Measurable[m₀] KE := (Measure.measurable_map _ htoE_meas).comp hKpi_meas
  let φ : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ toE (fun k ↦ X k ω)
  have hφ_meas : Measurable φ := htoE_meas.comp (Measurable.of_eval hX)
  let ρ₁ : Measure (EuclideanSpace ℝ (Fin n)) := (P.restrict F).map φ
  let ρ₂ : Measure (EuclideanSpace ℝ (Fin n)) := (P.restrict F).bind KE
  have hρ₁_fin : IsFiniteMeasure ρ₁ := Measure.isFiniteMeasure_map (P.restrict F) φ
  have hρ₂_fin : IsFiniteMeasure ρ₂ := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ (hKE_meas.mono hm₀ le_rfl).aemeasurable]
    have h1 : (fun ω ↦ KE ω Set.univ) = fun _ ↦ 1 := by ext ω; exact measure_univ
    rw [h1, lintegral_one]
    exact measure_lt_top (P.restrict F) Set.univ
  have hchar_eq : charFun ρ₁ = charFun ρ₂ := by
    ext t
    let u : Fin n → ℝ := fun k ↦ t.ofLp k
    have hinner (v : Fin n → ℝ) : ⟪toE v, t⟫_ℝ = ∑ k, u k * v k := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [toE, u, RCLike.inner_apply, mul_comm]
    have h1 : charFun ρ₁ t =
        ∫ ω in F, Complex.exp (Complex.I * ∑ k, (u k : ℂ) * (X k ω : ℂ)) ∂P := by
      rw [charFun_apply, integral_map hφ_meas.aemeasurable (by fun_prop)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [φ]
      rw [hinner]
      congr 1
      push_cast
      ring
    have hint_cf : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        Complex.exp ((⟪y, t⟫_ℝ : ℂ) * Complex.I)) ρ₂ := by
      refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [Complex.norm_exp_ofReal_mul_I]
    have h2 : charFun ρ₂ t = ∫ ω in F, ∏ k, charFun (κ k ω) (u k) ∂P := by
      rw [charFun_apply, Measure.integral_bind (hKE_meas.mono hm₀ le_rfl).aemeasurable hint_cf]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hcf := MeasureTheory.charFun_pi (μ := fun k ↦ κ k ω) t
      rw [charFun_apply] at hcf
      exact hcf
    rw [h1, h2, hchar F hF u]
  have hρ_eq : ρ₁ = ρ₂ := Measure.ext_of_charFun hchar_eq
  rcases hΨ_bdd with ⟨C, hC⟩
  let ΨE : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ Ψ y.ofLp
  have hΨE_meas : Measurable ΨE := hΨ_meas.comp (PiLp.continuous_ofLp 2 _).measurable
  have hΨE_bdd : ∀ y : EuclideanSpace ℝ (Fin n), ‖ΨE y‖ ≤ C := fun y ↦ by
    rw [Real.norm_eq_abs]; exact hC y.ofLp
  have hint_ΨE : Integrable ΨE ρ₂ := Integrable.of_bound hΨE_meas.aestronglyMeasurable C
    (Filter.Eventually.of_forall hΨE_bdd)
  have hint_eq : ∫ y, ΨE y ∂ρ₁ = ∫ y, ΨE y ∂ρ₂ := by rw [hρ_eq]
  rw [integral_map hφ_meas.aemeasurable hΨE_meas.aestronglyMeasurable,
    Measure.integral_bind (hKE_meas.mono hm₀ le_rfl).aemeasurable hint_ΨE] at hint_eq
  let H : Ω → ℝ := fun ω ↦ ∫ v : Fin n → ℝ, Ψ v ∂(Kpi ω)
  have hH_meas : Measurable H := by
    let sk : ℕ → SimpleFunc (Fin n → ℝ) ℝ := SimpleFunc.approxOn Ψ hΨ_meas Set.univ 0 trivial
    have hsk_meas (k : ℕ) : Measurable (fun ω ↦ ∫ v : Fin n → ℝ, sk k v ∂(Kpi ω)) := by
      have hrew : (fun ω ↦ ∫ v : Fin n → ℝ, sk k v ∂(Kpi ω)) =
          fun ω ↦ ∑ r ∈ (sk k).range, (Kpi ω (sk k ⁻¹' {r})).toReal * r := by
        ext ω
        have : IsFiniteMeasure (Kpi ω) := inferInstance
        rw [SimpleFunc.integral_eq_sum _ (sk k).integrable_of_isFiniteMeasure]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [Measure.real, smul_eq_mul]
      rw [hrew]
      refine Finset.measurable_sum _ fun r _ ↦ ?_
      exact (((Measure.measurable_coe ((sk k).measurableSet_fiber r)).comp
        (hKpi_meas.mono hm₀ le_rfl)).ennreal_toReal).mul_const r
    refine measurable_of_tendsto_metrizable hsk_meas (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    have : IsFiniteMeasure (Kpi ω) := inferInstance
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * C)
      (fun k ↦ (sk k).aestronglyMeasurable) (integrable_const (2 * C))
      (fun k ↦ Filter.Eventually.of_forall fun v ↦ ?_)
      (Filter.Eventually.of_forall fun v ↦
        SimpleFunc.tendsto_approxOn hΨ_meas trivial (by simp))
    exact (SimpleFunc.norm_approxOn_zero_le hΨ_meas trivial v k).trans
      (by rw [Real.norm_eq_abs]; linarith [hC v])
  refine ⟨H, hH_meas.aestronglyMeasurable, fun _ ↦ rfl, hint_eq.trans ?_⟩
  refine setIntegral_congr_ae (hm₀ F hF) (Filter.Eventually.of_forall fun ω _ ↦ ?_)
  dsimp only [KE, H]
  rw [integral_map htoE_meas.aemeasurable hΨE_meas.aestronglyMeasurable]

end GaussPoisson

/-! ### 2. Conditional moments and orthogonal increments -/

namespace IsTimeChangedLevyMeasure

section MomentsAndOrthogonality

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ} {lamB lamH : ℝ → Ω → ℝ} {ν : Measure ℝ} [SigmaFinite ν]
  {μ : Set (ℝ × ℝ) → Ω → ℝ} (hμ : IsTimeChangedLevyMeasure P T lamB lamH ν μ)
  (hlamB : Measurable (Function.uncurry lamB)) (hlamH : Measurable (Function.uncurry lamH))

include hlamB hlamH in
private lemma measurable_timeChangeKernelWeight :
    Measurable (timeChangeKernelWeight lamB lamH) := by
  refine Measurable.ite
    ((measurable_snd.comp measurable_snd) (measurableSet_singleton 0)) ?_ ?_
  · exact ENNReal.measurable_ofReal.comp
      (Measurable.comp hlamB ((measurable_fst.comp measurable_snd).prodMk measurable_fst))
  · exact ENNReal.measurable_ofReal.comp
      (Measurable.comp hlamH ((measurable_fst.comp measurable_snd).prodMk measurable_fst))

include hlamB hlamH in
/-- Measurability of `ω ↦ timeChangeKernel T lamB lamH ν ω Δ` for Borel `Δ`. -/
theorem measurable_timeChangeKernel_apply {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ) :
    Measurable (fun ω ↦ timeChangeKernel T lamB lamH ν ω Δ) := by
  have : SigmaFinite (jumpDiffusionMeasure ν) := sigmaFinite_jumpDiffusionMeasure ν
  have happly : (fun ω ↦ timeChangeKernel T lamB lamH ν ω Δ) =
      fun ω ↦ ∫⁻ tz, Δ.indicator (fun tz ↦ timeChangeKernelWeight lamB lamH (ω, tz)) tz ∂
        ((volume.restrict (Ioc 0 T)).prod (jumpDiffusionMeasure ν)) := by
    ext ω
    rw [timeChangeKernel_def, withDensity_apply _ hΔ, ← lintegral_indicator hΔ]
  rw [happly]
  have hpre : MeasurableSet {p : Ω × (ℝ × ℝ) | p.2 ∈ Δ} := measurable_snd hΔ
  have hind (ω : Ω) (tz : ℝ × ℝ) : Δ.indicator
      (fun tz ↦ timeChangeKernelWeight lamB lamH (ω, tz)) tz =
      {p : Ω × (ℝ × ℝ) | p.2 ∈ Δ}.indicator (timeChangeKernelWeight lamB lamH) (ω, tz) := by
    by_cases htz : tz ∈ Δ <;> simp [htz]
  simp_rw [hind]
  exact Measurable.lintegral_prod_right'
    (ν := (volume.restrict (Ioc 0 T)).prod (jumpDiffusionMeasure ν))
    ((measurable_timeChangeKernelWeight hlamB hlamH).indicator hpre)

include hlamB hlamH in
private lemma measurable_timeChangeKernel_toReal {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ) :
    Measurable[timeChangeSigmaAlgebra mΩ T lamB lamH ν]
      (fun ω ↦ (timeChangeKernel T lamB lamH ν ω Δ).toReal) := by
  rw [timeChangeSigmaAlgebra_def]
  refine measurable_iff_comap_le.mpr (le_inf ?_ ?_)
  · exact measurable_iff_comap_le.mp
      (measurable_timeChangeKernel_apply hlamB hlamH hΔ).ennreal_toReal
  · exact le_iSup₂_of_le (f := fun Δ (_ : MeasurableSet Δ) ↦
      MeasurableSpace.comap (fun ω ↦ (timeChangeKernel T lamB lamH ν ω Δ).toReal) inferInstance)
      Δ hΔ le_rfl

omit [IsProbabilityMeasure P] [SigmaFinite ν] mΩ in
private lemma timeChangeKernelB_apply_inter_zero {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ) (ω : Ω) :
    timeChangeKernelB T lamB ω (Δ ∩ (univ ×ˢ {(0 : ℝ)})) = timeChangeKernelB T lamB ω Δ := by
  have hprod (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) :
      timeChangeKernelB T lamB ω s =
        ∫⁻ t, s.indicator 1 (t, (0 : ℝ)) ∂
          ((volume.restrict (Ioc 0 T)).withDensity (fun t ↦ ENNReal.ofReal (lamB t ω))) := by
    rw [timeChangeKernelB_def, Measure.prod_apply
      (μ := (volume.restrict (Ioc 0 T)).withDensity (fun t ↦ ENNReal.ofReal (lamB t ω)))
      (ν := Measure.dirac (0 : ℝ)) hs]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : (t, (0 : ℝ)) ∈ s <;> simp [ht]
  rw [hprod _ (hΔ.inter (MeasurableSet.univ.prod (measurableSet_singleton 0))), hprod _ hΔ]
  refine lintegral_congr fun t ↦ ?_
  by_cases ht : (t, (0 : ℝ)) ∈ Δ <;> simp [ht]

omit [IsProbabilityMeasure P] mΩ in
private lemma timeChangeKernelH_apply_inter_zero {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ) (ω : Ω) :
    timeChangeKernelH T lamH ν ω (Δ ∩ (univ ×ˢ {(0 : ℝ)})) = 0 := by
  have hs : MeasurableSet (Δ ∩ (univ ×ˢ {(0 : ℝ)})) :=
    hΔ.inter (MeasurableSet.univ.prod (measurableSet_singleton 0))
  have hrew (t : ℝ) : (ν.restrict ({(0 : ℝ)}ᶜ)) (Prod.mk t ⁻¹' (Δ ∩ (univ ×ˢ {(0 : ℝ)}))) =
      ∫⁻ y, (Δ ∩ (univ ×ˢ {(0 : ℝ)})).indicator 1 (t, y) ∂(ν.restrict ({(0 : ℝ)}ᶜ)) :=
    (lintegral_indicator_one (hs.preimage measurable_prodMk_left)).symm
  rw [timeChangeKernelH_def, Measure.prod_apply
    (μ := (volume.restrict (Ioc 0 T)).withDensity (fun t ↦ ENNReal.ofReal (lamH t ω)))
    (ν := ν.restrict ({(0 : ℝ)}ᶜ)) hs]
  refine lintegral_eq_zero_iff' ?_ |>.mpr (Filter.Eventually.of_forall fun t ↦ ?_)
  · simp_rw [hrew]
    exact (Measurable.lintegral_prod_right' (ν := ν.restrict ({(0 : ℝ)}ᶜ))
      (measurable_indicator_const_iff 1 |>.mpr hs)).aemeasurable
  · have hsub : Prod.mk t ⁻¹' (Δ ∩ (univ ×ˢ {(0 : ℝ)})) ⊆ {(0 : ℝ)} := fun _ hz ↦ hz.2.2
    refine measure_mono_null hsub ?_
    simp [Measure.restrict_apply (measurableSet_singleton (0 : ℝ))]

omit [IsProbabilityMeasure P] [SigmaFinite ν] mΩ in
private lemma timeChangeKernelB_apply_inter_compl_zero {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ)
    (ω : Ω) : timeChangeKernelB T lamB ω (Δ ∩ (univ ×ˢ ({(0 : ℝ)}ᶜ))) = 0 := by
  have hs : MeasurableSet (Δ ∩ (univ ×ˢ ({(0 : ℝ)}ᶜ))) :=
    hΔ.inter (MeasurableSet.univ.prod (measurableSet_singleton 0).compl)
  have hrew (t : ℝ) : (Measure.dirac (0 : ℝ)) (Prod.mk t ⁻¹' (Δ ∩ (univ ×ˢ ({(0 : ℝ)}ᶜ)))) =
      ∫⁻ y, (Δ ∩ (univ ×ˢ ({(0 : ℝ)}ᶜ))).indicator 1 (t, y) ∂(Measure.dirac (0 : ℝ)) :=
    (lintegral_indicator_one (hs.preimage measurable_prodMk_left)).symm
  rw [timeChangeKernelB_def, Measure.prod_apply
    (μ := (volume.restrict (Ioc 0 T)).withDensity (fun t ↦ ENNReal.ofReal (lamB t ω)))
    (ν := Measure.dirac (0 : ℝ)) hs]
  refine lintegral_eq_zero_iff' ?_ |>.mpr (Filter.Eventually.of_forall fun t ↦ ?_)
  · simp_rw [hrew]
    exact (Measurable.lintegral_prod_right' (ν := Measure.dirac (0 : ℝ))
      (measurable_indicator_const_iff 1 |>.mpr hs)).aemeasurable
  · have hsub : Prod.mk t ⁻¹' (Δ ∩ (univ ×ˢ ({(0 : ℝ)}ᶜ))) ⊆ {(0 : ℝ)}ᶜ := fun _ hz ↦ hz.2.2
    exact measure_mono_null hsub (by simp)

omit [IsProbabilityMeasure P] mΩ in
private lemma timeChangeKernelH_apply_inter_compl_zero {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ)
    (ω : Ω) :
    timeChangeKernelH T lamH ν ω (Δ ∩ (univ ×ˢ ({(0 : ℝ)}ᶜ))) = timeChangeKernelH T lamH ν ω Δ := by
  have hs : MeasurableSet (Δ ∩ (univ ×ˢ ({(0 : ℝ)}ᶜ))) :=
    hΔ.inter (MeasurableSet.univ.prod (measurableSet_singleton 0).compl)
  rw [timeChangeKernelH_def, Measure.prod_apply
      (μ := (volume.restrict (Ioc 0 T)).withDensity (fun t ↦ ENNReal.ofReal (lamH t ω)))
      (ν := ν.restrict ({(0 : ℝ)}ᶜ)) hs,
    Measure.prod_apply
      (μ := (volume.restrict (Ioc 0 T)).withDensity (fun t ↦ ENNReal.ofReal (lamH t ω)))
      (ν := ν.restrict ({(0 : ℝ)}ᶜ)) hΔ]
  refine lintegral_congr fun t ↦ ?_
  have heq : (Prod.mk t ⁻¹' (Δ ∩ (univ ×ˢ ({(0 : ℝ)}ᶜ)))) ∩ ({(0 : ℝ)}ᶜ) =
      (Prod.mk t ⁻¹' Δ) ∩ ({(0 : ℝ)}ᶜ) := by
    ext z; simp
  rw [Measure.restrict_apply (hs.preimage measurable_prodMk_left),
    Measure.restrict_apply (hΔ.preimage measurable_prodMk_left), heq]

include hlamB hlamH in
private lemma timeChangeKernelB_eq_inter_zero {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ) (ω : Ω) :
    timeChangeKernelB T lamB ω Δ =
      timeChangeKernel T lamB lamH ν ω (Δ ∩ (univ ×ˢ {(0 : ℝ)})) := by
  have hB : Measurable (fun t ↦ lamB t ω) :=
    hlamB.comp (measurable_id.prodMk measurable_const)
  have hH : Measurable (fun t ↦ lamH t ω) :=
    hlamH.comp (measurable_id.prodMk measurable_const)
  rw [timeChangeKernel_eq_add (ν := ν) hB hH,
    add_apply, timeChangeKernelB_apply_inter_zero hΔ ω,
    timeChangeKernelH_apply_inter_zero (ν := ν) hΔ ω, add_zero]

include hlamB hlamH in
private lemma timeChangeKernelH_eq_inter_compl_zero {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ)
    (ω : Ω) :
    timeChangeKernelH T lamH ν ω Δ =
      timeChangeKernel T lamB lamH ν ω (Δ ∩ (univ ×ˢ ({(0 : ℝ)}ᶜ))) := by
  have hB : Measurable (fun t ↦ lamB t ω) :=
    hlamB.comp (measurable_id.prodMk measurable_const)
  have hH : Measurable (fun t ↦ lamH t ω) :=
    hlamH.comp (measurable_id.prodMk measurable_const)
  rw [timeChangeKernel_eq_add (ν := ν) hB hH,
    add_apply, timeChangeKernelB_apply_inter_compl_zero hΔ ω,
    timeChangeKernelH_apply_inter_compl_zero (ν := ν) hΔ ω, zero_add]

include hlamB hlamH in
/-- `ℱ^Λ`-measurability of `ω ↦ (timeChangeKernelB T lamB ω Δ).toReal`. -/
theorem measurable_timeChangeKernelB_toReal {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ) :
    Measurable[timeChangeSigmaAlgebra mΩ T lamB lamH ν]
      (fun ω ↦ (timeChangeKernelB T lamB ω Δ).toReal) := by
  have heq : (fun ω ↦ (timeChangeKernelB T lamB ω Δ).toReal) =
      fun ω ↦ (timeChangeKernel T lamB lamH ν ω (Δ ∩ (univ ×ˢ {(0 : ℝ)}))).toReal := by
    ext ω; rw [timeChangeKernelB_eq_inter_zero (ν := ν) hlamB hlamH hΔ ω]
  rw [heq]
  exact measurable_timeChangeKernel_toReal (ν := ν) hlamB hlamH
    (hΔ.inter (MeasurableSet.univ.prod (measurableSet_singleton 0)))

include hlamB hlamH in
/-- `ℱ^Λ`-measurability of `ω ↦ (timeChangeKernelH T lamH ν ω Δ).toReal`. -/
theorem measurable_timeChangeKernelH_toReal {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ) :
    Measurable[timeChangeSigmaAlgebra mΩ T lamB lamH ν]
      (fun ω ↦ (timeChangeKernelH T lamH ν ω Δ).toReal) := by
  have heq : (fun ω ↦ (timeChangeKernelH T lamH ν ω Δ).toReal) =
      fun ω ↦ (timeChangeKernel T lamB lamH ν ω (Δ ∩ (univ ×ˢ ({(0 : ℝ)}ᶜ)))).toReal := by
    ext ω; rw [timeChangeKernelH_eq_inter_compl_zero (ν := ν) hlamB hlamH hΔ ω]
  rw [heq]
  exact measurable_timeChangeKernel_toReal (ν := ν) hlamB hlamH
    (hΔ.inter (MeasurableSet.univ.prod (measurableSet_singleton 0).compl))

include hlamB hlamH in
omit [IsProbabilityMeasure P] in
private lemma timeChangeKernel_toReal_ae_eq_add {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ)
    (hΔ_fin : timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ Δ) < ⊤) :
    (fun ω ↦ (timeChangeKernel T lamB lamH ν ω Δ).toReal) =ᵐ[P]
      fun ω ↦ (timeChangeKernelB T lamB ω Δ).toReal + (timeChangeKernelH T lamH ν ω Δ).toReal := by
  have hlt : ∫⁻ ω, timeChangeKernel T lamB lamH ν ω Δ ∂P < ⊤ := by
    have h1 := timeChangeProdMeasure_apply_prod P (T := T) (ν := ν) hlamB hlamH
      MeasurableSet.univ hΔ
    rwa [← setLIntegral_univ, ← h1]
  have hae_fin : ∀ᵐ ω ∂P, timeChangeKernel T lamB lamH ν ω Δ ≠ ⊤ :=
    (ae_lt_top (measurable_timeChangeKernel_apply (ν := ν) hlamB hlamH hΔ) hlt.ne).mono
      fun _ h ↦ h.ne
  refine hae_fin.mono fun ω hω ↦ ?_
  have hB : Measurable (fun t ↦ lamB t ω) :=
    hlamB.comp (measurable_id.prodMk measurable_const)
  have hH : Measurable (fun t ↦ lamH t ω) :=
    hlamH.comp (measurable_id.prodMk measurable_const)
  have hsum := timeChangeKernel_eq_add (T := T) (ν := ν) hB hH (ω := ω)
  have happly : timeChangeKernel T lamB lamH ν ω Δ =
      timeChangeKernelB T lamB ω Δ + timeChangeKernelH T lamH ν ω Δ := by
    rw [hsum]; rfl
  dsimp only
  rw [happly] at hω ⊢
  exact ENNReal.toReal_add (ne_top_of_lt (lt_of_le_of_lt le_self_add hω.lt_top))
    (ne_top_of_lt (lt_of_le_of_lt le_add_self hω.lt_top))

omit [IsProbabilityMeasure P] [SigmaFinite ν] in
include hμ in
/-- `P`-almost-everywhere strong measurability of `μ Δ` when `(P ⊗ Λ)(Ω × Δ) < ∞`. -/
theorem measurable_apply {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ)
    (hΔ_fin : timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ Δ) < ⊤) :
    AEStronglyMeasurable (μ Δ) P := by
  have hsub : Δ ∩ (Icc 0 T ×ˢ univ) ⊆ Icc 0 T ×ˢ univ := Set.inter_subset_right
  have hfin' : timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ (Δ ∩ (Icc 0 T ×ˢ univ))) < ⊤ :=
    lt_of_le_of_lt (measure_mono (Set.prod_mono Subset.rfl Set.inter_subset_left)) hΔ_fin
  have hm := hμ.measurable_of_subset_Icc
    (hΔ.inter (measurableSet_Icc.prod MeasurableSet.univ)) hsub hfin'
  have hm₀ : Measurable (μ (Δ ∩ (Icc 0 T ×ˢ univ))) :=
    hm.mono ((rawRandomMeasureFiltration mΩ T μ).le T) le_rfl
  exact hm₀.aestronglyMeasurable.congr (hμ.ae_eq_restrict_horizon hΔ hΔ_fin).symm

/-- Conditional compound Gaussian–Poisson distribution of `μ Δ` given `ℱ^Λ`. -/
def condLawKernel (T : ℝ) (lamB lamH : ℝ → Ω → ℝ) (ν : Measure ℝ)
    (Δ : Set (ℝ × ℝ)) (ω : Ω) : Measure ℝ :=
  gaussPoissonLaw (Real.toNNReal (timeChangeKernelB T lamB ω Δ).toReal)
    (Real.toNNReal (timeChangeKernelH T lamH ν ω Δ).toReal)

/-- `condLawKernel` is a probability measure at every sample `ω`. -/
instance isProbabilityMeasure_condLawKernel (T : ℝ) (lamB lamH : ℝ → Ω → ℝ)
    (ν : Measure ℝ) (Δ : Set (ℝ × ℝ)) (ω : Ω) :
    IsProbabilityMeasure (condLawKernel T lamB lamH ν Δ ω) :=
  isProbabilityMeasure_gaussPoissonLaw _ _

omit [IsProbabilityMeasure P] [SigmaFinite ν] mΩ in
/-- Characteristic function of `condLawKernel T lamB lamH ν Δ ω`. -/
theorem charFun_condLawKernel (Δ : Set (ℝ × ℝ)) (ω : Ω) (u : ℝ) :
    charFun (condLawKernel T lamB lamH ν Δ ω) u =
      Complex.exp (-(1 / 2 : ℂ) * (u : ℂ) ^ 2 * ((timeChangeKernelB T lamB ω Δ).toReal : ℂ) +
        (Complex.exp (Complex.I * (u : ℂ)) - 1 - Complex.I * (u : ℂ)) *
          ((timeChangeKernelH T lamH ν ω Δ).toReal : ℂ)) := by
  unfold condLawKernel
  rw [charFun_gaussPoissonLaw,
    Real.coe_toNNReal _ ENNReal.toReal_nonneg,
    Real.coe_toNNReal _ ENNReal.toReal_nonneg]

omit [IsProbabilityMeasure P] [SigmaFinite ν] mΩ in
private lemma lintegral_sq_condLawKernel (Δ : Set (ℝ × ℝ)) (ω : Ω) :
    ∫⁻ y : ℝ, ENNReal.ofReal (y ^ 2) ∂(condLawKernel T lamB lamH ν Δ ω) =
      ENNReal.ofReal ((timeChangeKernelB T lamB ω Δ).toReal +
        (timeChangeKernelH T lamH ν ω Δ).toReal) := by
  unfold condLawKernel
  rw [lintegral_sq_gaussPoissonLaw,
    Real.coe_toNNReal _ ENNReal.toReal_nonneg,
    Real.coe_toNNReal _ ENNReal.toReal_nonneg]

omit [IsProbabilityMeasure P] [SigmaFinite ν] mΩ in
/-- First moment of `condLawKernel T lamB lamH ν Δ ω` vanishes identically. -/
theorem integral_id_condLawKernel (Δ : Set (ℝ × ℝ)) (ω : Ω) :
    ∫ y : ℝ, y ∂(condLawKernel T lamB lamH ν Δ ω) = 0 := by
  unfold condLawKernel
  exact integral_id_gaussPoissonLaw _ _

omit [IsProbabilityMeasure P] [SigmaFinite ν] mΩ in
/-- Second moment of `condLawKernel T lamB lamH ν Δ ω`. -/
theorem integral_sq_condLawKernel (Δ : Set (ℝ × ℝ)) (ω : Ω) :
    ∫ y : ℝ, y ^ 2 ∂(condLawKernel T lamB lamH ν Δ ω) =
      (timeChangeKernelB T lamB ω Δ).toReal + (timeChangeKernelH T lamH ν ω Δ).toReal := by
  unfold condLawKernel
  rw [integral_sq_gaussPoissonLaw,
    Real.coe_toNNReal _ ENNReal.toReal_nonneg,
    Real.coe_toNNReal _ ENNReal.toReal_nonneg]

omit [IsProbabilityMeasure P] [SigmaFinite ν] mΩ in
/-- Square-integrability of the identity under `condLawKernel T lamB lamH ν Δ ω`. -/
theorem integrable_sq_condLawKernel (Δ : Set (ℝ × ℝ)) (ω : Ω) :
    Integrable (fun y : ℝ ↦ y ^ 2) (condLawKernel T lamB lamH ν Δ ω) := by
  unfold condLawKernel
  exact (memLp_id_gaussPoissonLaw _ _).integrable_sq

include hlamB hlamH in
/-- `ℱ^Λ`-measurability of `ω ↦ condLawKernel T lamB lamH ν Δ ω`. -/
theorem measurable_condLawKernel {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ) :
    Measurable[timeChangeSigmaAlgebra mΩ T lamB lamH ν] (condLawKernel T lamB lamH ν Δ) := by
  change Measurable[timeChangeSigmaAlgebra mΩ T lamB lamH ν]
    ((fun p : ℝ≥0 × ℝ≥0 ↦ gaussPoissonLaw p.1 p.2) ∘
      (fun ω ↦ (Real.toNNReal (timeChangeKernelB T lamB ω Δ).toReal,
        Real.toNNReal (timeChangeKernelH T lamH ν ω Δ).toReal)))
  exact measurable_gaussPoissonLaw.comp
    (((measurable_timeChangeKernelB_toReal (ν := ν) hlamB hlamH hΔ).real_toNNReal).prodMk
      ((measurable_timeChangeKernelH_toReal (ν := ν) hlamB hlamH hΔ).real_toNNReal))

attribute [irreducible] condLawKernel

include hμ hlamB hlamH in
private lemma map_eq_bind_condLawKernel {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ)
    (hΔ_fin : timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ Δ) < ⊤)
    {F : Set Ω} (hF : MeasurableSet[timeChangeSigmaAlgebra mΩ T lamB lamH ν] F) :
    (P.restrict F).map (μ Δ) = (P.restrict F).bind (condLawKernel T lamB lamH ν Δ) := by
  have hℱΛ : timeChangeSigmaAlgebra mΩ T lamB lamH ν ≤ mΩ :=
    timeChangeSigmaAlgebra_le mΩ T lamB lamH ν
  have hFm : MeasurableSet F := hℱΛ F hF
  have hκ_meas : Measurable (condLawKernel T lamB lamH ν Δ) :=
    (measurable_condLawKernel hlamB hlamH hΔ).mono hℱΛ le_rfl
  have hfin₁ : IsFiniteMeasure ((P.restrict F).map (μ Δ)) :=
    Measure.isFiniteMeasure_map (P.restrict F) (μ Δ)
  have hfin₂ : IsFiniteMeasure ((P.restrict F).bind (condLawKernel T lamB lamH ν Δ)) := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ hκ_meas.aemeasurable]
    have h1 : (fun ω ↦ condLawKernel T lamB lamH ν Δ ω Set.univ) = fun _ ↦ 1 := by
      ext ω; exact measure_univ
    rw [h1, lintegral_one]
    exact measure_lt_top (P.restrict F) Set.univ
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  have hμ_meas := measurable_apply hμ hΔ hΔ_fin
  let fexp : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I * ((u : ℂ) * (μ Δ ω : ℂ)))
  have hint_exp : Integrable fexp P := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    have : Complex.I * ((u : ℂ) * (μ Δ ω : ℂ)) = ((u * μ Δ ω : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [show fexp ω = Complex.exp (Complex.I * ((u : ℂ) * (μ Δ ω : ℂ))) from rfl,
      this, Complex.norm_exp_ofReal_mul_I]
  have h1 : charFun ((P.restrict F).map (μ Δ)) u = ∫ ω in F, fexp ω ∂P := by
    rw [charFun_apply_real, integral_map hμ_meas.restrict.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp [fexp]; congr 1; ring
  have hcond := hμ.condCharFun_eq (n := 1) (fun _ ↦ Δ) (fun _ ↦ hΔ) (fun _ ↦ hΔ_fin)
    (fun i j h ↦ absurd (Subsingleton.elim i j) h) (fun _ ↦ u)
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hcond
  have hset : ∫ ω in F, fexp ω ∂P =
      ∫ ω in F, Complex.exp
        (-(1 / 2 : ℂ) * (u : ℂ) ^ 2 * ((timeChangeKernelB T lamB ω Δ).toReal : ℂ) +
          (Complex.exp (Complex.I * (u : ℂ)) - 1 - Complex.I * (u : ℂ)) *
            ((timeChangeKernelH T lamH ν ω Δ).toReal : ℂ)) ∂P := by
    rw [← setIntegral_condExp hℱΛ hint_exp hF]
    exact setIntegral_congr_ae hFm (hcond.mono fun ω hω _ ↦ hω)
  have hint_cf2 : Integrable (fun y : ℝ ↦ Complex.exp ((u : ℂ) * (y : ℂ) * Complex.I))
      ((P.restrict F).bind (condLawKernel T lamB lamH ν Δ)) := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun y ↦ ?_)
    have : (u : ℂ) * (y : ℂ) * Complex.I = ((u * y : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have h2 : charFun ((P.restrict F).bind (condLawKernel T lamB lamH ν Δ)) u =
      ∫ ω in F, charFun (condLawKernel T lamB lamH ν Δ ω) u ∂P := by
    rw [charFun_apply_real, Measure.integral_bind hκ_meas.aemeasurable hint_cf2]
    simp_rw [charFun_apply_real]
  rw [h1, hset, h2]
  simp_rw [charFun_condLawKernel]

include hμ hlamB hlamH in
/-- Square-integrability `μ Δ ∈ L²(P)` for every Borel set `Δ` with finite expected `Λ`-measure. -/
theorem memLp_two {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ)
    (hΔ_fin : timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ Δ) < ⊤) :
    MemLp (μ Δ) 2 P := by
  have hμ_meas := measurable_apply hμ hΔ hΔ_fin
  refine (memLp_two_iff_integrable_sq hμ_meas).mpr ?_
  have heq := map_eq_bind_condLawKernel hμ hlamB hlamH hΔ hΔ_fin MeasurableSet.univ
  have hκ_meas : Measurable (condLawKernel T lamB lamH ν Δ) :=
    (measurable_condLawKernel hlamB hlamH hΔ).mono
      (timeChangeSigmaAlgebra_le mΩ T lamB lamH ν) le_rfl
  have hlin : ∫⁻ ω, ENNReal.ofReal ((μ Δ ω) ^ 2) ∂P < ⊤ := by
    have h1 : ∫⁻ y : ℝ, ENNReal.ofReal (y ^ 2) ∂((P.restrict univ).map (μ Δ)) =
        ∫⁻ ω, ENNReal.ofReal ((μ Δ ω) ^ 2) ∂(P.restrict univ) :=
      lintegral_map' (by fun_prop) hμ_meas.restrict.aemeasurable
    rw [← Measure.restrict_univ (μ := P), ← h1, heq,
      Measure.lintegral_bind hκ_meas.aemeasurable (by fun_prop)]
    simp_rw [lintegral_sq_condLawKernel, Measure.restrict_univ]
    have hae := timeChangeKernel_toReal_ae_eq_add hlamB hlamH hΔ hΔ_fin
    have hcongr : ∫⁻ ω, ENNReal.ofReal ((timeChangeKernelB T lamB ω Δ).toReal +
        (timeChangeKernelH T lamH ν ω Δ).toReal) ∂P =
        ∫⁻ ω, ENNReal.ofReal ((timeChangeKernel T lamB lamH ν ω Δ).toReal) ∂P :=
      lintegral_congr_ae (hae.mono fun ω hω ↦ by dsimp at hω ⊢; rw [hω])
    rw [hcongr]
    refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ENNReal.ofReal_toReal_le) ?_
    have hprod := timeChangeProdMeasure_apply_prod P (T := T) (ν := ν) hlamB hlamH
      MeasurableSet.univ hΔ
    rwa [← setLIntegral_univ, ← hprod]
  refine ⟨(by fun_prop : AEStronglyMeasurable (fun ω ↦ (μ Δ ω) ^ 2) P), ?_⟩
  have hpt : (fun ω ↦ ‖(μ Δ ω) ^ 2‖ₑ) = fun ω ↦ ENNReal.ofReal ((μ Δ ω) ^ 2) := by
    ext ω
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
  rw [HasFiniteIntegral, hpt]
  exact hlin

include hμ hlamB hlamH in
/-- Conditional centering `𝔼[μ Δ | ℱ^Λ] = 0` `P`-almost surely. -/
theorem condExp_ae_eq_zero {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ)
    (hΔ_fin : timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ Δ) < ⊤) :
    P[μ Δ | timeChangeSigmaAlgebra mΩ T lamB lamH ν] =ᵐ[P] 0 := by
  have hℱΛ : timeChangeSigmaAlgebra mΩ T lamB lamH ν ≤ mΩ :=
    timeChangeSigmaAlgebra_le mΩ T lamB lamH ν
  have hint := (memLp_two hμ hlamB hlamH hΔ hΔ_fin).integrable one_le_two
  refine (ae_eq_condExp_of_forall_setIntegral_eq hℱΛ hint
    (fun _ _ _ ↦ integrable_zero _ _ _) (fun F hF _ ↦ ?_)
    stronglyMeasurable_zero.aestronglyMeasurable).symm
  simp only [Pi.zero_apply, integral_zero]
  have hμ_meas := measurable_apply hμ hΔ hΔ_fin
  have hκ_meas : Measurable (condLawKernel T lamB lamH ν Δ) :=
    (measurable_condLawKernel hlamB hlamH hΔ).mono hℱΛ le_rfl
  have heq := map_eq_bind_condLawKernel hμ hlamB hlamH hΔ hΔ_fin hF
  have hint_id : Integrable (fun y : ℝ ↦ y)
      ((P.restrict F).bind (condLawKernel T lamB lamH ν Δ)) := by
    rw [← heq]
    exact (integrable_map_measure (by fun_prop) hμ_meas.restrict.aemeasurable).mpr hint.integrableOn
  have h1 : ∫ ω in F, μ Δ ω ∂P = ∫ y : ℝ, y ∂((P.restrict F).map (μ Δ)) :=
    (integral_map hμ_meas.restrict.aemeasurable
      (aestronglyMeasurable_id : AEStronglyMeasurable (fun y : ℝ ↦ y) _)).symm
  rw [h1, heq, Measure.integral_bind hκ_meas.aemeasurable hint_id]
  simp_rw [integral_id_condLawKernel, integral_zero]

include hμ hlamB hlamH in
/-- Conditional second moment `𝔼[(μ Δ)² | ℱ^Λ] = Λ(Δ).toReal` `P`-almost surely. -/
theorem condExp_sq_ae_eq {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ)
    (hΔ_fin : timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ Δ) < ⊤) :
    P[fun ω ↦ (μ Δ ω) ^ 2 | timeChangeSigmaAlgebra mΩ T lamB lamH ν] =ᵐ[P]
      fun ω ↦ (timeChangeKernel T lamB lamH ν ω Δ).toReal := by
  have hℱΛ : timeChangeSigmaAlgebra mΩ T lamB lamH ν ≤ mΩ :=
    timeChangeSigmaAlgebra_le mΩ T lamB lamH ν
  have hint_sq := (memLp_two hμ hlamB hlamH hΔ hΔ_fin).integrable_sq
  have hRHS_sm : StronglyMeasurable[timeChangeSigmaAlgebra mΩ T lamB lamH ν]
      (fun ω ↦ (timeChangeKernel T lamB lamH ν ω Δ).toReal) :=
    (measurable_timeChangeKernel_toReal hlamB hlamH hΔ).stronglyMeasurable
  have hae_add := timeChangeKernel_toReal_ae_eq_add hlamB hlamH hΔ hΔ_fin
  have hint_RHS : Integrable (fun ω ↦ (timeChangeKernel T lamB lamH ν ω Δ).toReal) P := by
    have hmeas_R : AEStronglyMeasurable
        (fun ω ↦ (timeChangeKernel T lamB lamH ν ω Δ).toReal) P :=
      (hRHS_sm.mono hℱΛ).aestronglyMeasurable
    refine ⟨hmeas_R, ?_⟩
    have hpt : (fun ω ↦ ‖(timeChangeKernel T lamB lamH ν ω Δ).toReal‖ₑ) =
        fun ω ↦ ENNReal.ofReal ((timeChangeKernel T lamB lamH ν ω Δ).toReal) := by
      ext ω
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    rw [HasFiniteIntegral, hpt]
    refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ENNReal.ofReal_toReal_le) ?_
    have hprod := timeChangeProdMeasure_apply_prod P (T := T) (ν := ν) hlamB hlamH
      MeasurableSet.univ hΔ
    rwa [← setLIntegral_univ, ← hprod]
  refine (ae_eq_condExp_of_forall_setIntegral_eq hℱΛ hint_sq
    (fun _ _ _ ↦ hint_RHS.integrableOn) (fun F hF _ ↦ ?_)
    hRHS_sm.aestronglyMeasurable).symm
  have hμ_meas := measurable_apply hμ hΔ hΔ_fin
  have hκ_meas : Measurable (condLawKernel T lamB lamH ν Δ) :=
    (measurable_condLawKernel hlamB hlamH hΔ).mono hℱΛ le_rfl
  have heq := map_eq_bind_condLawKernel hμ hlamB hlamH hΔ hΔ_fin hF
  have hint_y2 : Integrable (fun y : ℝ ↦ y ^ 2)
      ((P.restrict F).bind (condLawKernel T lamB lamH ν Δ)) := by
    rw [← heq]
    exact (integrable_map_measure (by fun_prop) hμ_meas.restrict.aemeasurable).mpr
      hint_sq.integrableOn
  have h1 : ∫ ω in F, (μ Δ ω) ^ 2 ∂P = ∫ y : ℝ, y ^ 2 ∂((P.restrict F).map (μ Δ)) :=
    (integral_map hμ_meas.restrict.aemeasurable
      ((continuous_pow 2).aestronglyMeasurable)).symm
  rw [h1, heq, Measure.integral_bind hκ_meas.aemeasurable hint_y2]
  simp_rw [integral_sq_condLawKernel]
  exact setIntegral_congr_ae (hℱΛ F hF) (hae_add.mono fun ω hω _ ↦ hω)

include hμ hlamB hlamH in
/-- Second moment identity `𝔼[(μ Δ)²] = (P ⊗ Λ)(Ω × Δ).toReal`. -/
theorem integral_sq_eq {Δ : Set (ℝ × ℝ)} (hΔ : MeasurableSet Δ)
    (hΔ_fin : timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ Δ) < ⊤) :
    ∫ ω, (μ Δ ω) ^ 2 ∂P =
      (timeChangeProdMeasure P T lamB lamH ν (univ ×ˢ Δ)).toReal := by
  have hℱΛ := timeChangeSigmaAlgebra_le mΩ T lamB lamH ν
  have hce := condExp_sq_ae_eq hμ hlamB hlamH hΔ hΔ_fin
  have h1 : ∫ ω, (μ Δ ω) ^ 2 ∂P =
      ∫ ω, (timeChangeKernel T lamB lamH ν ω Δ).toReal ∂P := by
    rw [← integral_condExp hℱΛ]
    exact integral_congr_ae hce
  have hlt : ∫⁻ ω, timeChangeKernel T lamB lamH ν ω Δ ∂P < ⊤ := by
    have hp := timeChangeProdMeasure_apply_prod P (T := T) (ν := ν) hlamB hlamH
      MeasurableSet.univ hΔ
    rwa [← setLIntegral_univ, ← hp]
  have hae_lt : ∀ᵐ ω ∂P, timeChangeKernel T lamB lamH ν ω Δ < ⊤ :=
    ae_lt_top (measurable_timeChangeKernel_apply (ν := ν) hlamB hlamH hΔ) hlt.ne
  rw [h1, integral_toReal (measurable_timeChangeKernel_apply (ν := ν) hlamB hlamH hΔ).aemeasurable
    hae_lt, timeChangeProdMeasure_apply_prod P (T := T) (ν := ν) hlamB hlamH
    MeasurableSet.univ hΔ, setLIntegral_univ]


end MomentsAndOrthogonality

end IsTimeChangedLevyMeasure

end ProbabilityTheory
