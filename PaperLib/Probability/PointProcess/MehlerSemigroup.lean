module

public import PaperLib.Probability.PointProcess.RealWickDensity

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Poisson Mehler Semigroup on Configuration Space

Constructs `PaperLib.ProbabilityTheory.poissonMehlerParam` and
`PaperLib.ProbabilityTheory.poissonMehler` on configuration space `Measure X` via `L¹` Poisson Wick
polynomial approximations, establishes coupling pushforward identities, joint measurability,
conditional expectation representation under `mehlerCouplingLaw`, endpoint evaluations at `u = 1`
and `u = 0`, `L^p` contraction, `L²` symmetry, spectral gap contraction, linearity under
subtraction, and action on finite Wick linear combinations under standard Lean axioms.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TauCeti.Probability
open _root_.ProbabilityTheory
open scoped ENNReal NNReal _root_.ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. `L¹` Wick Approximations and Construction of `poissonMehlerParam` and `poissonMehler` -/

section MehlerConstruction

variable {X α : Type*} [MeasurableSpace X] [MeasurableSpace α]

/-- The base coordinate `mehlerBase` preserves measure from `mehlerCouplingLaw Λ` to
`Λ.poissonLaw`. -/
theorem measurePreserving_mehlerBase (Λ : Measure X) [SigmaFinite Λ] :
    MeasurePreserving mehlerBase (mehlerCouplingLaw Λ) Λ.poissonLaw :=
  ⟨measurable_mehlerBase, ((isPoissonRandomMeasure_mehlerBase Λ).map_eq
    (isPoissonRandomMeasure_poissonLaw Λ)).trans Measure.map_id⟩

/-- For `u ∈ [0, 1]`, the shifted coordinate `mehlerShift Λ u` preserves measure from
`mehlerCouplingLaw Λ` to `Λ.poissonLaw`. -/
theorem measurePreserving_mehlerShift (Λ : Measure X) [SigmaFinite Λ] {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    MeasurePreserving (mehlerShift Λ u) (mehlerCouplingLaw Λ) Λ.poissonLaw :=
  ⟨measurable_mehlerShift Λ u, ((isPoissonRandomMeasure_mehlerShift Λ hu.1 hu.2).map_eq
    (isPoissonRandomMeasure_poissonLaw Λ)).trans Measure.map_id⟩

/-- Pushing forward `mehlerCouplingLaw Λ` along `mehlerBase` identifies integrals against
`Λ.poissonLaw`. -/
theorem integral_comp_mehlerBase {Λ : Measure X} [SigmaFinite Λ] {f : Measure X → ℝ}
    (hf : Measurable f) :
    ∫ ω, f (mehlerBase ω) ∂(mehlerCouplingLaw Λ) = ∫ μ, f μ ∂Λ.poissonLaw := by
  have hmp := measurePreserving_mehlerBase Λ
  rw [← hmp.map_eq, integral_map hmp.aemeasurable hf.aestronglyMeasurable]

/-- For `u ∈ [0, 1]`, pushing forward `mehlerCouplingLaw Λ` along `mehlerShift Λ u` identifies
integrals against `Λ.poissonLaw`. -/
theorem integral_comp_mehlerShift {Λ : Measure X} [SigmaFinite Λ] {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) {f : Measure X → ℝ} (hf : Measurable f) :
    ∫ ω, f (mehlerShift Λ u ω) ∂(mehlerCouplingLaw Λ) = ∫ μ, f μ ∂Λ.poissonLaw := by
  have hmp := measurePreserving_mehlerShift Λ hu
  rw [← hmp.map_eq, integral_map hmp.aemeasurable hf.aestronglyMeasurable]

/-- Almost everywhere equality on `mehlerCouplingLaw Λ` after composition with `mehlerBase` implies
`Λ.poissonLaw`-almost everywhere equality. -/
theorem ae_eq_of_ae_eq_comp_mehlerBase {Λ : Measure X} [SigmaFinite Λ]
    {f g : Measure X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hae : (fun ω ↦ f (mehlerBase ω)) =ᵐ[mehlerCouplingLaw Λ] fun ω ↦ g (mehlerBase ω)) :
    f =ᵐ[Λ.poissonLaw] g := by
  have hS : MeasurableSet {μ : Measure X | f μ ≠ g μ} := (measurableSet_eq_fun hf hg).compl
  rw [Filter.EventuallyEq, ae_iff]
  change Λ.poissonLaw {μ : Measure X | f μ ≠ g μ} = 0
  rw [← (measurePreserving_mehlerBase Λ).measure_preimage hS.nullMeasurableSet]
  exact ae_iff.mp hae

private lemma eLpNorm_two_eq_ofReal_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : Ω → ℝ} (hg : MemLp g 2 P) :
    eLpNorm g 2 P = ENNReal.ofReal (√(∫ ω, g ω ^ 2 ∂P)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hg.aestronglyMeasurable, ENNReal.toReal_ofNat]
  have hlint : (∫⁻ ω, ‖g ω‖ₑ ^ (2 : ℝ) ∂P) = ∫⁻ ω, ENNReal.ofReal (g ω ^ 2) ∂P :=
    lintegral_congr fun ω ↦ by
      rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hg.integrable_sq
      (Eventually.of_forall fun _ ↦ sq_nonneg _), Real.sqrt_eq_rpow,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)]

private lemma abs_integral_sub_mul_le_of_eLpNorm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {φ W h : Ω → ℝ} (hφ : MemLp φ 2 P) (hW : MemLp W 2 P) (hh : MemLp h 2 P)
    {δ : ℝ} (hδ : 0 ≤ δ) (herr : eLpNorm (φ - W) 2 P ≤ ENNReal.ofReal δ) :
    |∫ ω, φ ω * h ω ∂P - ∫ ω, W ω * h ω ∂P| ≤ δ * √(∫ ω, h ω ^ 2 ∂P) := by
  have hdiff : MemLp (φ - W) 2 P := hφ.sub hW
  have hsq_le : ∫ ω, (φ ω - W ω) ^ 2 ∂P ≤ δ ^ 2 := by
    rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq hdiff] at herr
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((ENNReal.ofReal_le_ofReal_iff hδ).mp herr) 2
    rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at h2
  have hbound : (∫ ω, (φ ω - W ω) * h ω ∂P) ^ 2 ≤ (δ * √(∫ ω, h ω ^ 2 ∂P)) ^ 2 :=
    (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hdiff hh).trans
      ((mul_le_mul_of_nonneg_right hsq_le (integral_nonneg fun _ ↦ sq_nonneg _)).trans_eq
        (by rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]))
  have h1 : Integrable (fun ω ↦ φ ω * h ω) P := hφ.integrable_mul hh
  have h2 : Integrable (fun ω ↦ W ω * h ω) P := hW.integrable_mul hh
  rw [← integral_sub h1 h2, show (fun ω ↦ φ ω * h ω - W ω * h ω) = fun ω ↦ (φ ω - W ω) * h ω from
    funext fun _ ↦ by ring]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hbound (mul_nonneg hδ (Real.sqrt_nonneg _)))

private lemma ofReal_integral_abs_sub_eq_eLpNorm_one {Λ : Measure X} [SigmaFinite Λ]
    {f g : Measure X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable f Λ.poissonLaw) (hgi : Integrable g Λ.poissonLaw) :
    ENNReal.ofReal (∫ μ, |f μ - g μ| ∂Λ.poissonLaw) = eLpNorm (f - g) 1 Λ.poissonLaw := by
  have hsub : Integrable (fun μ ↦ |f μ - g μ|) Λ.poissonLaw := (hfi.sub hgi).abs
  rw [ofReal_integral_eq_lintegral_ofReal hsub (Eventually.of_forall fun _ ↦ abs_nonneg _),
    eLpNorm_one_eq_lintegral_eNorm (hf.sub hg).aestronglyMeasurable]
  exact lintegral_congr fun μ ↦ (Real.eNorm_eq_ofReal_abs _).symm

private lemma measurable_finsetSum_realWickFun (Λ : Measure X) {k : ℕ} (c : Fin k → ℝ)
    (P : Fin k → RealPoissonPart X Λ) (u : ℝ) :
    Measurable fun μ : Measure X ↦
      ∑ i : Fin k, c i * realWickFun Λ (P i).sets (fun j ↦ u * (P i).coeff j) μ :=
  Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul (measurable_realWickFun Λ (P i).measurable _)

private lemma memLp_finsetSum_realWickFun {Λ : Measure X} [SigmaFinite Λ] {k : ℕ} (c : Fin k → ℝ)
    (P : Fin k → RealPoissonPart X Λ) (u : ℝ) :
    MemLp (fun μ : Measure X ↦
        ∑ i : Fin k, c i * realWickFun Λ (P i).sets (fun j ↦ u * (P i).coeff j) μ)
      2 Λ.poissonLaw :=
  memLp_finsetSum Finset.univ fun i _ ↦ (memLp_realWickFun ((P i).scale u)).const_mul (c i)

private lemma realWickFun_congr_part {Λ : Measure X} {P Q : RealPoissonPart X Λ} (h : P = Q)
    (u : ℝ) (μ : Measure X) :
    realWickFun Λ P.sets (fun j ↦ u * P.coeff j) μ =
      realWickFun Λ Q.sets (fun j ↦ u * Q.coeff j) μ := by subst h; rfl

private lemma realWickFun_congr_part_one {Λ : Measure X} {P Q : RealPoissonPart X Λ} (h : P = Q)
    (μ : Measure X) :
    realWickFun Λ P.sets P.coeff μ = realWickFun Λ Q.sets Q.coeff μ := by subst h; rfl

private def wickProdSum (Λ : Measure X) {k : ℕ} (c : Fin k → ℝ) (A : Fin k → Set α)
    (P : Fin k → RealPoissonPart X Λ) (u : ℝ) (a : α) (μ : Measure X) : ℝ :=
  ∑ i : Fin k, c i * (A i).indicator 1 a *
    realWickFun Λ (P i).sets (fun j ↦ u * (P i).coeff j) μ

private lemma measurable_wickProdSum_uncurry (Λ : Measure X) {k : ℕ} (c : Fin k → ℝ)
    {A : Fin k → Set α} (hA : ∀ i, MeasurableSet (A i)) (P : Fin k → RealPoissonPart X Λ) :
    Measurable fun p : ℝ × α × Measure X ↦ wickProdSum Λ c A P p.1 p.2.1 p.2.2 :=
  Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_const.mul ((measurable_one.indicator (hA i)).comp
      (measurable_fst.comp measurable_snd))).mul
      ((measurable_realWickFun_param Λ (P i).measurable (P i).coeff).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

omit [MeasurableSpace α] in
private lemma wickProdSum_zero (Λ : Measure X) {k : ℕ} (c : Fin k → ℝ) (A : Fin k → Set α)
    (P : Fin k → RealPoissonPart X Λ) (a : α) (μ : Measure X) :
    wickProdSum Λ c A P 0 a μ = ∑ i : Fin k, c i * (A i).indicator 1 a :=
  Finset.sum_congr rfl fun i _ ↦ by
    have hw : realWickFun Λ (P i).sets (fun j ↦ 0 * (P i).coeff j) μ = 1 := by
      simp [realWickFun_apply]
    rw [hw, mul_one]

omit [MeasurableSpace α] in
private lemma wickProdSum_one (Λ : Measure X) {k : ℕ} (c : Fin k → ℝ) (A : Fin k → Set α)
    (P : Fin k → RealPoissonPart X Λ) (a : α) (μ : Measure X) :
    wickProdSum Λ c A P 1 a μ =
      ∑ i : Fin k, c i * (A i).indicator 1 a * realWickFun Λ (P i).sets (P i).coeff μ :=
  Finset.sum_congr rfl fun _ _ ↦ by simp only [one_mul]

private lemma finsetSum_realWickFun_scale_ae_eq_condExp {Λ : Measure X} [SigmaFinite Λ]
    {k : ℕ} (c : Fin k → ℝ) (P : Fin k → RealPoissonPart X Λ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    (fun ω ↦ ∑ i : Fin k,
        c i * realWickFun Λ (P i).sets (fun j ↦ u * (P i).coeff j) (mehlerBase ω))
      =ᵐ[mehlerCouplingLaw Λ]
      (mehlerCouplingLaw Λ)[fun ω ↦
        ∑ i : Fin k, c i * realWickFun Λ (P i).sets (P i).coeff (mehlerShift Λ u ω) |
        MeasurableSpace.comap mehlerBase inferInstance] := by
  have _ := isProbabilityMeasure_mehlerCouplingLaw Λ
  have hm := measurable_mehlerBase (X := X).comap_le
  have hmp_b := measurePreserving_mehlerBase Λ
  have hmp_s := measurePreserving_mehlerShift Λ hu
  let g₀ : Measure X → ℝ := fun μ ↦
    ∑ i : Fin k, c i * realWickFun Λ (P i).sets (fun j ↦ u * (P i).coeff j) μ
  let f₀ : Measure X → ℝ := fun μ ↦ ∑ i : Fin k, c i * realWickFun Λ (P i).sets (P i).coeff μ
  have hg₀_m : Measurable g₀ := measurable_finsetSum_realWickFun Λ c P u
  have hf₀_m : Measurable f₀ := by
    simpa only [one_mul] using measurable_finsetSum_realWickFun Λ c P 1
  have hg₀_mem : MemLp g₀ 2 Λ.poissonLaw := memLp_finsetSum_realWickFun c P u
  have hf₀_mem : MemLp f₀ 2 Λ.poissonLaw := by
    simpa only [one_mul] using memLp_finsetSum_realWickFun c P 1
  have hg_mem := hg₀_mem.comp_measurePreserving hmp_b
  have hf_mem := hf₀_mem.comp_measurePreserving hmp_s
  have hint_wick (Q : RealPoissonPart X Λ) :
      ∫ ω, realWickFun Λ Q.sets Q.coeff (mehlerBase ω) * f₀ (mehlerShift Λ u ω)
          ∂(mehlerCouplingLaw Λ) =
        ∫ ω, realWickFun Λ Q.sets Q.coeff (mehlerBase ω) * g₀ (mehlerBase ω)
          ∂(mehlerCouplingLaw Λ) := by
    have hQ_b := (memLp_realWickFun Q).comp_measurePreserving hmp_b
    have hterm_s (i : Fin k) : Integrable (fun ω ↦ realWickFun Λ Q.sets Q.coeff (mehlerBase ω) *
        (c i * realWickFun Λ (P i).sets (P i).coeff (mehlerShift Λ u ω)))
        (mehlerCouplingLaw Λ) :=
      hQ_b.integrable_mul (((memLp_realWickFun (P i)).const_mul (c i)).comp_measurePreserving hmp_s)
    have hterm_b (i : Fin k) : Integrable (fun ω ↦ realWickFun Λ Q.sets Q.coeff (mehlerBase ω) *
        (c i * realWickFun Λ (P i).sets (fun j ↦ u * (P i).coeff j) (mehlerBase ω)))
        (mehlerCouplingLaw Λ) :=
      hQ_b.integrable_mul
        (((memLp_realWickFun ((P i).scale u)).const_mul (c i)).comp_measurePreserving hmp_b)
    simp_rw [f₀, g₀, Finset.mul_sum]
    rw [integral_finsetSum Finset.univ (fun i _ ↦ hterm_s i),
      integral_finsetSum Finset.univ (fun i _ ↦ hterm_b i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [mul_left_comm _ (c i), integral_const_mul,
      integral_realWickFun_base_shift_eq Q (P i) hu.1 hu.2]
    congr 1
    exact (integral_comp_mehlerBase ((measurable_realWickFun Λ Q.measurable Q.coeff).mul
      (measurable_realWickFun Λ (P i).measurable _))).symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm (hf_mem.integrable one_le_two)
    (fun _ _ _ ↦ (hg_mem.integrable one_le_two).integrableOn) (fun s hs _ ↦ ?_)
    (hg₀_m.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable.aestronglyMeasurable
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
  let φ : Measure X → ℝ := B.indicator fun _ ↦ 1
  have hφ_mem : MemLp φ 2 Λ.poissonLaw := memLp_indicator_const (2 : ℝ≥0∞) hB.nullMeasurableSet
    (1 : ℝ) (Or.inr (measure_ne_top Λ.poissonLaw B))
  have hset_ind (ψ : _ → ℝ) : ∫ ω in mehlerBase ⁻¹' B, ψ ω ∂(mehlerCouplingLaw Λ) =
      ∫ ω, φ (mehlerBase ω) * ψ ω ∂(mehlerCouplingLaw Λ) := by
    rw [← integral_indicator (measurable_mehlerBase hB)]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : mehlerBase ω ∈ B
    · simp only [φ, indicator_of_mem (mem_preimage.mpr hω), indicator_of_mem hω, one_mul]
    · simp only [φ, indicator_of_notMem (mt mem_preimage.mp hω), indicator_of_notMem hω, zero_mul]
  rw [hset_ind (fun ω ↦ g₀ (mehlerBase ω)), hset_ind (fun ω ↦ f₀ (mehlerShift Λ u ω)),
    ← sub_eq_zero, ← abs_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _)
  rw [zero_add]
  let M : ℝ := √(∫ μ, g₀ μ ^ 2 ∂Λ.poissonLaw) + √(∫ μ, f₀ μ ^ 2 ∂Λ.poissonLaw) + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨n, d, R, hR_err⟩ := exists_finsetSum_realWickFun_Lp_lt Λ hφ_mem (div_pos hε hM_pos)
  let W : Measure X → ℝ := fun μ ↦ ∑ j : Fin n, d j * realWickFun Λ (R j).sets (R j).coeff μ
  have hW_mem : MemLp W 2 Λ.poissonLaw := by
    simpa only [one_mul] using memLp_finsetSum_realWickFun d R 1
  have hW_eq : ∫ ω, W (mehlerBase ω) * f₀ (mehlerShift Λ u ω) ∂(mehlerCouplingLaw Λ) =
      ∫ ω, W (mehlerBase ω) * g₀ (mehlerBase ω) ∂(mehlerCouplingLaw Λ) := by
    have ht1 (j : Fin n) : Integrable (fun ω ↦ d j * realWickFun Λ (R j).sets (R j).coeff
        (mehlerBase ω) * f₀ (mehlerShift Λ u ω)) (mehlerCouplingLaw Λ) :=
      (((memLp_realWickFun (R j)).const_mul (d j)).comp_measurePreserving hmp_b).integrable_mul
        hf_mem
    have ht2 (j : Fin n) : Integrable (fun ω ↦ d j * realWickFun Λ (R j).sets (R j).coeff
        (mehlerBase ω) * g₀ (mehlerBase ω)) (mehlerCouplingLaw Λ) :=
      (((memLp_realWickFun (R j)).const_mul (d j)).comp_measurePreserving hmp_b).integrable_mul
        hg_mem
    simp_rw [W, Finset.sum_mul]
    rw [integral_finsetSum Finset.univ (fun j _ ↦ ht1 j),
      integral_finsetSum Finset.univ (fun j _ ↦ ht2 j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [mul_assoc, integral_const_mul, hint_wick (R j)]
  have herr_b : eLpNorm (φ ∘ mehlerBase - W ∘ mehlerBase) 2 (mehlerCouplingLaw Λ) ≤
      ENNReal.ofReal (ε / M) := by
    have hsp : φ ∘ mehlerBase - W ∘ mehlerBase = (φ - W) ∘ mehlerBase := rfl
    rw [hsp, eLpNorm_comp_measurePreserving (hφ_mem.sub hW_mem).aestronglyMeasurable hmp_b]
    exact hR_err.le
  have hcs_g := abs_integral_sub_mul_le_of_eLpNorm (hφ_mem.comp_measurePreserving hmp_b)
    (hW_mem.comp_measurePreserving hmp_b) hg_mem (div_pos hε hM_pos).le herr_b
  have hcs_f := abs_integral_sub_mul_le_of_eLpNorm (hφ_mem.comp_measurePreserving hmp_b)
    (hW_mem.comp_measurePreserving hmp_b) hf_mem (div_pos hε hM_pos).le herr_b
  have hg_sq : ∫ ω, (g₀ ∘ mehlerBase) ω ^ 2 ∂(mehlerCouplingLaw Λ) =
      ∫ μ, g₀ μ ^ 2 ∂Λ.poissonLaw :=
    integral_comp_mehlerBase (f := fun μ ↦ g₀ μ ^ 2) (hg₀_m.pow_const 2)
  have hf_sq : ∫ ω, (f₀ ∘ mehlerShift Λ u) ω ^ 2 ∂(mehlerCouplingLaw Λ) =
      ∫ μ, f₀ μ ^ 2 ∂Λ.poissonLaw :=
    integral_comp_mehlerShift hu (f := fun μ ↦ f₀ μ ^ 2) (hf₀_m.pow_const 2)
  rw [hg_sq] at hcs_g; rw [hf_sq] at hcs_f
  calc |∫ ω, φ (mehlerBase ω) * g₀ (mehlerBase ω) ∂(mehlerCouplingLaw Λ) -
        ∫ ω, φ (mehlerBase ω) * f₀ (mehlerShift Λ u ω) ∂(mehlerCouplingLaw Λ)|
      = |(∫ ω, φ (mehlerBase ω) * g₀ (mehlerBase ω) ∂(mehlerCouplingLaw Λ) -
          ∫ ω, W (mehlerBase ω) * g₀ (mehlerBase ω) ∂(mehlerCouplingLaw Λ)) -
         (∫ ω, φ (mehlerBase ω) * f₀ (mehlerShift Λ u ω) ∂(mehlerCouplingLaw Λ) -
          ∫ ω, W (mehlerBase ω) * f₀ (mehlerShift Λ u ω) ∂(mehlerCouplingLaw Λ))| := by
        congr 1; rw [hW_eq]; ring
    _ ≤ (ε / M) * √(∫ μ, g₀ μ ^ 2 ∂Λ.poissonLaw) +
          (ε / M) * √(∫ μ, f₀ μ ^ 2 ∂Λ.poissonLaw) := (abs_sub _ _).trans (add_le_add hcs_g hcs_f)
    _ = ε * ((√(∫ μ, g₀ μ ^ 2 ∂Λ.poissonLaw) + √(∫ μ, f₀ μ ^ 2 ∂Λ.poissonLaw)) / M) := by ring
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one hM_pos).mpr (by dsimp only [M]; linarith))
        hε.le
    _ = ε := mul_one ε

private lemma lintegral_enorm_finsetSum_realWickFun_scale_le {Λ : Measure X} [SigmaFinite Λ]
    {k : ℕ} (c : Fin k → ℝ) (P : Fin k → RealPoissonPart X Λ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    ∫⁻ μ, ‖∑ i : Fin k, c i * realWickFun Λ (P i).sets (fun j ↦ u * (P i).coeff j) μ‖ₑ
        ∂Λ.poissonLaw ≤
      ∫⁻ μ, ‖∑ i : Fin k, c i * realWickFun Λ (P i).sets (P i).coeff μ‖ₑ ∂Λ.poissonLaw := by
  have hg₀_m := measurable_finsetSum_realWickFun Λ c P u
  have hf₀_m : Measurable fun μ ↦ ∑ i : Fin k, c i * realWickFun Λ (P i).sets (P i).coeff μ := by
    simpa only [one_mul] using measurable_finsetSum_realWickFun Λ c P 1
  rw [← eLpNorm_one_eq_lintegral_eNorm hg₀_m.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_eNorm hf₀_m.aestronglyMeasurable,
    ← eLpNorm_comp_measurePreserving hg₀_m.aestronglyMeasurable (measurePreserving_mehlerBase Λ),
    ← eLpNorm_comp_measurePreserving hf₀_m.aestronglyMeasurable
      (measurePreserving_mehlerShift Λ hu)]
  exact (eLpNorm_congr_ae (finsetSum_realWickFun_scale_ae_eq_condExp c P hu)).trans_le
    (eLpNorm_condExp_le_eLpNorm _ le_rfl)

omit [MeasurableSpace α] in
private lemma lintegral_enorm_wickProdSum_sub_le {Λ : Measure X} [SigmaFinite Λ]
    {k₁ k₂ : ℕ} (c₁ : Fin k₁ → ℝ) (A₁ : Fin k₁ → Set α) (P₁ : Fin k₁ → RealPoissonPart X Λ)
    (c₂ : Fin k₂ → ℝ) (A₂ : Fin k₂ → Set α) (P₂ : Fin k₂ → RealPoissonPart X Λ)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (a : α) :
    ∫⁻ μ, ‖wickProdSum Λ c₁ A₁ P₁ u a μ - wickProdSum Λ c₂ A₂ P₂ u a μ‖ₑ ∂Λ.poissonLaw ≤
      ∫⁻ μ, ‖wickProdSum Λ c₁ A₁ P₁ 1 a μ - wickProdSum Λ c₂ A₂ P₂ 1 a μ‖ₑ ∂Λ.poissonLaw := by
  let c : Fin (k₁ + k₂) → ℝ :=
    Fin.addCases (fun i ↦ c₁ i * (A₁ i).indicator 1 a) (fun i ↦ -(c₂ i * (A₂ i).indicator 1 a))
  let P : Fin (k₁ + k₂) → RealPoissonPart X Λ := Fin.addCases P₁ P₂
  have hsub_t (t : ℝ) (μ : Measure X) :
      wickProdSum Λ c₁ A₁ P₁ t a μ - wickProdSum Λ c₂ A₂ P₂ t a μ =
        ∑ i : Fin (k₁ + k₂), c i * realWickFun Λ (P i).sets (fun j ↦ t * (P i).coeff j) μ := by
    dsimp only [wickProdSum]
    rw [Fin.sum_univ_add, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show c (Fin.castAdd k₂ i) = c₁ i * (A₁ i).indicator 1 a from Fin.addCases_left i,
        realWickFun_congr_part (Fin.addCases_left i : P (Fin.castAdd k₂ i) = P₁ i)]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show c (Fin.natAdd k₁ i) = -(c₂ i * (A₂ i).indicator 1 a) from Fin.addCases_right i,
        realWickFun_congr_part (Fin.addCases_right i : P (Fin.natAdd k₁ i) = P₂ i), neg_mul]
  have hsub_1 (μ : Measure X) :
      wickProdSum Λ c₁ A₁ P₁ 1 a μ - wickProdSum Λ c₂ A₂ P₂ 1 a μ =
        ∑ i : Fin (k₁ + k₂), c i * realWickFun Λ (P i).sets (P i).coeff μ := by
    simpa only [one_mul] using hsub_t 1 μ
  simp_rw [hsub_t u, hsub_1]
  exact lintegral_enorm_finsetSum_realWickFun_scale_le c P hu

private def mehlerParamPiece (Λ : Measure X) [SigmaFinite Λ] (να : Measure α) [SigmaFinite να]
    (G : α → Measure X → ℝ) (r : ℕ) : Set α :=
  disjointed (spanningSets να) (Nat.unpair r).1 ∩
    {a' | ((Nat.unpair r).2 : ℝ≥0∞) ≤ ∫⁻ ν, ‖G a' ν‖ₑ ∂Λ.poissonLaw ∧
      ∫⁻ ν, ‖G a' ν‖ₑ ∂Λ.poissonLaw < ((Nat.unpair r).2 + 1 : ℝ≥0∞)}

private lemma measurableSet_mehlerParamPiece {Λ : Measure X} [SigmaFinite Λ] (να : Measure α)
    [SigmaFinite να] {G : α → Measure X → ℝ} (hGm : Measurable (Function.uncurry G)) (r : ℕ) :
    MeasurableSet (mehlerParamPiece Λ να G r) :=
  (MeasurableSet.disjointed (measurableSet_spanningSets να) _).inter
    ((measurableSet_le measurable_const hGm.eNorm.lintegral_prod_right').inter
      (measurableSet_lt hGm.eNorm.lintegral_prod_right' measurable_const))

private lemma pairwise_disjoint_mehlerParamPiece (Λ : Measure X) [SigmaFinite Λ] (να : Measure α)
    [SigmaFinite να] (G : α → Measure X → ℝ) : Pairwise (Disjoint on mehlerParamPiece Λ να G) := by
  intro r₁ r₂ hne
  dsimp only [onFun]; rw [disjoint_left]
  intro a ha₁ ha₂
  have hun : Nat.unpair r₁ ≠ Nat.unpair r₂ := fun h ↦ hne (by
    have hp := congrArg (fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2) h
    rwa [Nat.pair_unpair, Nat.pair_unpair] at hp)
  by_cases hm : (Nat.unpair r₁).1 = (Nat.unpair r₂).1
  · rcases lt_or_gt_of_ne (fun hj ↦ hun (Prod.ext hm hj)) with hlt | hgt
    · exact (ha₁.2.2.trans_le (ha₂.2.1.trans' (by exact_mod_cast Nat.succ_le_of_lt hlt))).false
    · exact (ha₂.2.2.trans_le (ha₁.2.1.trans' (by exact_mod_cast Nat.succ_le_of_lt hgt))).false
  · exact disjoint_left.mp (disjoint_disjointed (spanningSets να) hm) ha₁.1 ha₂.1

private lemma measure_mehlerParamPiece_lt_top (Λ : Measure X) [SigmaFinite Λ] (να : Measure α)
    [SigmaFinite να] (G : α → Measure X → ℝ) (r : ℕ) : να (mehlerParamPiece Λ να G r) < ⊤ :=
  (measure_mono Set.inter_subset_left).trans_lt
    ((measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top να _))

private lemma integrable_uncurry_on_mehlerParamPiece (Λ : Measure X) [SigmaFinite Λ]
    (να : Measure α) [SigmaFinite να] {G : α → Measure X → ℝ}
    (hGm : Measurable (Function.uncurry G)) (r : ℕ) :
    Integrable (Function.uncurry G) ((να.restrict (mehlerParamPiece Λ να G r)).prod Λ.poissonLaw)
      := by
  refine ⟨hGm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hGm.eNorm.aemeasurable]
  have hmem : ∀ᵐ a ∂(να.restrict (mehlerParamPiece Λ να G r)),
      (∫⁻ ν, ‖G a ν‖ₑ ∂Λ.poissonLaw) ≤ ((Nat.unpair r).2 + 1 : ℝ≥0∞) :=
    ae_restrict_of_forall_mem (measurableSet_mehlerParamPiece να hGm r) fun a ha ↦ ha.2.2.le
  calc ∫⁻ a in mehlerParamPiece Λ να G r, (∫⁻ ν, ‖G a ν‖ₑ ∂Λ.poissonLaw) ∂να
      ≤ ∫⁻ _ in mehlerParamPiece Λ να G r, ((Nat.unpair r).2 + 1 : ℝ≥0∞) ∂να :=
        lintegral_mono_ae hmem
    _ = ((Nat.unpair r).2 + 1 : ℝ≥0∞) * να (mehlerParamPiece Λ να G r) := by
        rw [lintegral_const, Measure.restrict_apply_univ]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
        ⟨ENNReal.natCast_lt_top _, ENNReal.one_lt_top⟩) (measure_mehlerParamPiece_lt_top Λ να G r)

private lemma ae_mem_iUnion_mehlerParamPiece {Λ : Measure X} [SigmaFinite Λ] {να : Measure α}
    [SigmaFinite να] {G : α → Measure X → ℝ} (hGi : ∀ᵐ a ∂να, Integrable (G a) Λ.poissonLaw) :
    ∀ᵐ a ∂να, a ∈ ⋃ r : ℕ, mehlerParamPiece Λ να G r := by
  filter_upwards [hGi] with a ha
  obtain ⟨m, hm⟩ := mem_iUnion.mp
    ((iUnion_disjointed (f := spanningSets να)).trans (iUnion_spanningSets να) ▸ mem_univ a)
  let j : ℕ := ⌊(∫⁻ ν, ‖G a ν‖ₑ ∂Λ.poissonLaw).toReal⌋₊
  have hj_le : (j : ℝ≥0∞) ≤ ∫⁻ ν, ‖G a ν‖ₑ ∂Λ.poissonLaw := by
    rw [← ENNReal.ofReal_toReal ha.2.ne, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le ENNReal.toReal_nonneg)
  have hj_lt : ∫⁻ ν, ‖G a ν‖ₑ ∂Λ.poissonLaw < (j + 1 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal ha.2.ne, show (j : ℝ≥0∞) + 1 = ENNReal.ofReal ((j : ℝ) + 1) by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one, ENNReal.ofReal_add (Nat.cast_nonneg j)
        zero_le_one]]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (Nat.lt_floor_add_one _)
  exact mem_iUnion.mpr ⟨Nat.pair m j,
    ⟨by simp [Nat.unpair_pair, hm], by simp [Nat.unpair_pair, hj_le, hj_lt]⟩⟩

private def mehlerParamApprox (Λ : Measure X) [SigmaFinite Λ] (να : Measure α) [SigmaFinite να]
    (G : α → Measure X → ℝ) (r k : ℕ) (u : ℝ) (a : α) (μ : Measure X) : ℝ := by
  classical
  exact if hint : Integrable (Function.uncurry G)
      ((να.restrict (mehlerParamPiece Λ να G r)).prod Λ.poissonLaw) then
    let ex := exists_finsetSum_realWickFun_prod_eLpNorm_one_lt Λ hint
      (pow_pos (by norm_num : (0 : ℝ) < 4⁻¹) k)
    wickProdSum Λ ex.choose_spec.choose ex.choose_spec.choose_spec.choose
      ex.choose_spec.choose_spec.choose_spec.choose u a μ
  else 0

private lemma mehlerParamApprox_eq (Λ : Measure X) [SigmaFinite Λ] (να : Measure α)
    [SigmaFinite να] {G : α → Measure X → ℝ} (hGm : Measurable (Function.uncurry G)) (r k : ℕ) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (A : Fin n → Set α) (P : Fin n → RealPoissonPart X Λ),
      (∀ i, MeasurableSet (A i)) ∧
      (∀ u a μ, mehlerParamApprox Λ να G r k u a μ = wickProdSum Λ c A P u a μ) := by
  have hint := integrable_uncurry_on_mehlerParamPiece Λ να hGm r
  let ex := exists_finsetSum_realWickFun_prod_eLpNorm_one_lt Λ hint
    (pow_pos (by norm_num : (0 : ℝ) < 4⁻¹) k)
  refine ⟨ex.choose, ex.choose_spec.choose, ex.choose_spec.choose_spec.choose,
    ex.choose_spec.choose_spec.choose_spec.choose,
    fun i ↦ (ex.choose_spec.choose_spec.choose_spec.choose_spec.1 i).1, fun u a μ ↦ ?_⟩
  simp only [mehlerParamApprox, hint, ↓reduceDIte]

private lemma measurable_mehlerParamApprox_uncurry (Λ : Measure X) [SigmaFinite Λ]
    (να : Measure α) [SigmaFinite να] (G : α → Measure X → ℝ) (r k : ℕ) :
    Measurable fun p : ℝ × α × Measure X ↦ mehlerParamApprox Λ να G r k p.1 p.2.1 p.2.2 := by
  classical
  by_cases hint : Integrable (Function.uncurry G)
      ((να.restrict (mehlerParamPiece Λ να G r)).prod Λ.poissonLaw)
  · simp only [mehlerParamApprox, hint, ↓reduceDIte]
    let ex := exists_finsetSum_realWickFun_prod_eLpNorm_one_lt Λ hint
      (pow_pos (by norm_num : (0 : ℝ) < 4⁻¹) k)
    have hA : ∀ i, MeasurableSet (ex.choose_spec.choose_spec.choose i) :=
      fun i ↦ (ex.choose_spec.choose_spec.choose_spec.choose_spec.1 i).1
    exact measurable_wickProdSum_uncurry Λ _ hA _
  · simp only [mehlerParamApprox, hint, ↓reduceDIte]; exact measurable_const

private lemma eLpNorm_one_sub_mehlerParamApprox_one_lt {Λ : Measure X} [SigmaFinite Λ]
    {να : Measure α} [SigmaFinite να] {G : α → Measure X → ℝ}
    (hGm : Measurable (Function.uncurry G)) (r k : ℕ) :
    eLpNorm (fun p : α × Measure X ↦ G p.1 p.2 - mehlerParamApprox Λ να G r k 1 p.1 p.2) 1
        ((να.restrict (mehlerParamPiece Λ να G r)).prod Λ.poissonLaw) <
      ENNReal.ofReal ((4 : ℝ)⁻¹ ^ k) := by
  have hint := integrable_uncurry_on_mehlerParamPiece Λ να hGm r
  let ex := exists_finsetSum_realWickFun_prod_eLpNorm_one_lt Λ hint
    (pow_pos (by norm_num : (0 : ℝ) < 4⁻¹) k)
  simpa only [mehlerParamApprox, hint, ↓reduceDIte, wickProdSum_one] using
    ex.choose_spec.choose_spec.choose_spec.choose_spec.2

private lemma lintegral_enorm_mehlerParamApprox_sub_le {Λ : Measure X} [SigmaFinite Λ]
    {να : Measure α} [SigmaFinite να] {G : α → Measure X → ℝ}
    (hGm : Measurable (Function.uncurry G)) (r k₁ k₂ : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (a : α) :
    ∫⁻ μ, ‖mehlerParamApprox Λ να G r k₁ u a μ - mehlerParamApprox Λ να G r k₂ u a μ‖ₑ
        ∂Λ.poissonLaw ≤
      ∫⁻ μ, ‖mehlerParamApprox Λ να G r k₁ 1 a μ - mehlerParamApprox Λ να G r k₂ 1 a μ‖ₑ
        ∂Λ.poissonLaw := by
  obtain ⟨_, _, _, _, _, h1⟩ := mehlerParamApprox_eq Λ να hGm r k₁
  obtain ⟨_, _, _, _, _, h2⟩ := mehlerParamApprox_eq Λ να hGm r k₂
  simp_rw [h1, h2]
  exact lintegral_enorm_wickProdSum_sub_le _ _ _ _ _ _ hu a

private lemma tendsto_eLpNorm_one_of_summable_enorm_diff {Λ : Measure X} [SigmaFinite Λ]
    {f : ℕ → Measure X → ℝ} (hf : ∀ k, Measurable (f k))
    (hsum : ∑' k, ∫⁻ μ, ‖f (k + 1) μ - f k μ‖ₑ ∂Λ.poissonLaw < ⊤) :
    let h_lim : Measure X → ℝ := fun μ ↦
      (Filter.liminf (fun k ↦ ((f k μ : ℝ) : EReal)) Filter.atTop).toReal
    Tendsto (fun k ↦ eLpNorm (f k - h_lim) 1 Λ.poissonLaw) atTop (𝓝 0) := by
  intro h_lim
  have hfdiff (k : ℕ) : Measurable fun μ ↦ ‖f (k + 1) μ - f k μ‖ₑ :=
    ((hf (k + 1)).sub (hf k)).eNorm
  have hae_fin : ∀ᵐ μ ∂Λ.poissonLaw, ∑' k, ‖f (k + 1) μ - f k μ‖ₑ < ⊤ := by
    refine ae_lt_top' (AEMeasurable.tsum fun k ↦ (hfdiff k).aemeasurable) ?_
    rw [lintegral_tsum fun k ↦ (hfdiff k).aemeasurable]; exact hsum.ne
  have hae_tend : ∀ᵐ μ ∂Λ.poissonLaw, Tendsto (fun k ↦ f k μ) atTop (𝓝 (h_lim μ)) := by
    filter_upwards [hae_fin] with μ hμ
    have hsumm : Summable fun k ↦ dist (f k μ) (f (k + 1) μ) :=
      (ENNReal.summable_toReal hμ.ne).congr fun k ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), dist_eq_norm,
          Real.norm_eq_abs, abs_sub_comm]
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsumm)
    have hlim_eq : h_lim μ = L := by
      change (Filter.liminf (Real.toEReal ∘ fun k ↦ f k μ) Filter.atTop).toReal = L
      rw [((continuous_coe_real_ereal.tendsto L).comp hL).liminf_eq, EReal.toReal_coe]
    rwa [hlim_eq]
  have hlim_m : Measurable h_lim :=
    (Measurable.liminf fun k ↦ continuous_coe_real_ereal.measurable.comp (hf k)).ereal_toReal
  have herr_le (k : ℕ) : eLpNorm (f k - h_lim) 1 Λ.poissonLaw ≤
      ∑' j : ℕ, ∫⁻ μ, ‖f (k + j + 1) μ - f (k + j) μ‖ₑ ∂Λ.poissonLaw := by
    rw [eLpNorm_one_eq_lintegral_eNorm ((hf k).sub hlim_m).aestronglyMeasurable]
    have hae_pt : ∀ᵐ μ ∂Λ.poissonLaw,
        ‖f k μ - h_lim μ‖ₑ ≤ ∑' j : ℕ, ‖f (k + j + 1) μ - f (k + j) μ‖ₑ := by
      filter_upwards [hae_fin, hae_tend] with μ hμ htend
      have hsumm : Summable fun j ↦ ‖f (k + j + 1) μ - f (k + j) μ‖ := by
        have h' : Summable fun m ↦ ‖f (m + 1) μ - f m μ‖ := by
          simpa only [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs,
            ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal hμ.ne
        exact (h'.comp_injective (add_right_injective k)).congr fun j ↦ by
          simp only [Function.comp_apply, add_assoc]
      have hbd (N : ℕ) : ‖f k μ - f (k + N) μ‖ ≤ ∑' j : ℕ, ‖f (k + j + 1) μ - f (k + j) μ‖ := by
        have htri : ‖f k μ - f (k + N) μ‖ ≤
            ∑ i ∈ Finset.range N, ‖f (k + i + 1) μ - f (k + i) μ‖ := by
          simpa only [add_zero, dist_eq_norm, ← add_assoc, norm_sub_rev] using
            dist_le_range_sum_dist (fun j ↦ f (k + j) μ) N
        exact htri.trans (hsumm.sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _)
      have hlim_bd : ‖f k μ - h_lim μ‖ ≤ ∑' j : ℕ, ‖f (k + j + 1) μ - f (k + j) μ‖ :=
        le_of_tendsto (((tendsto_const_nhds.sub
          (htend.comp (tendsto_add_atTop_nat k))).norm).congr fun N ↦ by
            simp only [Function.comp_apply, add_comm N k]) (Eventually.of_forall hbd)
      calc ‖f k μ - h_lim μ‖ₑ = ENNReal.ofReal ‖f k μ - h_lim μ‖ := (ofReal_norm _).symm
        _ ≤ ENNReal.ofReal (∑' j : ℕ, ‖f (k + j + 1) μ - f (k + j) μ‖) :=
            ENNReal.ofReal_le_ofReal hlim_bd
        _ = ∑' j : ℕ, ‖f (k + j + 1) μ - f (k + j) μ‖ₑ := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsumm]
            exact tsum_congr fun j ↦ ofReal_norm _
    calc ∫⁻ μ, ‖f k μ - h_lim μ‖ₑ ∂Λ.poissonLaw
        ≤ ∫⁻ μ, (∑' j : ℕ, ‖f (k + j + 1) μ - f (k + j) μ‖ₑ) ∂Λ.poissonLaw :=
          lintegral_mono_ae hae_pt
      _ = ∑' j : ℕ, ∫⁻ μ, ‖f (k + j + 1) μ - f (k + j) μ‖ₑ ∂Λ.poissonLaw :=
          lintegral_tsum fun j ↦ (hfdiff (k + j)).aemeasurable.congr
            (Eventually.of_forall fun μ ↦ by simp only [add_assoc])
  have htail : Tendsto (fun k : ℕ ↦
      ∑' j : ℕ, ∫⁻ μ, ‖f (k + j + 1) μ - f (k + j) μ‖ₑ ∂Λ.poissonLaw) atTop (𝓝 0) := by
    let a : ℕ → ℝ≥0∞ := fun m ↦ ∫⁻ μ, ‖f (m + 1) μ - f m μ‖ₑ ∂Λ.poissonLaw
    have ht0 := (ENNReal.tendsto_tsum_compl_atTop_zero hsum.ne).comp tendsto_finset_range
    refine ht0.congr fun k ↦ ?_
    let e : ℕ ≃ {m : ℕ // m ∉ Finset.range k} :=
      { toFun := fun j ↦ ⟨k + j, Finset.mem_range.not.mpr (by omega)⟩
        invFun := fun b ↦ b.1 - k
        left_inv := fun j ↦ Nat.add_sub_cancel_left k j
        right_inv := fun b ↦ Subtype.ext (Nat.add_sub_cancel'
          (not_lt.mp (Finset.mem_range.not.mp b.2))) }
    exact (e.tsum_eq fun b : {m : ℕ // m ∉ Finset.range k} ↦ a b).symm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail (fun _ ↦ zero_le) herr_le

/-- **Parameterized Poisson Mehler semigroup** `P_u^param` constructed via `L¹` Wick
approximations on finite-mass `L¹` level sets of `(G a)`. -/
def poissonMehlerParam (Λ : Measure X) [SigmaFinite Λ] (να : Measure α) [SigmaFinite να]
    (G : α → Measure X → ℝ) (u : ℝ) (a : α) (μ : Measure X) : ℝ := by
  classical
  let T : ℕ → Set α := fun r ↦ disjointed (spanningSets να) (Nat.unpair r).1 ∩
    {a' | ((Nat.unpair r).2 : ℝ≥0∞) ≤ ∫⁻ ν, ‖G a' ν‖ₑ ∂Λ.poissonLaw ∧
      ∫⁻ ν, ‖G a' ν‖ₑ ∂Λ.poissonLaw < ((Nat.unpair r).2 + 1 : ℝ≥0∞)}
  let R : ℕ → ℕ → ℝ → α → Measure X → ℝ := fun r k u' a' μ' ↦
    if hint : Integrable (Function.uncurry G) ((να.restrict (T r)).prod Λ.poissonLaw) then
      let ex := exists_finsetSum_realWickFun_prod_eLpNorm_one_lt Λ hint
        (pow_pos (by norm_num : (0 : ℝ) < 4⁻¹) k)
      ∑ i : Fin ex.choose, ex.choose_spec.choose i *
        (ex.choose_spec.choose_spec.choose i).indicator 1 a' *
        realWickFun Λ (ex.choose_spec.choose_spec.choose_spec.choose i).sets
          (fun j ↦ u' * (ex.choose_spec.choose_spec.choose_spec.choose i).coeff j) μ'
    else 0
  let h : ℕ → ℝ → α → Measure X → ℝ := fun r u' a' μ' ↦
    (Filter.liminf (fun k ↦ ((R r k u' a' μ' : ℝ) : EReal)) Filter.atTop).toReal
  exact if u ∈ Icc (0 : ℝ) 1 ∧ Measurable (Function.uncurry G) ∧
      ∀ᵐ a' ∂να, Integrable (G a') Λ.poissonLaw then
    (Filter.liminf (fun N : ℕ ↦ ((∑ r ∈ Finset.range N,
      (T r).indicator (fun a' ↦ h r u a' μ) a : ℝ) : EReal)) Filter.atTop).toReal
  else 0

/-- Definitional expansion of `PaperLib.ProbabilityTheory.poissonMehlerParam`. -/
lemma poissonMehlerParam_def (Λ : Measure X) [SigmaFinite Λ] (να : Measure α) [SigmaFinite να]
    (G : α → Measure X → ℝ) (u : ℝ) (a : α) (μ : Measure X) :
    poissonMehlerParam Λ να G u a μ = (by
      classical
      let T : ℕ → Set α := fun r ↦ disjointed (spanningSets να) (Nat.unpair r).1 ∩
        {a' | ((Nat.unpair r).2 : ℝ≥0∞) ≤ ∫⁻ ν, ‖G a' ν‖ₑ ∂Λ.poissonLaw ∧
          ∫⁻ ν, ‖G a' ν‖ₑ ∂Λ.poissonLaw < ((Nat.unpair r).2 + 1 : ℝ≥0∞)}
      let R : ℕ → ℕ → ℝ → α → Measure X → ℝ := fun r k u' a' μ' ↦
        if hint : Integrable (Function.uncurry G) ((να.restrict (T r)).prod Λ.poissonLaw) then
          let ex := exists_finsetSum_realWickFun_prod_eLpNorm_one_lt Λ hint
            (pow_pos (by norm_num : (0 : ℝ) < 4⁻¹) k)
          ∑ i : Fin ex.choose, ex.choose_spec.choose i *
            (ex.choose_spec.choose_spec.choose i).indicator 1 a' *
            realWickFun Λ (ex.choose_spec.choose_spec.choose_spec.choose i).sets
              (fun j ↦ u' * (ex.choose_spec.choose_spec.choose_spec.choose i).coeff j) μ'
        else 0
      let h : ℕ → ℝ → α → Measure X → ℝ := fun r u' a' μ' ↦
        (Filter.liminf (fun k ↦ ((R r k u' a' μ' : ℝ) : EReal)) Filter.atTop).toReal
      exact if u ∈ Icc (0 : ℝ) 1 ∧ Measurable (Function.uncurry G) ∧
          ∀ᵐ a' ∂να, Integrable (G a') Λ.poissonLaw then
        (Filter.liminf (fun N : ℕ ↦ ((∑ r ∈ Finset.range N,
          (T r).indicator (fun a' ↦ h r u a' μ) a : ℝ) : EReal)) Filter.atTop).toReal
      else 0) := (rfl)

/-- **Poisson Mehler semigroup** `P_u F` on configuration space `Measure X`. -/
def poissonMehler (Λ : Measure X) [SigmaFinite Λ] (u : ℝ) (F : Measure X → ℝ)
    (μ : Measure X) : ℝ :=
  poissonMehlerParam Λ (Measure.dirac ()) (fun _ ↦ F) u () μ

/-- Definitional expansion of `PaperLib.ProbabilityTheory.poissonMehler`. -/
lemma poissonMehler_def (Λ : Measure X) [SigmaFinite Λ] (u : ℝ) (F : Measure X → ℝ) :
    poissonMehler Λ u F =
      fun μ ↦ poissonMehlerParam Λ (Measure.dirac ()) (fun _ ↦ F) u () μ := (rfl)

private def mehlerParamPieceLimit (Λ : Measure X) [SigmaFinite Λ] (να : Measure α)
    [SigmaFinite να] (G : α → Measure X → ℝ) (r : ℕ) (u : ℝ) (a : α) (μ : Measure X) : ℝ :=
  (Filter.liminf (fun k ↦ ((mehlerParamApprox Λ να G r k u a μ : ℝ) : EReal))
    Filter.atTop).toReal

private lemma measurable_mehlerParamPieceLimit_uncurry (Λ : Measure X) [SigmaFinite Λ]
    (να : Measure α) [SigmaFinite να] (G : α → Measure X → ℝ) (r : ℕ) :
    Measurable fun p : ℝ × α × Measure X ↦ mehlerParamPieceLimit Λ να G r p.1 p.2.1 p.2.2 :=
  (Measurable.liminf fun k ↦
    continuous_coe_real_ereal.measurable.comp
      (measurable_mehlerParamApprox_uncurry Λ να G r k)).ereal_toReal

/-- Joint measurability of `(u, a, μ) ↦ poissonMehlerParam Λ να G u a μ`. -/
theorem measurable_poissonMehlerParam_uncurry (Λ : Measure X) [SigmaFinite Λ]
    (να : Measure α) [SigmaFinite να] (G : α → Measure X → ℝ) :
    Measurable fun p : ℝ × α × Measure X ↦ poissonMehlerParam Λ να G p.1 p.2.1 p.2.2 := by
  classical
  by_cases hG : Measurable (Function.uncurry G) ∧ ∀ᵐ a' ∂να, Integrable (G a') Λ.poissonLaw
  · have hsum_m (N : ℕ) : Measurable fun p : ℝ × α × Measure X ↦
        ∑ r ∈ Finset.range N, (mehlerParamPiece Λ να G r).indicator
          (fun a' ↦ mehlerParamPieceLimit Λ να G r p.1 a' p.2.2) p.2.1 := by
      refine Finset.measurable_sum (Finset.range N) fun r _ ↦ ?_
      rw [show (fun p : ℝ × α × Measure X ↦ (mehlerParamPiece Λ να G r).indicator
          (fun a' ↦ mehlerParamPieceLimit Λ να G r p.1 a' p.2.2) p.2.1) =
          fun p : ℝ × α × Measure X ↦ if p.2.1 ∈ mehlerParamPiece Λ να G r then
            mehlerParamPieceLimit Λ να G r p.1 p.2.1 p.2.2 else 0 by
        ext p; by_cases hp : p.2.1 ∈ mehlerParamPiece Λ να G r <;> simp [hp]]
      exact Measurable.ite
        ((measurableSet_mehlerParamPiece να hG.1 r).preimage (measurable_fst.comp measurable_snd))
        (measurable_mehlerParamPieceLimit_uncurry Λ να G r) measurable_const
    have hlim_m : Measurable fun p : ℝ × α × Measure X ↦
        (Filter.liminf (fun N : ℕ ↦ ((∑ r ∈ Finset.range N,
          (mehlerParamPiece Λ να G r).indicator
            (fun a' ↦ mehlerParamPieceLimit Λ να G r p.1 a' p.2.2) p.2.1 : ℝ) : EReal))
          Filter.atTop).toReal :=
      (Measurable.liminf fun N ↦ continuous_coe_real_ereal.measurable.comp (hsum_m N)).ereal_toReal
    rw [show (fun p : ℝ × α × Measure X ↦ poissonMehlerParam Λ να G p.1 p.2.1 p.2.2) =
        fun p : ℝ × α × Measure X ↦ if p.1 ∈ Icc (0 : ℝ) 1 then
          (Filter.liminf (fun N : ℕ ↦ ((∑ r ∈ Finset.range N,
            (mehlerParamPiece Λ να G r).indicator
              (fun a' ↦ mehlerParamPieceLimit Λ να G r p.1 a' p.2.2) p.2.1 : ℝ) : EReal))
            Filter.atTop).toReal else 0 by
      ext p; rw [poissonMehlerParam_def]
      by_cases hu : p.1 ∈ Icc (0 : ℝ) 1
      · simp only [hu, hG.1, hG.2, and_self, ↓reduceIte]; rfl
      · simp [hu]]
    exact Measurable.ite (measurableSet_Icc.preimage measurable_fst) hlim_m measurable_const
  · rw [show (fun p : ℝ × α × Measure X ↦ poissonMehlerParam Λ να G p.1 p.2.1 p.2.2) = 0 by
      ext p; rw [poissonMehlerParam_def]; simp [hG]]
    exact measurable_const

/-- Slice measurability of `poissonMehlerParam Λ να G u a`. -/
theorem measurable_poissonMehlerParam (Λ : Measure X) [SigmaFinite Λ]
    (να : Measure α) [SigmaFinite να] (G : α → Measure X → ℝ) (u : ℝ) (a : α) :
    Measurable (poissonMehlerParam Λ να G u a) :=
  (measurable_poissonMehlerParam_uncurry Λ να G).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

/-- Joint measurability of `(u, μ) ↦ poissonMehler Λ u F μ`. -/
theorem measurable_poissonMehler_uncurry (Λ : Measure X) [SigmaFinite Λ] (F : Measure X → ℝ) :
    Measurable fun p : ℝ × Measure X ↦ poissonMehler Λ p.1 F p.2 :=
  (measurable_poissonMehlerParam_uncurry Λ (Measure.dirac ()) (fun _ ↦ F)).comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))

/-- Measurability of `poissonMehler Λ u F` on `Measure X`. -/
theorem measurable_poissonMehler (Λ : Measure X) [SigmaFinite Λ] (u : ℝ) (F : Measure X → ℝ) :
    Measurable (poissonMehler Λ u F) :=
  (measurable_poissonMehler_uncurry Λ F).comp (measurable_const.prodMk measurable_id)

private lemma poissonMehlerParam_ae_good {Λ : Measure X} [SigmaFinite Λ]
    {να : Measure α} [SigmaFinite να] {G : α → Measure X → ℝ}
    (hGm : Measurable (Function.uncurry G)) (hGi : ∀ᵐ a ∂να, Integrable (G a) Λ.poissonLaw) :
    ∀ᵐ a ∂να, Integrable (G a) Λ.poissonLaw ∧ ∃ r₀ : ℕ, a ∈ mehlerParamPiece Λ να G r₀ ∧
      (∑' k : ℕ, ∫⁻ μ, ‖G a μ - mehlerParamApprox Λ να G r₀ k 1 a μ‖ₑ ∂Λ.poissonLaw < ⊤) := by
  have hr_ae (r : ℕ) : ∀ᵐ a ∂να, a ∈ mehlerParamPiece Λ να G r →
      ∑' k : ℕ, ∫⁻ μ, ‖G a μ - mehlerParamApprox Λ να G r k 1 a μ‖ₑ ∂Λ.poissonLaw < ⊤ := by
    let diff : ℕ → α × Measure X → ℝ := fun k p ↦ G p.1 p.2 - mehlerParamApprox Λ να G r k 1 p.1 p.2
    have hdiff_m (k : ℕ) : Measurable (diff k) :=
      hGm.sub ((measurable_mehlerParamApprox_uncurry Λ να G r k).comp
        (measurable_const.prodMk measurable_id))
    let d : ℕ → α → ℝ≥0∞ := fun k a ↦ ∫⁻ μ, ‖diff k (a, μ)‖ₑ ∂Λ.poissonLaw
    have hd_m (k : ℕ) : Measurable (d k) := (hdiff_m k).eNorm.lintegral_prod_right'
    have hsum_int : ∫⁻ a in mehlerParamPiece Λ να G r, (∑' k, d k a) ∂να < ⊤ := by
      rw [lintegral_tsum fun k ↦ (hd_m k).aemeasurable]
      have hterm (k : ℕ) : ∫⁻ a in mehlerParamPiece Λ να G r, d k a ∂να ≤
          ENNReal.ofReal ((4 : ℝ)⁻¹ ^ k) := by
        have hl : ∫⁻ a in mehlerParamPiece Λ να G r, d k a ∂να =
            eLpNorm (diff k) 1 ((να.restrict (mehlerParamPiece Λ να G r)).prod Λ.poissonLaw) := by
          dsimp only [d]
          rw [eLpNorm_one_eq_lintegral_eNorm (hdiff_m k).aestronglyMeasurable,
            lintegral_prod _ (hdiff_m k).eNorm.aemeasurable]
        rw [hl]; exact (eLpNorm_one_sub_mehlerParamApprox_one_lt hGm r k).le
      refine (tsum_le_tsum hterm).trans_lt ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        (summable_geometric_of_lt_one (by positivity) (by norm_num))]
      exact ENNReal.ofReal_lt_top
    exact (ae_restrict_iff' (measurableSet_mehlerParamPiece να hGm r)).mp
      (ae_lt_top' (AEMeasurable.tsum fun k ↦ (hd_m k).aemeasurable) hsum_int.ne)
  filter_upwards [hGi, ae_mem_iUnion_mehlerParamPiece hGi, ae_all_iff.mpr hr_ae] with a ha_int
    ha_mem ha_r
  obtain ⟨r₀, hr₀⟩ := mem_iUnion.mp ha_mem
  exact ⟨ha_int, r₀, hr₀, ha_r r₀ hr₀⟩

private lemma poissonMehlerParam_eq_pieceLimit_of_mem {Λ : Measure X} [SigmaFinite Λ]
    {να : Measure α} [SigmaFinite να] {G : α → Measure X → ℝ}
    (hGm : Measurable (Function.uncurry G)) (hGi : ∀ᵐ a ∂να, Integrable (G a) Λ.poissonLaw)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {a : α} {r₀ : ℕ} (ha : a ∈ mehlerParamPiece Λ να G r₀)
    (μ : Measure X) :
    poissonMehlerParam Λ να G u a μ = mehlerParamPieceLimit Λ να G r₀ u a μ := by
  have hdisj (r : ℕ) (hne : r ≠ r₀) : a ∉ mehlerParamPiece Λ να G r := fun hmem ↦
    disjoint_left.mp (pairwise_disjoint_mehlerParamPiece Λ να G hne) hmem ha
  have hevent (N : ℕ) (hN : r₀ + 1 ≤ N) :
      (∑ r ∈ Finset.range N, (mehlerParamPiece Λ να G r).indicator
        (fun a' ↦ mehlerParamPieceLimit Λ να G r u a' μ) a) =
        mehlerParamPieceLimit Λ να G r₀ u a μ := by
    rw [Finset.sum_eq_single r₀ (fun r _ hne ↦ indicator_of_notMem (hdisj r hne) _)
      (fun hm ↦ absurd (Finset.mem_range.mpr (by omega)) hm), indicator_of_mem ha]
  have htend : Tendsto (fun N : ℕ ↦ ((∑ r ∈ Finset.range N,
      (mehlerParamPiece Λ να G r).indicator
        (fun a' ↦ mehlerParamPieceLimit Λ να G r u a' μ) a : ℝ) : EReal))
      atTop (𝓝 ((mehlerParamPieceLimit Λ να G r₀ u a μ : ℝ) : EReal)) :=
    tendsto_atTop_of_eventually_const fun N hN ↦ by rw [hevent N hN]
  simp only [poissonMehlerParam_def, hu, hGm, hGi, and_self, ↓reduceIte]
  change (Filter.liminf (fun N : ℕ ↦ ((∑ r ∈ Finset.range N,
    (mehlerParamPiece Λ να G r).indicator
      (fun a' ↦ mehlerParamPieceLimit Λ να G r u a' μ) a : ℝ) : EReal))
    Filter.atTop).toReal = _
  rw [htend.liminf_eq, EReal.toReal_coe]

private lemma tendsto_eLpNorm_one_poissonMehlerParam_approx {Λ : Measure X} [SigmaFinite Λ]
    {να : Measure α} [SigmaFinite να] {G : α → Measure X → ℝ}
    (hGm : Measurable (Function.uncurry G)) (hGi : ∀ᵐ a ∂να, Integrable (G a) Λ.poissonLaw)
    {a : α} {r₀ : ℕ} (ha_mem : a ∈ mehlerParamPiece Λ να G r₀)
    (ha_sum : ∑' k : ℕ, ∫⁻ μ, ‖G a μ - mehlerParamApprox Λ να G r₀ k 1 a μ‖ₑ ∂Λ.poissonLaw < ⊤)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun k : ℕ ↦
        eLpNorm (mehlerParamApprox Λ να G r₀ k u a - poissonMehlerParam Λ να G u a) 1 Λ.poissonLaw)
      atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦
        eLpNorm (mehlerParamApprox Λ να G r₀ k 1 a - G a) 1 Λ.poissonLaw) atTop (𝓝 0) := by
  have hf_m (k : ℕ) : Measurable (mehlerParamApprox Λ να G r₀ k u a) :=
    (measurable_mehlerParamApprox_uncurry Λ να G r₀ k).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hf1_m (k : ℕ) : Measurable (mehlerParamApprox Λ να G r₀ k 1 a) :=
    (measurable_mehlerParamApprox_uncurry Λ να G r₀ k).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hdiff_sum : ∑' k : ℕ, ∫⁻ μ,
      ‖mehlerParamApprox Λ να G r₀ (k + 1) u a μ - mehlerParamApprox Λ να G r₀ k u a μ‖ₑ
        ∂Λ.poissonLaw < ⊤ := by
    have hterm (k : ℕ) :
        ∫⁻ μ, ‖mehlerParamApprox Λ να G r₀ (k + 1) u a μ -
          mehlerParamApprox Λ να G r₀ k u a μ‖ₑ ∂Λ.poissonLaw ≤
        (∫⁻ μ, ‖G a μ - mehlerParamApprox Λ να G r₀ (k + 1) 1 a μ‖ₑ ∂Λ.poissonLaw) +
          (∫⁻ μ, ‖G a μ - mehlerParamApprox Λ να G r₀ k 1 a μ‖ₑ ∂Λ.poissonLaw) := by
      refine (lintegral_enorm_mehlerParamApprox_sub_le hGm r₀ (k + 1) k hu a).trans ?_
      have hpt (μ : Measure X) : ‖mehlerParamApprox Λ να G r₀ (k + 1) 1 a μ -
          mehlerParamApprox Λ να G r₀ k 1 a μ‖ₑ ≤
          ‖G a μ - mehlerParamApprox Λ να G r₀ (k + 1) 1 a μ‖ₑ +
          ‖G a μ - mehlerParamApprox Λ να G r₀ k 1 a μ‖ₑ := by
        rw [show mehlerParamApprox Λ να G r₀ (k + 1) 1 a μ - mehlerParamApprox Λ να G r₀ k 1 a μ =
          -(G a μ - mehlerParamApprox Λ να G r₀ (k + 1) 1 a μ) +
            (G a μ - mehlerParamApprox Λ να G r₀ k 1 a μ) by ring]
        exact (eNorm_add_le _ _).trans (by rw [eNorm_neg])
      exact (lintegral_mono hpt).trans_eq (lintegral_add_left
        ((hGm.comp (measurable_const.prodMk measurable_id)).sub (hf1_m (k + 1))).eNorm _)
    refine (tsum_le_tsum hterm).trans_lt ?_
    rw [CompleteLattice.summable.tsum_add CompleteLattice.summable]
    have hshift : ∑' k : ℕ,
        ∫⁻ μ, ‖G a μ - mehlerParamApprox Λ να G r₀ (k + 1) 1 a μ‖ₑ ∂Λ.poissonLaw ≤
        ∑' k : ℕ, ∫⁻ μ, ‖G a μ - mehlerParamApprox Λ να G r₀ k 1 a μ‖ₑ ∂Λ.poissonLaw :=
      tsum_comp_le_tsum_of_injective Nat.succ_injective
        (fun k ↦ ∫⁻ μ, ‖G a μ - mehlerParamApprox Λ να G r₀ k 1 a μ‖ₑ ∂Λ.poissonLaw)
    exact ENNReal.add_lt_top.mpr ⟨hshift.trans_lt ha_sum, ha_sum⟩
  have hpiece_eq : poissonMehlerParam Λ να G u a =
      fun μ ↦ (Filter.liminf (fun k ↦ ((mehlerParamApprox Λ να G r₀ k u a μ : ℝ) : EReal))
        Filter.atTop).toReal := funext fun μ ↦
    poissonMehlerParam_eq_pieceLimit_of_mem hGm hGi hu ha_mem μ
  have htend_one : Tendsto (fun k : ℕ ↦
      eLpNorm (mehlerParamApprox Λ να G r₀ k 1 a - G a) 1 Λ.poissonLaw) atTop (𝓝 0) := by
    have heq (k : ℕ) : eLpNorm (mehlerParamApprox Λ να G r₀ k 1 a - G a) 1 Λ.poissonLaw =
        ENNReal.ofReal
          (∫⁻ μ, ‖G a μ - mehlerParamApprox Λ να G r₀ k 1 a μ‖ₑ ∂Λ.poissonLaw).toReal := by
      have hsm : AEStronglyMeasurable (fun μ ↦ mehlerParamApprox Λ να G r₀ k 1 a μ - G a μ)
          Λ.poissonLaw :=
        ((hf1_m k).sub (hGm.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      change eLpNorm (fun μ ↦ mehlerParamApprox Λ να G r₀ k 1 a μ - G a μ) 1 Λ.poissonLaw = _
      rw [eLpNorm_one_eq_lintegral_eNorm hsm,
        ENNReal.ofReal_toReal ((le_tsum
          (fun j ↦ ∫⁻ μ, ‖G a μ - mehlerParamApprox Λ να G r₀ j 1 a μ‖ₑ ∂Λ.poissonLaw) k).trans_lt
          ha_sum).ne]
      exact lintegral_congr fun μ ↦ eNorm_sub_rev _ _
    simp_rw [heq]
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp
        (ENNReal.summable_toReal ha_sum.ne).tendsto_atTop_zero
  exact ⟨hpiece_eq ▸ tendsto_eLpNorm_one_of_summable_enorm_diff hf_m hdiff_sum, htend_one⟩

/-- **Conditional expectation representation of `poissonMehlerParam`** on a `u`-independent
full-measure set in `α`. -/
theorem poissonMehlerParam_ae_eq_condExp {Λ : Measure X} [SigmaFinite Λ]
    {να : Measure α} [SigmaFinite να] {G : α → Measure X → ℝ}
    (hGm : Measurable (Function.uncurry G)) (hGi : ∀ᵐ a ∂να, Integrable (G a) Λ.poissonLaw) :
    ∀ᵐ a ∂να, ∀ u ∈ Icc (0 : ℝ) 1,
      (fun ω ↦ poissonMehlerParam Λ να G u a (mehlerBase ω)) =ᵐ[mehlerCouplingLaw Λ]
        (mehlerCouplingLaw Λ)[fun ω ↦ G a (mehlerShift Λ u ω) |
          MeasurableSpace.comap mehlerBase inferInstance] := by
  have _ := isProbabilityMeasure_mehlerCouplingLaw Λ
  have hmp_b := measurePreserving_mehlerBase Λ
  filter_upwards [poissonMehlerParam_ae_good hGm hGi] with a ⟨ha_int, r₀, ha_mem, ha_sum⟩
  intro u hu
  have hmp_s := measurePreserving_mehlerShift Λ hu
  have hf_m (k : ℕ) : Measurable (mehlerParamApprox Λ να G r₀ k u a) :=
    (measurable_mehlerParamApprox_uncurry Λ να G r₀ k).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hf1_m (k : ℕ) : Measurable (mehlerParamApprox Λ να G r₀ k 1 a) :=
    (measurable_mehlerParamApprox_uncurry Λ να G r₀ k).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  obtain ⟨htend_u, htend_one⟩ :=
    tendsto_eLpNorm_one_poissonMehlerParam_approx hGm hGi ha_mem ha_sum hu
  have herr_tot (k : ℕ) :
      eLpNorm (fun ω ↦ poissonMehlerParam Λ να G u a (mehlerBase ω) -
          ((mehlerCouplingLaw Λ)[fun ω' ↦ G a (mehlerShift Λ u ω') |
            MeasurableSpace.comap mehlerBase inferInstance] ω))
        1 (mehlerCouplingLaw Λ) ≤
      eLpNorm (mehlerParamApprox Λ να G r₀ k u a - poissonMehlerParam Λ να G u a) 1 Λ.poissonLaw +
        eLpNorm (mehlerParamApprox Λ να G r₀ k 1 a - G a) 1 Λ.poissonLaw := by
    obtain ⟨n, c, A, P, _, happrox⟩ := mehlerParamApprox_eq Λ να hGm r₀ k
    have hce_k : (fun ω ↦ mehlerParamApprox Λ να G r₀ k u a (mehlerBase ω)) =ᵐ[mehlerCouplingLaw Λ]
        (mehlerCouplingLaw Λ)[fun ω ↦ mehlerParamApprox Λ να G r₀ k 1 a (mehlerShift Λ u ω) |
          MeasurableSpace.comap mehlerBase inferInstance] := by
      simp_rw [happrox, wickProdSum_one, wickProdSum]
      exact finsetSum_realWickFun_scale_ae_eq_condExp (fun i ↦ c i * (A i).indicator 1 a) P hu
    have h1 : eLpNorm (fun ω ↦ poissonMehlerParam Λ να G u a (mehlerBase ω) -
        mehlerParamApprox Λ να G r₀ k u a (mehlerBase ω)) 1 (mehlerCouplingLaw Λ) =
        eLpNorm (mehlerParamApprox Λ να G r₀ k u a - poissonMehlerParam Λ να G u a) 1
          Λ.poissonLaw := by
      rw [← eLpNorm_comp_measurePreserving
        ((hf_m k).sub (measurable_poissonMehlerParam Λ να G u a)).aestronglyMeasurable hmp_b,
        ← eLpNorm_neg]
      exact eLpNorm_congr_ae (Eventually.of_forall fun ω ↦ by
        simp only [Pi.neg_apply, Function.comp_apply, Pi.sub_apply]; ring)
    have h2 : eLpNorm (fun ω ↦ mehlerParamApprox Λ να G r₀ k u a (mehlerBase ω) -
        ((mehlerCouplingLaw Λ)[fun ω' ↦ G a (mehlerShift Λ u ω') |
          MeasurableSpace.comap mehlerBase inferInstance] ω)) 1 (mehlerCouplingLaw Λ) ≤
        eLpNorm (mehlerParamApprox Λ να G r₀ k 1 a - G a) 1 Λ.poissonLaw := by
      have hk_p' : Integrable (fun μ ↦ mehlerParamApprox Λ να G r₀ k 1 a μ) Λ.poissonLaw := by
        simp_rw [happrox, wickProdSum_one]
        exact integrable_finsetSum Finset.univ fun i _ ↦ (integrable_realWickFun _).const_mul _
      have hk_int : Integrable (fun ω ↦ mehlerParamApprox Λ να G r₀ k 1 a (mehlerShift Λ u ω))
          (mehlerCouplingLaw Λ) :=
        (hmp_s.integrable_comp (hf1_m k).aestronglyMeasurable).mpr hk_p'
      have hG_int : Integrable (fun ω ↦ G a (mehlerShift Λ u ω)) (mehlerCouplingLaw Λ) :=
        (hmp_s.integrable_comp
          (hGm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr ha_int
      have hsub_ae : (fun ω ↦ mehlerParamApprox Λ να G r₀ k u a (mehlerBase ω) -
          ((mehlerCouplingLaw Λ)[fun ω' ↦ G a (mehlerShift Λ u ω') |
            MeasurableSpace.comap mehlerBase inferInstance] ω))
          =ᵐ[mehlerCouplingLaw Λ]
          (mehlerCouplingLaw Λ)[fun ω ↦
            (mehlerParamApprox Λ να G r₀ k 1 a - G a) (mehlerShift Λ u ω) |
            MeasurableSpace.comap mehlerBase inferInstance] := by
        filter_upwards [hce_k, condExp_sub hk_int hG_int
          (MeasurableSpace.comap mehlerBase inferInstance)] with ω h1 h2
        dsimp only [Pi.sub_apply] at h2 ⊢; rw [h1, ← h2]; rfl
      rw [eLpNorm_congr_ae hsub_ae]
      refine (eLpNorm_condExp_le_eLpNorm _ le_rfl).trans_eq ?_
      exact eLpNorm_comp_measurePreserving
        ((hf1_m k).sub (hGm.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        hmp_s
    have hsplit : (fun ω ↦ poissonMehlerParam Λ να G u a (mehlerBase ω) -
        ((mehlerCouplingLaw Λ)[fun ω' ↦ G a (mehlerShift Λ u ω') |
          MeasurableSpace.comap mehlerBase inferInstance] ω)) =
        (fun ω ↦ poissonMehlerParam Λ να G u a (mehlerBase ω) -
          mehlerParamApprox Λ να G r₀ k u a (mehlerBase ω)) +
        (fun ω ↦ mehlerParamApprox Λ να G r₀ k u a (mehlerBase ω) -
          ((mehlerCouplingLaw Λ)[fun ω' ↦ G a (mehlerShift Λ u ω') |
            MeasurableSpace.comap mehlerBase inferInstance] ω)) := by
      ext ω; simp only [Pi.add_apply]; ring
    rw [hsplit]; exact (eLpNorm_add_le le_rfl).trans (add_le_add h1.le h2)
  have heLp0 : eLpNorm (fun ω ↦ poissonMehlerParam Λ να G u a (mehlerBase ω) -
      ((mehlerCouplingLaw Λ)[fun ω' ↦ G a (mehlerShift Λ u ω') |
        MeasurableSpace.comap mehlerBase inferInstance] ω))
      1 (mehlerCouplingLaw Λ) = 0 :=
    le_antisymm (ge_of_tendsto' (by simpa only [add_zero] using htend_u.add htend_one) herr_tot)
      zero_le
  exact ((eLpNorm_eq_zero_iff one_ne_zero).mp heLp0).mono fun ω hω ↦ sub_eq_zero.mp hω

/-- **Conditional expectation representation of `poissonMehler`**. -/
theorem poissonMehler_ae_eq_condExp {Λ : Measure X} [SigmaFinite Λ] {F : Measure X → ℝ}
    (hF : Measurable F) (hFi : Integrable F Λ.poissonLaw) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (fun ω ↦ poissonMehler Λ u F (mehlerBase ω)) =ᵐ[mehlerCouplingLaw Λ]
      (mehlerCouplingLaw Λ)[fun ω ↦ F (mehlerShift Λ u ω) |
        MeasurableSpace.comap mehlerBase inferInstance] := by
  have hGm : Measurable (Function.uncurry fun _ : Unit ↦ F) := hF.comp measurable_snd
  have hae := poissonMehlerParam_ae_eq_condExp (να := Measure.dirac ()) hGm
    (Eventually.of_forall fun _ : Unit ↦ hFi)
  rw [ae_dirac_eq, eventually_pure] at hae
  exact hae u hu

/-- Almost every slice `poissonMehlerParam Λ να G u a` agrees `Λ.poissonLaw`-a.e. with
`poissonMehler Λ u (G a)` uniformly for all `u ∈ [0, 1]`. -/
theorem poissonMehlerParam_ae_eq_poissonMehler {Λ : Measure X} [SigmaFinite Λ]
    {να : Measure α} [SigmaFinite να] {G : α → Measure X → ℝ}
    (hGm : Measurable (Function.uncurry G)) (hGi : ∀ᵐ a ∂να, Integrable (G a) Λ.poissonLaw) :
    ∀ᵐ a ∂να, ∀ u ∈ Icc (0 : ℝ) 1,
      poissonMehlerParam Λ να G u a =ᵐ[Λ.poissonLaw] poissonMehler Λ u (G a) := by
  filter_upwards [hGi, poissonMehlerParam_ae_eq_condExp hGm hGi] with a ha_int ha_ce u hu
  have hF_m : Measurable (G a) := hGm.comp (measurable_const.prodMk measurable_id)
  exact ae_eq_of_ae_eq_comp_mehlerBase (measurable_poissonMehlerParam Λ να G u a)
    (measurable_poissonMehler Λ u (G a))
    ((ha_ce u hu).trans (poissonMehler_ae_eq_condExp hF_m ha_int hu).symm)

private lemma unit_poissonMehler_ae_good {Λ : Measure X} [SigmaFinite Λ] {F : Measure X → ℝ}
    (hF : Measurable F) (hFi : Integrable F Λ.poissonLaw) :
    ∃ r₀ : ℕ, () ∈ mehlerParamPiece Λ (Measure.dirac ()) (fun _ ↦ F) r₀ ∧
      (∑' k : ℕ, ∫⁻ μ, ‖F μ -
        mehlerParamApprox Λ (Measure.dirac ()) (fun _ ↦ F) r₀ k 1 () μ‖ₑ ∂Λ.poissonLaw < ⊤)
      := by
  have hGm : Measurable (Function.uncurry fun _ : Unit ↦ F) := hF.comp measurable_snd
  have hae := poissonMehlerParam_ae_good (να := Measure.dirac ()) hGm
    (Eventually.of_forall fun _ : Unit ↦ hFi)
  rw [ae_dirac_eq, eventually_pure] at hae
  exact ⟨hae.2.choose, hae.2.choose_spec⟩

/-- At `u = 1`, `poissonMehler Λ 1 F = F` almost everywhere under `Λ.poissonLaw`. -/
theorem poissonMehler_one_ae_eq {Λ : Measure X} [SigmaFinite Λ] {F : Measure X → ℝ}
    (hF : Measurable F) (hFi : Integrable F Λ.poissonLaw) :
    poissonMehler Λ 1 F =ᵐ[Λ.poissonLaw] F := by
  obtain ⟨r₀, ha_mem, ha_sum⟩ := unit_poissonMehler_ae_good hF hFi
  have hGm : Measurable (Function.uncurry fun _ : Unit ↦ F) := hF.comp measurable_snd
  obtain ⟨htend_u, htend_one⟩ := tendsto_eLpNorm_one_poissonMehlerParam_approx
    hGm (Eventually.of_forall fun _ : Unit ↦ hFi) ha_mem ha_sum (right_mem_Icc.mpr zero_le_one)
  have herr (k : ℕ) : eLpNorm (poissonMehler Λ 1 F - F) 1 Λ.poissonLaw ≤
      eLpNorm (mehlerParamApprox Λ (Measure.dirac ()) (fun _ ↦ F) r₀ k 1 () -
        poissonMehlerParam Λ (Measure.dirac ()) (fun _ ↦ F) 1 ()) 1 Λ.poissonLaw +
        eLpNorm (mehlerParamApprox Λ (Measure.dirac ()) (fun _ ↦ F) r₀ k 1 () - F) 1
          Λ.poissonLaw := by
    have hsp : poissonMehler Λ 1 F - F =
        -(mehlerParamApprox Λ (Measure.dirac ()) (fun _ ↦ F) r₀ k 1 () -
          poissonMehlerParam Λ (Measure.dirac ()) (fun _ ↦ F) 1 ()) +
          (mehlerParamApprox Λ (Measure.dirac ()) (fun _ ↦ F) r₀ k 1 () - F) := by
      ext μ; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, poissonMehler_def]; ring
    rw [hsp]; refine (eLpNorm_add_le le_rfl).trans (add_le_add ?_ le_rfl); rw [eLpNorm_neg]
  have heLp0 : eLpNorm (poissonMehler Λ 1 F - F) 1 Λ.poissonLaw = 0 :=
    le_antisymm (ge_of_tendsto' (by simpa only [add_zero] using htend_u.add htend_one) herr) zero_le
  exact ((eLpNorm_eq_zero_iff one_ne_zero).mp heLp0).mono fun μ hμ ↦ sub_eq_zero.mp hμ

/-- At `u = 0`, `poissonMehler Λ 0 F` equals the constant expectation `∫ μ, F μ ∂Λ.poissonLaw`
almost everywhere under `Λ.poissonLaw`. -/
theorem poissonMehler_zero_ae_eq {Λ : Measure X} [SigmaFinite Λ] {F : Measure X → ℝ}
    (hF : Measurable F) (hFi : Integrable F Λ.poissonLaw) :
    poissonMehler Λ 0 F =ᵐ[Λ.poissonLaw] fun _ ↦ ∫ μ, F μ ∂Λ.poissonLaw := by
  let να : Measure Unit := Measure.dirac ()
  let G : Unit → Measure X → ℝ := fun _ ↦ F
  have hGm : Measurable (Function.uncurry G) := hF.comp measurable_snd
  have hGi : ∀ᵐ a ∂να, Integrable (G a) Λ.poissonLaw := Eventually.of_forall fun _ ↦ hFi
  obtain ⟨r₀, ha_mem, ha_sum⟩ := unit_poissonMehler_ae_good hF hFi
  obtain ⟨_, htend_one⟩ := tendsto_eLpNorm_one_poissonMehlerParam_approx
    hGm hGi ha_mem ha_sum (left_mem_Icc.mpr zero_le_one)
  have hzero_eq (k : ℕ) (μ : Measure X) :
      mehlerParamApprox Λ να G r₀ k 0 () μ =
        ∫ ν, mehlerParamApprox Λ να G r₀ k 1 () ν ∂Λ.poissonLaw := by
    obtain ⟨n, c, A, P, _, happrox⟩ := mehlerParamApprox_eq Λ να hGm r₀ k
    simp_rw [happrox, wickProdSum_zero, wickProdSum_one]
    rw [integral_finsetSum Finset.univ fun i _ ↦ (integrable_realWickFun _).const_mul _]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_const_mul, integral_realWickFun_eq, mul_one]
  have htend_int : Tendsto (fun k : ℕ ↦ ∫ ν, mehlerParamApprox Λ να G r₀ k 1 () ν ∂Λ.poissonLaw)
      atTop (𝓝 (∫ ν, F ν ∂Λ.poissonLaw)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
      (htend_one.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε)))
    refine ⟨K₀, fun k hk ↦ ?_⟩
    obtain ⟨n, c, A, P, _, happrox⟩ := mehlerParamApprox_eq Λ να hGm r₀ k
    have h1_m : Measurable (mehlerParamApprox Λ να G r₀ k 1 ()) :=
      (measurable_mehlerParamApprox_uncurry Λ να G r₀ k).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have h1_int' : Integrable (fun μ ↦ mehlerParamApprox Λ να G r₀ k 1 () μ) Λ.poissonLaw := by
      simp_rw [happrox, wickProdSum_one]
      exact integrable_finsetSum Finset.univ fun i _ ↦ (integrable_realWickFun _).const_mul _
    have h1_int : Integrable (mehlerParamApprox Λ να G r₀ k 1 ()) Λ.poissonLaw := h1_int'
    rw [Real.dist_eq, ← integral_sub h1_int hFi]
    refine abs_integral_le_integral_abs.trans_lt ?_
    have hl := ofReal_integral_abs_sub_eq_eLpNorm_one h1_m hF h1_int hFi
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mp (hl ▸ hK₀ k hk)
  refine Eventually.of_forall fun μ ↦ ?_
  change poissonMehlerParam Λ να G 0 () μ = _
  rw [poissonMehlerParam_eq_pieceLimit_of_mem hGm hGi (left_mem_Icc.mpr zero_le_one) ha_mem μ]
  dsimp only [mehlerParamPieceLimit]
  have ht_er : Tendsto (fun k : ℕ ↦ ((mehlerParamApprox Λ να G r₀ k 0 () μ : ℝ) : EReal))
      atTop (𝓝 ((∫ ν, F ν ∂Λ.poissonLaw : ℝ) : EReal)) := by
    simp_rw [hzero_eq]; exact (continuous_coe_real_ereal.tendsto _).comp htend_int
  rw [ht_er.liminf_eq, EReal.toReal_coe]

end MehlerConstruction

/-! ### 2. `L^p` Contraction, Symmetry, Spectral Gap, Linearity, and Wick Scaling -/

section MehlerProperties

variable {X α : Type*} [MeasurableSpace X] [MeasurableSpace α]

/-- **`L^p` contraction** for the Poisson Mehler semigroup for every `p ≥ 1` and `u ∈ [0, 1]`. -/
theorem eLpNorm_poissonMehler_le {Λ : Measure X} [SigmaFinite Λ] {F : Measure X → ℝ}
    (hF : Measurable F) (hFi : Integrable F Λ.poissonLaw) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    eLpNorm (poissonMehler Λ u F) p Λ.poissonLaw ≤ eLpNorm F p Λ.poissonLaw := by
  rw [← eLpNorm_comp_measurePreserving (measurable_poissonMehler Λ u F).aestronglyMeasurable
    (measurePreserving_mehlerBase Λ)]
  change eLpNorm (fun ω ↦ poissonMehler Λ u F (mehlerBase ω)) p (mehlerCouplingLaw Λ) ≤ _
  rw [eLpNorm_congr_ae (poissonMehler_ae_eq_condExp hF hFi hu)]
  exact (eLpNorm_condExp_le_eLpNorm _ hp).trans_eq
    (eLpNorm_comp_measurePreserving hF.aestronglyMeasurable (measurePreserving_mehlerShift Λ hu))

/-- `L^p(Λ.poissonLaw)` preservation for `poissonMehler` for every `1 ≤ p` and `u ∈ [0, 1]`. -/
theorem memLp_poissonMehler {Λ : Measure X} [SigmaFinite Λ] {F : Measure X → ℝ}
    (hF : Measurable F) {p : ℝ≥0∞} (hp : 1 ≤ p) (hFp : MemLp F p Λ.poissonLaw)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    MemLp (poissonMehler Λ u F) p Λ.poissonLaw :=
  (eLpNorm_poissonMehler_le hF (hFp.integrable hp) hp hu).trans_lt hFp.eLpNorm_lt_top

private lemma ae_eLpNorm_poissonMehlerParam_le {Λ : Measure X} [SigmaFinite Λ]
    {να : Measure α} [SigmaFinite να] {G : α → Measure X → ℝ}
    (hGm : Measurable (Function.uncurry G)) (hGi : ∀ᵐ a ∂να, Integrable (G a) Λ.poissonLaw)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∀ᵐ a ∂να, ∀ u ∈ Icc (0 : ℝ) 1,
      eLpNorm (poissonMehlerParam Λ να G u a) p Λ.poissonLaw ≤ eLpNorm (G a) p Λ.poissonLaw := by
  filter_upwards [hGi, poissonMehlerParam_ae_eq_poissonMehler hGm hGi] with a ha_int ha_eq u hu
  rw [eLpNorm_congr_ae (ha_eq u hu)]
  exact eLpNorm_poissonMehler_le (hGm.comp (measurable_const.prodMk measurable_id)) ha_int hp hu

/-- **Product `L^p` contraction** for `poissonMehlerParam` on `να.prod Λ.poissonLaw`. -/
theorem eLpNorm_poissonMehlerParam_le {Λ : Measure X} [SigmaFinite Λ]
    {να : Measure α} [SigmaFinite να] {G : α → Measure X → ℝ}
    (hGm : Measurable (Function.uncurry G)) (hGi : ∀ᵐ a ∂να, Integrable (G a) Λ.poissonLaw)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    eLpNorm (fun q : α × Measure X ↦ poissonMehlerParam Λ να G u q.1 q.2) p
        (να.prod Λ.poissonLaw) ≤
      eLpNorm (Function.uncurry G) p (να.prod Λ.poissonLaw) := by
  have hP_m : Measurable fun q : α × Measure X ↦ poissonMehlerParam Λ να G u q.1 q.2 :=
    (measurable_poissonMehlerParam_uncurry Λ να G).comp (measurable_const.prodMk measurable_id)
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · set M : ℝ≥0∞ := eLpNorm (Function.uncurry G) ⊤ (να.prod Λ.poissonLaw)
    rcases eq_or_ne M ⊤ with hM | hM
    · rw [hM]; exact le_top
    · have hae_M : ∀ᵐ q : α × Measure X ∂(να.prod Λ.poissonLaw),
          ‖Function.uncurry G q‖ₑ ≤ M := by
        rw [show M = eLpNormEssSup (Function.uncurry G) (να.prod Λ.poissonLaw) from
          eLpNorm_exponent_top hGm.aestronglyMeasurable]
        exact ae_le_eLpNormEssSup
      have hae_P : ∀ᵐ a ∂να, ∀ᵐ μ ∂Λ.poissonLaw,
          ‖poissonMehlerParam Λ να G u a μ‖ₑ ≤ M := by
        filter_upwards [Measure.ae_ae_of_ae_prod hae_M,
          ae_eLpNorm_poissonMehlerParam_le hGm hGi le_top] with a haM haL
        have hGa_m : Measurable (G a) := hGm.comp (measurable_const.prodMk measurable_id)
        have hGa_le : eLpNorm (G a) ⊤ Λ.poissonLaw ≤ M :=
          (eLpNorm_le_of_ae_eNorm_bound hGa_m.aestronglyMeasurable haM).trans (by simp)
        have hPa_m : AEStronglyMeasurable (poissonMehlerParam Λ να G u a) Λ.poissonLaw :=
          (measurable_poissonMehlerParam Λ να G u a).aestronglyMeasurable
        filter_upwards [ae_le_eLpNormEssSup (f := poissonMehlerParam Λ να G u a)
          (μ := Λ.poissonLaw)] with μ hμ
        exact hμ.trans ((eLpNorm_exponent_top hPa_m).symm.trans_le ((haL u hu).trans hGa_le))
      exact (eLpNorm_le_of_ae_eNorm_bound hP_m.aestronglyMeasurable
        ((Measure.ae_prod_iff_ae_ae (measurableSet_le hP_m.eNorm measurable_const)).mpr
          hae_P)).trans (by simp [M])
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hP_m.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hGm.aestronglyMeasurable]
    refine ENNReal.rpow_le_rpow ?_ (one_div_pos.mpr hpr_pos).le
    rw [lintegral_prod _ (hP_m.eNorm.pow_const p.toReal).aemeasurable,
      lintegral_prod _ (hGm.eNorm.pow_const p.toReal).aemeasurable]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_eLpNorm_poissonMehlerParam_le hGm hGi hp] with a ha
    have hPa_m : AEStronglyMeasurable (poissonMehlerParam Λ να G u a) Λ.poissonLaw :=
      (measurable_poissonMehlerParam Λ να G u a).aestronglyMeasurable
    have hGa_m : AEStronglyMeasurable (G a) Λ.poissonLaw :=
      (hGm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hle := ENNReal.rpow_le_rpow (ha u hu) hpr_pos.le
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hPa_m,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hGa_m,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hpr_pos.ne',
      ENNReal.rpow_one, ENNReal.rpow_one] at hle
    exact hle

/-- Invariance of expectation under `poissonMehler`. -/
theorem integral_poissonMehler_eq {Λ : Measure X} [SigmaFinite Λ] {F : Measure X → ℝ}
    (hF : Measurable F) (hFi : Integrable F Λ.poissonLaw) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∫ μ, poissonMehler Λ u F μ ∂Λ.poissonLaw = ∫ μ, F μ ∂Λ.poissonLaw := by
  have _ := isProbabilityMeasure_mehlerCouplingLaw Λ
  rw [← integral_comp_mehlerBase (measurable_poissonMehler Λ u F),
    integral_congr_ae (poissonMehler_ae_eq_condExp hF hFi hu),
    integral_condExp measurable_mehlerBase.comap_le, integral_comp_mehlerShift hu hF]

private lemma integral_mul_poissonMehler_eq_coupling {Λ : Measure X} [SigmaFinite Λ]
    {A B : Measure X → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hA2 : MemLp A 2 Λ.poissonLaw) (hB2 : MemLp B 2 Λ.poissonLaw)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∫ μ, A μ * poissonMehler Λ u B μ ∂Λ.poissonLaw =
      ∫ ω, A (mehlerBase ω) * B (mehlerShift Λ u ω) ∂(mehlerCouplingLaw Λ) := by
  have _ := isProbabilityMeasure_mehlerCouplingLaw Λ
  have hmp_b := measurePreserving_mehlerBase Λ
  have hmp_s := measurePreserving_mehlerShift Λ hu
  have hA_sm : StronglyMeasurable[MeasurableSpace.comap mehlerBase inferInstance]
      (fun ω ↦ A (mehlerBase ω)) :=
    (hA.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hAB_int : Integrable (fun ω ↦ A (mehlerBase ω) * B (mehlerShift Λ u ω))
      (mehlerCouplingLaw Λ) :=
    (hA2.comp_measurePreserving hmp_b).integrable_mul (hB2.comp_measurePreserving hmp_s)
  have hBs_int : Integrable (fun ω ↦ B (mehlerShift Λ u ω)) (mehlerCouplingLaw Λ) :=
    (hmp_s.integrable_comp hB.aestronglyMeasurable).mpr (hB2.integrable one_le_two)
  rw [← integral_comp_mehlerBase (f := fun μ ↦ A μ * poissonMehler Λ u B μ)
    (hA.mul (measurable_poissonMehler Λ u B))]
  have hae : (fun ω ↦ A (mehlerBase ω) * poissonMehler Λ u B (mehlerBase ω))
      =ᵐ[mehlerCouplingLaw Λ]
      (mehlerCouplingLaw Λ)[fun ω ↦ A (mehlerBase ω) * B (mehlerShift Λ u ω) |
        MeasurableSpace.comap mehlerBase inferInstance] := by
    have hpo : (mehlerCouplingLaw Λ)[fun ω ↦ A (mehlerBase ω) * B (mehlerShift Λ u ω) |
        MeasurableSpace.comap mehlerBase inferInstance] =ᵐ[mehlerCouplingLaw Λ]
        fun ω ↦ A (mehlerBase ω) * (mehlerCouplingLaw Λ)[fun ω ↦ B (mehlerShift Λ u ω) |
          MeasurableSpace.comap mehlerBase inferInstance] ω :=
      condExp_mul_of_stronglyMeasurable_left hA_sm hAB_int hBs_int
    filter_upwards [poissonMehler_ae_eq_condExp hB (hB2.integrable one_le_two) hu, hpo] with ω h1 h2
    rw [h1, ← h2]
  rw [integral_congr_ae hae, integral_condExp measurable_mehlerBase.comap_le]

/-- **Symmetry of `poissonMehler`** in `L²(Λ.poissonLaw)` for every `u ∈ [0, 1]`. -/
theorem integral_mul_poissonMehler_comm {Λ : Measure X} [SigmaFinite Λ]
    {F G : Measure X → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hF2 : MemLp F 2 Λ.poissonLaw) (hG2 : MemLp G 2 Λ.poissonLaw)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∫ μ, F μ * poissonMehler Λ u G μ ∂Λ.poissonLaw =
      ∫ μ, poissonMehler Λ u F μ * G μ ∂Λ.poissonLaw := by
  rw [integral_mul_poissonMehler_eq_coupling hF hG hF2 hG2 hu,
    show (fun μ ↦ poissonMehler Λ u F μ * G μ) = fun μ ↦ G μ * poissonMehler Λ u F μ by
      ext μ; ring,
    integral_mul_poissonMehler_eq_coupling hG hF hG2 hF2 hu]
  have hid := ((identDistrib_mehlerBase_mehlerShift Λ hu.1 hu.2).comp
    ((hF.comp measurable_fst).mul (hG.comp measurable_snd))).integral_eq
  dsimp only [Function.comp_apply, Pi.mul_apply] at hid
  exact hid.trans (integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _))

/-- **Spectral gap contraction** for centered `L²(Λ.poissonLaw)` functionals:
`‖P_u F‖_{L²} ≤ u ‖F‖_{L²}` whenever `∫ F ∂P_Λ = 0` and `u ∈ [0, 1]`. -/
theorem eLpNorm_poissonMehler_le_mul_of_integral_eq_zero {Λ : Measure X} [SigmaFinite Λ]
    {F : Measure X → ℝ} (hF : Measurable F) (hF2 : MemLp F 2 Λ.poissonLaw)
    (hmean : ∫ μ, F μ ∂Λ.poissonLaw = 0) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    eLpNorm (poissonMehler Λ u F) 2 Λ.poissonLaw ≤
      ENNReal.ofReal u * eLpNorm F 2 Λ.poissonLaw := by
  have _ := isProbabilityMeasure_mehlerCouplingLaw Λ
  have hmp_b := measurePreserving_mehlerBase Λ
  have hmp_s := measurePreserving_mehlerShift Λ hu
  have hPF2 := memLp_poissonMehler hF one_le_two hF2 hu
  have hPF_lt : eLpNorm (poissonMehler Λ u F) 2 Λ.poissonLaw ≠ ⊤ := hPF2.eLpNorm_lt_top.ne
  have hF_lt : eLpNorm F 2 Λ.poissonLaw ≠ ⊤ := hF2.eLpNorm_lt_top.ne
  rw [← ENNReal.ofReal_toReal hPF_lt, ← ENNReal.ofReal_toReal hF_lt, ← ENNReal.ofReal_mul hu.1]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨n, c, P, herr⟩ := exists_finsetSum_realWickFun_Lp_lt Λ hF2 (by linarith : 0 < ε / 4)
  let S : Measure X → ℝ := fun μ ↦ ∑ i : Fin n, c i * realWickFun Λ (P i).sets (P i).coeff μ
  let meanS : ℝ := ∑ i : Fin n, c i
  have hS_m : Measurable S := by simpa only [one_mul] using measurable_finsetSum_realWickFun Λ c P 1
  have hS_mem : MemLp S 2 Λ.poissonLaw := by
    simpa only [one_mul] using memLp_finsetSum_realWickFun c P 1
  have hmeanS_eq : meanS = ∫ μ, S μ ∂Λ.poissonLaw := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ (integrable_realWickFun (P i)).const_mul (c i)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [integral_const_mul, integral_realWickFun_eq,
      mul_one]
  have hmeanS_le : ENNReal.ofReal |meanS| ≤ ENNReal.ofReal (ε / 4) := by
    have habs_le : |meanS| ≤ ∫ μ, |F μ - S μ| ∂Λ.poissonLaw := by
      have hsub : meanS = ∫ μ, (S μ - F μ) ∂Λ.poissonLaw := by
        rw [integral_sub (hS_mem.integrable one_le_two) (hF2.integrable one_le_two),
          ← hmeanS_eq, hmean, sub_zero]
      exact hsub ▸ abs_integral_le_integral_abs.trans_eq
        (integral_congr_ae (Eventually.of_forall fun _ ↦ abs_sub_comm _ _))
    refine (ENNReal.ofReal_le_ofReal habs_le).trans ?_
    rw [ofReal_integral_abs_sub_eq_eLpNorm_one hF hS_m (hF2.integrable one_le_two)
      (hS_mem.integrable one_le_two)]
    exact (eLpNorm_le_eLpNorm_of_exponent_le one_le_two).trans herr.le
  let c' : Fin (n + 1) → ℝ := Fin.cons (-meanS) c
  let P' : Fin (n + 1) → RealPoissonPart X Λ := Fin.cons (RealPoissonPart.empty Λ) P
  let S₀ : Measure X → ℝ :=
    fun μ ↦ ∑ i : Fin (n + 1), c' i * realWickFun Λ (P' i).sets (P' i).coeff μ
  let S₀_u : Measure X → ℝ := fun μ ↦
    ∑ i : Fin (n + 1), c' i * realWickFun Λ (P' i).sets (fun j ↦ u * (P' i).coeff j) μ
  have hS₀_eq (μ : Measure X) : S₀ μ = S μ - meanS := by
    simp only [S₀, Fin.sum_univ_succ, c', Fin.cons_zero, Fin.cons_succ]
    rw [realWickFun_congr_part_one (show P' 0 = RealPoissonPart.empty Λ from rfl) μ,
      show realWickFun Λ (RealPoissonPart.empty Λ).sets (RealPoissonPart.empty Λ).coeff μ = 1 from
        by
          have : IsEmpty (Fin (RealPoissonPart.empty Λ).card) :=
            ⟨fun i ↦ Nat.not_lt_zero i.1 (RealPoissonPart.empty_card Λ ▸ i.isLt)⟩
          simp only [realWickFun_apply, Fintype.sum_empty, neg_zero, Real.exp_zero,
            Fintype.prod_empty, mul_one],
      show ∑ x : Fin n, c x * realWickFun Λ (P' x.succ).sets (P' x.succ).coeff μ = S μ from rfl]
    ring
  have hS₀_m : Measurable S₀ := by
    simpa only [one_mul] using measurable_finsetSum_realWickFun Λ c' P' 1
  have hS₀u_m : Measurable S₀_u := measurable_finsetSum_realWickFun Λ c' P' u
  have hS₀_mem : MemLp S₀ 2 Λ.poissonLaw := by
    simpa only [one_mul] using memLp_finsetSum_realWickFun c' P' 1
  have hS₀u_mem : MemLp S₀_u 2 Λ.poissonLaw := memLp_finsetSum_realWickFun c' P' u
  have hS₀_err : eLpNorm (F - S₀) 2 Λ.poissonLaw ≤ ENNReal.ofReal (ε / 2) := by
    rw [show F - S₀ = (fun μ ↦ F μ - S μ) + fun _ ↦ meanS by
      ext μ; simp only [Pi.sub_apply, Pi.add_apply, hS₀_eq]; ring]
    refine (eLpNorm_add_le one_le_two).trans ?_
    have hconst_le : eLpNorm (fun _ : Measure X ↦ meanS) 2 Λ.poissonLaw ≤
        ENNReal.ofReal |meanS| :=
      (eLpNorm_le_of_ae_bound aestronglyMeasurable_const
        (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs])).trans (by simp [measure_univ])
    calc eLpNorm (fun μ ↦ F μ - S μ) 2 Λ.poissonLaw +
          eLpNorm (fun _ : Measure X ↦ meanS) 2 Λ.poissonLaw
        ≤ ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) :=
          add_le_add herr.le (hconst_le.trans hmeanS_le)
      _ = ENNReal.ofReal (ε / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
  have hPF_sub_le : eLpNorm (poissonMehler Λ u F - S₀_u) 2 Λ.poissonLaw ≤
      ENNReal.ofReal (ε / 2) := by
    rw [← eLpNorm_comp_measurePreserving
      ((measurable_poissonMehler Λ u F).sub hS₀u_m).aestronglyMeasurable hmp_b]
    have hce_sub : (fun ω ↦ (poissonMehler Λ u F - S₀_u) (mehlerBase ω)) =ᵐ[mehlerCouplingLaw Λ]
        (mehlerCouplingLaw Λ)[fun ω ↦ (F - S₀) (mehlerShift Λ u ω) |
          MeasurableSpace.comap mehlerBase inferInstance] := by
      have hF_s : Integrable (fun ω ↦ F (mehlerShift Λ u ω)) (mehlerCouplingLaw Λ) :=
        (hmp_s.integrable_comp hF.aestronglyMeasurable).mpr (hF2.integrable one_le_two)
      have hS₀_s : Integrable (fun ω ↦ S₀ (mehlerShift Λ u ω)) (mehlerCouplingLaw Λ) :=
        (hmp_s.integrable_comp hS₀_m.aestronglyMeasurable).mpr (hS₀_mem.integrable one_le_two)
      filter_upwards [poissonMehler_ae_eq_condExp hF (hF2.integrable one_le_two) hu,
        finsetSum_realWickFun_scale_ae_eq_condExp c' P' hu,
        condExp_sub hF_s hS₀_s (MeasurableSpace.comap mehlerBase inferInstance)] with ω h1 h2 h3
      simp only [Pi.sub_apply] at h3 ⊢
      dsimp only [S₀_u]; rw [h1, h2, ← h3]; rfl
    change eLpNorm (fun ω ↦ (poissonMehler Λ u F - S₀_u) (mehlerBase ω)) 2 (mehlerCouplingLaw Λ) ≤ _
    rw [eLpNorm_congr_ae hce_sub]
    refine (eLpNorm_condExp_le_eLpNorm _ one_le_two).trans ?_
    change eLpNorm ((F - S₀) ∘ mehlerShift Λ u) 2 (mehlerCouplingLaw Λ) ≤ _
    rw [eLpNorm_comp_measurePreserving (hF.sub hS₀_m).aestronglyMeasurable hmp_s]
    exact hS₀_err
  have hc'0 : ∑ i : Fin (n + 1), c' i = 0 := by
    simp only [c', Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    change -meanS + meanS = 0; ring
  have hS₀u_le : eLpNorm S₀_u 2 Λ.poissonLaw ≤ ENNReal.ofReal u * eLpNorm S₀ 2 Λ.poissonLaw := by
    rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq hS₀u_mem,
      eLpNorm_two_eq_ofReal_sqrt_integral_sq hS₀_mem, ← ENNReal.ofReal_mul hu.1]
    refine ENNReal.ofReal_le_ofReal ?_
    calc √(∫ μ, S₀_u μ ^ 2 ∂Λ.poissonLaw)
        ≤ √(u ^ 2 * ∫ μ, S₀ μ ^ 2 ∂Λ.poissonLaw) := Real.sqrt_le_sqrt
          (integral_sum_realWickFun_scale_sq_le_mul_of_sum_eq_zero hu.1 hu.2 c' P' hc'0)
      _ = u * √(∫ μ, S₀ μ ^ 2 ∂Λ.poissonLaw) := by
          rw [Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu.1]
  have hS₀_le : eLpNorm S₀ 2 Λ.poissonLaw ≤ eLpNorm F 2 Λ.poissonLaw + ENNReal.ofReal (ε / 2) := by
    have hsp : S₀ = F + -(F - S₀) := by ext μ; simp
    rw [hsp]; refine (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl ?_); rwa [eLpNorm_neg]
  have htot : eLpNorm (poissonMehler Λ u F) 2 Λ.poissonLaw ≤
      ENNReal.ofReal u * eLpNorm F 2 Λ.poissonLaw + ENNReal.ofReal ε :=
    calc eLpNorm (poissonMehler Λ u F) 2 Λ.poissonLaw
        = eLpNorm ((poissonMehler Λ u F - S₀_u) + S₀_u) 2 Λ.poissonLaw := by congr 1; ext μ; simp
      _ ≤ eLpNorm (poissonMehler Λ u F - S₀_u) 2 Λ.poissonLaw + eLpNorm S₀_u 2 Λ.poissonLaw :=
          eLpNorm_add_le one_le_two
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal u * eLpNorm S₀ 2 Λ.poissonLaw :=
          add_le_add hPF_sub_le hS₀u_le
      _ ≤ ENNReal.ofReal (ε / 2) +
            ENNReal.ofReal u * (eLpNorm F 2 Λ.poissonLaw + ENNReal.ofReal (ε / 2)) := by gcongr
      _ ≤ ENNReal.ofReal (ε / 2) +
            (ENNReal.ofReal u * eLpNorm F 2 Λ.poissonLaw + 1 * ENNReal.ofReal (ε / 2)) := by
          rw [mul_add]; gcongr; simpa using ENNReal.ofReal_le_ofReal hu.2
      _ = ENNReal.ofReal u * eLpNorm F 2 Λ.poissonLaw + ENNReal.ofReal ε := by
          rw [one_mul, add_comm (ENNReal.ofReal (ε / 2)), add_assoc,
            ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  rw [← ENNReal.ofReal_toReal hPF_lt, ← ENNReal.ofReal_toReal hF_lt, ← ENNReal.ofReal_mul hu.1,
    ← ENNReal.ofReal_add (mul_nonneg hu.1 ENNReal.toReal_nonneg) hε.le] at htot
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (mul_nonneg hu.1 ENNReal.toReal_nonneg) hε.le)).mp htot

/-- **Linearity under subtraction** for `poissonMehler`:
`P_u F₁ - P_u F₂ = P_u (F₁ - F₂)` almost everywhere under `Λ.poissonLaw`. -/
theorem poissonMehler_sub_ae_eq {Λ : Measure X} [SigmaFinite Λ] {F₁ F₂ : Measure X → ℝ}
    (hF₁ : Measurable F₁) (hF₂ : Measurable F₂)
    (hFi₁ : Integrable F₁ Λ.poissonLaw) (hFi₂ : Integrable F₂ Λ.poissonLaw)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (fun μ ↦ poissonMehler Λ u F₁ μ - poissonMehler Λ u F₂ μ) =ᵐ[Λ.poissonLaw]
      poissonMehler Λ u (F₁ - F₂) := by
  have _ := isProbabilityMeasure_mehlerCouplingLaw Λ
  have hmp_s := measurePreserving_mehlerShift Λ hu
  have hI₁ : Integrable (fun ω ↦ F₁ (mehlerShift Λ u ω)) (mehlerCouplingLaw Λ) :=
    (hmp_s.integrable_comp hF₁.aestronglyMeasurable).mpr hFi₁
  have hI₂ : Integrable (fun ω ↦ F₂ (mehlerShift Λ u ω)) (mehlerCouplingLaw Λ) :=
    (hmp_s.integrable_comp hF₂.aestronglyMeasurable).mpr hFi₂
  have hce : (fun ω ↦ poissonMehler Λ u F₁ (mehlerBase ω) - poissonMehler Λ u F₂ (mehlerBase ω))
      =ᵐ[mehlerCouplingLaw Λ] fun ω ↦ poissonMehler Λ u (F₁ - F₂) (mehlerBase ω) := by
    filter_upwards [poissonMehler_ae_eq_condExp hF₁ hFi₁ hu,
      poissonMehler_ae_eq_condExp hF₂ hFi₂ hu,
      poissonMehler_ae_eq_condExp (hF₁.sub hF₂) (hFi₁.sub hFi₂) hu,
      condExp_sub hI₁ hI₂ (MeasurableSpace.comap mehlerBase inferInstance)] with ω ha hb hab hsub
    dsimp only [Pi.sub_apply] at hsub hab ⊢; rw [ha, hb, hab, ← hsub]; rfl
  exact ae_eq_of_ae_eq_comp_mehlerBase
    ((measurable_poissonMehler Λ u F₁).sub (measurable_poissonMehler Λ u F₂))
    (measurable_poissonMehler Λ u (F₁ - F₂)) hce

/-- **Action on finite Poisson Wick linear combinations**: for `u ∈ [0, 1]`, `poissonMehler Λ u`
scales the partition coefficients by `u` almost everywhere under `Λ.poissonLaw`. -/
theorem poissonMehler_finsetSum_ae_eq {Λ : Measure X} [SigmaFinite Λ] {n : ℕ} (c : Fin n → ℝ)
    (P : Fin n → RealPoissonPart X Λ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    poissonMehler Λ u (fun μ ↦ ∑ i : Fin n, c i * realWickFun Λ (P i).sets (P i).coeff μ)
      =ᵐ[Λ.poissonLaw]
      fun μ ↦ ∑ i : Fin n, c i * realWickFun Λ (P i).sets (fun j ↦ u * (P i).coeff j) μ := by
  have hH_m : Measurable fun μ ↦ ∑ i : Fin n, c i * realWickFun Λ (P i).sets (P i).coeff μ := by
    simpa only [one_mul] using measurable_finsetSum_realWickFun Λ c P 1
  have hHu_m : Measurable fun μ ↦
      ∑ i : Fin n, c i * realWickFun Λ (P i).sets (fun j ↦ u * (P i).coeff j) μ :=
    measurable_finsetSum_realWickFun Λ c P u
  have hH_mem : MemLp (fun μ ↦ ∑ i : Fin n, c i * realWickFun Λ (P i).sets (P i).coeff μ) 2
      Λ.poissonLaw := by
    simpa only [one_mul] using memLp_finsetSum_realWickFun c P 1
  exact ae_eq_of_ae_eq_comp_mehlerBase (measurable_poissonMehler Λ u _) hHu_m
    ((poissonMehler_ae_eq_condExp hH_m (hH_mem.integrable one_le_two) hu).trans
      (finsetSum_realWickFun_scale_ae_eq_condExp c P hu).symm)

end MehlerProperties

end PaperLib.ProbabilityTheory
