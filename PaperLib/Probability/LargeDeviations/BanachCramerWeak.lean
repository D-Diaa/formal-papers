module

public import PaperLib.Probability.LargeDeviations.BanachCramerRate
public import PaperLib.Probability.LargeDeviations.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.LargeDeviations.Varadhan
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Data.EReal.Operations

/-!
# Super-Multiplicativity and the Weak Banach Cramér Large Deviation Principle

Empirical sample means (`banachSampleMean`) and sample laws (`banachSampleLaw`) for independent
identically distributed random elements in real normed and Banach spaces `E`, block-splitting
super-multiplicativity on measurable convex sets (`banachSampleLaw_add_ge_mul`), Fekete existence
and supremum identification for normalized logarithmic probabilities of open convex sets
(`tendsto_inv_mul_log_banachSampleLaw_isOpen_convex`), the Bahadur–Zabell open-convex rate
functional (`bahadurZabellRate`) and its unconditional weak large deviation principle
(`hasWeakLDP_bahadurZabellRate`), Fenchel–Moreau and Varadhan identification
`bahadurZabellRate_eq_banachCramerRate` on real separable Banach spaces, and the weak Banach
Cramér large deviation principle `hasWeakLDP_banachSampleLaw` at speed `n⁻¹` under standard Lean
axioms.

## Main declarations

- `ProbabilityTheory.banachSampleMean`, `ProbabilityTheory.banachSampleMean_def`,
  `ProbabilityTheory.banachSampleMean_zero`, `ProbabilityTheory.banachSampleMean_one`,
  `ProbabilityTheory.banachSampleMean_add`, `ProbabilityTheory.continuous_banachSampleMean`,
  `ProbabilityTheory.measurable_banachSampleMean`.
- `ProbabilityTheory.banachSampleLaw`, `ProbabilityTheory.banachSampleLaw_def`,
  `ProbabilityTheory.instIsProbabilityMeasureBanachSampleLaw`,
  `ProbabilityTheory.isProbabilityMeasure_banachSampleLaw`,
  `ProbabilityTheory.iIndepFun.map_sampleMean_eq_banachSampleLaw`.
- `ProbabilityTheory.banachSampleLaw_add_ge_mul`.
- `ProbabilityTheory.tendsto_inv_mul_log_banachSampleLaw_isOpen_convex`.
- `ProbabilityTheory.bahadurZabellRate`, `ProbabilityTheory.bahadurZabellRate_def`,
  `ProbabilityTheory.lowerSemicontinuous_bahadurZabellRate`,
  `ProbabilityTheory.convex_real_epigraph_bahadurZabellRate`,
  `ProbabilityTheory.hasWeakLDP_bahadurZabellRate`.
- `ProbabilityTheory.bahadurZabellRate_eq_banachCramerRate`,
  `ProbabilityTheory.hasWeakLDP_banachSampleLaw`,
  `ProbabilityTheory.le_liminf_banachSampleLaw_isOpen`,
  `ProbabilityTheory.limsup_banachSampleLaw_isCompact_le`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Empirical sample mean and sample law -/

section SampleMean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Empirical mean `(n : ℝ)⁻¹ • ∑ i : Fin n, x i` of an `n`-tuple in a real normed space `E`. -/
def banachSampleMean (n : ℕ) (x : Fin n → E) : E :=
  (n : ℝ)⁻¹ • ∑ i, x i

/-- Definitional expansion of `banachSampleMean`. -/
theorem banachSampleMean_def (n : ℕ) (x : Fin n → E) :
    banachSampleMean n x = (n : ℝ)⁻¹ • ∑ i, x i := rfl

/-- The empty empirical mean vanishes. -/
@[simp, grind =]
theorem banachSampleMean_zero (x : Fin 0 → E) :
    banachSampleMean 0 x = 0 := by
  simp [banachSampleMean_def]

/-- The single-sample empirical mean is the unique coordinate. -/
@[simp, grind =]
theorem banachSampleMean_one (x : Fin 1 → E) :
    banachSampleMean 1 x = x 0 := by
  simp [banachSampleMean_def]

/-- Convex-combination identity splitting `banachSampleMean (m + n) (Fin.append x y)` into a
weighted combination of `banachSampleMean m x` and `banachSampleMean n y` when `0 < m + n`. -/
theorem banachSampleMean_add {m n : ℕ} (hmn : 0 < m + n) (x : Fin m → E) (y : Fin n → E) :
    banachSampleMean (m + n) (Fin.append x y) =
      ((m : ℝ) / (m + n : ℝ)) • banachSampleMean m x +
        ((n : ℝ) / (m + n : ℝ)) • banachSampleMean n y := by
  have hmn_ne : ((m : ℝ) + (n : ℝ)) ≠ 0 := by exact_mod_cast hmn.ne'
  simp only [banachSampleMean_def, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    Nat.cast_add, smul_add, smul_smul]
  congr 1
  · rcases eq_or_ne m 0 with rfl | hm
    · simp
    · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      congr 1
      field_simp [hmn_ne, hm_ne]
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      congr 1
      field_simp [hmn_ne, hn_ne]

/-- Continuity of `banachSampleMean n`. -/
theorem continuous_banachSampleMean (n : ℕ) :
    Continuous (banachSampleMean (E := E) n) := by
  rw [funext (banachSampleMean_def n)]
  fun_prop

/-- Measurability of `banachSampleMean n` on a second-countable Borel normed space. -/
@[fun_prop]
theorem measurable_banachSampleMean [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (n : ℕ) :
    Measurable (banachSampleMean (E := E) n) :=
  (continuous_banachSampleMean n).measurable

/-- Law of the `n`-sample empirical mean under the product measure
`Measure.pi (fun _ : Fin n ↦ μ)`. -/
def banachSampleLaw [MeasurableSpace E] (μ : Measure E) (n : ℕ) : Measure E :=
  (Measure.pi fun _ : Fin n ↦ μ).map (banachSampleMean n)

/-- Definitional expansion of `banachSampleLaw`. -/
theorem banachSampleLaw_def [MeasurableSpace E] (μ : Measure E) (n : ℕ) :
    banachSampleLaw μ n = (Measure.pi fun _ : Fin n ↦ μ).map (banachSampleMean n) := rfl

/-- When `μ` is a probability measure on a second-countable Borel normed space,
`banachSampleLaw μ n` is a probability measure. -/
instance instIsProbabilityMeasureBanachSampleLaw [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (banachSampleLaw μ n) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_banachSampleMean n).aemeasurable).mpr
    inferInstance

/-- Theorem form of `instIsProbabilityMeasureBanachSampleLaw`. -/
theorem isProbabilityMeasure_banachSampleLaw [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (banachSampleLaw μ n) :=
  inferInstance

/-- For an i.i.d. sequence `X : ℕ → Ω → E`, the law of `(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω`
equals `banachSampleLaw (P.map (X 0)) n`. -/
theorem iIndepFun.map_sampleMean_eq_banachSampleLaw [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → E} (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (n : ℕ) :
    P.map (fun ω ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω) =
      banachSampleLaw (P.map (X 0)) n := by
  have hmeas_X : ∀ k, AEMeasurable (X k) P := fun k ↦ (hident k).aemeasurable_fst
  have hindep_fin : iIndepFun (fun (i : Fin n) ω ↦ X i ω) P :=
    hindep.precomp Fin.val_injective
  have hpi : P.map (fun ω (i : Fin n) ↦ X i ω) =
      Measure.pi (fun _ : Fin n ↦ P.map (X 0)) := by
    have hfun : (fun i : Fin n ↦ P.map (fun ω ↦ X i ω)) =
        fun _ : Fin n ↦ P.map (X 0) :=
      funext fun i ↦ (hident i).map_eq
    rw [iIndepFun.map_fun_eq_pi_map (f := fun (i : Fin n) ω ↦ X i ω)
      (fun i ↦ hmeas_X i) hindep_fin, hfun]
  have hcomp : (fun ω ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω) =
      banachSampleMean n ∘ (fun ω (i : Fin n) ↦ X i ω) := by
    ext ω
    rw [Function.comp_apply, banachSampleMean_def, Fin.sum_univ_eq_sum_range (fun i ↦ X i ω) n]
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (measurable_banachSampleMean n).aemeasurable
    (AEMeasurable.of_eval fun i ↦ hmeas_X i), hpi, banachSampleLaw_def]

end SampleMean

/-! ### Super-multiplicativity and Fekete asymptotics on open convex sets -/

section SupermultAndFekete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

private def appendMeasurableEquiv (m n : ℕ) :
    (Fin m → E) × (Fin n → E) ≃ᵐ (Fin (m + n) → E) :=
  ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n ↦ E)).symm).trans
    (MeasurableEquiv.piCongrLeft (fun _ ↦ E) finSumFinEquiv)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E] [BorelSpace E] in
private lemma appendMeasurableEquiv_apply (m n : ℕ) (p : (Fin m → E) × (Fin n → E)) :
    appendMeasurableEquiv (E := E) m n p = Fin.append p.1 p.2 := by
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i
  · have h : finSumFinEquiv (Sum.inl j) = Fin.castAdd n j := finSumFinEquiv_apply_left j
    rw [← h, appendMeasurableEquiv, MeasurableEquiv.trans_apply,
      MeasurableEquiv.piCongrLeft_apply_apply]
    simp [MeasurableEquiv.sumPiEquivProdPi]
  · have h : finSumFinEquiv (Sum.inr k) = Fin.natAdd m k := finSumFinEquiv_apply_right k
    rw [← h, appendMeasurableEquiv, MeasurableEquiv.trans_apply,
      MeasurableEquiv.piCongrLeft_apply_apply]
    simp [MeasurableEquiv.sumPiEquivProdPi]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E] [BorelSpace E] in
private lemma measurePreserving_append (μ : Measure E) [SigmaFinite μ] (m n : ℕ) :
    MeasurePreserving (fun p : (Fin m → E) × (Fin n → E) ↦ Fin.append p.1 p.2)
      ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin n ↦ μ))
      (Measure.pi fun _ : Fin (m + n) ↦ μ) := by
  have h1 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n ↦ E)).symm
      ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin n ↦ μ))
      (Measure.pi fun _ : Fin m ⊕ Fin n ↦ μ) :=
    MeasurePreserving.symm _ (measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n ↦ μ))
  have h2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ E) finSumFinEquiv)
      (Measure.pi fun _ : Fin m ⊕ Fin n ↦ μ) (Measure.pi fun _ : Fin (m + n) ↦ μ) :=
    measurePreserving_piCongrLeft (fun _ : Fin (m + n) ↦ μ) finSumFinEquiv
  have hcomp : MeasurePreserving (appendMeasurableEquiv (E := E) m n)
      ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin n ↦ μ))
      (Measure.pi fun _ : Fin (m + n) ↦ μ) := h2.comp h1
  convert hcomp using 1
  ext p i
  exact congr_fun (appendMeasurableEquiv_apply m n p).symm i

private lemma banachSampleLaw_add_ge_mul_of_subset (μ : Measure E) [IsProbabilityMeasure μ]
    {m n : ℕ} (hmn : 0 < m + n) {A B C : Set E}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hsub : ∀ x ∈ A, ∀ y ∈ B,
      ((m : ℝ) / (m + n : ℝ)) • x + ((n : ℝ) / (m + n : ℝ)) • y ∈ C) :
    banachSampleLaw μ m A * banachSampleLaw μ n B ≤ banachSampleLaw μ (m + n) C := by
  let μm := Measure.pi fun _ : Fin m ↦ μ
  let μn := Measure.pi fun _ : Fin n ↦ μ
  let μmn := Measure.pi fun _ : Fin (m + n) ↦ μ
  let SA : Set (Fin m → E) := banachSampleMean m ⁻¹' A
  let SB : Set (Fin n → E) := banachSampleMean n ⁻¹' B
  have hSA : MeasurableSet SA := (measurable_banachSampleMean m) hA
  have hSB : MeasurableSet SB := (measurable_banachSampleMean n) hB
  have hmp := measurePreserving_append μ m n
  have hprod_sub : SA ×ˢ SB ⊆
      (fun p : (Fin m → E) × (Fin n → E) ↦ Fin.append p.1 p.2) ⁻¹'
        (banachSampleMean (m + n) ⁻¹' C) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    simp only [mem_preimage]
    rw [banachSampleMean_add hmn]
    exact hsub _ hx _ hy
  calc banachSampleLaw μ m A * banachSampleLaw μ n B
    _ = μm SA * μn SB := by
        rw [banachSampleLaw_def, Measure.map_apply (measurable_banachSampleMean m) hA,
          banachSampleLaw_def, Measure.map_apply (measurable_banachSampleMean n) hB]
    _ = (μm.prod μn) (SA ×ˢ SB) := (Measure.prod_prod SA SB).symm
    _ ≤ (μm.prod μn) ((fun p : (Fin m → E) × (Fin n → E) ↦ Fin.append p.1 p.2) ⁻¹'
          (banachSampleMean (m + n) ⁻¹' C)) := measure_mono hprod_sub
    _ = μmn (banachSampleMean (m + n) ⁻¹' C) :=
        hmp.measure_preimage ((measurable_banachSampleMean (m + n)) hC).nullMeasurableSet
    _ = banachSampleLaw μ (m + n) C := by
        rw [banachSampleLaw_def, Measure.map_apply (measurable_banachSampleMean (m + n)) hC]

/-- **Super-multiplicativity of empirical-mean laws on measurable convex sets** (Dembo–Zeitouni
Lemma 6.1.12): for any probability measure `μ` on a separable Borel normed space `E`, any
measurable convex set `C ⊆ E`, and all `m, n : ℕ`,
`banachSampleLaw μ m C * banachSampleLaw μ n C ≤ banachSampleLaw μ (m + n) C`. -/
theorem banachSampleLaw_add_ge_mul (μ : Measure E) [IsProbabilityMeasure μ]
    {C : Set E} (hC_conv : Convex ℝ C) (hC_meas : MeasurableSet C) (m n : ℕ) :
    banachSampleLaw μ m C * banachSampleLaw μ n C ≤ banachSampleLaw μ (m + n) C := by
  rcases eq_or_ne (m + n) 0 with h0 | hpos
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h0
    simp only [Nat.add_zero]
    exact mul_le_of_le_one_left bot_le prob_le_one
  · refine banachSampleLaw_add_ge_mul_of_subset μ (Nat.pos_of_ne_zero hpos) hC_meas hC_meas
      hC_meas fun x hx y hy ↦ ?_
    have hm : 0 ≤ (m : ℝ) / ((m : ℝ) + (n : ℝ)) := by positivity
    have hn : 0 ≤ (n : ℝ) / ((m : ℝ) + (n : ℝ)) := by positivity
    have hsum : (m : ℝ) / ((m : ℝ) + (n : ℝ)) + (n : ℝ) / ((m : ℝ) + (n : ℝ)) = 1 := by
      have hne : (m : ℝ) + (n : ℝ) ≠ 0 := by exact_mod_cast hpos
      field_simp [hne]
    exact hC_conv hx hy hm hn hsum

private lemma pow_le_banachSampleLaw_mul (μ : Measure E) [IsProbabilityMeasure μ]
    {C : Set E} (hC_conv : Convex ℝ C) (hC_meas : MeasurableSet C) (n₀ : ℕ) :
    ∀ {q : ℕ}, 1 ≤ q → (banachSampleLaw μ n₀ C) ^ q ≤ banachSampleLaw μ (q * n₀) C
  | 0, hq => by omega
  | 1, _ => by simp
  | k + 2, _ => by
      have hk : 1 ≤ k + 1 := by omega
      calc (banachSampleLaw μ n₀ C) ^ (k + 2)
        _ = (banachSampleLaw μ n₀ C) ^ (k + 1) * banachSampleLaw μ n₀ C := by ring
        _ ≤ banachSampleLaw μ ((k + 1) * n₀) C * banachSampleLaw μ n₀ C :=
            mul_le_mul_of_nonneg_right (pow_le_banachSampleLaw_mul μ hC_conv hC_meas n₀ hk)
              bot_le
        _ ≤ banachSampleLaw μ ((k + 1) * n₀ + n₀) C :=
            banachSampleLaw_add_ge_mul μ hC_conv hC_meas ((k + 1) * n₀) n₀
        _ = banachSampleLaw μ ((k + 2) * n₀) C := by
            congr 1; ring_nf

private lemma pow_one_le_banachSampleLaw (μ : Measure E) [IsProbabilityMeasure μ]
    {C : Set E} (hC_conv : Convex ℝ C) (hC_meas : MeasurableSet C) (h0 : (0 : E) ∈ C) :
    ∀ r : ℕ, (banachSampleLaw μ 1 C) ^ r ≤ banachSampleLaw μ r C
  | 0 => by
      have hpre : banachSampleMean 0 ⁻¹' C = Set.univ := by ext x; simp [h0]
      simp [banachSampleLaw_def, Measure.map_apply (measurable_banachSampleMean 0) hC_meas, hpre]
  | r + 1 => by
      simpa using pow_le_banachSampleLaw_mul μ hC_conv hC_meas 1 (by omega : 1 ≤ r + 1)

private def openConvexExhaustion (C : Set E) (m : ℕ) : Set E :=
  {x : E | ∃ δ : ℝ, ((m : ℝ) + 1)⁻¹ < δ ∧ Metric.ball x δ ⊆ C} ∩
    Metric.ball (0 : E) ((m : ℝ) + 1)

omit [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
private lemma isOpen_openConvexExhaustion (C : Set E) (m : ℕ) :
    IsOpen (openConvexExhaustion C m) := by
  refine IsOpen.inter (Metric.isOpen_iff.mpr fun x ⟨δ, hδ, hsub⟩ ↦ ?_) Metric.isOpen_ball
  let η : ℝ := (δ - ((m : ℝ) + 1)⁻¹) / 2
  have hη : 0 < η := half_pos (sub_pos.mpr hδ)
  refine ⟨η, hη, fun x' hx' ↦ ⟨((m : ℝ) + 1)⁻¹ + η, by linarith, fun y hy ↦ hsub ?_⟩⟩
  rw [Metric.mem_ball] at hx' hy ⊢
  have htri : dist y x < ((m : ℝ) + 1)⁻¹ + η + η :=
    lt_of_le_of_lt (dist_triangle y x' x) (add_lt_add hy hx')
  dsimp [η] at htri
  linarith

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
private lemma convex_openConvexExhaustion {C : Set E} (hC : Convex ℝ C) (m : ℕ) :
    Convex ℝ (openConvexExhaustion C m) := by
  refine Convex.inter (fun x₁ ⟨δ₁, hδ₁, hsub₁⟩ x₂ ⟨δ₂, hδ₂, hsub₂⟩ a b ha hb hab ↦ ?_)
    (convex_ball 0 _)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  let u : E := y - (a • x₁ + b • x₂)
  have hu₁ : x₁ + u ∈ Metric.ball x₁ δ₁ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact lt_of_lt_of_le hy (min_le_left _ _)
  have hu₂ : x₂ + u ∈ Metric.ball x₂ δ₂ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact lt_of_lt_of_le hy (min_le_right _ _)
  have hy_eq : y = a • (x₁ + u) + b • (x₂ + u) := by
    calc y = (a + b) • (y - (a • x₁ + b • x₂)) + (a • x₁ + b • x₂) := by
          rw [hab, one_smul, sub_add_cancel]
      _ = a • (x₁ + u) + b • (x₂ + u) := by
          dsimp [u]; simp only [add_smul, smul_add]; abel
  rw [hy_eq]
  exact hC (hsub₁ hu₁) (hsub₂ hu₂) ha hb hab

omit [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
private lemma monotone_openConvexExhaustion (C : Set E) :
    Monotone (openConvexExhaustion C) := by
  intro m n hmn x ⟨⟨δ, hδ, hsub⟩, hball⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
  refine ⟨⟨δ, lt_of_le_of_lt (inv_anti₀ hm_pos hle) hδ, hsub⟩, ?_⟩
  rw [Metric.mem_ball] at hball ⊢
  exact lt_of_lt_of_le hball hle

omit [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
private lemma iUnion_openConvexExhaustion {C : Set E} (hC : IsOpen C) :
    (⋃ m : ℕ, openConvexExhaustion C m) = C := by
  ext x
  simp only [mem_iUnion]
  refine ⟨fun ⟨m, ⟨δ, hδ, hsub⟩, _⟩ ↦ hsub (Metric.mem_ball_self (lt_trans (by positivity) hδ)),
    fun hx ↦ ?_⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hC x hx
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt r⁻¹
  obtain ⟨m₂, hm₂⟩ := exists_nat_gt ‖x‖
  let m : ℕ := max m₁ m₂
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hr_lt : ((m : ℝ) + 1)⁻¹ < r := by
    rw [inv_lt_comm₀ hm_pos hr]
    exact lt_of_lt_of_le hm₁ (by exact_mod_cast le_trans (le_max_left m₁ m₂) (Nat.le_succ m))
  refine ⟨m, ⟨r, hr_lt, hsub⟩, ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  exact lt_of_lt_of_le hm₂ (by exact_mod_cast le_trans (le_max_right m₁ m₂) (Nat.le_succ m))

private lemma tendsto_natCast_inv_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- **Fekete existence and supremum identity on open convex sets** (Dembo–Zeitouni
Lemma 1.1.14 & Lemma 6.1.12): for any probability measure `μ` on a separable Borel normed space
`E` and any open convex set `C ⊆ E`, the normalized logarithmic sample probabilities
`n⁻¹ * log (banachSampleLaw μ n C)` converge in `EReal` as `n → ∞` to their supremum over
`n > 0`. -/
theorem tendsto_inv_mul_log_banachSampleLaw_isOpen_convex
    (μ : Measure E) [IsProbabilityMeasure μ] {C : Set E} (hC_open : IsOpen C)
    (hC_conv : Convex ℝ C) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ n C)) atTop
      (𝓝 (⨆ (n : ℕ) (_ : 0 < n),
        ((n : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ n C))) := by
  let a : ℕ → EReal := fun n ↦ ((n : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ n C)
  let L : EReal := ⨆ (n : ℕ) (_ : 0 < n), a n
  have hlimsup : limsup a atTop ≤ L := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact le_iSup₂ (f := fun k (_ : 0 < k) ↦ a k) n hn
  have hls : liminf a atTop ≤ limsup a atTop := liminf_le_limsup
  suffices hliminf : L ≤ liminf a atTop from
    tendsto_of_liminf_eq_limsup (a := L) (le_antisymm (hls.trans hlimsup) hliminf)
      (le_antisymm hlimsup (hliminf.trans hls))
  refine iSup₂_le fun n₀ hn₀ ↦ ?_
  by_cases h0 : banachSampleLaw μ n₀ C = 0
  · have hbot : a n₀ = ⊥ := by
      dsimp [a]
      rw [h0, ENNReal.log_zero]
      exact EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr (Nat.cast_pos.mpr hn₀)))
    rw [hbot]
    exact bot_le
  refine EReal.ge_of_forall_gt_iff_ge.1 fun γ hγ ↦ ?_
  have hU_tendsto : Tendsto (fun m : ℕ ↦ banachSampleLaw μ n₀ (openConvexExhaustion C m)) atTop
      (𝓝 (banachSampleLaw μ n₀ C)) := by
    conv_rhs =>
      rw [← iUnion_openConvexExhaustion hC_open, (monotone_openConvexExhaustion C).measure_iUnion]
    exact tendsto_atTop_iSup fun m k hmk ↦
      measure_mono (μ := banachSampleLaw μ n₀) (monotone_openConvexExhaustion C hmk)
  have ha_tendsto : Tendsto (fun m : ℕ ↦
      ((n₀ : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ n₀ (openConvexExhaustion C m))) atTop
      (𝓝 (a n₀)) :=
    EReal.Tendsto.const_mul (ENNReal.continuous_log.continuousAt.tendsto.comp hU_tendsto)
      (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
  obtain ⟨m, hm⟩ := eventually_atTop.mp ((tendsto_order.mp ha_tendsto).1 γ hγ)
  have hm_gt := hm m le_rfl
  set U : Set E := openConvexExhaustion C m
  have hU_open : IsOpen U := isOpen_openConvexExhaustion C m
  have hU_conv : Convex ℝ U := convex_openConvexExhaustion hC_conv m
  have hU_pos : 0 < banachSampleLaw μ n₀ U := by
    by_contra hle0
    have hU0 : banachSampleLaw μ n₀ U = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle0)
    rw [hU0, ENNReal.log_zero, ← EReal.coe_inv,
      EReal.mul_bot_of_pos (EReal.coe_pos.mpr (inv_pos.mpr (Nat.cast_pos.mpr hn₀)))] at hm_gt
    exact not_lt_of_ge bot_le hm_gt
  let R : ℝ := (m : ℝ) + 1
  have hR_pos : 0 < R := by positivity
  let ε₀ : ℝ := R⁻¹
  have hε₀_pos : 0 < ε₀ := inv_pos.mpr hR_pos
  obtain ⟨k₀, hk₀⟩ : ∃ k : ℕ, 0 < μ (Metric.closedBall (0 : E) (k : ℝ)) :=
    lt_iSup_iff.mp (by
      have hu : (⋃ k : ℕ, Metric.closedBall (0 : E) (k : ℝ)) = univ := by
        ext y; simp only [mem_iUnion, Metric.mem_closedBall, dist_zero_right, mem_univ, iff_true]
        exact exists_nat_ge ‖y‖
      have hmono : Monotone fun k : ℕ ↦ Metric.closedBall (0 : E) (k : ℝ) :=
        fun _ _ h ↦ Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h)
      rw [← hmono.measure_iUnion, hu, measure_univ]; exact zero_lt_one)
  let M : ℝ := max R (k₀ : ℝ)
  have hRM : R ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le hR_pos hRM
  let B : Set E := Metric.closedBall (0 : E) M
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB_conv : Convex ℝ B := convex_closedBall 0 M
  have h0B : (0 : E) ∈ B := Metric.mem_closedBall_self hM_pos.le
  have hμB_pos : 0 < μ B :=
    lt_of_lt_of_le hk₀ (measure_mono (Metric.closedBall_subset_closedBall (le_max_right _ _)))
  have h1B_eq : banachSampleLaw μ 1 B = μ B := by
    rw [banachSampleLaw_def, Measure.map_apply (measurable_banachSampleMean 1) hB_meas]
    have hpre : banachSampleMean 1 ⁻¹' B = Set.univ.pi (fun _ : Fin 1 ↦ B) := by
      ext x; simp
    rw [hpre, Measure.pi_pi]
    simp
  let c₀ : ℝ≥0∞ := (μ B) ^ n₀
  have hc₀_pos : 0 < c₀ := ENNReal.pow_pos hμB_pos _
  have hc₀_le : ∀ r : ℕ, r < n₀ → c₀ ≤ banachSampleLaw μ r B := fun r hr ↦ by
    calc c₀ = (μ B) ^ n₀ := rfl
      _ ≤ (μ B) ^ r := pow_le_pow_of_le_one bot_le prob_le_one hr.le
      _ = (banachSampleLaw μ 1 B) ^ r := by rw [h1B_eq]
      _ ≤ banachSampleLaw μ r B := pow_one_le_banachSampleLaw μ hB_conv hB_meas h0B r
  let N₀ : ℕ := ⌈2 * M * (n₀ : ℝ) / ε₀⌉₊ + n₀ + 1
  have hblock : ∀ n : ℕ, N₀ ≤ n →
      c₀ * (banachSampleLaw μ n₀ U) ^ (n / n₀) ≤ banachSampleLaw μ n C := by
    intro n hn
    set q : ℕ := n / n₀
    set r : ℕ := n % n₀
    have hqr : q * n₀ + r = n := Nat.div_add_mod' n n₀
    have hq_pos : 1 ≤ q := Nat.div_pos (by omega) hn₀
    have hr_lt : r < n₀ := Nat.mod_lt n hn₀
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega : 0 < n)
    have hmul_bound :
        banachSampleLaw μ (q * n₀) U * banachSampleLaw μ r B ≤ banachSampleLaw μ n C := by
      rw [← hqr]
      refine banachSampleLaw_add_ge_mul_of_subset μ
        (Nat.add_pos_left (Nat.mul_pos (by omega) hn₀) r)
        hU_open.measurableSet hB_meas hC_open.measurableSet fun y hy z hz ↦ ?_
      rcases hy with ⟨⟨δ, hδ, hsub⟩, hyR⟩
      rw [Metric.mem_ball, dist_zero_right] at hyR
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      refine hsub ?_
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff :
          ((q * n₀ : ℕ) / ((q * n₀ : ℕ) + (r : ℝ))) • y +
              ((r : ℝ) / ((q * n₀ : ℕ) + (r : ℝ))) • z - y =
            ((r : ℝ) / (n : ℝ)) • (z - y) := by
        have hsum_eq : ((q * n₀ : ℕ) : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hqr
        rw [hsum_eq]
        have h1 : ((q * n₀ : ℕ) : ℝ) / (n : ℝ) = 1 - (r : ℝ) / (n : ℝ) := by
          rw [eq_sub_iff_add_eq, ← add_div, hsum_eq, div_self hn_pos.ne']
        rw [h1, sub_smul, one_smul, smul_sub]
        abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg r) hn_pos.le)]
      have hzy : ‖z - y‖ ≤ 2 * M := by
        linarith [norm_sub_le z y, show ‖y‖ ≤ M from le_trans hyR.le hRM]
      have hrn : (r : ℝ) / (n : ℝ) ≤ (n₀ : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hr_lt.le) hn_pos.le
      have hN₀_lt : 2 * M * (n₀ : ℝ) / ε₀ < (n : ℝ) := by
        have h1 : 2 * M * (n₀ : ℝ) / ε₀ ≤ (⌈2 * M * (n₀ : ℝ) / ε₀⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈2 * M * (n₀ : ℝ) / ε₀⌉₊ : ℝ) < (n : ℝ) := by
          exact_mod_cast show ⌈2 * M * (n₀ : ℝ) / ε₀⌉₊ < n by omega
        exact lt_of_le_of_lt h1 h2
      have hquot : 2 * M * (n₀ : ℝ) / (n : ℝ) < ε₀ := by
        rw [div_lt_iff₀ hn_pos]
        have := (div_lt_iff₀ hε₀_pos).mp hN₀_lt
        linarith
      have hbound1 : ((r : ℝ) / (n : ℝ)) * ‖z - y‖ ≤ 2 * M * (n₀ : ℝ) / (n : ℝ) := by
        calc ((r : ℝ) / (n : ℝ)) * ‖z - y‖
          _ ≤ ((n₀ : ℝ) / (n : ℝ)) * (2 * M) :=
              mul_le_mul hrn hzy (norm_nonneg _) (by positivity)
          _ = 2 * M * (n₀ : ℝ) / (n : ℝ) := by ring
      exact lt_of_le_of_lt hbound1 (lt_trans hquot hδ)
    calc c₀ * (banachSampleLaw μ n₀ U) ^ q
      _ ≤ banachSampleLaw μ r B * banachSampleLaw μ (q * n₀) U :=
          mul_le_mul' (hc₀_le r hr_lt)
            (pow_le_banachSampleLaw_mul μ hU_conv hU_open.measurableSet n₀ hq_pos)
      _ = banachSampleLaw μ (q * n₀) U * banachSampleLaw μ r B := mul_comm _ _
      _ ≤ banachSampleLaw μ n C := hmul_bound
  let pU : ℝ := (banachSampleLaw μ n₀ U).toReal
  let pc : ℝ := c₀.toReal
  have hpU_pos : 0 < pU := ENNReal.toReal_pos hU_pos.ne' (measure_ne_top _ _)
  have hpc_pos : 0 < pc := ENNReal.toReal_pos hc₀_pos.ne' (ENNReal.pow_ne_top (measure_ne_top _ _))
  let rU : ℝ := (n₀ : ℝ)⁻¹ * Real.log pU
  have hrU_gt : γ < rU := by
    have hlogU : ENNReal.log (banachSampleLaw μ n₀ U) = (Real.log pU : EReal) :=
      ENNReal.log_pos_real hU_pos.ne' (measure_ne_top _ _)
    rw [hlogU, ← EReal.coe_inv, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hm_gt
    exact hm_gt
  let lb : ℕ → ℝ := fun n ↦
    (n : ℝ)⁻¹ * Real.log pc + (((n / n₀) * n₀ : ℕ) : ℝ) / (n : ℝ) * rU
  have hlb_tendsto : Tendsto lb atTop (𝓝 rU) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log pc) atTop (𝓝 0) := by
      simpa using tendsto_natCast_inv_atTop.mul_const (Real.log pc)
    have h2 : Tendsto (fun n : ℕ ↦ (((n / n₀) * n₀ : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun n : ℕ ↦ 1 - (n₀ : ℝ) / (n : ℝ)) (h := fun _ ↦ (1 : ℝ)) ?_ tendsto_const_nhds
        ?_ ?_
      · have h0 : Tendsto (fun n : ℕ ↦ (n₀ : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.mul tendsto_natCast_inv_atTop
        simpa [div_eq_mul_inv] using tendsto_const_nhds.sub h0
      · filter_upwards [eventually_gt_atTop 0] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hmod : n % n₀ < n₀ := Nat.mod_lt n hn₀
        have hdiv : (n / n₀) * n₀ + n % n₀ = n := Nat.div_add_mod' n n₀
        have hcast : (((n / n₀) * n₀ : ℕ) : ℝ) + ((n % n₀ : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast hdiv
        have hsum_ge : 1 ≤ (((n / n₀) * n₀ : ℕ) : ℝ) / (n : ℝ) + (n₀ : ℝ) / (n : ℝ) := by
          rw [← add_div, one_le_div hn_pos]
          have : ((n % n₀ : ℕ) : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hmod.le
          linarith
        linarith
      · filter_upwards [eventually_gt_atTop 0] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        rw [div_le_one hn_pos]
        exact_mod_cast Nat.div_mul_le_self n n₀
    simpa [lb] using h1.add (h2.mul_const rU)
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop N₀, eventually_gt_atTop 0,
    (tendsto_order.mp hlb_tendsto).1 γ hrU_gt] with n hnN hn0 hlb_gt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀
  have hprod_eq : c₀ * (banachSampleLaw μ n₀ U) ^ (n / n₀) =
      ENNReal.ofReal (pc * pU ^ (n / n₀)) := by
    rw [ENNReal.ofReal_mul hpc_pos.le, ENNReal.ofReal_pow hpU_pos.le,
      ENNReal.ofReal_toReal (ENNReal.pow_ne_top (measure_ne_top _ _)),
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hlog_eq : ENNReal.log (c₀ * (banachSampleLaw μ n₀ U) ^ (n / n₀)) =
      ((Real.log pc + ((n / n₀ : ℕ) : ℝ) * Real.log pU : ℝ) : EReal) := by
    rw [hprod_eq, ENNReal.log_ofReal_of_pos (mul_pos hpc_pos (pow_pos hpU_pos _)),
      Real.log_mul hpc_pos.ne' (pow_pos hpU_pos _).ne', Real.log_pow]
  have hlb_le_an : (lb n : EReal) ≤ a n := by
    have hmono := mul_le_mul_of_nonneg_left (ENNReal.log_monotone (hblock n hnN))
      (EReal.coe_nonneg.mpr (inv_nonneg.mpr hn_pos.le))
    rw [hlog_eq, ← EReal.coe_mul] at hmono
    refine le_trans (le_of_eq ?_) hmono
    rw [EReal.coe_eq_coe_iff]
    dsimp [lb, rU]
    push_cast
    field_simp [hn_pos.ne', hn₀_pos.ne']
  exact (EReal.coe_le_coe_iff.mpr hlb_gt.le).trans hlb_le_an

end SupermultAndFekete

/-! ### Bahadur–Zabell rate, weak LDP, and Fenchel–Moreau identification -/

section WeakLDP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Open-convex Bahadur–Zabell rate functional
`J_μ^open(x) = sup { -sup_{n > 0} n⁻¹ log μ_n(U) | U open convex, x ∈ U }` in `ℝ≥0∞`. -/
def bahadurZabellRate [MeasurableSpace E] (μ : Measure E) (x : E) : ℝ≥0∞ :=
  sSup ((fun U : Set E ↦
    (-(⨆ (n : ℕ) (_ : 0 < n),
      ((n : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ n U))).toENNReal) ''
    {U : Set E | IsOpen U ∧ Convex ℝ U ∧ x ∈ U})

/-- Definitional expansion of `bahadurZabellRate`. -/
theorem bahadurZabellRate_def [MeasurableSpace E] (μ : Measure E) (x : E) :
    bahadurZabellRate μ x =
      sSup ((fun U : Set E ↦
        (-(⨆ (n : ℕ) (_ : 0 < n),
          ((n : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ n U))).toENNReal) ''
        {U : Set E | IsOpen U ∧ Convex ℝ U ∧ x ∈ U}) := rfl

private noncomputable def openConvexLogLimit [MeasurableSpace E] (μ : Measure E) (U : Set E) :
    EReal :=
  ⨆ (n : ℕ) (_ : 0 < n), ((n : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ n U)

private lemma openConvexLogLimit_nonpos [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (μ : Measure E) [IsProbabilityMeasure μ] (U : Set E) :
    openConvexLogLimit μ U ≤ 0 := by
  refine iSup₂_le fun n _ ↦ ?_
  exact mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.mpr (by positivity))
    (ENNReal.log_le_zero_iff.mpr prob_le_one)

private lemma coe_neg_openConvexLogLimit_toENNReal [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (μ : Measure E) [IsProbabilityMeasure μ] (U : Set E) :
    (((-openConvexLogLimit μ U).toENNReal : ℝ≥0∞) : EReal) = -openConvexLogLimit μ U :=
  EReal.coe_toENNReal (EReal.neg_nonneg.mpr (openConvexLogLimit_nonpos μ U))

private lemma neg_bahadurZabellRate_le_openConvexLogLimit [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] (μ : Measure E) [IsProbabilityMeasure μ]
    {x : E} {U : Set E} (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hxU : x ∈ U) :
    -(bahadurZabellRate μ x : EReal) ≤ openConvexLogLimit μ U := by
  have hle : (-openConvexLogLimit μ U).toENNReal ≤ bahadurZabellRate μ x :=
    le_sSup ⟨U, ⟨hU_open, hU_conv, hxU⟩, rfl⟩
  have hcoe := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle
  rw [coe_neg_openConvexLogLimit_toENNReal] at hcoe
  exact EReal.neg_le_of_neg_le hcoe

/-- Lower semicontinuity of `bahadurZabellRate μ`. -/
theorem lowerSemicontinuous_bahadurZabellRate [MeasurableSpace E] (μ : Measure E) :
    LowerSemicontinuous (bahadurZabellRate μ) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro α
  have heq : (bahadurZabellRate μ ⁻¹' Ioi α) =
      ⋃ (U : Set E) (_ : IsOpen U ∧ Convex ℝ U ∧ α < (-openConvexLogLimit μ U).toENNReal), U := by
    ext x
    simp only [mem_preimage, mem_Ioi, bahadurZabellRate_def, lt_sSup_iff, mem_image,
      mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨_, ⟨U, ⟨hU_open, hU_conv, hxU⟩, rfl⟩, hα⟩
      exact ⟨U, ⟨hU_open, hU_conv, hα⟩, hxU⟩
    · rintro ⟨U, ⟨hU_open, hU_conv, hα⟩, hxU⟩
      exact ⟨(-openConvexLogLimit μ U).toENNReal, ⟨U, ⟨hU_open, hU_conv, hxU⟩, rfl⟩, hα⟩
  rw [heq]
  exact isOpen_iUnion fun U ↦ isOpen_iUnion fun hU ↦ hU.1

/-- **Unconditional weak LDP for empirical sample laws with the Bahadur–Zabell rate**
(Dembo–Zeitouni Lemma 6.1.7): on any separable Borel normed space `E`, every probability measure
`μ` satisfies `HasWeakLDP atTop (fun n ↦ (n : ℝ≥0)⁻¹) (banachSampleLaw μ) (bahadurZabellRate μ)`. -/
theorem hasWeakLDP_bahadurZabellRate [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ] :
    HasWeakLDP atTop (fun n : ℕ ↦ ((n : ℝ≥0))⁻¹) (banachSampleLaw μ)
      (bahadurZabellRate μ) where
  lowerSemicontinuous := lowerSemicontinuous_bahadurZabellRate μ
  lower_bound G hG := by
    rw [EReal.neg_le, sInf_image, EReal.coe_ennreal_iInf]
    simp_rw [EReal.coe_ennreal_iInf, le_iInf_iff, EReal.neg_le]
    intro x hxG
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hG x hxG
    let U : Set E := Metric.ball x r
    have hU_open : IsOpen U := Metric.isOpen_ball
    have hU_conv : Convex ℝ U := convex_ball x r
    have hxU : x ∈ U := Metric.mem_ball_self hr
    have htend := tendsto_inv_mul_log_banachSampleLaw_isOpen_convex μ hU_open hU_conv
    have hliminf_U : liminf (fun n : ℕ ↦
        ((n : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ n U)) atTop =
        openConvexLogLimit μ U := htend.liminf_eq
    have hmono : liminf (fun n : ℕ ↦
        ((n : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ n U)) atTop ≤
        liminf (fun n : ℕ ↦
          ((((n : ℝ≥0))⁻¹ : ℝ) : EReal) * ENNReal.log (banachSampleLaw μ n G)) atTop := by
      have hcoe (n : ℕ) : ((((n : ℝ≥0))⁻¹ : ℝ) : EReal) = ((n : ℝ)⁻¹ : EReal) := by
        push_cast; rfl
      simp_rw [hcoe]
      refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
      exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hsub))
        (EReal.coe_nonneg.mpr (by positivity))
    exact (neg_bahadurZabellRate_le_openConvexLogLimit μ hU_open hU_conv hxU).trans
      (hliminf_U ▸ hmono)
  upper_bound K hK := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · have hev : (fun n : ℕ ↦
          ((((n : ℝ≥0))⁻¹ : ℝ) : EReal) * ENNReal.log (banachSampleLaw μ n ∅)) =ᶠ[atTop]
            fun _ ↦ (⊥ : EReal) := by
        filter_upwards [eventually_gt_atTop 0] with n hn
        simp only [measure_empty, ENNReal.log_zero]
        exact EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity))
      exact (limsup_congr hev).trans_le (by simp)
    refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
    rcases le_or_gt 0 z with hz0 | hzn
    · refine (limsup_le_of_le (by isBoundedDefault) ?_).trans (EReal.coe_nonneg.mpr hz0)
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.mpr (by positivity))
        (ENNReal.log_le_zero_iff.mpr prob_le_one)
    · have hrz : ENNReal.ofReal (-z) < sInf (bahadurZabellRate μ '' K) := by
        rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
          max_eq_left (neg_nonneg.mpr hzn.le), EReal.coe_neg]
        simpa using EReal.neg_lt_neg_iff.mpr hz
      have hex : ∀ x : K, ∃ U : Set E, IsOpen U ∧ Convex ℝ U ∧ (x : E) ∈ U ∧
          openConvexLogLimit μ U < (z : EReal) := fun x ↦ by
        have hx_gt : ENNReal.ofReal (-z) < bahadurZabellRate μ x :=
          lt_of_lt_of_le hrz (sInf_le (mem_image_of_mem _ x.2))
        obtain ⟨_, ⟨U, ⟨hU_open, hU_conv, hxU⟩, rfl⟩, hU_lt⟩ := lt_sSup_iff.mp hx_gt
        refine ⟨U, hU_open, hU_conv, hxU, ?_⟩
        change ENNReal.ofReal (-z) < (-openConvexLogLimit μ U).toENNReal at hU_lt
        rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, coe_neg_openConvexLogLimit_toENNReal,
          EReal.coe_ennreal_ofReal, max_eq_left (neg_nonneg.mpr hzn.le), EReal.coe_neg] at hU_lt
        simpa using EReal.neg_lt_neg_iff.mpr hU_lt
      choose U hU_open hU_conv hxU hU_lim using hex
      have : CompactSpace K := isCompact_iff_compactSpace.mp hK
      obtain ⟨s, _, hcover⟩ := isCompact_univ.elim_nhds_subcover
        (fun x : K ↦ Subtype.val ⁻¹' U x)
        (fun x _ ↦ ((hU_open x).preimage continuous_subtype_val).mem_nhds (hxU x))
      have hs_ne : s.Nonempty := by
        obtain ⟨x, hxs, _⟩ := mem_iUnion₂.mp (hcover (mem_univ (⟨hKne.some, hKne.some_mem⟩ : K)))
        exact ⟨x, hxs⟩
      have hK_sub : K ⊆ ⋃ x ∈ s, U x := fun y hy ↦ by
        obtain ⟨x, hxs, hmem⟩ := mem_iUnion₂.mp (hcover (mem_univ (⟨y, hy⟩ : K)))
        exact mem_biUnion hxs hmem
      have hε_tendsto : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0))⁻¹) atTop (𝓝 0) := by
        rw [← NNReal.tendsto_coe]
        exact tendsto_natCast_inv_atTop
      have hmono : limsup (fun n : ℕ ↦
          ((((n : ℝ≥0))⁻¹ : ℝ) : EReal) * ENNReal.log (banachSampleLaw μ n K)) atTop ≤
          limsup (fun n : ℕ ↦
            ((((n : ℝ≥0))⁻¹ : ℝ) : EReal) *
              ENNReal.log (banachSampleLaw μ n (⋃ x ∈ s, U x))) atTop :=
        limsup_le_limsup (Eventually.of_forall fun n ↦
          mul_le_mul_of_nonneg_left (ENNReal.log_monotone (measure_mono hK_sub))
            (EReal.coe_nonneg.mpr (by positivity)))
      refine hmono.trans ((limsup_mul_log_measure_biUnion_finset_of_nonempty hε_tendsto
        (banachSampleLaw μ) hs_ne U).trans_le (Finset.sup_le fun x _ ↦ ?_))
      have htend := tendsto_inv_mul_log_banachSampleLaw_isOpen_convex μ (hU_open x) (hU_conv x)
      have hlimsup_eq : limsup (fun n : ℕ ↦
          ((((n : ℝ≥0))⁻¹ : ℝ) : EReal) * ENNReal.log (banachSampleLaw μ n (U x))) atTop =
          openConvexLogLimit μ (U x) := by
        have hcoe : (fun n : ℕ ↦
            ((((n : ℝ≥0))⁻¹ : ℝ) : EReal) * ENNReal.log (banachSampleLaw μ n (U x))) =
            fun n : ℕ ↦ ((n : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ n (U x)) := by
          ext n; push_cast; rfl
        rw [hcoe]
        exact htend.limsup_eq
      exact hlimsup_eq.le.trans (hU_lim x).le

private lemma tendsto_nat_mul_const_atTop {m : ℕ} (hm : 0 < m) :
    Tendsto (fun k : ℕ ↦ k * m) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ le_trans hk (Nat.le_mul_of_pos_right k hm)⟩

private lemma ereal_coe_mul_ne_top {c : ℝ} {z : EReal} (hc : 0 ≤ c) (hz : z ≠ ⊤) :
    (c : EReal) * z ≠ ⊤ := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · rw [ne_eq, EReal.mul_eq_top]
    simp [hc_pos, hc_pos.not_gt, hz]

private lemma bahadurZabellRate_rat_combo_le [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ] {p r : ℕ} (hp : 0 < p)
    (hr : 0 < r) (x y : E) :
    let q : ℝ := (p : ℝ) / ((p + r : ℕ) : ℝ)
    bahadurZabellRate μ (q • x + (1 - q) • y) ≤
      ENNReal.ofReal q * bahadurZabellRate μ x +
        ENNReal.ofReal (1 - q) * bahadurZabellRate μ y := by
  intro q
  have hpr_pos : (0 : ℝ) < ((p + r : ℕ) : ℝ) := by positivity
  have hq_pos : 0 < q := div_pos (Nat.cast_pos.mpr hp) hpr_pos
  have h1q_eq : 1 - q = (r : ℝ) / ((p + r : ℕ) : ℝ) := by
    dsimp [q]; push_cast; field_simp [hpr_pos.ne']; ring
  have h1q_pos : 0 < 1 - q := h1q_eq ▸ div_pos (Nat.cast_pos.mpr hr) hpr_pos
  by_cases hx_top : bahadurZabellRate μ x = ∞
  · simp [hx_top, hq_pos]
  by_cases hy_top : bahadurZabellRate μ y = ∞
  · rw [hy_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr h1q_pos).ne', add_top]
    exact le_top
  rw [bahadurZabellRate_def]
  refine sSup_le ?_
  rintro _ ⟨W, ⟨hW_open, hW_conv, hzW⟩, rfl⟩
  obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp hW_open _ hzW
  let U : Set E := Metric.ball x δ
  let V : Set E := Metric.ball y δ
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hV_open : IsOpen V := Metric.isOpen_ball
  have hU_conv : Convex ℝ U := convex_ball x δ
  have hV_conv : Convex ℝ V := convex_ball y δ
  have hstep : ∀ k : ℕ, 0 < k →
      ((k * (p + r) : ℕ) : ℝ)⁻¹ * ENNReal.log (banachSampleLaw μ (k * p) U) +
        ((k * (p + r) : ℕ) : ℝ)⁻¹ * ENNReal.log (banachSampleLaw μ (k * r) V) ≤
      ((k * (p + r) : ℕ) : ℝ)⁻¹ * ENNReal.log (banachSampleLaw μ (k * (p + r)) W) := by
    intro k hk
    have hkpr_eq : k * p + k * r = k * (p + r) := (Nat.mul_add k p r).symm
    have hsub_UV : ∀ u ∈ U, ∀ v ∈ V,
        (((k * p : ℕ) : ℝ) / (((k * p : ℕ) : ℝ) + ((k * r : ℕ) : ℝ))) • u +
          (((k * r : ℕ) : ℝ) / (((k * p : ℕ) : ℝ) + ((k * r : ℕ) : ℝ))) • v ∈ W := by
      intro u hu v hv
      rw [Metric.mem_ball, dist_eq_norm] at hu hv
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have hcoeff1 : ((k * p : ℕ) : ℝ) / (((k * p : ℕ) : ℝ) + ((k * r : ℕ) : ℝ)) = q := by
        dsimp [q]; push_cast; field_simp [hk_ne, hpr_pos.ne']
      have hcoeff2 : ((k * r : ℕ) : ℝ) / (((k * p : ℕ) : ℝ) + ((k * r : ℕ) : ℝ)) = 1 - q := by
        rw [h1q_eq]; push_cast; field_simp [hk_ne, hpr_pos.ne']
      rw [hcoeff1, hcoeff2]
      refine hball_sub ?_
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : (q • u + (1 - q) • v) - (q • x + (1 - q) • y) =
          q • (u - x) + (1 - q) • (v - y) := by
        rw [smul_sub, smul_sub]; abel
      rw [hdiff]
      calc ‖q • (u - x) + (1 - q) • (v - y)‖
        _ ≤ ‖q • (u - x)‖ + ‖(1 - q) • (v - y)‖ := norm_add_le _ _
        _ = q * ‖u - x‖ + (1 - q) * ‖v - y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hq_pos.le,
              Real.norm_of_nonneg h1q_pos.le]
        _ < q * δ + (1 - q) * δ :=
            add_lt_add (mul_lt_mul_of_pos_left hu hq_pos) (mul_lt_mul_of_pos_left hv h1q_pos)
        _ = δ := by ring
    have hmeas_ineq := banachSampleLaw_add_ge_mul_of_subset μ (by positivity)
      hU_open.measurableSet hV_open.measurableSet hW_open.measurableSet hsub_UV
    rw [hkpr_eq] at hmeas_ineq
    have hlog_ineq := ENNReal.log_monotone hmeas_ineq
    rw [ENNReal.log_mul_add] at hlog_ineq
    have hcoeff_nn : (0 : EReal) ≤ (((k * (p + r) : ℕ) : ℝ)⁻¹ : EReal) :=
      EReal.coe_nonneg.mpr (by positivity)
    calc (((k * (p + r) : ℕ) : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ (k * p) U) +
          (((k * (p + r) : ℕ) : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ (k * r) V)
      _ = (((k * (p + r) : ℕ) : ℝ)⁻¹ : EReal) *
            (ENNReal.log (banachSampleLaw μ (k * p) U) +
              ENNReal.log (banachSampleLaw μ (k * r) V)) :=
          (EReal.left_distrib_of_nonneg_of_ne_top hcoeff_nn (EReal.coe_ne_top _) _ _).symm
      _ ≤ (((k * (p + r) : ℕ) : ℝ)⁻¹ : EReal) *
            ENNReal.log (banachSampleLaw μ (k * (p + r)) W) :=
          mul_le_mul_of_nonneg_left hlog_ineq hcoeff_nn
  have hlim_U : Tendsto (fun k : ℕ ↦
      (((k * (p + r) : ℕ) : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ (k * p) U)) atTop
      (𝓝 ((q : EReal) * openConvexLogLimit μ U)) := by
    have ht1 : Tendsto (fun k : ℕ ↦
        (((k * p : ℕ) : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ (k * p) U)) atTop
        (𝓝 (openConvexLogLimit μ U)) :=
      (tendsto_inv_mul_log_banachSampleLaw_isOpen_convex μ hU_open hU_conv).comp
        (tendsto_nat_mul_const_atTop hp)
    have heq : ∀ᶠ k : ℕ in atTop,
        (((k * (p + r) : ℕ) : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ (k * p) U) =
          (q : EReal) *
            ((((k * p : ℕ) : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ (k * p) U)) := by
      filter_upwards [eventually_gt_atTop 0] with k hk
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      have hreal : (((k * (p + r) : ℕ) : ℝ)⁻¹) = q * (((k * p : ℕ) : ℝ)⁻¹) := by
        dsimp [q]; push_cast; field_simp [hk_ne, hp_ne, hpr_pos.ne']
      rw [← EReal.coe_inv, hreal, EReal.coe_mul, EReal.coe_inv, mul_assoc]
    rw [tendsto_congr' heq]
    exact EReal.Tendsto.const_mul ht1 (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
  have hlim_V : Tendsto (fun k : ℕ ↦
      (((k * (p + r) : ℕ) : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ (k * r) V)) atTop
      (𝓝 (((1 - q : ℝ) : EReal) * openConvexLogLimit μ V)) := by
    have ht1 : Tendsto (fun k : ℕ ↦
        (((k * r : ℕ) : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ (k * r) V)) atTop
        (𝓝 (openConvexLogLimit μ V)) :=
      (tendsto_inv_mul_log_banachSampleLaw_isOpen_convex μ hV_open hV_conv).comp
        (tendsto_nat_mul_const_atTop hr)
    have heq : ∀ᶠ k : ℕ in atTop,
        (((k * (p + r) : ℕ) : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ (k * r) V) =
          ((1 - q : ℝ) : EReal) *
            ((((k * r : ℕ) : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ (k * r) V)) := by
      filter_upwards [eventually_gt_atTop 0] with k hk
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
      have hreal : (((k * (p + r) : ℕ) : ℝ)⁻¹) = (1 - q) * (((k * r : ℕ) : ℝ)⁻¹) := by
        rw [h1q_eq]; push_cast; field_simp [hk_ne, hr_ne, hpr_pos.ne']
      rw [← EReal.coe_inv, hreal, EReal.coe_mul, EReal.coe_inv, mul_assoc]
    rw [tendsto_congr' heq]
    exact EReal.Tendsto.const_mul ht1 (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
  have hlim_W : Tendsto (fun k : ℕ ↦
      (((k * (p + r) : ℕ) : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ (k * (p + r)) W)) atTop
      (𝓝 (openConvexLogLimit μ W)) :=
    (tendsto_inv_mul_log_banachSampleLaw_isOpen_convex μ hW_open hW_conv).comp
      (tendsto_nat_mul_const_atTop (by omega : 0 < p + r))
  have hlim_add : Tendsto (fun k : ℕ ↦
      (((k * (p + r) : ℕ) : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ (k * p) U) +
        (((k * (p + r) : ℕ) : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ (k * r) V)) atTop
      (𝓝 ((q : EReal) * openConvexLogLimit μ U +
        ((1 - q : ℝ) : EReal) * openConvexLogLimit μ V)) := by
    have hne1 : (q : EReal) * openConvexLogLimit μ U ≠ ⊤ :=
      ereal_coe_mul_ne_top hq_pos.le
        (ne_top_of_le_ne_top EReal.zero_ne_top (openConvexLogLimit_nonpos μ U))
    have hne2 : ((1 - q : ℝ) : EReal) * openConvexLogLimit μ V ≠ ⊤ :=
      ereal_coe_mul_ne_top h1q_pos.le
        (ne_top_of_le_ne_top EReal.zero_ne_top (openConvexLogLimit_nonpos μ V))
    exact (EReal.continuousAt_add
      (p := ((q : EReal) * openConvexLogLimit μ U,
        ((1 - q : ℝ) : EReal) * openConvexLogLimit μ V))
      (Or.inl hne1) (Or.inr hne2)).tendsto.comp
      (hlim_U.prodMk_nhds hlim_V)
  have hlim_ineq :
      (q : EReal) * openConvexLogLimit μ U + ((1 - q : ℝ) : EReal) * openConvexLogLimit μ V ≤
        openConvexLogLimit μ W :=
    le_of_tendsto_of_tendsto hlim_add hlim_W
      ((eventually_gt_atTop 0).mono fun k hk ↦ hstep k hk)
  have hU_ge := neg_bahadurZabellRate_le_openConvexLogLimit μ hU_open hU_conv
    (Metric.mem_ball_self hδ)
  have hV_ge := neg_bahadurZabellRate_le_openConvexLogLimit μ hV_open hV_conv
    (Metric.mem_ball_self hδ)
  have hcomb :
      (q : EReal) * -(bahadurZabellRate μ x : EReal) +
        ((1 - q : ℝ) : EReal) * -(bahadurZabellRate μ y : EReal) ≤
      openConvexLogLimit μ W :=
    (add_le_add (mul_le_mul_of_nonneg_left hU_ge (EReal.coe_nonneg.mpr hq_pos.le))
      (mul_le_mul_of_nonneg_left hV_ge (EReal.coe_nonneg.mpr h1q_pos.le))).trans hlim_ineq
  rw [← EReal.neg_coe_ennreal_ofReal_mul_add_ofReal_mul hq_pos.le h1q_pos.le] at hcomb
  have hneg := EReal.neg_le_of_neg_le hcomb
  rw [← coe_neg_openConvexLogLimit_toENNReal, EReal.coe_ennreal_le_coe_ennreal_iff] at hneg
  exact hneg

/-- Convexity of the real epigraph of `bahadurZabellRate μ`. -/
theorem convex_real_epigraph_bahadurZabellRate [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ] :
    Convex ℝ {p : E × ℝ | (bahadurZabellRate μ p.1 : EReal) ≤ (p.2 : EReal)} := by
  have hcombo : ∀ {x y : E} {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 →
      bahadurZabellRate μ (a • x + b • y) ≤
        ENNReal.ofReal a * bahadurZabellRate μ x + ENNReal.ofReal b * bahadurZabellRate μ y := by
    intro x y a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp
    rcases hb.eq_or_lt with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simp
    have ha_lt1 : a < 1 := by linarith
    let p_seq : ℕ → ℕ := fun k ↦ max 1 ⌊a * ((k + 2 : ℕ) : ℝ)⌋₊
    let r_seq : ℕ → ℕ := fun k ↦ (k + 2) - p_seq k
    let q_seq : ℕ → ℝ := fun k ↦ (p_seq k : ℝ) / ((p_seq k + r_seq k : ℕ) : ℝ)
    have hp_lt : ∀ᶠ k : ℕ in atTop, p_seq k < k + 2 := by
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / (1 - a))
      filter_upwards [eventually_ge_atTop K] with k hk
      have h1a_pos : 0 < 1 - a := sub_pos.mpr ha_lt1
      have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hk_gt : 1 / (1 - a) < ((k + 2 : ℕ) : ℝ) := by
        have h1 : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        have h2 : (k : ℝ) < ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
        exact lt_of_lt_of_le (lt_of_lt_of_le hK h1) h2.le
      have hmul_gt : 1 < (1 - a) * ((k + 2 : ℕ) : ℝ) := by
        have := (div_lt_iff₀ h1a_pos).mp hk_gt
        linarith
      have hfloor_lt : ⌊a * ((k + 2 : ℕ) : ℝ)⌋₊ < k + 2 := by
        rw [Nat.floor_lt (by positivity)]
        linarith [show (1 - a) * ((k + 2 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) - a * ((k + 2 : ℕ) : ℝ)
          by ring]
      exact max_lt (by omega) hfloor_lt
    have hpr_eq : ∀ᶠ k : ℕ in atTop, p_seq k + r_seq k = k + 2 :=
      hp_lt.mono fun k hk ↦ Nat.add_sub_of_le hk.le
    have hq_tendsto : Tendsto q_seq atTop (𝓝 a) := by
      have hp_tendsto : Tendsto (fun k : ℕ ↦ (p_seq k : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 a) := by
        have hinv2 : Tendsto (fun k : ℕ ↦ 1 / ((k + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
          have h := tendsto_natCast_inv_atTop.comp (tendsto_add_atTop_nat 2)
          simpa [Function.comp_def, one_div] using h
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (g := fun k : ℕ ↦ a - 1 / ((k + 2 : ℕ) : ℝ))
          (h := fun k : ℕ ↦ a + 1 / ((k + 2 : ℕ) : ℝ))
          (by simpa using tendsto_const_nhds.sub hinv2)
          (by simpa using tendsto_const_nhds.add hinv2) ?_ ?_
        · filter_upwards [eventually_gt_atTop 0] with k _
          have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
          have hrew : a - 1 / ((k + 2 : ℕ) : ℝ) =
              (a * ((k + 2 : ℕ) : ℝ) - 1) / ((k + 2 : ℕ) : ℝ) := by
            field_simp [hk2_pos.ne']
          rw [hrew]
          refine div_le_div_of_nonneg_right ?_ hk2_pos.le
          have hfl := Nat.sub_one_lt_floor (a * ((k + 2 : ℕ) : ℝ))
          have hle_max : (⌊a * ((k + 2 : ℕ) : ℝ)⌋₊ : ℝ) ≤ (p_seq k : ℝ) :=
            Nat.cast_le.mpr (le_max_right _ _)
          push_cast at hfl hle_max ⊢
          linarith
        · filter_upwards [eventually_gt_atTop 0] with k _
          have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
          have hrew : a + 1 / ((k + 2 : ℕ) : ℝ) =
              (a * ((k + 2 : ℕ) : ℝ) + 1) / ((k + 2 : ℕ) : ℝ) := by
            field_simp [hk2_pos.ne']
          rw [hrew]
          refine div_le_div_of_nonneg_right ?_ hk2_pos.le
          rcases max_cases (1 : ℕ) ⌊a * ((k + 2 : ℕ) : ℝ)⌋₊ with ⟨hmax, _⟩ | ⟨hmax, _⟩
          · dsimp [p_seq]; rw [hmax]; push_cast
            nlinarith [show (0 : ℝ) < a * ((k : ℝ) + 2) by positivity]
          · dsimp [p_seq]; rw [hmax]
            have hfl := Nat.floor_le (show 0 ≤ a * ((k + 2 : ℕ) : ℝ) by positivity)
            push_cast at hfl ⊢
            linarith
      refine hp_tendsto.congr' ?_
      filter_upwards [hpr_eq] with k hk
      dsimp [q_seq]; rw [hk]
    have hz_tendsto : Tendsto (fun k : ℕ ↦ q_seq k • x + (1 - q_seq k) • y) atTop
        (𝓝 (a • x + b • y)) := by
      have hb_eq : 1 - a = b := by linarith
      rw [← hb_eq]
      exact (hq_tendsto.smul_const x).add ((tendsto_const_nhds.sub hq_tendsto).smul_const y)
    have hrhs_tendsto : Tendsto (fun k : ℕ ↦
        ENNReal.ofReal (q_seq k) * bahadurZabellRate μ x +
          ENNReal.ofReal (1 - q_seq k) * bahadurZabellRate μ y) atTop
        (𝓝 (ENNReal.ofReal a * bahadurZabellRate μ x +
          ENNReal.ofReal b * bahadurZabellRate μ y)) := by
      have hb_eq : 1 - a = b := by linarith
      rw [← hb_eq]
      by_cases hx_top : bahadurZabellRate μ x = ∞
      · have hev : ∀ᶠ k : ℕ in atTop,
            (∞ : ℝ≥0∞) = ENNReal.ofReal (q_seq k) * ∞ +
              ENNReal.ofReal (1 - q_seq k) * bahadurZabellRate μ y := by
          filter_upwards [(tendsto_order.mp hq_tendsto).1 (a / 2) (half_lt_self ha_pos)] with k hk
          have hpos : 0 < ENNReal.ofReal (q_seq k) :=
            ENNReal.ofReal_pos.mpr (lt_trans (half_pos ha_pos) hk)
          simp [ENNReal.mul_top hpos.ne']
        rw [hx_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha_pos).ne', top_add]
        exact tendsto_const_nhds.congr' hev
      by_cases hy_top : bahadurZabellRate μ y = ∞
      · have h1q_t : Tendsto (fun k : ℕ ↦ 1 - q_seq k) atTop (𝓝 (1 - a)) :=
          tendsto_const_nhds.sub hq_tendsto
        have h1a_pos : 0 < 1 - a := sub_pos.mpr ha_lt1
        have hev : ∀ᶠ k : ℕ in atTop,
            (∞ : ℝ≥0∞) = ENNReal.ofReal (q_seq k) * bahadurZabellRate μ x +
              ENNReal.ofReal (1 - q_seq k) * ∞ := by
          filter_upwards [(tendsto_order.mp h1q_t).1 ((1 - a) / 2)
            (half_lt_self h1a_pos)] with k hk
          have hpos : 0 < ENNReal.ofReal (1 - q_seq k) :=
            ENNReal.ofReal_pos.mpr (lt_trans (half_pos h1a_pos) hk)
          rw [ENNReal.mul_top hpos.ne', add_top]
        rw [hy_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr h1a_pos).ne', add_top]
        exact tendsto_const_nhds.congr' hev
      exact (ENNReal.Tendsto.mul_const
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hq_tendsto) (Or.inr hx_top)).add
        (ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_const_nhds.sub hq_tendsto)) (Or.inr hy_top))
    have hev_rat : ∀ᶠ k : ℕ in atTop,
        bahadurZabellRate μ (q_seq k • x + (1 - q_seq k) • y) ≤
          ENNReal.ofReal (q_seq k) * bahadurZabellRate μ x +
            ENNReal.ofReal (1 - q_seq k) * bahadurZabellRate μ y :=
      hp_lt.mono fun k hk ↦ bahadurZabellRate_rat_combo_le μ
        (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (by dsimp [r_seq]; omega) x y
    have hlsc_z : bahadurZabellRate μ (a • x + b • y) ≤
        liminf (fun k : ℕ ↦ bahadurZabellRate μ (q_seq k • x + (1 - q_seq k) • y)) atTop := by
      by_contra hnot
      push Not at hnot
      obtain ⟨c, hc_gt, hc_lt⟩ := exists_between hnot
      have hev_c : ∀ᶠ k : ℕ in atTop,
          c ≤ bahadurZabellRate μ (q_seq k • x + (1 - q_seq k) • y) :=
        (hz_tendsto.eventually
          (((lowerSemicontinuous_bahadurZabellRate μ).isOpen_preimage c).mem_nhds hc_lt)).mono
            fun _ h ↦ h.le
      exact not_lt_of_ge (le_liminf_of_le (by isBoundedDefault) hev_c) hc_gt
    exact hlsc_z.trans ((liminf_le_liminf hev_rat).trans_eq hrhs_tendsto.liminf_eq)
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, mem_ofPred_eq] at hx₁ hx₂ ⊢
  have hr₁ : 0 ≤ r₁ := by
    have := (EReal.coe_ennreal_nonneg (bahadurZabellRate μ x₁)).trans hx₁
    exact EReal.coe_nonneg.mp this
  have hr₂ : 0 ≤ r₂ := by
    have := (EReal.coe_ennreal_nonneg (bahadurZabellRate μ x₂)).trans hx₂
    exact EReal.coe_nonneg.mp this
  have hx₁' : bahadurZabellRate μ x₁ ≤ ENNReal.ofReal r₁ := by
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hr₁]
    exact hx₁
  have hx₂' : bahadurZabellRate μ x₂ ≤ ENNReal.ofReal r₂ := by
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hr₂]
    exact hx₂
  have hle : bahadurZabellRate μ (a • x₁ + b • x₂) ≤ ENNReal.ofReal (a * r₁ + b * r₂) := by
    calc bahadurZabellRate μ (a • x₁ + b • x₂)
      _ ≤ ENNReal.ofReal a * bahadurZabellRate μ x₁ + ENNReal.ofReal b * bahadurZabellRate μ x₂ :=
          hcombo ha hb hab
      _ ≤ ENNReal.ofReal a * ENNReal.ofReal r₁ + ENNReal.ofReal b * ENNReal.ofReal r₂ :=
          add_le_add (mul_le_mul_of_nonneg_left hx₁' bot_le)
            (mul_le_mul_of_nonneg_left hx₂' bot_le)
      _ = ENNReal.ofReal (a * r₁ + b * r₂) := by
          rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
            ← ENNReal.ofReal_add (mul_nonneg ha hr₁) (mul_nonneg hb hr₂)]
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
    max_eq_left (add_nonneg (mul_nonneg ha hr₁) (mul_nonneg hb hr₂))] at hle
  simpa [smul_eq_mul] using hle

private lemma lintegral_fin_prod_eq_pow {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∀ n : ℕ, ∫⁻ z : Fin n → α, ∏ i : Fin n, f (z i) ∂(Measure.pi fun _ : Fin n ↦ μ) =
      (∫⁻ u, f u ∂μ) ^ n
  | 0 => by
      have hbody : (fun z : Fin 0 → α ↦ ∏ i : Fin 0, f (z i)) = fun _ ↦ 1 := by
        ext z; simp
      rw [hbody, lintegral_const, Measure.pi_univ]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, pow_zero]
  | n + 1 => by
      have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm
      rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.prod_univ_succ,
        Fin.insertNthEquiv_apply, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ, cast_eq]
      rw [lintegral_prod_mul (f := f) (g := fun y : Fin n → α ↦ ∏ x : Fin n, f (y x))
        hf.aemeasurable
        (Finset.aemeasurable_fun_prod _ fun i _ ↦ (hf.comp (measurable_pi_apply i)).aemeasurable),
        lintegral_fin_prod_eq_pow μ hf n, pow_succ']

/-- **Fenchel–Moreau identification of `bahadurZabellRate` and `banachCramerRate`** on real
separable Banach spaces (Dembo–Zeitouni Theorem 6.1.3). -/
theorem bahadurZabellRate_eq_banachCramerRate [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ] :
    bahadurZabellRate μ = banachCramerRate μ := by
  let B := topDualPairing ℝ E
  let Jopen : E → EReal := fun x ↦ (bahadurZabellRate μ x : EReal)
  have hJ_lsc : LowerSemicontinuous Jopen := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro α
    rcases le_or_gt 0 α with hα | hα
    · have heq : Jopen ⁻¹' Iic α = bahadurZabellRate μ ⁻¹' Iic α.toENNReal := by
        ext x; simp only [Jopen, mem_preimage, mem_Iic]
        refine ⟨fun h ↦ ?_,
          fun h ↦ (EReal.coe_ennreal_le_coe_ennreal_iff.mpr h).trans_eq (EReal.coe_toENNReal hα)⟩
        have h' : (Jopen x).toENNReal ≤ α.toENNReal := EReal.toENNReal_le_toENNReal h
        simpa [Jopen] using h'
      rw [heq]
      exact (lowerSemicontinuous_bahadurZabellRate μ).isClosed_preimage _
    · have heq : Jopen ⁻¹' Iic α = ∅ := by
        ext x; simp only [Jopen, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        exact lt_of_lt_of_le hα (EReal.coe_ennreal_nonneg _)
      rw [heq]; exact isClosed_empty
  have hJ_ne_bot : ∀ x : E, Jopen x ≠ ⊥ := fun x ↦ EReal.coe_ennreal_ne_bot _
  have hconj : TauCeti.fenchelConjugate B.flip Jopen = banachLogMgf μ := by
    ext φ
    refine le_antisymm ?_ ?_
    · rcases eq_or_ne (banachLogMgf μ φ) ⊤ with htop | hne_top
      · rw [htop]; exact le_top
      have hφ_mem : φ ∈ banachIntegrableExpSet μ := by
        by_contra hnot
        exact hne_top (banachLogMgf_eq_top_of_notMem hnot)
      rw [banachLogMgf_eq_coe_banachCgf hφ_mem]
      refine TauCeti.fenchelConjugate_le B.flip fun x₀ ↦ ?_
      rw [LinearMap.flip_apply, topDualPairing_apply]
      rcases eq_or_ne (bahadurZabellRate μ x₀) ∞ with hx₀_top | hx₀_fin
      · simp [Jopen, hx₀_top]
      let M : ℝ := max |φ x₀| (|banachCgf μ φ| + 1) + 1
      have hM_x₀ : |φ x₀| < M := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
      have hM_cgf : |banachCgf μ φ| < M := by
        linarith [le_max_right |φ x₀| (|banachCgf μ φ| + 1)]
      let ψ : E → ℝ := fun x ↦ max (-M) (min (φ x) M)
      have hψ_cont : Continuous ψ := continuous_const.max (φ.continuous.min continuous_const)
      have hψ_x₀ : ψ x₀ = φ x₀ := by
        have h1 : -M ≤ φ x₀ := by linarith [(abs_lt.mp hM_x₀).1]
        have h2 : φ x₀ ≤ M := by linarith [(abs_lt.mp hM_x₀).2]
        simp [ψ, min_eq_left h2, max_eq_right h1]
      have hε_pos : ∀ᶠ n : ℕ in atTop, 0 < ((n : ℝ≥0))⁻¹ := by
        filter_upwards [eventually_gt_atTop 0] with n hn
        positivity
      have hvar_low := (hasWeakLDP_bahadurZabellRate μ).varadhan_lower_bound_open hε_pos
        isOpen_univ hψ_cont.lowerSemicontinuous
      have hterm_le : (ψ x₀ : EReal) - Jopen x₀ ≤
          varadhanDualOn Set.univ (bahadurZabellRate μ) ψ := by
        rw [varadhanDualOn_def]
        exact le_sSup ⟨x₀, ⟨trivial, hx₀_fin⟩, rfl⟩
      have hliminf_le : liminf (fun n : ℕ ↦
          ((((n : ℝ≥0))⁻¹ : ℝ) : EReal) *
            ENNReal.log (∫⁻ x in Set.univ,
              ENNReal.ofReal (Real.exp (ψ x / (((n : ℝ≥0))⁻¹ : ℝ))) ∂banachSampleLaw μ n)) atTop ≤
          (banachCgf μ φ : EReal) := by
        have hub_n : ∀ n : ℕ, 0 < n →
            ((((n : ℝ≥0))⁻¹ : ℝ) : EReal) *
              ENNReal.log (∫⁻ x in Set.univ,
                ENNReal.ofReal (Real.exp (ψ x / (((n : ℝ≥0))⁻¹ : ℝ))) ∂banachSampleLaw μ n) ≤
              (((n : ℝ)⁻¹ * Real.log 2 + banachCgf μ φ : ℝ) : EReal) := by
          intro n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          have hdiv_eq : ∀ x : E, ψ x / (((n : ℝ≥0))⁻¹ : ℝ) = (n : ℝ) * ψ x := fun x ↦ by
            simp [div_eq_mul_inv, mul_comm]
          simp_rw [setLIntegral_univ, hdiv_eq]
          rw [banachSampleLaw_def,
            lintegral_map (by fun_prop) (measurable_banachSampleMean n)]
          have hint_pt : ∀ z : Fin n → E,
              ENNReal.ofReal (Real.exp ((n : ℝ) * ψ (banachSampleMean n z))) ≤
                ENNReal.ofReal (Real.exp (∑ i : Fin n, φ (z i))) +
                  ENNReal.ofReal (Real.exp ((n : ℝ) * (-M))) := fun z ↦ by
            have hψ_le : ψ (banachSampleMean n z) ≤ max (φ (banachSampleMean n z)) (-M) := by
              dsimp [ψ]
              rcases le_total (φ (banachSampleMean n z)) M with hle | hgt
              · rw [min_eq_left hle, max_comm]
              · rw [min_eq_right hgt, max_comm (-M) M]
                exact max_le_max hgt le_rfl
            have hexp_le : Real.exp ((n : ℝ) * ψ (banachSampleMean n z)) ≤
                Real.exp (∑ i : Fin n, φ (z i)) + Real.exp ((n : ℝ) * (-M)) := by
              calc Real.exp ((n : ℝ) * ψ (banachSampleMean n z))
                _ ≤ Real.exp ((n : ℝ) * max (φ (banachSampleMean n z)) (-M)) :=
                    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hψ_le hn_pos.le)
                _ = Real.exp (max ((n : ℝ) * φ (banachSampleMean n z)) ((n : ℝ) * (-M))) := by
                    rw [mul_max_of_nonneg _ _ hn_pos.le]
                _ = max (Real.exp ((n : ℝ) * φ (banachSampleMean n z)))
                      (Real.exp ((n : ℝ) * (-M))) := Real.exp_monotone.map_max
                _ ≤ Real.exp ((n : ℝ) * φ (banachSampleMean n z)) +
                      Real.exp ((n : ℝ) * (-M)) :=
                    max_le_add_of_nonneg (exp_pos _).le (exp_pos _).le
                _ = Real.exp (∑ i : Fin n, φ (z i)) + Real.exp ((n : ℝ) * (-M)) := by
                    congr 2
                    rw [banachSampleMean_def, map_smul, map_sum, smul_eq_mul, ← mul_assoc,
                      mul_inv_cancel₀ hn_pos.ne', one_mul]
            exact (ENNReal.ofReal_le_ofReal hexp_le).trans ENNReal.ofReal_add_le
          have hprod_int : ∫⁻ z : Fin n → E,
              ENNReal.ofReal (Real.exp (∑ i : Fin n, φ (z i))) ∂(Measure.pi fun _ : Fin n ↦ μ) =
              ENNReal.ofReal (Real.exp ((n : ℝ) * banachCgf μ φ)) := by
            have hexp_prod : ∀ z : Fin n → E,
                ENNReal.ofReal (Real.exp (∑ i : Fin n, φ (z i))) =
                  ∏ i : Fin n, ENNReal.ofReal (Real.exp (φ (z i))) := fun z ↦ by
              rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (exp_pos _).le]
            simp_rw [hexp_prod]
            rw [lintegral_fin_prod_eq_pow μ
              (f := fun u : E ↦ ENNReal.ofReal (Real.exp (φ u))) (by fun_prop) n]
            rw [← ofReal_integral_eq_lintegral_ofReal hφ_mem
              (ae_of_all _ fun _ ↦ (exp_pos _).le), ← exp_banachCgf hφ_mem,
              ← ENNReal.ofReal_pow (exp_pos _).le, ← Real.exp_nat_mul, mul_comm (n : ℝ)]
          have hconst_int : ∫⁻ _ : Fin n → E,
              ENNReal.ofReal (Real.exp ((n : ℝ) * (-M))) ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
              ENNReal.ofReal (Real.exp ((n : ℝ) * banachCgf μ φ)) := by
            rw [lintegral_const, measure_univ, mul_one]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
            have : -M ≤ banachCgf μ φ := by linarith [(abs_lt.mp hM_cgf).1]
            exact mul_le_mul_of_nonneg_left this hn_pos.le
          have htot_int : ∫⁻ z : Fin n → E,
              ENNReal.ofReal (Real.exp ((n : ℝ) * ψ (banachSampleMean n z)))
                ∂(Measure.pi fun _ : Fin n ↦ μ) ≤
              ENNReal.ofReal (2 * Real.exp ((n : ℝ) * banachCgf μ φ)) := by
            calc ∫⁻ z : Fin n → E,
                ENNReal.ofReal (Real.exp ((n : ℝ) * ψ (banachSampleMean n z)))
                  ∂(Measure.pi fun _ : Fin n ↦ μ)
              _ ≤ ∫⁻ z : Fin n → E,
                    (ENNReal.ofReal (Real.exp (∑ i : Fin n, φ (z i))) +
                      ENNReal.ofReal (Real.exp ((n : ℝ) * (-M))))
                      ∂(Measure.pi fun _ : Fin n ↦ μ) := lintegral_mono hint_pt
              _ = (∫⁻ z : Fin n → E, ENNReal.ofReal (Real.exp (∑ i : Fin n, φ (z i)))
                    ∂(Measure.pi fun _ : Fin n ↦ μ)) +
                  (∫⁻ _ : Fin n → E, ENNReal.ofReal (Real.exp ((n : ℝ) * (-M)))
                    ∂(Measure.pi fun _ : Fin n ↦ μ)) :=
                  lintegral_add_left (by fun_prop) _
              _ ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * banachCgf μ φ)) +
                    ENNReal.ofReal (Real.exp ((n : ℝ) * banachCgf μ φ)) :=
                  add_le_add (le_of_eq hprod_int) hconst_int
              _ = ENNReal.ofReal (2 * Real.exp ((n : ℝ) * banachCgf μ φ)) := by
                  rw [two_mul, ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
          have hlog_le := ENNReal.log_monotone htot_int
          rw [ENNReal.log_ofReal_of_pos (mul_pos two_pos (exp_pos _)),
            Real.log_mul two_ne_zero (exp_pos _).ne', Real.log_exp] at hlog_le
          have hcoeff_eq :
              ((((n : ℝ≥0))⁻¹ : ℝ) : EReal) * ((Real.log 2 + (n : ℝ) * banachCgf μ φ : ℝ) : EReal) =
                (((n : ℝ)⁻¹ * Real.log 2 + banachCgf μ φ : ℝ) : EReal) := by
            rw [← EReal.coe_mul, EReal.coe_eq_coe_iff]
            push_cast
            rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
          calc ((((n : ℝ≥0))⁻¹ : ℝ) : EReal) *
                ENNReal.log (∫⁻ z : Fin n → E,
                  ENNReal.ofReal (Real.exp ((n : ℝ) * ψ (banachSampleMean n z)))
                    ∂(Measure.pi fun _ : Fin n ↦ μ))
            _ ≤ ((((n : ℝ≥0))⁻¹ : ℝ) : EReal) *
                  ((Real.log 2 + (n : ℝ) * banachCgf μ φ : ℝ) : EReal) :=
                mul_le_mul_of_nonneg_left hlog_le (EReal.coe_nonneg.mpr (by positivity))
            _ = (((n : ℝ)⁻¹ * Real.log 2 + banachCgf μ φ : ℝ) : EReal) := hcoeff_eq
        have hlim_rhs : Tendsto (fun n : ℕ ↦
            (((n : ℝ)⁻¹ * Real.log 2 + banachCgf μ φ : ℝ) : EReal)) atTop
            (𝓝 (banachCgf μ φ : EReal)) := by
          refine EReal.tendsto_coe.mpr ?_
          simpa using (tendsto_natCast_inv_atTop.mul_const (Real.log 2)).add tendsto_const_nhds
        exact (liminf_le_limsup).trans ((limsup_le_limsup
          ((eventually_gt_atTop 0).mono fun n hn ↦ hub_n n hn)).trans_eq hlim_rhs.limsup_eq)
      rw [← hψ_x₀]
      exact hterm_le.trans (hvar_low.trans hliminf_le)
    · have hcompact_le : ∀ K₀ : Set E, IsCompact K₀ →
          ENNReal.log (∫⁻ u in K₀, ENNReal.ofReal (Real.exp (φ u)) ∂μ) ≤
            TauCeti.fenchelConjugate B.flip Jopen φ := by
        intro K₀ hK₀
        rcases K₀.eq_empty_or_nonempty with rfl | hK₀_ne
        · simp
        let K : Set E := closure (convexHull ℝ K₀)
        have hK_cpt : IsCompact K :=
          isCompact_iff_totallyBounded_isComplete.mpr
            ⟨hK₀.totallyBounded.convexHull.closure, isClosed_closure.isComplete⟩
        have hK_conv : Convex ℝ K := (convex_convexHull ℝ K₀).closure
        have hK₀_sub : K₀ ⊆ K := (subset_convexHull ℝ K₀).trans subset_closure
        have hK_meas : MeasurableSet K := hK_cpt.isClosed.measurableSet
        have hε_tendsto : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0))⁻¹) atTop (𝓝 0) := by
          rw [← NNReal.tendsto_coe]; exact tendsto_natCast_inv_atTop
        have hε_pos : ∀ᶠ n : ℕ in atTop, 0 < ((n : ℝ≥0))⁻¹ := by
          filter_upwards [eventually_gt_atTop 0] with n hn; positivity
        have hvar_up := (hasWeakLDP_bahadurZabellRate μ).varadhan_upper_bound_compact
          hε_tendsto hε_pos hK_cpt φ.continuous.upperSemicontinuous
        have hdual_le : varadhanDualOn K (bahadurZabellRate μ) (fun x ↦ φ x) ≤
            TauCeti.fenchelConjugate B.flip Jopen φ := by
          rw [varadhanDualOn_eq_sSup_image, TauCeti.fenchelConjugate_apply]
          refine sSup_le ?_
          rintro _ ⟨x, _, rfl⟩
          exact le_iSup (fun y : E ↦ (B.flip y φ : EReal) - Jopen y) x
        have hn_bound : ∀ n : ℕ, 0 < n →
            ENNReal.log (∫⁻ u in K₀, ENNReal.ofReal (Real.exp (φ u)) ∂μ) ≤
              ((((n : ℝ≥0))⁻¹ : ℝ) : EReal) *
                ENNReal.log (∫⁻ x in K,
                  ENNReal.ofReal (Real.exp (φ x / (((n : ℝ≥0))⁻¹ : ℝ)))
                    ∂banachSampleLaw μ n) := by
          intro n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          have hpow_le : (∫⁻ u in K₀, ENNReal.ofReal (Real.exp (φ u)) ∂μ) ^ n ≤
              ∫⁻ x in K, ENNReal.ofReal (Real.exp (φ x / (((n : ℝ≥0))⁻¹ : ℝ)))
                ∂banachSampleLaw μ n := by
            have h1 : (∫⁻ u in K₀, ENNReal.ofReal (Real.exp (φ u)) ∂μ) ^ n ≤
                (∫⁻ u in K, ENNReal.ofReal (Real.exp (φ u)) ∂μ) ^ n :=
              pow_le_pow_left' (lintegral_mono_set hK₀_sub) n
            have h2 : (∫⁻ u in K, ENNReal.ofReal (Real.exp (φ u)) ∂μ) ^ n =
                ∫⁻ z in Set.univ.pi (fun _ : Fin n ↦ K),
                  ENNReal.ofReal (Real.exp (φ (banachSampleMean n z) / (((n : ℝ≥0))⁻¹ : ℝ)))
                    ∂(Measure.pi fun _ : Fin n ↦ μ) := by
              rw [← lintegral_fin_prod_eq_pow (μ.restrict K)
                (f := fun u : E ↦ ENNReal.ofReal (Real.exp (φ u))) (by fun_prop) n,
                ← Measure.restrict_pi_pi]
              congr 1 with z
              rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (exp_pos _).le, ← Real.exp_sum]
              congr 2
              rw [banachSampleMean_def, map_smul, map_sum, smul_eq_mul]
              push_cast
              field_simp [hn_pos.ne']
            have hpi_sub : Set.univ.pi (fun _ : Fin n ↦ K) ⊆ banachSampleMean n ⁻¹' K := by
              intro z hz
              simp only [mem_univ_pi] at hz
              rw [mem_preimage, banachSampleMean_def, Finset.smul_sum]
              have hsum_one : ∑ _ : Fin n, (n : ℝ)⁻¹ = 1 := by
                simp [mul_inv_cancel₀ hn_pos.ne']
              exact hK_conv.sum_mem (fun _ _ ↦ inv_nonneg.mpr hn_pos.le) hsum_one
                fun i _ ↦ hz i
            calc (∫⁻ u in K₀, ENNReal.ofReal (Real.exp (φ u)) ∂μ) ^ n
              _ ≤ (∫⁻ u in K, ENNReal.ofReal (Real.exp (φ u)) ∂μ) ^ n := h1
              _ = ∫⁻ z in Set.univ.pi (fun _ : Fin n ↦ K),
                    ENNReal.ofReal (Real.exp (φ (banachSampleMean n z) / (((n : ℝ≥0))⁻¹ : ℝ)))
                      ∂(Measure.pi fun _ : Fin n ↦ μ) := h2
              _ ≤ ∫⁻ z in banachSampleMean n ⁻¹' K,
                    ENNReal.ofReal (Real.exp (φ (banachSampleMean n z) / (((n : ℝ≥0))⁻¹ : ℝ)))
                      ∂(Measure.pi fun _ : Fin n ↦ μ) := lintegral_mono_set hpi_sub
              _ = ∫⁻ x in K, ENNReal.ofReal (Real.exp (φ x / (((n : ℝ≥0))⁻¹ : ℝ)))
                    ∂banachSampleLaw μ n := by
                  rw [banachSampleLaw_def,
                    setLIntegral_map hK_meas (by fun_prop) (measurable_banachSampleMean n)]
          have hlog_pow := ENNReal.log_monotone hpow_le
          rw [ENNReal.log_pow] at hlog_pow
          have hcoeff_one : ((((n : ℝ≥0))⁻¹ : ℝ) : EReal) * ((n : ℝ) : EReal) = 1 := by
            rw [← EReal.coe_mul]
            exact EReal.coe_eq_coe_iff.mpr (by push_cast; exact inv_mul_cancel₀ hn_pos.ne')
          calc ENNReal.log (∫⁻ u in K₀, ENNReal.ofReal (Real.exp (φ u)) ∂μ)
            _ = (((((n : ℝ≥0))⁻¹ : ℝ) : EReal) * ((n : ℝ) : EReal)) *
                  ENNReal.log (∫⁻ u in K₀, ENNReal.ofReal (Real.exp (φ u)) ∂μ) := by
                rw [hcoeff_one, one_mul]
            _ = ((((n : ℝ≥0))⁻¹ : ℝ) : EReal) *
                  (((n : ℝ) : EReal) *
                    ENNReal.log (∫⁻ u in K₀, ENNReal.ofReal (Real.exp (φ u)) ∂μ)) :=
                mul_assoc _ _ _
            _ ≤ ((((n : ℝ≥0))⁻¹ : ℝ) : EReal) *
                  ENNReal.log (∫⁻ x in K,
                    ENNReal.ofReal (Real.exp (φ x / (((n : ℝ≥0))⁻¹ : ℝ)))
                      ∂banachSampleLaw μ n) :=
                mul_le_mul_of_nonneg_left hlog_pow (EReal.coe_nonneg.mpr (by positivity))
        exact ((tendsto_const_nhds (x := ENNReal.log
          (∫⁻ u in K₀, ENNReal.ofReal (Real.exp (φ u)) ∂μ))).limsup_eq.symm.trans_le
          (limsup_le_limsup
            ((eventually_gt_atTop 0).mono fun n hn ↦ hn_bound n hn))).trans
          (hvar_up.trans hdual_le)
      have hinner := (Measure.InnerRegularCompactLTTop.innerRegular (μ := μ))
        ⟨MeasurableSet.univ, measure_ne_top μ Set.univ⟩
      have hex_K : ∀ m : ℕ, ∃ K' : Set E, IsCompact K' ∧
          1 - ((m + 1 : ℝ≥0∞))⁻¹ < μ K' := fun m ↦ by
        have hlt : 1 - ((m + 1 : ℝ≥0∞))⁻¹ < μ Set.univ := by
          rw [measure_univ]
          exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
            (ENNReal.inv_ne_zero.mpr (by simp))
        obtain ⟨K', _, hK'_cpt, hK'_gt⟩ := hinner (1 - ((m + 1 : ℝ≥0∞))⁻¹) hlt
        exact ⟨K', hK'_cpt, hK'_gt⟩
      choose K' hK'_cpt hK'_gt using hex_K
      let Km : ℕ → Set E := fun m ↦ ⋃ j ∈ Finset.range (m + 1), K' j
      have hKm_cpt : ∀ m : ℕ, IsCompact (Km m) := fun m ↦
        (Finset.finite_toSet _).isCompact_biUnion fun j _ ↦ hK'_cpt j
      have hKm_meas : ∀ m : ℕ, MeasurableSet (Km m) := fun m ↦ (hKm_cpt m).isClosed.measurableSet
      have hKm_mono : Monotone Km := fun m n hmn ↦
        biUnion_subset_biUnion_left (Finset.range_mono (Nat.add_le_add_right hmn 1))
      have hKm_univ : μ (⋃ m : ℕ, Km m) = μ Set.univ := by
        refine le_antisymm (measure_mono (subset_univ _)) ?_
        rw [measure_univ]
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        obtain ⟨m, hm⟩ := exists_nat_gt (ε : ℝ)⁻¹
        have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hsub_K : K' m ⊆ ⋃ k : ℕ, Km k :=
          subset_iUnion_of_subset m (subset_biUnion_of_mem (Finset.self_mem_range_succ m))
        have hinv_le : ((m + 1 : ℝ≥0∞))⁻¹ ≤ (ε : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          have : ((m : ℝ) + 1)⁻¹ ≤ (ε : ℝ) := by
            rw [inv_le_comm₀ hm_pos (NNReal.coe_pos.mpr hε)]
            exact le_trans hm.le (by exact_mod_cast Nat.le_succ m)
          calc ((m + 1 : ℝ≥0∞))⁻¹ = ENNReal.ofReal (((m : ℝ) + 1)⁻¹) := by
                rw [ENNReal.ofReal_inv_of_pos hm_pos]; norm_cast
            _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal this
        have h1 : 1 - ((m + 1 : ℝ≥0∞))⁻¹ ≤ μ (⋃ k : ℕ, Km k) :=
          (hK'_gt m).le.trans (measure_mono hsub_K)
        calc (1 : ℝ≥0∞) = (1 - ((m + 1 : ℝ≥0∞))⁻¹) + ((m + 1 : ℝ≥0∞))⁻¹ :=
              (tsub_add_cancel_of_le (ENNReal.inv_le_one.mpr (by norm_cast; omega))).symm
          _ ≤ μ (⋃ k : ℕ, Km k) + (ε : ℝ≥0∞) := add_le_add h1 hinv_le
      have hlint_iSup :
          (∫⁻ u, ENNReal.ofReal (Real.exp (φ u)) ∂μ) =
            ⨆ m : ℕ, ∫⁻ u in Km m, ENNReal.ofReal (Real.exp (φ u)) ∂μ := by
        let g : E → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (Real.exp (φ u))
        have hg : Measurable g := by fun_prop
        have hae : (⋃ m : ℕ, Km m) =ᵐ[μ] Set.univ := ae_eq_univ.mpr (by
          rw [measure_compl (MeasurableSet.iUnion hKm_meas) (measure_ne_top μ _),
            hKm_univ, tsub_self])
        have hind_eq : (⋃ m : ℕ, Km m).indicator g = fun u ↦ ⨆ m : ℕ, (Km m).indicator g u := by
          ext u
          by_cases hu : u ∈ ⋃ m : ℕ, Km m
          · rw [indicator_of_mem hu]
            obtain ⟨m₀, hm₀⟩ := mem_iUnion.mp hu
            exact le_antisymm (le_iSup_of_le m₀ (by rw [indicator_of_mem hm₀]))
              (iSup_le fun m ↦ Set.indicator_le_self' (fun _ _ ↦ bot_le) u)
          · rw [indicator_of_notMem hu]
            have hnot : ∀ m : ℕ, u ∉ Km m := fun m hm ↦ hu (mem_iUnion.mpr ⟨m, hm⟩)
            simp [hnot]
        calc ∫⁻ u, g u ∂μ
          _ = ∫⁻ u in Set.univ, g u ∂μ := by simp
          _ = ∫⁻ u in ⋃ m : ℕ, Km m, g u ∂μ := (setLIntegral_congr hae).symm
          _ = ∫⁻ u, (⋃ m : ℕ, Km m).indicator g u ∂μ :=
              (lintegral_indicator (MeasurableSet.iUnion hKm_meas) _).symm
          _ = ∫⁻ u, ⨆ m : ℕ, (Km m).indicator g u ∂μ := by rw [hind_eq]
          _ = ⨆ m : ℕ, ∫⁻ u, (Km m).indicator g u ∂μ :=
              lintegral_iSup (fun m ↦ hg.indicator (hKm_meas m))
                (fun m n hmn u ↦ indicator_le_indicator_of_subset (hKm_mono hmn)
                  (fun _ ↦ bot_le) u)
          _ = ⨆ m : ℕ, ∫⁻ u in Km m, g u ∂μ := by
              congr 1 with m; exact lintegral_indicator (hKm_meas m) _
      rw [banachLogMgf_def, hlint_iSup]
      have htend_log : Tendsto (fun m : ℕ ↦
          ENNReal.log (∫⁻ u in Km m, ENNReal.ofReal (Real.exp (φ u)) ∂μ)) atTop
          (𝓝 (ENNReal.log (⨆ m : ℕ, ∫⁻ u in Km m, ENNReal.ofReal (Real.exp (φ u)) ∂μ))) :=
        ENNReal.continuous_log.continuousAt.tendsto.comp
          (tendsto_atTop_iSup fun m n hmn ↦ lintegral_mono_set (hKm_mono hmn))
      exact le_of_tendsto_of_tendsto' htend_log tendsto_const_nhds
        fun m ↦ hcompact_le (Km m) (hKm_cpt m)
  have hbiconj := TauCeti.fenchelConjugate_flip_fenchelConjugate_eq (B := B.flip)
    (fun ℓ ↦ ⟨ℓ, fun _ ↦ rfl⟩) (convex_real_epigraph_bahadurZabellRate μ) hJ_lsc hJ_ne_bot
  rw [LinearMap.flip_flip, hconj, ← banachCramerRate_ereal_eq_fenchelConjugate] at hbiconj
  ext x
  exact EReal.coe_ennreal_injective (congr_fun hbiconj x).symm

/-- **Weak Cramér large deviation principle on real separable Banach spaces** (Dembo–Zeitouni
Theorem 6.1.3): for every probability measure `μ` on a real separable Banach space `E`,
`banachSampleLaw μ` satisfies `HasWeakLDP atTop (fun n ↦ (n : ℝ≥0)⁻¹) (banachSampleLaw μ)
(banachCramerRate μ)`. -/
theorem hasWeakLDP_banachSampleLaw [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ] :
    HasWeakLDP atTop (fun n : ℕ ↦ ((n : ℝ≥0))⁻¹) (banachSampleLaw μ)
      (banachCramerRate μ) :=
  bahadurZabellRate_eq_banachCramerRate μ ▸ hasWeakLDP_bahadurZabellRate μ

/-- Open-set asymptotic logarithmic lower bound for `banachSampleLaw μ` with rate
`banachCramerRate μ` on a real separable Banach space `E`. -/
theorem le_liminf_banachSampleLaw_isOpen [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    {G : Set E} (hG : IsOpen G) :
    -(↑(sInf (banachCramerRate μ '' G)) : EReal) ≤
      liminf (fun n : ℕ ↦ ((n : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ n G)) atTop :=
  (hasWeakLDP_banachSampleLaw μ).lower_bound G hG

/-- Compact-set asymptotic logarithmic upper bound for `banachSampleLaw μ` with rate
`banachCramerRate μ` on a real separable Banach space `E`. -/
theorem limsup_banachSampleLaw_isCompact_le [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    {K : Set E} (hK : IsCompact K) :
    limsup (fun n : ℕ ↦ ((n : ℝ)⁻¹ : EReal) * ENNReal.log (banachSampleLaw μ n K)) atTop ≤
      -(↑(sInf (banachCramerRate μ '' K)) : EReal) :=
  (hasWeakLDP_banachSampleLaw μ).upper_bound K hK

end WeakLDP

end ProbabilityTheory
