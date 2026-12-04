module

public import PaperLib.Probability.StatisticalMechanics.DilutedSpinGlass.HighTempExpansion
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Diluted Edwards–Anderson Guerra Interpolation Carriers

Foundational carriers, normalized interpolating partition functions, cavity weights, compensators,
single-site cavity means, and endpoint evaluations ($t = 0, 1$) for the high-temperature
replica-symmetric Guerra interpolation on $G(n, d/n)$ under standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.eaUnitMul`, `PaperLib.ProbabilityTheory.eaCavityProb`: clamped
  unit-interval interpolation probabilities $t p$ and $\frac{n - 1}{n} p_n(d)$.
- `PaperLib.ProbabilityTheory.eaFairBoolMeasure`: fair $\mathrm{Ber}(1/2)$ measure on `Bool`.
- `PaperLib.ProbabilityTheory.eaCavityWeight`,
  `PaperLib.ProbabilityTheory.eaInterpNormPartition`,
  `PaperLib.ProbabilityTheory.eaCavityBoolMeasure`: normalized interpolating partition function and
  cavity indicators.
- `PaperLib.ProbabilityTheory.eaInterpLogMean`, `PaperLib.ProbabilityTheory.eaInterpCompensator`,
  `PaperLib.ProbabilityTheory.eaInterpFreeEnergy`,
  `PaperLib.ProbabilityTheory.eaSingleSiteCavityMean`: interpolating free energy, compensator, and
  single-site cavity logarithmic mean.

## Main results

- `PaperLib.ProbabilityTheory.integral_eaFairBoolMeasure`,
  `PaperLib.ProbabilityTheory.integral_isingSpin_eaFairBoolMeasure`: fair-spin expectation
  identities.
- `PaperLib.ProbabilityTheory.eaInterpFreeEnergy_one_eq`,
  `PaperLib.ProbabilityTheory.eaInterpFreeEnergy_zero_eq`: exact $t = 1$ and $t = 0$ endpoint
  identities.

## References

- F. Guerra and F. L. Toninelli (2004), *The high temperature region of the Viana–Bray diluted
  spin glass model*, J. Stat. Phys. 115, 531–555.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Clamped unit-interval interpolation probabilities and fair spin measure -/

section InterpolationMeasures

/-- Clamped scalar multiplication `max 0 (min (t * p) 1)` on `unitInterval`. -/
def eaUnitMul (t : ℝ) (p : unitInterval) : unitInterval :=
  ⟨max 0 (min (t * (p : ℝ)) 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- Coercion of `PaperLib.ProbabilityTheory.eaUnitMul` to `ℝ`. -/
@[simp, grind =]
theorem eaUnitMul_coe (t : ℝ) (p : unitInterval) :
    (eaUnitMul t p : ℝ) = max 0 (min (t * (p : ℝ)) 1) := by rfl

/-- When `t ∈ [0, 1]`, `(eaUnitMul t p : ℝ) = t * (p : ℝ)`. -/
theorem eaUnitMul_coe_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (p : unitInterval) :
    (eaUnitMul t p : ℝ) = t * (p : ℝ) := by
  have h0 : 0 ≤ t * (p : ℝ) := mul_nonneg ht.1 p.2.1
  have h1 : t * (p : ℝ) ≤ 1 := by
    simpa only [one_mul] using mul_le_mul ht.2 p.2.2 p.2.1 zero_le_one
  rw [eaUnitMul_coe, min_eq_left h1, max_eq_right h0]

/-- At `t = 0`, `eaUnitMul 0 p = 0`. -/
@[simp]
theorem eaUnitMul_zero (p : unitInterval) : eaUnitMul 0 p = 0 :=
  Subtype.ext <| by simp [eaUnitMul_coe]

/-- At `t = 1`, `eaUnitMul 1 p = p`. -/
@[simp]
theorem eaUnitMul_one (p : unitInterval) : eaUnitMul 1 p = p :=
  Subtype.ext <| by rw [eaUnitMul_coe_of_mem_Icc ⟨zero_le_one, le_rfl⟩, one_mul]

/-- Clamped cavity Bernoulli probability `((n : ℝ) - 1) * (eaEdgeProb d n : ℝ) / n`. -/
def eaCavityProb (d : ℝ) (n : ℕ) : unitInterval :=
  ⟨max 0 (min (((n : ℝ) - 1) * (eaEdgeProb d n : ℝ) / (n : ℝ)) 1),
    le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- Coercion of `PaperLib.ProbabilityTheory.eaCavityProb` to `ℝ`. -/
@[simp, grind =]
theorem eaCavityProb_coe (d : ℝ) (n : ℕ) :
    (eaCavityProb d n : ℝ) = max 0 (min (((n : ℝ) - 1) * (eaEdgeProb d n : ℝ) / (n : ℝ)) 1) := by
  rfl

/-- For `1 ≤ n`, `(eaCavityProb d n : ℝ) = ((n : ℝ) - 1) * (eaEdgeProb d n : ℝ) / n`. -/
theorem eaCavityProb_coe_of_pos {d : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    (eaCavityProb d n : ℝ) = ((n : ℝ) - 1) * (eaEdgeProb d n : ℝ) / (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hfrac0 : 0 ≤ ((n : ℝ) - 1) / (n : ℝ) := div_nonneg (by linarith) hnpos.le
  have hfrac1 : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := (div_le_one hnpos).mpr (by linarith)
  have h0 : 0 ≤ ((n : ℝ) - 1) * (eaEdgeProb d n : ℝ) / (n : ℝ) := by
    rw [mul_div_right_comm]; exact mul_nonneg hfrac0 (eaEdgeProb d n).2.1
  have h1 : ((n : ℝ) - 1) * (eaEdgeProb d n : ℝ) / (n : ℝ) ≤ 1 := by
    rw [mul_div_right_comm]
    simpa only [one_mul] using
      mul_le_mul hfrac1 (eaEdgeProb d n).2.2 (eaEdgeProb d n).2.1 zero_le_one
  rw [eaCavityProb_coe, min_eq_left h1, max_eq_right h0]

/-- Fair `Ber(1/2)` probability measure on `Bool`. -/
def eaFairBoolMeasure : Measure Bool :=
  Ber((true : Bool), false, ⟨1 / 2, by norm_num, by norm_num⟩)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.eaFairBoolMeasure`. -/
theorem eaFairBoolMeasure_def :
    eaFairBoolMeasure = Ber((true : Bool), false, ⟨1 / 2, by norm_num, by norm_num⟩) := by rfl

/-- `PaperLib.ProbabilityTheory.eaFairBoolMeasure` is a probability measure. -/
instance instIsProbabilityMeasureEaFairBoolMeasure : IsProbabilityMeasure eaFairBoolMeasure := by
  rw [eaFairBoolMeasure_def]; infer_instance

/-- Integration against `PaperLib.ProbabilityTheory.eaFairBoolMeasure`. -/
@[simp]
theorem integral_eaFairBoolMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ s : Bool, f s ∂eaFairBoolMeasure = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  rw [eaFairBoolMeasure_def, integral_bernoulliMeasure]; norm_num

/-- Centered mean of `isingSpin` under `PaperLib.ProbabilityTheory.eaFairBoolMeasure`. -/
theorem integral_isingSpin_eaFairBoolMeasure :
    ∫ s : Bool, isingSpin s ∂eaFairBoolMeasure = 0 := by
  simp [smul_eq_mul]

end InterpolationMeasures

/-! ### 2. Cavity weights and normalized interpolating partition function -/

section InterpPartition

private lemma pi_dirac {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α] (a : α) :
    Measure.pi (fun _ : ι ↦ Measure.dirac a) = Measure.dirac (fun _ : ι ↦ a) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.dirac_apply' (fun _ : ι ↦ a) (MeasurableSet.univ_pi hs)]
  by_cases h : ∀ i : ι, a ∈ s i
  · simp [show (fun _ : ι ↦ a) ∈ Set.univ.pi s from fun i _ ↦ h i, h]
  · push Not at h; rcases h with ⟨i, hi⟩
    have hnot : (fun _ : ι ↦ a) ∉ Set.univ.pi s := fun hm ↦ hi (hm i (Set.mem_univ i))
    have hzero : Measure.dirac a (s i) = 0 := by
      rw [Measure.dirac_apply' a (hs i), Set.indicator_of_notMem hi]
    simp only [Set.indicator_of_notMem hnot]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) hzero).symm

private lemma measurableSingletonClass_pi_of_finite {ι α : Type*} [Finite ι]
    [MeasurableSpace α] [MeasurableSingletonClass α] : MeasurableSingletonClass (ι → α) where
  measurableSet_singleton f := by
    rw [show ({f} : Set (ι → α)) = ⋂ i : ι, Function.eval i ⁻¹' {f i} by ext g; simp [funext_iff]]
    exact MeasurableSet.iInter fun i ↦
      (measurableSet_singleton (f i)).preimage (measurable_pi_apply i)

private lemma measurableSingletonClass_simpleGraph_fin (n : ℕ) :
    MeasurableSingletonClass (SimpleGraph (Fin n)) where
  measurableSet_singleton G := by
    rw [show ({G} : Set (SimpleGraph (Fin n))) =
        ⋂ u : Fin n, ⋂ v : Fin n, {H : SimpleGraph (Fin n) | H.Adj u v ↔ G.Adj u v} by
      ext H; simp [SimpleGraph.ext_iff, funext_iff]]
    refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦ ?_
    have hm : Measurable (fun H : SimpleGraph (Fin n) ↦ H.Adj u v) :=
      (measurable_pi_apply v).comp ((measurable_pi_apply u).comp SimpleGraph.measurable_adj)
    by_cases hadj : G.Adj u v
    · rw [show {H : SimpleGraph (Fin n) | H.Adj u v ↔ G.Adj u v} =
        (fun H : SimpleGraph (Fin n) ↦ H.Adj u v) ⁻¹' {True} by ext H; simp [hadj]]
      exact hm (measurableSet_singleton True)
    · rw [show {H : SimpleGraph (Fin n) | H.Adj u v ↔ G.Adj u v} =
        (fun H : SimpleGraph (Fin n) ↦ H.Adj u v) ⁻¹' {False} by ext H; simp [hadj]]
      exact hm (measurableSet_singleton False)

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

private lemma prod_exp_neg_abs_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ s, Real.exp (-|f i|) ≤ 1 := by
  simpa using prod_le_prod_nonneg s (fun _ _ ↦ (Real.exp_pos _).le) fun i _ ↦
    Real.exp_le_one_iff.mpr (by linarith [abs_nonneg (f i)])

private lemma abs_log_le_of_bounds {x lo hi : ℝ} (hlo_pos : 0 < lo) (hlo : lo ≤ x)
    (hhi : x ≤ hi) (hlo_le_one : lo ≤ 1) (hhi_ge_one : 1 ≤ hi) :
    |Real.log x| ≤ Real.log hi + (-Real.log lo) := by
  have h1 := Real.log_le_log hlo_pos hlo; have h2 := Real.log_le_log (hlo_pos.trans_le hlo) hhi
  have hnn1 := Real.log_nonneg hhi_ge_one
  have hnn2 : 0 ≤ -Real.log lo := neg_nonneg.mpr (Real.log_nonpos hlo_pos.le hlo_le_one)
  rw [abs_le]; constructor <;> linarith

private lemma two_inv_pow_mul_sum_const (n : ℕ) (c : ℝ) :
    (2 : ℝ)⁻¹ ^ n * ∑ _σ : Fin n → Bool, c = c := by
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]

private lemma integrable_abs_mul_eval_pi {ι : Type*} [Fintype ι] (β : ℝ) (i : ι) :
    Integrable (fun x : ι → ℝ ↦ |β| * |x i|) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  have h1 : Integrable (fun y : ℝ ↦ |β| * |y|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).norm.const_mul |β|
  simpa [Function.comp_def] using
    (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).integrable_comp_of_integrable h1

private lemma integral_eval_pi {ι : Type*} [Fintype ι] {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (u : ι) (g : α → ℝ)
    (hg : AEStronglyMeasurable g μ) :
    ∫ x : ι → α, g (x u) ∂(Measure.pi fun _ ↦ μ) = ∫ y : α, g y ∂μ := by
  have hmp : MeasurePreserving (fun x : ι → α ↦ x u) (Measure.pi fun _ : ι ↦ μ) μ :=
    measurePreserving_eval _ u
  have hmap : (∫ y : α, g y ∂((Measure.pi fun _ : ι ↦ μ).map fun x ↦ x u)) =
      ∫ x : ι → α, g (x u) ∂(Measure.pi fun _ ↦ μ) :=
    integral_map (measurable_pi_apply u).aemeasurable (hmp.map_eq.symm ▸ hg)
  rw [hmp.map_eq] at hmap; exact hmap.symm

/-- Cavity Boltzmann factor `∏ u, ∏ k, (if b u k then 1 + tanhHalf β (J' u k) * r * ξ_{u,k} *
σ_u else 1)` for a spin configuration `σ : Fin n → Bool`. -/
def eaCavityWeight (β r : ℝ) {n : ℕ} (b : Fin n → Fin n → Bool)
    (J' : Fin n → Fin n → ℝ) (ξ : Fin n → Fin n → Bool) (σ : Fin n → Bool) : ℝ :=
  ∏ u : Fin n, ∏ k : Fin n,
    if b u k then 1 + tanhHalf β (J' u k) * r * isingSpin (ξ u k) * isingSpin (σ u) else 1

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.eaCavityWeight`. -/
theorem eaCavityWeight_def (β r : ℝ) {n : ℕ} (b : Fin n → Fin n → Bool)
    (J' : Fin n → Fin n → ℝ) (ξ : Fin n → Fin n → Bool) (σ : Fin n → Bool) :
    eaCavityWeight β r b J' ξ σ =
      ∏ u : Fin n, ∏ k : Fin n,
        if b u k then 1 + tanhHalf β (J' u k) * r * isingSpin (ξ u k) * isingSpin (σ u) else 1 := by
  rfl

/-- At `b = fun _ _ ↦ false`, `eaCavityWeight` identically equals `1`. -/
@[simp]
theorem eaCavityWeight_false (β r : ℝ) {n : ℕ} (J' : Fin n → Fin n → ℝ)
    (ξ : Fin n → Fin n → Bool) (σ : Fin n → Bool) :
    eaCavityWeight β r (fun _ _ ↦ false) J' ξ σ = 1 := by
  simp [eaCavityWeight_def]

private lemma cavityFactor_bounds (β : ℝ) {r : ℝ} (hr : |r| ≤ 1) (b : Bool) (x : ℝ)
    (ξ s : Bool) :
    Real.exp (-|β * x|) ≤ (if b then 1 + tanhHalf β x * r * isingSpin ξ * isingSpin s else 1) ∧
      (if b then 1 + tanhHalf β x * r * isingSpin ξ * isingSpin s else 1) ≤ 2 := by
  have hexp : Real.exp (-|β * x|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg (β * x)])
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨hexp, by norm_num⟩
  · simp only [↓reduceIte]
    have habs : |tanhHalf β x * r * isingSpin ξ * isingSpin s| ≤ |tanhHalf β x| := by
      rw [abs_mul, abs_mul, abs_mul, abs_isingSpin, abs_isingSpin, mul_one, mul_one]
      exact mul_le_of_le_one_right (abs_nonneg _) hr
    have hth := abs_tanhHalf_le_one β x
    exact ⟨(exp_neg_abs_le_one_sub_abs_tanhHalf β x).trans (by linarith [(abs_le.mp habs).1]),
      by linarith [(abs_le.mp habs).2]⟩

private lemma edgeFactor_bounds {n : ℕ} (β x : ℝ) (σ : Fin n → Bool) (e : Sym2 (Fin n)) :
    Real.exp (-|β * x|) ≤ 1 + tanhHalf β x * edgeSpinProd σ e ∧
      1 + tanhHalf β x * edgeSpinProd σ e ≤ 2 := by
  have habs : |tanhHalf β x * edgeSpinProd σ e| = |tanhHalf β x| := by
    rw [abs_mul, abs_edgeSpinProd, mul_one]
  have hth := abs_tanhHalf_le_one β x
  exact ⟨(exp_neg_abs_le_one_sub_abs_tanhHalf β x).trans (by linarith [(abs_le.mp habs.le).1]),
    by linarith [(abs_le.mp habs.le).2]⟩

/-- Strict positivity of `eaCavityWeight` whenever `|r| ≤ 1`. -/
theorem eaCavityWeight_pos (β : ℝ) {r : ℝ} (hr : |r| ≤ 1) {n : ℕ}
    (b : Fin n → Fin n → Bool) (J' : Fin n → Fin n → ℝ) (ξ : Fin n → Fin n → Bool)
    (σ : Fin n → Bool) : 0 < eaCavityWeight β r b J' ξ σ := by
  rw [eaCavityWeight_def]
  exact Finset.prod_pos fun u _ ↦ Finset.prod_pos fun k _ ↦
    lt_of_lt_of_le (Real.exp_pos _) (cavityFactor_bounds β hr (b u k) (J' u k) (ξ u k) (σ u)).1

/-- Normalized high-temperature interpolating partition function combining graph edges of `G`
and cavity couplings `b`. -/
def eaInterpNormPartition (n : ℕ) (β r : ℝ) (G : SimpleGraph (Fin n))
    (b : Fin n → Fin n → Bool) (J : Sym2 (Fin n) → ℝ)
    (J' : Fin n → Fin n → ℝ) (ξ : Fin n → Fin n → Bool) : ℝ :=
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  (2 : ℝ)⁻¹ ^ n * ∑ σ : Fin n → Bool,
    (∏ e ∈ G.edgeFinset, (1 + tanhHalf β (J e) * edgeSpinProd σ e)) *
      eaCavityWeight β r b J' ξ σ

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.eaInterpNormPartition`. -/
theorem eaInterpNormPartition_def (n : ℕ) (β r : ℝ) (G : SimpleGraph (Fin n))
    [Fintype G.edgeSet] (b : Fin n → Fin n → Bool) (J : Sym2 (Fin n) → ℝ)
    (J' : Fin n → Fin n → ℝ) (ξ : Fin n → Fin n → Bool) :
    eaInterpNormPartition n β r G b J J' ξ =
      (2 : ℝ)⁻¹ ^ n * ∑ σ : Fin n → Bool,
        (∏ e ∈ G.edgeFinset, (1 + tanhHalf β (J e) * edgeSpinProd σ e)) *
          eaCavityWeight β r b J' ξ σ := by
  unfold eaInterpNormPartition; dsimp only; congr! 2
  rw [show @SimpleGraph.edgeFinset (Fin n) G (Fintype.ofFinite G.edgeSet) = G.edgeFinset from
    Finset.ext fun e ↦ by simp [SimpleGraph.mem_edgeFinset]]

/-- When `b = fun _ _ ↦ false`, `eaInterpNormPartition` reduces to `spinGlassNormPartition`. -/
@[simp]
theorem eaInterpNormPartition_false (n : ℕ) (β r : ℝ) (G : SimpleGraph (Fin n))
    (J : Sym2 (Fin n) → ℝ) (J' : Fin n → Fin n → ℝ) (ξ : Fin n → Fin n → Bool) :
    eaInterpNormPartition n β r G (fun _ _ ↦ false) J J' ξ = spinGlassNormPartition G J β := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [eaInterpNormPartition_def, spinGlassNormPartition_def]
  simp only [eaCavityWeight_false, mul_one, Fintype.card_fin]
  exact congr_arg ((2 : ℝ)⁻¹ ^ n * ·) (Finset.sum_congr (Finset.ext fun _ ↦ by simp) fun _ _ ↦ rfl)

/-- Lower bound for `eaInterpNormPartition` when `|r| ≤ 1`. -/
theorem prod_exp_neg_abs_le_eaInterpNormPartition (n : ℕ) (β : ℝ) {r : ℝ} (hr : |r| ≤ 1)
    (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] (b : Fin n → Fin n → Bool)
    (J : Sym2 (Fin n) → ℝ) (J' : Fin n → Fin n → ℝ) (ξ : Fin n → Fin n → Bool) :
    (∏ e ∈ G.edgeFinset, Real.exp (-|β * J e|)) *
        (∏ u : Fin n, ∏ k : Fin n, Real.exp (-|β * J' u k|)) ≤
      eaInterpNormPartition n β r G b J J' ξ := by
  rw [eaInterpNormPartition_def]
  have hterm : ∀ σ : Fin n → Bool,
      (∏ e ∈ G.edgeFinset, Real.exp (-|β * J e|)) *
          (∏ u : Fin n, ∏ k : Fin n, Real.exp (-|β * J' u k|)) ≤
        (∏ e ∈ G.edgeFinset, (1 + tanhHalf β (J e) * edgeSpinProd σ e)) *
          eaCavityWeight β r b J' ξ σ := fun σ ↦ by
    refine mul_le_mul (prod_le_prod_nonneg G.edgeFinset (fun _ _ ↦ (Real.exp_pos _).le) fun e _ ↦
        (edgeFactor_bounds β (J e) σ e).1) ?_
      (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      (Finset.prod_nonneg fun e _ ↦ (Real.exp_pos _).le.trans (edgeFactor_bounds β (J e) σ e).1)
    rw [eaCavityWeight_def]
    exact prod_le_prod_nonneg Finset.univ
      (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) fun u _ ↦
      prod_le_prod_nonneg Finset.univ (fun _ _ ↦ (Real.exp_pos _).le) fun k _ ↦
        (cavityFactor_bounds β hr (b u k) (J' u k) (ξ u k) (σ u)).1
  calc (∏ e ∈ G.edgeFinset, Real.exp (-|β * J e|)) *
        (∏ u : Fin n, ∏ k : Fin n, Real.exp (-|β * J' u k|))
      = (2 : ℝ)⁻¹ ^ n * ∑ _σ : Fin n → Bool,
          (∏ e ∈ G.edgeFinset, Real.exp (-|β * J e|)) *
            (∏ u : Fin n, ∏ k : Fin n, Real.exp (-|β * J' u k|)) :=
          (two_inv_pow_mul_sum_const n _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hterm σ) (by positivity)

/-- Upper bound `eaInterpNormPartition ≤ 2 ^ (G.edgeFinset.card + n * n)` when `|r| ≤ 1`. -/
theorem eaInterpNormPartition_le_two_pow (n : ℕ) (β : ℝ) {r : ℝ} (hr : |r| ≤ 1)
    (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] (b : Fin n → Fin n → Bool)
    (J : Sym2 (Fin n) → ℝ) (J' : Fin n → Fin n → ℝ) (ξ : Fin n → Fin n → Bool) :
    eaInterpNormPartition n β r G b J J' ξ ≤ (2 : ℝ) ^ (G.edgeFinset.card + n * n) := by
  rw [eaInterpNormPartition_def]
  have hterm : ∀ σ : Fin n → Bool,
      (∏ e ∈ G.edgeFinset, (1 + tanhHalf β (J e) * edgeSpinProd σ e)) *
          eaCavityWeight β r b J' ξ σ ≤ (2 : ℝ) ^ G.edgeFinset.card * (2 : ℝ) ^ (n * n) :=
    fun σ ↦ by
      have h1 : (∏ e ∈ G.edgeFinset, (1 + tanhHalf β (J e) * edgeSpinProd σ e)) ≤
          (2 : ℝ) ^ G.edgeFinset.card :=
        (prod_le_prod_nonneg G.edgeFinset
          (fun e _ ↦ (Real.exp_pos _).le.trans (edgeFactor_bounds β (J e) σ e).1)
          fun e _ ↦ (edgeFactor_bounds β (J e) σ e).2).trans (by simp)
      have h2 : eaCavityWeight β r b J' ξ σ ≤ (2 : ℝ) ^ (n * n) := by
        rw [eaCavityWeight_def, pow_mul]
        have hu : ∀ u : Fin n, (∏ k : Fin n,
            if b u k then 1 + tanhHalf β (J' u k) * r * isingSpin (ξ u k) * isingSpin (σ u)
            else 1) ≤ (2 : ℝ) ^ n := fun u ↦
          (prod_le_prod_nonneg Finset.univ
            (fun k _ ↦ (Real.exp_pos _).le.trans
              (cavityFactor_bounds β hr (b u k) (J' u k) (ξ u k) (σ u)).1)
            fun k _ ↦ (cavityFactor_bounds β hr (b u k) (J' u k) (ξ u k) (σ u)).2).trans (by simp)
        calc ∏ u : Fin n, ∏ k : Fin n,
              (if b u k then 1 + tanhHalf β (J' u k) * r * isingSpin (ξ u k) * isingSpin (σ u)
               else 1)
            ≤ ∏ _u : Fin n, (2 : ℝ) ^ n := prod_le_prod_nonneg Finset.univ
              (fun u _ ↦ Finset.prod_nonneg fun k _ ↦ (Real.exp_pos _).le.trans
                (cavityFactor_bounds β hr (b u k) (J' u k) (ξ u k) (σ u)).1) fun u _ ↦ hu u
          _ = ((2 : ℝ) ^ n) ^ n := by simp
      exact mul_le_mul h1 h2 (eaCavityWeight_pos β hr b J' ξ σ).le (by positivity)
  calc (2 : ℝ)⁻¹ ^ n * ∑ σ : Fin n → Bool,
        (∏ e ∈ G.edgeFinset, (1 + tanhHalf β (J e) * edgeSpinProd σ e)) *
          eaCavityWeight β r b J' ξ σ
      ≤ (2 : ℝ)⁻¹ ^ n * ∑ _σ : Fin n → Bool, (2 : ℝ) ^ G.edgeFinset.card * (2 : ℝ) ^ (n * n) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ hterm σ) (by positivity)
    _ = (2 : ℝ) ^ (G.edgeFinset.card + n * n) := by
          rw [two_inv_pow_mul_sum_const, pow_add]

/-- Strict positivity of `eaInterpNormPartition` whenever `|r| ≤ 1`. -/
theorem eaInterpNormPartition_pos (n : ℕ) (β : ℝ) {r : ℝ} (hr : |r| ≤ 1)
    (G : SimpleGraph (Fin n)) (b : Fin n → Fin n → Bool) (J : Sym2 (Fin n) → ℝ)
    (J' : Fin n → Fin n → ℝ) (ξ : Fin n → Fin n → Bool) :
    0 < eaInterpNormPartition n β r G b J J' ξ := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  exact lt_of_lt_of_le (mul_pos (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)
    (Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Real.exp_pos _))
    (prod_exp_neg_abs_le_eaInterpNormPartition n β hr G b J J' ξ)

/-- Joint measurability of `eaInterpNormPartition` in `(J, J', ξ)`. -/
@[fun_prop]
theorem measurable_eaInterpNormPartition (n : ℕ) (β r : ℝ) (G : SimpleGraph (Fin n))
    (b : Fin n → Fin n → Bool) :
    Measurable fun p : (Sym2 (Fin n) → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → Fin n → Bool) ↦
      eaInterpNormPartition n β r G b p.1 p.2.1 p.2.2 := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  simp_rw [eaInterpNormPartition_def, eaCavityWeight_def]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun σ _ ↦ Measurable.mul
    (Finset.measurable_prod G.edgeFinset fun e _ ↦ measurable_const.add
      (((measurable_tanhHalf β).comp ((measurable_pi_apply e).comp measurable_fst)).mul
        measurable_const))
    (Finset.measurable_prod Finset.univ fun u _ ↦ Finset.measurable_prod Finset.univ fun k _ ↦ ?_))
  by_cases hbuk : b u k
  · simp only [hbuk, ↓reduceIte]
    have hm1 : Measurable fun p : (Sym2 (Fin n) → ℝ) × (Fin n → Fin n → ℝ) ×
        (Fin n → Fin n → Bool) ↦ tanhHalf β (p.2.1 u k) :=
      (measurable_tanhHalf β).comp ((measurable_pi_apply k).comp
        ((measurable_pi_apply u).comp (measurable_fst.comp measurable_snd)))
    have hm2 : Measurable fun p : (Sym2 (Fin n) → ℝ) × (Fin n → Fin n → ℝ) ×
        (Fin n → Fin n → Bool) ↦ isingSpin (p.2.2 u k) :=
      (measurable_of_countable isingSpin).comp ((measurable_pi_apply k).comp
        ((measurable_pi_apply u).comp (measurable_snd.comp measurable_snd)))
    exact measurable_const.add (((hm1.mul measurable_const).mul hm2).mul measurable_const)
  · simp only [hbuk]; exact measurable_const

/-- Joint integrability of `Real.log (eaInterpNormPartition ...)` over `(J, J', ξ)` when `|r| ≤ 1`.
-/
theorem integrable_log_eaInterpNormPartition (n : ℕ) (β : ℝ) {r : ℝ} (hr : |r| ≤ 1)
    (G : SimpleGraph (Fin n)) (b : Fin n → Fin n → Bool) :
    Integrable
      (fun p : (Sym2 (Fin n) → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → Fin n → Bool) ↦
        Real.log (eaInterpNormPartition n β r G b p.1 p.2.1 p.2.2))
      ((treeSpinGlassMeasure (Fin n) (gaussianReal 0 1)).prod
        ((Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod
          (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure))) := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let μJ := treeSpinGlassMeasure (Fin n) (gaussianReal 0 1)
  let μJ' := Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let μξ := Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure
  have hint_J (e : Sym2 (Fin n)) : Integrable (fun J : Sym2 (Fin n) → ℝ ↦ |β| * |J e|) μJ :=
    integrable_abs_mul_eval_pi β e
  have hint_J' (u k : Fin n) : Integrable (fun J' : Fin n → Fin n → ℝ ↦ |β| * |J' u k|) μJ' := by
    simpa [Function.comp_def] using
      (measurePreserving_eval (fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
        u).integrable_comp_of_integrable (integrable_abs_mul_eval_pi β k)
  have hmaj : Integrable
      (fun p : (Sym2 (Fin n) → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → Fin n → Bool) ↦
        ((G.edgeFinset.card + n * n : ℕ) : ℝ) * Real.log 2 +
          ((∑ e ∈ G.edgeFinset, |β| * |p.1 e|) +
            ∑ u : Fin n, ∑ k : Fin n, |β| * |p.2.1 u k|))
      (μJ.prod (μJ'.prod μξ)) :=
    (integrable_const _).add
      (((integrable_finsetSum G.edgeFinset fun e _ ↦ hint_J e).comp_fst (μJ'.prod μξ)).add
        (((integrable_finsetSum Finset.univ fun u _ ↦
          integrable_finsetSum Finset.univ fun k _ ↦ hint_J' u k).comp_fst μξ).comp_snd μJ))
  refine hmaj.mono' (measurable_eaInterpNormPartition n β r G b).log.aestronglyMeasurable
    (ae_of_all _ fun ⟨J, J', ξ⟩ ↦ ?_)
  have hlo_le1 : (∏ e ∈ G.edgeFinset, Real.exp (-|β * J e|)) *
      (∏ u : Fin n, ∏ k : Fin n, Real.exp (-|β * J' u k|)) ≤ 1 := by
    have hle2 : (∏ u : Fin n, ∏ k : Fin n, Real.exp (-|β * J' u k|)) ≤ 1 :=
      (prod_le_prod_nonneg Finset.univ
        (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
        fun u _ ↦ prod_exp_neg_abs_le_one Finset.univ fun k ↦ β * J' u k).trans (by simp)
    simpa only [one_mul] using mul_le_mul (prod_exp_neg_abs_le_one G.edgeFinset fun e ↦ β * J e)
      hle2 (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      zero_le_one
  have hb := abs_log_le_of_bounds (mul_pos (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)
      (Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Real.exp_pos _))
    (prod_exp_neg_abs_le_eaInterpNormPartition n β hr G b J J' ξ)
    (eaInterpNormPartition_le_two_pow n β hr G b J J' ξ) hlo_le1 (one_le_pow₀ (by norm_num))
  rw [Real.log_pow, Real.log_mul (Finset.prod_pos fun _ _ ↦ Real.exp_pos _).ne'
    (Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Real.exp_pos _).ne',
    Real.log_prod fun _ _ ↦ (Real.exp_pos _).ne',
    Real.log_prod fun _ _ ↦ (Finset.prod_pos fun _ _ ↦ Real.exp_pos _).ne'] at hb
  simpa only [Real.log_prod (fun _ _ ↦ (Real.exp_pos _).ne'), Real.log_exp, Finset.sum_neg_distrib,
    neg_add, neg_neg, abs_mul, Nat.cast_add, Nat.cast_mul, Real.norm_eq_abs] using hb

/-- Product Bernoulli measure on cavity edge indicators `b : Fin n → Fin n → Bool`. -/
def eaCavityBoolMeasure (n : ℕ) (pB : unitInterval) : Measure (Fin n → Fin n → Bool) :=
  Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ Ber((true : Bool), false, pB)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.eaCavityBoolMeasure`. -/
theorem eaCavityBoolMeasure_def (n : ℕ) (pB : unitInterval) :
    eaCavityBoolMeasure n pB =
      Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ Ber((true : Bool), false, pB) := by
  rfl

/-- `PaperLib.ProbabilityTheory.eaCavityBoolMeasure` is a probability measure. -/
instance instIsProbabilityMeasureEaCavityBoolMeasure (n : ℕ) (pB : unitInterval) :
    IsProbabilityMeasure (eaCavityBoolMeasure n pB) := by
  rw [eaCavityBoolMeasure_def]; infer_instance

/-- At `pB = 0`, `eaCavityBoolMeasure n 0` is the Dirac mass at `fun _ _ ↦ false`. -/
@[simp]
theorem eaCavityBoolMeasure_zero (n : ℕ) :
    eaCavityBoolMeasure n 0 = Measure.dirac (fun _ _ ↦ false) := by
  rw [eaCavityBoolMeasure_def]; simp only [bernoulliMeasure_zero]
  rw [show (fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ Measure.dirac false) =
      fun _ : Fin n ↦ Measure.dirac (fun _ : Fin n ↦ false) from funext fun _ ↦ pi_dirac false]
  exact pi_dirac (fun _ : Fin n ↦ false)

end InterpPartition

/-! ### 3. Interpolating free energy, compensator, and endpoint evaluations -/

section InterpEndpoints

/-- Quenched logarithmic mean of `eaInterpNormPartition` under $G(n, p_G)$, cavity indicators
`eaCavityBoolMeasure n pB`, and standard Gaussian / fair-spin disorder. -/
def eaInterpLogMean (n : ℕ) (β r : ℝ) (pG pB : unitInterval) : ℝ :=
  ∫ G : SimpleGraph (Fin n), ∫ b : Fin n → Fin n → Bool, ∫ J : Sym2 (Fin n) → ℝ,
    ∫ J' : Fin n → Fin n → ℝ, ∫ ξ : Fin n → Fin n → Bool,
      Real.log (eaInterpNormPartition n β r G b J J' ξ)
    ∂(Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure)
    ∂(Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
    ∂treeSpinGlassMeasure (Fin n) (gaussianReal 0 1)
    ∂eaCavityBoolMeasure n pB ∂SimpleGraph.binomialRandom (Fin n) pG

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.eaInterpLogMean`. -/
theorem eaInterpLogMean_def (n : ℕ) (β r : ℝ) (pG pB : unitInterval) :
    eaInterpLogMean n β r pG pB =
      ∫ G : SimpleGraph (Fin n), ∫ b : Fin n → Fin n → Bool, ∫ J : Sym2 (Fin n) → ℝ,
        ∫ J' : Fin n → Fin n → ℝ, ∫ ξ : Fin n → Fin n → Bool,
          Real.log (eaInterpNormPartition n β r G b J J' ξ)
        ∂(Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure)
        ∂(Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
        ∂treeSpinGlassMeasure (Fin n) (gaussianReal 0 1)
        ∂eaCavityBoolMeasure n pB ∂SimpleGraph.binomialRandom (Fin n) pG := by rfl

/-- Guerra interpolation compensator `∫ x, (1/2) * log(1 - (tanh(β x / 2) * r^2)^2) dN(0,1)`. -/
def eaInterpCompensator (β r : ℝ) : ℝ :=
  ∫ x : ℝ, (1 / 2 : ℝ) * Real.log (1 - (tanhHalf β x * r ^ 2) ^ 2) ∂gaussianReal 0 1

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.eaInterpCompensator`. -/
theorem eaInterpCompensator_def (β r : ℝ) :
    eaInterpCompensator β r =
      ∫ x : ℝ, (1 / 2 : ℝ) * Real.log (1 - (tanhHalf β x * r ^ 2) ^ 2) ∂gaussianReal 0 1 := by
  rfl

/-- Integrability of the compensator integrand under `gaussianReal 0 1` whenever `|r| ≤ 1`. -/
theorem integrable_eaInterpCompensator (β : ℝ) {r : ℝ} (hr : |r| ≤ 1) :
    Integrable (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 - (tanhHalf β x * r ^ 2) ^ 2))
      (gaussianReal 0 1) := by
  have hid : Integrable (fun x : ℝ ↦ |β| * ‖x‖) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).norm.const_mul |β|
  have hmeas : Measurable fun x : ℝ ↦
      (1 / 2 : ℝ) * Real.log (1 - (tanhHalf β x * r ^ 2) ^ 2) :=
    measurable_const.mul (Measurable.log
      (measurable_const.sub (((measurable_tanhHalf β).mul measurable_const).pow_const 2)))
  refine hid.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hr2 : r ^ 2 ≤ 1 := by rw [← sq_abs] at *; nlinarith [abs_nonneg r]
  have hsq_le : (tanhHalf β x * r ^ 2) ^ 2 ≤ tanhHalf β x ^ 2 := by
    rw [← sq_abs (tanhHalf β x * r ^ 2), ← sq_abs (tanhHalf β x), abs_mul,
      abs_of_nonneg (sq_nonneg r)]
    exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (sq_nonneg r))
      (mul_le_of_le_one_right (abs_nonneg _) hr2) 2
  have hlt1 : (tanhHalf β x * r ^ 2) ^ 2 < 1 := lt_of_le_of_lt hsq_le <| by
    rw [← sq_abs]; exact pow_lt_one₀ (abs_nonneg _) (abs_tanhHalf_lt_one β x) (by norm_num)
  have hpos_th : 0 < 1 - tanhHalf β x ^ 2 := by
    rw [← sq_abs]; have hlt := abs_tanhHalf_lt_one β x; nlinarith [abs_nonneg (tanhHalf β x)]
  have hlog_le : Real.log (1 - tanhHalf β x ^ 2) ≤ Real.log (1 - (tanhHalf β x * r ^ 2) ^ 2) :=
    Real.log_le_log hpos_th (by linarith)
  have hlog_nonpos : Real.log (1 - (tanhHalf β x * r ^ 2) ^ 2) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith [sq_nonneg (tanhHalf β x * r ^ 2)])
  rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hlog_nonpos)]
  calc -((1 / 2 : ℝ) * Real.log (1 - (tanhHalf β x * r ^ 2) ^ 2))
      ≤ -((1 / 2 : ℝ) * Real.log (1 - tanhHalf β x ^ 2)) := by linarith
    _ ≤ |β * x| := neg_half_log_one_sub_tanhHalf_sq_le β x
    _ = |β| * ‖x‖ := by rw [abs_mul, Real.norm_eq_abs]

/-- Guerra interpolating free energy `n⁻¹ * eaInterpLogMean - (1/2) * (1 - t) * (n - 1) * p * C`.
-/
def eaInterpFreeEnergy (n : ℕ) (β d r t : ℝ) : ℝ :=
  (1 / (n : ℝ)) * eaInterpLogMean n β r (eaUnitMul t (eaEdgeProb d n))
      (eaUnitMul (1 - t) (eaCavityProb d n)) -
    (1 / 2 : ℝ) * (1 - t) * (((n : ℝ) - 1) * (eaEdgeProb d n : ℝ)) * eaInterpCompensator β r

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.eaInterpFreeEnergy`. -/
theorem eaInterpFreeEnergy_def (n : ℕ) (β d r t : ℝ) :
    eaInterpFreeEnergy n β d r t =
      (1 / (n : ℝ)) * eaInterpLogMean n β r (eaUnitMul t (eaEdgeProb d n))
          (eaUnitMul (1 - t) (eaCavityProb d n)) -
        (1 / 2 : ℝ) * (1 - t) * (((n : ℝ) - 1) * (eaEdgeProb d n : ℝ)) *
          eaInterpCompensator β r := by rfl

/-- Single-site cavity logarithmic mean at interpolation endpoint `t = 0`. -/
def eaSingleSiteCavityMean (n : ℕ) (β d r : ℝ) : ℝ :=
  ∫ b : Fin n → Bool, ∫ J' : Fin n → ℝ, ∫ ξ : Fin n → Bool,
    Real.log ((1 / 2 : ℝ) * ∑ s : Bool, ∏ k : Fin n,
      if b k then 1 + tanhHalf β (J' k) * r * isingSpin (ξ k) * isingSpin s else 1)
    ∂(Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure) ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
    ∂(Measure.pi fun _ : Fin n ↦ Ber((true : Bool), false, eaCavityProb d n))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.eaSingleSiteCavityMean`. -/
theorem eaSingleSiteCavityMean_def (n : ℕ) (β d r : ℝ) :
    eaSingleSiteCavityMean n β d r =
      ∫ b : Fin n → Bool, ∫ J' : Fin n → ℝ, ∫ ξ : Fin n → Bool,
        Real.log ((1 / 2 : ℝ) * ∑ s : Bool, ∏ k : Fin n,
          if b k then 1 + tanhHalf β (J' k) * r * isingSpin (ξ k) * isingSpin s else 1)
        ∂(Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure)
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
        ∂(Measure.pi fun _ : Fin n ↦ Ber((true : Bool), false, eaCavityProb d n)) := by rfl

/-- Endpoint evaluation at `t = 1`: `eaInterpFreeEnergy n β d r 1` equals the quenched
normalized log-partition density on $G(n, p_n(d))$. -/
theorem eaInterpFreeEnergy_one_eq (n : ℕ) (β d r : ℝ) :
    eaInterpFreeEnergy n β d r 1 =
      (1 / (n : ℝ)) * ∫ G : SimpleGraph (Fin n),
        (∫ J : Sym2 (Fin n) → ℝ, Real.log (spinGlassNormPartition G J β)
          ∂treeSpinGlassMeasure (Fin n) (gaussianReal 0 1))
        ∂SimpleGraph.binomialRandom (Fin n) (eaEdgeProb d n) := by
  have : MeasurableSingletonClass (Fin n → Fin n → Bool) :=
    let _ : MeasurableSingletonClass (Fin n → Bool) := measurableSingletonClass_pi_of_finite
    measurableSingletonClass_pi_of_finite
  rw [eaInterpFreeEnergy_def, sub_self, eaUnitMul_one, eaUnitMul_zero, mul_zero, zero_mul,
    zero_mul, sub_zero, eaInterpLogMean_def]
  simp only [eaCavityBoolMeasure_zero, integral_dirac, eaInterpNormPartition_false,
    integral_const, probReal_univ, one_smul]

private def singleSiteCavityFactor (β r : ℝ) {n : ℕ}
    (b₀ : Fin n → Bool) (J₀ : Fin n → ℝ) (ξ₀ : Fin n → Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ s : Bool,
    ∏ k : Fin n, if b₀ k then 1 + tanhHalf β (J₀ k) * r * isingSpin (ξ₀ k) * isingSpin s else 1

private lemma singleSiteCavityFactor_bounds (β : ℝ) {r : ℝ} (hr : |r| ≤ 1) {n : ℕ}
    (b₀ : Fin n → Bool) (J₀ : Fin n → ℝ) (ξ₀ : Fin n → Bool) :
    (∏ k : Fin n, Real.exp (-|β * J₀ k|)) ≤ singleSiteCavityFactor β r b₀ J₀ ξ₀ ∧
      singleSiteCavityFactor β r b₀ J₀ ξ₀ ≤ (2 : ℝ) ^ n := by
  rw [singleSiteCavityFactor]
  have hlo : ∀ s : Bool, (∏ k : Fin n, Real.exp (-|β * J₀ k|)) ≤
      ∏ k : Fin n, if b₀ k then 1 + tanhHalf β (J₀ k) * r * isingSpin (ξ₀ k) * isingSpin s else 1 :=
    fun s ↦ prod_le_prod_nonneg Finset.univ (fun _ _ ↦ (Real.exp_pos _).le) fun k _ ↦
      (cavityFactor_bounds β hr (b₀ k) (J₀ k) (ξ₀ k) s).1
  have hhi : ∀ s : Bool, (∏ k : Fin n,
      if b₀ k then 1 + tanhHalf β (J₀ k) * r * isingSpin (ξ₀ k) * isingSpin s else 1) ≤
      (2 : ℝ) ^ n := fun s ↦
    (prod_le_prod_nonneg Finset.univ (fun k _ ↦ (Real.exp_pos _).le.trans
      (cavityFactor_bounds β hr (b₀ k) (J₀ k) (ξ₀ k) s).1) fun k _ ↦
      (cavityFactor_bounds β hr (b₀ k) (J₀ k) (ξ₀ k) s).2).trans (by simp)
  exact ⟨by calc (∏ k : Fin n, Real.exp (-|β * J₀ k|))
        = (1 / 2 : ℝ) * ∑ _s : Bool, (∏ k : Fin n, Real.exp (-|β * J₀ k|)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hlo s) (by norm_num),
    by calc (1 / 2 : ℝ) * ∑ s : Bool, _
        ≤ (1 / 2 : ℝ) * ∑ _s : Bool, (2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hhi s) (by norm_num)
      _ = (2 : ℝ) ^ n := by simp⟩

private lemma singleSiteCavityFactor_pos (β : ℝ) {r : ℝ} (hr : |r| ≤ 1) {n : ℕ}
    (b₀ : Fin n → Bool) (J₀ : Fin n → ℝ) (ξ₀ : Fin n → Bool) :
    0 < singleSiteCavityFactor β r b₀ J₀ ξ₀ :=
  lt_of_lt_of_le (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)
    (singleSiteCavityFactor_bounds β hr b₀ J₀ ξ₀).1

private lemma eaInterpNormPartition_bot (n : ℕ) (β r : ℝ) (b : Fin n → Fin n → Bool)
    (J : Sym2 (Fin n) → ℝ) (J' : Fin n → Fin n → ℝ) (ξ : Fin n → Fin n → Bool) :
    eaInterpNormPartition n β r ⊥ b J J' ξ =
      ∏ u : Fin n, singleSiteCavityFactor β r (b u) (J' u) (ξ u) := by
  let _ : Fintype (⊥ : SimpleGraph (Fin n)).edgeSet := Fintype.ofFinite _
  have hedge : (⊥ : SimpleGraph (Fin n)).edgeFinset = ∅ := by
    ext e; simp [SimpleGraph.mem_edgeFinset]
  rw [eaInterpNormPartition_def, hedge]
  simp only [Finset.prod_empty, one_mul, eaCavityWeight_def]
  rw [← Fintype.prod_sum fun (u : Fin n) (s : Bool) ↦
    ∏ k : Fin n, if b u k then 1 + tanhHalf β (J' u k) * r * isingSpin (ξ u k) * isingSpin s else 1]
  rw [show (2 : ℝ)⁻¹ ^ n = ∏ _u : Fin n, (1 / 2 : ℝ) by simp [one_div], ← Finset.prod_mul_distrib]
  rfl

private lemma measurable_integral_xi_singleSite (β r : ℝ) {n : ℕ} (b₀ : Fin n → Bool) :
    Measurable fun J₀ : Fin n → ℝ ↦ ∫ ξ₀ : Fin n → Bool,
      Real.log (singleSiteCavityFactor β r b₀ J₀ ξ₀)
      ∂(Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure) := by
  let μξ₀ := Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure
  rw [show (fun J₀ : Fin n → ℝ ↦ ∫ ξ₀ : Fin n → Bool,
      Real.log (singleSiteCavityFactor β r b₀ J₀ ξ₀) ∂μξ₀) = fun J₀ ↦ ∑ ξ₀ : Fin n → Bool,
      μξ₀.real {ξ₀} * Real.log (singleSiteCavityFactor β r b₀ J₀ ξ₀) from funext fun J₀ ↦ by
    rw [integral_fintype Integrable.of_finite]; rfl]
  refine Finset.measurable_sum Finset.univ fun ξ₀ _ ↦ measurable_const.mul (Measurable.log
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun s _ ↦
      Finset.measurable_prod Finset.univ fun k _ ↦ ?_)))
  by_cases hbk : b₀ k
  · simp only [hbk, ↓reduceIte]
    exact measurable_const.add (((((measurable_tanhHalf β).comp (measurable_pi_apply k)).mul
      measurable_const).mul measurable_const).mul measurable_const)
  · simp only [hbk]; exact measurable_const

private lemma integrable_integral_singleSiteCavityFactor (β : ℝ) {r : ℝ} (hr : |r| ≤ 1)
    {n : ℕ} (b₀ : Fin n → Bool) :
    Integrable (fun J₀ : Fin n → ℝ ↦ ∫ ξ₀ : Fin n → Bool,
        Real.log (singleSiteCavityFactor β r b₀ J₀ ξ₀)
        ∂(Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure))
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  let μξ₀ := Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure
  let μJ₀ := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hmaj : Integrable (fun J₀ : Fin n → ℝ ↦ (n : ℝ) * Real.log 2 + ∑ k : Fin n, |β| * |J₀ k|)
      μJ₀ := (integrable_const _).add
    (integrable_finsetSum Finset.univ fun k _ ↦ integrable_abs_mul_eval_pi β k)
  refine hmaj.mono' (measurable_integral_xi_singleSite β r b₀).aestronglyMeasurable
    (ae_of_all _ fun J₀ ↦ ?_)
  have hpt : ∀ ξ₀ : Fin n → Bool, |Real.log (singleSiteCavityFactor β r b₀ J₀ ξ₀)| ≤
      (n : ℝ) * Real.log 2 + ∑ k : Fin n, |β| * |J₀ k| := fun ξ₀ ↦ by
    have hb := abs_log_le_of_bounds (Finset.prod_pos fun _ _ ↦ Real.exp_pos _)
      (singleSiteCavityFactor_bounds β hr b₀ J₀ ξ₀).1
      (singleSiteCavityFactor_bounds β hr b₀ J₀ ξ₀).2
      (prod_exp_neg_abs_le_one Finset.univ fun k ↦ β * J₀ k) (one_le_pow₀ (by norm_num))
    rw [Real.log_pow, Real.log_prod fun _ _ ↦ (Real.exp_pos _).ne'] at hb
    simpa [Real.log_exp, Finset.sum_neg_distrib, neg_neg, abs_mul] using hb
  calc ‖∫ ξ₀ : Fin n → Bool, Real.log (singleSiteCavityFactor β r b₀ J₀ ξ₀) ∂μξ₀‖
      ≤ ∫ ξ₀ : Fin n → Bool, ‖Real.log (singleSiteCavityFactor β r b₀ J₀ ξ₀)‖ ∂μξ₀ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ _ξ₀ : Fin n → Bool, ((n : ℝ) * Real.log 2 + ∑ k : Fin n, |β| * |J₀ k|) ∂μξ₀ :=
          integral_mono Integrable.of_finite (integrable_const _) fun ξ₀ ↦ by
            rw [Real.norm_eq_abs]; exact hpt ξ₀
    _ = (n : ℝ) * Real.log 2 + ∑ k : Fin n, |β| * |J₀ k| := by simp

private lemma eaInterpZero_step_xi (β : ℝ) {r : ℝ} {n : ℕ}
    (b : Fin n → Fin n → Bool) (J' : Fin n → Fin n → ℝ) :
    (∫ ξ : Fin n → Fin n → Bool,
        ∑ u : Fin n, Real.log (singleSiteCavityFactor β r (b u) (J' u) (ξ u))
        ∂(Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure)) =
      ∑ u : Fin n, ∫ ξ₀ : Fin n → Bool, Real.log (singleSiteCavityFactor β r (b u) (J' u) ξ₀)
        ∂(Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure) := by
  have : MeasurableSingletonClass (Fin n → Bool) := measurableSingletonClass_pi_of_finite
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  exact Finset.sum_congr rfl fun u _ ↦
    integral_eval_pi (Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure) u
      (fun ξ₀ : Fin n → Bool ↦ Real.log (singleSiteCavityFactor β r (b u) (J' u) ξ₀))
      (measurable_of_countable _).aestronglyMeasurable

private lemma eaInterpZero_step_J' (β : ℝ) {r : ℝ} (hr : |r| ≤ 1) {n : ℕ}
    (b : Fin n → Fin n → Bool) :
    (∫ J' : Fin n → Fin n → ℝ,
        ∑ u : Fin n, ∫ ξ₀ : Fin n → Bool, Real.log (singleSiteCavityFactor β r (b u) (J' u) ξ₀)
          ∂(Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure)
        ∂(Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) =
      ∑ u : Fin n, ∫ J₀ : Fin n → ℝ, ∫ ξ₀ : Fin n → Bool,
        Real.log (singleSiteCavityFactor β r (b u) J₀ ξ₀)
        ∂(Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure)
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  let μJ₀ := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  have hint : ∀ u : Fin n, Integrable (fun J' : Fin n → Fin n → ℝ ↦
      ∫ ξ₀ : Fin n → Bool, Real.log (singleSiteCavityFactor β r (b u) (J' u) ξ₀)
        ∂(Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure))
      (Measure.pi fun _ : Fin n ↦ μJ₀) := fun u ↦
    (measurePreserving_eval (fun _ : Fin n ↦ μJ₀) u).integrable_comp_of_integrable
      (integrable_integral_singleSiteCavityFactor β hr (b u))
  rw [integral_finsetSum Finset.univ fun u _ ↦ hint u]
  exact Finset.sum_congr rfl fun u _ ↦ integral_eval_pi μJ₀ u
    (fun J₀ : Fin n → ℝ ↦ ∫ ξ₀ : Fin n → Bool,
      Real.log (singleSiteCavityFactor β r (b u) J₀ ξ₀)
      ∂(Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure))
    (measurable_integral_xi_singleSite β r (b u)).aestronglyMeasurable

/-- Endpoint evaluation at `t = 0`: for `n ≥ 1` and `|r| ≤ 1`,
`eaInterpFreeEnergy n β d r 0` decouples into `eaSingleSiteCavityMean n β d r` minus the
compensator term. -/
theorem eaInterpFreeEnergy_zero_eq {n : ℕ} (hn : 1 ≤ n) (β d : ℝ) {r : ℝ} (hr : |r| ≤ 1) :
    eaInterpFreeEnergy n β d r 0 =
      eaSingleSiteCavityMean n β d r -
        (1 / 2 : ℝ) * (((n : ℝ) - 1) * (eaEdgeProb d n : ℝ)) * eaInterpCompensator β r := by
  have : MeasurableSingletonClass (SimpleGraph (Fin n)) :=
    measurableSingletonClass_simpleGraph_fin n
  have : MeasurableSingletonClass (Fin n → Bool) := measurableSingletonClass_pi_of_finite
  rw [eaInterpFreeEnergy_def, sub_zero, mul_one, eaUnitMul_zero, eaUnitMul_one,
    eaInterpLogMean_def, SimpleGraph.binomialRandom_zero, integral_dirac]
  have hlog_bot : ∀ (b : Fin n → Fin n → Bool) (J : Sym2 (Fin n) → ℝ)
      (J' : Fin n → Fin n → ℝ) (ξ : Fin n → Fin n → Bool),
      Real.log (eaInterpNormPartition n β r ⊥ b J J' ξ) =
        ∑ u : Fin n, Real.log (singleSiteCavityFactor β r (b u) (J' u) (ξ u)) := fun b J J' ξ ↦ by
    rw [eaInterpNormPartition_bot, Real.log_prod fun u _ ↦
      (singleSiteCavityFactor_pos β hr (b u) (J' u) (ξ u)).ne']
  simp_rw [hlog_bot, integral_const, probReal_univ, one_smul, eaInterpZero_step_xi,
    eaInterpZero_step_J' β hr]
  have hstep3 :
      (∫ b : Fin n → Fin n → Bool,
          ∑ u : Fin n, ∫ J₀ : Fin n → ℝ, ∫ ξ₀ : Fin n → Bool,
            Real.log (singleSiteCavityFactor β r (b u) J₀ ξ₀)
            ∂(Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure)
            ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
          ∂eaCavityBoolMeasure n (eaCavityProb d n)) =
            (n : ℝ) * eaSingleSiteCavityMean n β d r := by
    rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    have hfac : ∀ u : Fin n,
        (∫ b : Fin n → Fin n → Bool, ∫ J₀ : Fin n → ℝ, ∫ ξ₀ : Fin n → Bool,
            Real.log (singleSiteCavityFactor β r (b u) J₀ ξ₀)
            ∂(Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure)
            ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
          ∂eaCavityBoolMeasure n (eaCavityProb d n)) = eaSingleSiteCavityMean n β d r := fun u ↦ by
      rw [eaCavityBoolMeasure_def, eaSingleSiteCavityMean_def]
      exact integral_eval_pi
        (Measure.pi fun _ : Fin n ↦ Ber((true : Bool), false, eaCavityProb d n)) u
        (fun b₀ : Fin n → Bool ↦ ∫ J₀ : Fin n → ℝ, ∫ ξ₀ : Fin n → Bool,
          Real.log ((1 / 2 : ℝ) * ∑ s : Bool, ∏ k : Fin n,
            if b₀ k then 1 + tanhHalf β (J₀ k) * r * isingSpin (ξ₀ k) * isingSpin s else 1)
          ∂(Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure)
          ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1))
        (measurable_of_countable _).aestronglyMeasurable
    rw [Finset.sum_congr rfl fun u _ ↦ hfac u, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hstep3]
  have hnpos : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  field_simp [hnpos]

end InterpEndpoints

end PaperLib.ProbabilityTheory
