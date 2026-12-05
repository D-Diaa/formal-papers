module

public import PaperLib.Probability.StatisticalMechanics.DilutedSpinGlass.InterpolationCarrier

import PaperLib.Probability.StatisticalMechanics.DilutedSpinGlass.FreeEnergySplit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Diluted Edwards–Anderson Replica-Symmetric Guerra Interpolation

Polynomial Guerra interpolation on $G(n, p)$, Mercator bond-increment series, TV decoupling, and
replica square-completion bound for diluted Edwards–Anderson under standard Lean axioms.

## Main results

- `PaperLib.ProbabilityTheory.eaInterpFreeEnergy_one_le_zero_add`: $t = 1$ vs. $t = 0$ bound.

## References

- F. Guerra and F. L. Toninelli (2004), *The high temperature region of the Viana–Bray diluted
  spin glass model*, J. Stat. Phys. 115, 531–555.
- Accompanying 1-to-1 TeX specification (`ReplicaSymmetryInterpolation.tex`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

private abbrev EdgeBool (n : ℕ) := nonDiagPairs (V := Fin n) → Bool

private abbrev CavBool (n : ℕ) := (Fin n × Fin n) → Bool

private abbrev DisorderSpace (n : ℕ) :=
  (Sym2 (Fin n) → ℝ) × (Fin n → Fin n → ℝ) × (Fin n → Fin n → Bool)

private abbrev CavSpace (n : ℕ) := (Fin n → Fin n → ℝ) × (Fin n → Fin n → Bool)

private abbrev DisorderFn (n : ℕ) :=
  (Sym2 (Fin n) → ℝ) → (Fin n → Fin n → ℝ) → (Fin n → Fin n → Bool) → ℝ

private abbrev μJ_meas (n : ℕ) : Measure (Sym2 (Fin n) → ℝ) :=
  treeSpinGlassMeasure (Fin n) (gaussianReal 0 1)

private abbrev μRow (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1

private abbrev μJ'_meas (n : ℕ) : Measure (Fin n → Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μRow n

private abbrev μξ_meas (n : ℕ) : Measure (Fin n → Fin n → Bool) :=
  Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ eaFairBoolMeasure

private abbrev μJ'ξ (n : ℕ) : Measure (CavSpace n) := (μJ'_meas n).prod (μξ_meas n)

private abbrev μDisorder (n : ℕ) : Measure (DisorderSpace n) := (μJ_meas n).prod (μJ'ξ n)

private abbrev toGraph {n : ℕ} (ω : EdgeBool n) : SimpleGraph (Fin n) :=
  (graphEquivBool (Fin n)).symm ω

private abbrev toCav {n : ℕ} (b' : CavBool n) : Fin n → Fin n → Bool :=
  Equiv.curry (Fin n) (Fin n) Bool b'

/-! ### 1. Polynomial interpolation and finite Bernoulli derivatives -/

section BernoulliPoly

private lemma measurableSingletonClass_simpleGraph (V : Type*) [Countable V] :
    MeasurableSingletonClass (SimpleGraph V) where
  measurableSet_singleton G := by
    rw [← SimpleGraph.measurableEmbedding_edgeSet.measurableSet_image, Set.image_singleton]
    exact MeasurableSet.singleton _

private lemma measurableSingletonClass_pi_of_finite {ι α : Type*} [Finite ι]
    [MeasurableSpace α] [MeasurableSingletonClass α] : MeasurableSingletonClass (ι → α) where
  measurableSet_singleton f := by
    rw [show ({f} : Set (ι → α)) = ⋂ i : ι, Function.eval i ⁻¹' {f i} by ext g; simp [funext_iff]]
    exact MeasurableSet.iInter fun i ↦
      (measurableSet_singleton (f i)).preimage (measurable_pi_apply i)

private def wBool {ι : Type*} [Fintype ι] (x : ℝ) (ω : ι → Bool) : ℝ :=
  ∏ i : ι, if ω i then x else 1 - x

private def wBoolMinus {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (x : ℝ)
    (ω : ι → Bool) : ℝ := ∏ j ∈ Finset.univ.erase i, if ω j then x else 1 - x

private def dwBool {ι : Type*} [Fintype ι] [DecidableEq ι] (x x' : ℝ) (ω : ι → Bool) : ℝ :=
  ∑ i : ι, (if ω i then x' else -x') * wBoolMinus i x ω

private lemma wBool_nonneg {ι : Type*} [Fintype ι] {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (ω : ι → Bool) : 0 ≤ wBool x ω :=
  Finset.prod_nonneg fun i _ ↦ by cases ω i <;> simp <;> linarith

private lemma wBoolMinus_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ω : ι → Bool) : 0 ≤ wBoolMinus i x ω :=
  Finset.prod_nonneg fun j _ ↦ by cases ω j <;> simp <;> linarith

private lemma sum_wBool {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ℝ) :
    ∑ ω : ι → Bool, wBool x ω = 1 := by
  simpa [wBool, Fintype.sum_bool] using
    (Fintype.prod_sum fun (_ : ι) (z : Bool) ↦ if z then x else 1 - x).symm

private lemma wBool_eq_ite_mul_wBoolMinus {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (x : ℝ) (ω : ι → Bool) :
    wBool x ω = (if ω i then x else 1 - x) * wBoolMinus i x ω := by
  rw [wBool, wBoolMinus, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]

private lemma wBoolMinus_update {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (x : ℝ)
    (ω : ι → Bool) (b : Bool) : wBoolMinus i x (Function.update ω i b) = wBoolMinus i x ω :=
  Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private lemma sum_bool_split_update {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (f : (ι → Bool) → ℝ) :
    ∑ ω : ι → Bool, f ω =
      ∑ ω₀ : {ω : ι → Bool // ω i = false}, (f (Function.update ω₀.1 i true) + f ω₀.1) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ι → Bool)) (· i = true)]
  have hT : (∑ ω ∈ Finset.univ.filter (fun ω : ι → Bool ↦ ω i = true), f ω) =
      ∑ ω₀ : {ω : ι → Bool // ω i = false}, f (Function.update ω₀.1 i true) :=
    Finset.sum_bij' (fun ω _ ↦ ⟨Function.update ω i false, by simp⟩)
      (fun ω₀ _ ↦ Function.update ω₀.1 i true) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun ω hω ↦ by ext j; by_cases hj : j = i <;> simp [hj, (Finset.mem_filter.mp hω).2])
      (fun ω₀ _ ↦ Subtype.ext <| by ext j; by_cases hj : j = i <;> simp [hj, ω₀.2])
      (fun ω hω ↦ by
        congr 1; ext j; by_cases hj : j = i <;> simp [hj, (Finset.mem_filter.mp hω).2])
  have hF : (∑ ω ∈ Finset.univ.filter (fun ω : ι → Bool ↦ ¬ ω i = true), f ω) =
      ∑ ω₀ : {ω : ι → Bool // ω i = false}, f ω₀.1 :=
    Finset.sum_bij' (fun ω hω ↦ ⟨ω, Bool.eq_false_iff.mpr (Finset.mem_filter.mp hω).2⟩)
      (fun ω₀ _ ↦ ω₀.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun ω₀ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ω₀.2]⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  rw [hT, hF, Finset.sum_add_distrib]

private lemma sum_wBoolMinus {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (x : ℝ) :
    ∑ ω₀ : {ω : ι → Bool // ω i = false}, wBoolMinus i x ω₀.1 = 1 := by
  have h := sum_wBool (ι := ι) x; rw [sum_bool_split_update i (wBool x)] at h
  have hterm (ω₀ : {ω : ι → Bool // ω i = false}) :
      wBool x (Function.update ω₀.1 i true) + wBool x ω₀.1 = wBoolMinus i x ω₀.1 := by
    rw [wBool_eq_ite_mul_wBoolMinus i x (Function.update ω₀.1 i true),
      wBool_eq_ite_mul_wBoolMinus i x ω₀.1, wBoolMinus_update, Function.update_self, ω₀.2]
    simp only [↓reduceIte, Bool.false_eq_true]; ring
  simpa [hterm] using h

private lemma hasDerivAt_wBool {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℝ → ℝ} {s' t : ℝ} (hs : HasDerivAt s s' t) (ω : ι → Bool) :
    HasDerivAt (fun τ ↦ wBool (s τ) ω) (dwBool (s t) s' ω) t := by
  have hprod : HasDerivAt (fun τ ↦ ∏ i ∈ Finset.univ, if ω i then s τ else 1 - s τ)
      (∑ i ∈ Finset.univ, wBoolMinus i (s t) ω • (if ω i then s' else -s')) t :=
    HasDerivAt.fun_finsetProd fun i _ ↦ by
      cases hω : ω i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (hasDerivAt_const t (1 : ℝ)).sub hs |>.congr_deriv (by ring)
      · simp only [↓reduceIte]; exact hs
  exact hprod.congr_deriv (Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, mul_comm, wBoolMinus])

private lemma sum_dwBool_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (x x' : ℝ)
    (g : (ι → Bool) → ℝ) :
    ∑ ω : ι → Bool, dwBool x x' ω * g ω =
      x' * ∑ i : ι, ∑ ω₀ : {ω : ι → Bool // ω i = false},
        wBoolMinus i x ω₀.1 * (g (Function.update ω₀.1 i true) - g ω₀.1) := by
  simp_rw [dwBool, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_bool_split_update i (fun ω ↦ (if ω i then x' else -x') * (wBoolMinus i x ω * g ω)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω₀ _ ↦ ?_
  rw [Function.update_self, ω₀.2, wBoolMinus_update]
  simp only [↓reduceIte, Bool.false_eq_true]; ring

private lemma bernoulliMeasure_real_singleton (p : unitInterval) (z : Bool) :
    (Ber((true : Bool), false, p)).real {z} = if z then (p : ℝ) else 1 - (p : ℝ) := by
  cases z
  · exact (bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false)
      (by simp) rfl).trans (by simp)
  · exact (bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true)
      rfl (by simp)).trans (by simp)

private lemma integral_binomialRandom_eq_sum_wBool {n : ℕ} (pG : unitInterval)
    (h : SimpleGraph (Fin n) → ℝ) :
    ∫ G : SimpleGraph (Fin n), h G ∂SimpleGraph.binomialRandom (Fin n) pG =
      ∑ ω : EdgeBool n, wBool (pG : ℝ) ω * h (toGraph ω) := by
  have : MeasurableSingletonClass (SimpleGraph (Fin n)) := measurableSingletonClass_simpleGraph _
  have : MeasurableSingletonClass (EdgeBool n) := measurableSingletonClass_pi_of_finite
  let _ : Countable (SimpleGraph (Fin n)) := (graphEquivBool (Fin n)).injective.countable
  rw [binomialRandom_eq_map_graphEquivBool pG, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [smul_eq_mul, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  exact congr_arg (· * h (toGraph ω)) (Finset.prod_congr rfl fun e _ ↦ by
    rw [← measureReal_def, bernoulliMeasure_real_singleton])

private lemma integral_eaCavityBoolMeasure_eq_sum_wBool {n : ℕ} (pB : unitInterval)
    (h : (Fin n → Fin n → Bool) → ℝ) :
    ∫ b : Fin n → Fin n → Bool, h b ∂eaCavityBoolMeasure n pB =
      ∑ b' : CavBool n, wBool (pB : ℝ) b' * h (toCav b') := by
  have : MeasurableSingletonClass (Fin n → Bool) := measurableSingletonClass_pi_of_finite
  have : MeasurableSingletonClass (Fin n → Fin n → Bool) := measurableSingletonClass_pi_of_finite
  rw [integral_fintype Integrable.of_finite]
  have hreal (b : Fin n → Fin n → Bool) : (eaCavityBoolMeasure n pB).real {b} =
      ∏ u : Fin n, ∏ k : Fin n, if b u k then (pB : ℝ) else 1 - (pB : ℝ) := by
    rw [eaCavityBoolMeasure_def, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun u _ ↦ ?_; rw [Measure.pi_singleton, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [← measureReal_def, bernoulliMeasure_real_singleton]
  simp_rw [smul_eq_mul, hreal]; rw [← (Equiv.curry (Fin n) (Fin n) Bool).sum_comp]
  exact Finset.sum_congr rfl fun b' _ ↦ by rw [wBool, Fintype.prod_prod_type]; rfl

private def F_log (n : ℕ) (β r : ℝ) (G : SimpleGraph (Fin n)) (b : Fin n → Fin n → Bool) : ℝ :=
  ∫ J : Sym2 (Fin n) → ℝ, ∫ J' : Fin n → Fin n → ℝ, ∫ ξ : Fin n → Fin n → Bool,
    Real.log (eaInterpNormPartition n β r G b J J' ξ) ∂μξ_meas n ∂μJ'_meas n ∂μJ_meas n

private def F_bool (n : ℕ) (β r : ℝ) (ω : EdgeBool n) (b' : CavBool n) : ℝ :=
  F_log n β r (toGraph ω) (toCav b')

private def phiPoly (n : ℕ) (β d r t : ℝ) : ℝ :=
  let p : ℝ := (eaEdgeProb d n : ℝ); let q : ℝ := (eaCavityProb d n : ℝ)
  (1 / (n : ℝ)) * ∑ ω : EdgeBool n, ∑ b' : CavBool n,
    wBool (t * p) ω * wBool ((1 - t) * q) b' * F_bool n β r ω b' -
    (1 / 2 : ℝ) * (1 - t) * (((n : ℝ) - 1) * p) * eaInterpCompensator β r

private lemma phiPoly_eq_eaInterpFreeEnergy {n : ℕ} (β d r : ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    phiPoly n β d r t = eaInterpFreeEnergy n β d r t := by
  have ht1 : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [phiPoly, eaInterpFreeEnergy_def, eaInterpLogMean_def]
  simp_rw [integral_binomialRandom_eq_sum_wBool (eaUnitMul t (eaEdgeProb d n)),
    integral_eaCavityBoolMeasure_eq_sum_wBool (eaUnitMul (1 - t) (eaCavityProb d n)),
    eaUnitMul_coe_of_mem_Icc ht, eaUnitMul_coe_of_mem_Icc ht1]
  congr 2; refine Finset.sum_congr rfl fun ω _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b' _ ↦ by dsimp only [F_bool, F_log]; ring

end BernoulliPoly

/-! ### 2. Mercator Taylor series for log-tanh expectations -/

section MercatorSeries

private lemma pow_even_nonneg (x : ℝ) (m : ℕ) : 0 ≤ x ^ (2 * (m + 1)) := by
  rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _

private lemma pow_even_le_one {x : ℝ} (hx : |x| ≤ 1) (m : ℕ) : x ^ (2 * (m + 1)) ≤ 1 := by
  have hsq : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  rw [pow_mul]; exact pow_le_one₀ (sq_nonneg _) hsq

private def coeffC (β : ℝ) (m : ℕ) : ℝ :=
  (∫ x : ℝ, tanhHalf β x ^ (2 * (m + 1)) ∂gaussianReal 0 1) / (2 * (m + 1) : ℝ)

private def lBeta (β : ℝ) : ℝ :=
  ∫ x : ℝ, -(1 / 2 : ℝ) * Real.log (1 - tanhHalf β x ^ 2) ∂gaussianReal 0 1

private lemma coeffC_nonneg (β : ℝ) (m : ℕ) : 0 ≤ coeffC β m :=
  div_nonneg (integral_nonneg fun x ↦ pow_even_nonneg (tanhHalf β x) m) (by positivity)

private lemma integrable_abs_mul_gaussianReal (β : ℝ) :
    Integrable (fun x : ℝ ↦ |β| * |x|) (gaussianReal 0 1) :=
  ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).norm.const_mul |β|

private lemma integrable_pow_tanhHalf (β : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ tanhHalf β x ^ k) (gaussianReal 0 1) :=
  Integrable.of_bound ((measurable_tanhHalf β).pow_const k).aestronglyMeasurable 1 <|
    ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_tanhHalf_le_one β x)

private lemma integral_odd_pow_tanhHalf (β : ℝ) (m : ℕ) :
    ∫ x : ℝ, tanhHalf β x ^ (2 * m + 1) ∂gaussianReal 0 1 = 0 := by
  have hneg : (gaussianReal (0 : ℝ) 1).map (-id : ℝ → ℝ) = gaussianReal 0 1 := by
    simpa using (gaussianReal_neg (μ := (0 : ℝ)) ⟨aemeasurable_id, by simp⟩).map_eq
  have heq : ∫ x : ℝ, tanhHalf β x ^ (2 * m + 1) ∂gaussianReal 0 1 =
      ∫ x : ℝ, tanhHalf β (-x) ^ (2 * m + 1) ∂gaussianReal 0 1 := by
    conv_lhs => rw [← hneg]
    exact integral_map (measurable_neg.comp measurable_id).aemeasurable
      ((measurable_tanhHalf β).pow_const (2 * m + 1)).aestronglyMeasurable
  have hodd (x : ℝ) : tanhHalf β (-x) ^ (2 * m + 1) = -(tanhHalf β x ^ (2 * m + 1)) := by
    rw [tanhHalf_neg, Odd.neg_pow ⟨m, rfl⟩]
  simp_rw [hodd, integral_neg] at heq; linarith

private lemma abs_log_one_add_tanhHalf_mul_le (β x M : ℝ) (hM : |M| ≤ 1) :
    |Real.log (1 + tanhHalf β x * M)| ≤ |β * x| := by
  have hmul : |tanhHalf β x * M| ≤ |tanhHalf β x| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hM
  have hlo : 1 - |tanhHalf β x| ≤ 1 + tanhHalf β x * M := by linarith [(abs_le.mp hmul).1]
  have hhi : 1 + tanhHalf β x * M ≤ 1 + |tanhHalf β x| := by linarith [(abs_le.mp hmul).2]
  have hpos : 0 < 1 - |tanhHalf β x| := sub_pos.mpr (abs_tanhHalf_lt_one β x)
  have hinv : 1 + |tanhHalf β x| ≤ (1 - |tanhHalf β x|)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hpos]; nlinarith [sq_nonneg (|tanhHalf β x|)]
  have hlog_lo := Real.log_le_log hpos hlo
  have hlog_hi := (Real.log_le_log (lt_of_lt_of_le hpos hlo) hhi).trans
    ((Real.log_le_log (by positivity) hinv).trans_eq (Real.log_inv _))
  rw [abs_le]; have hb := neg_log_one_sub_abs_tanhHalf_le β x; constructor <;> linarith

private lemma integral_log_one_add_tanhHalf_mul_gaussianReal (β M : ℝ) (hM : |M| ≤ 1) :
    ∫ x : ℝ, Real.log (1 + tanhHalf β x * M) ∂gaussianReal 0 1 =
      - ∑' m : ℕ, coeffC β m * M ^ (2 * (m + 1)) := by
  let f (k : ℕ) (x : ℝ) : ℝ := (-tanhHalf β x * M) ^ (k + 1) / ((k : ℝ) + 1)
  let S (N : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range N, f k x
  have hmeas_S (N : ℕ) : AEStronglyMeasurable (S N) (gaussianReal 0 1) :=
    (Finset.measurable_sum (Finset.range N) fun k _ ↦ (((measurable_tanhHalf β).neg.mul
      measurable_const).pow_const (k + 1)).div_const _).aestronglyMeasurable
  have hbound (N : ℕ) : ∀ᵐ x ∂gaussianReal 0 1, ‖S N x‖ ≤ |β| * |x| := ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs]
    have hhs := Real.hasSum_pow_div_log_of_abs_lt_one (x := |tanhHalf β x|)
      (by rw [abs_abs]; exact abs_tanhHalf_lt_one β x)
    calc |S N x| ≤ ∑ k ∈ Finset.range N, |f k x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, |tanhHalf β x| ^ (k + 1) / ((k : ℝ) + 1) :=
          Finset.sum_le_sum fun k _ ↦ by
            simp only [f, abs_div, abs_pow, abs_mul, abs_neg]
            rw [abs_of_pos (show (0 : ℝ) < (k : ℝ) + 1 by positivity)]
            gcongr; exact mul_le_of_le_one_right (abs_nonneg _) hM
      _ ≤ -Real.log (1 - |tanhHalf β x|) := (hhs.summable.sum_le_tsum (Finset.range N) fun k _ ↦
          div_nonneg (pow_nonneg (abs_nonneg _) _) (by positivity)).trans_eq hhs.tsum_eq
      _ ≤ |β| * |x| := (neg_log_one_sub_abs_tanhHalf_le β x).trans_eq (abs_mul β x)
  have hlim : ∀ᵐ x ∂gaussianReal 0 1,
      Tendsto (fun N ↦ S N x) atTop (𝓝 (-Real.log (1 + tanhHalf β x * M))) :=
    ae_of_all _ fun x ↦ by
      have hhs := Real.hasSum_pow_div_log_of_abs_lt_one (x := -tanhHalf β x * M) (by
        rw [abs_mul, abs_neg]
        exact (mul_le_of_le_one_right (abs_nonneg _) hM).trans_lt (abs_tanhHalf_lt_one β x))
      rw [show 1 - (-tanhHalf β x * M) = 1 + tanhHalf β x * M by ring] at hhs
      exact hhs.tendsto_sum_nat
  have htend := tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ |β| * |x|) hmeas_S
    (integrable_abs_mul_gaussianReal β) hbound hlim
  have heval (K : ℕ) : ∫ x : ℝ, S (2 * K) x ∂gaussianReal 0 1 =
      ∑ m ∈ Finset.range K, coeffC β m * M ^ (2 * (m + 1)) := by
    have hfk (k : ℕ) : f k = fun x ↦
        ((-1 : ℝ) ^ (k + 1) * M ^ (k + 1) / ((k : ℝ) + 1)) * tanhHalf β x ^ (k + 1) :=
      funext fun x ↦ by
        dsimp only [f]
        rw [show -tanhHalf β x * M = (-1 : ℝ) * M * tanhHalf β x by ring, mul_pow, mul_pow]; ring
    simp only [S]; rw [integral_finsetSum (Finset.range (2 * K)) fun k _ ↦ by
      rw [hfk k]; exact (integrable_pow_tanhHalf β (k + 1)).const_mul _]
    induction K with
    | zero => simp
    | succ K ih =>
      rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, hfk (2 * K), integral_const_mul, integral_odd_pow_tanhHalf, mul_zero, add_zero,
        hfk (2 * K + 1), Even.neg_one_pow ⟨K + 1, by ring⟩, one_mul, integral_const_mul, coeffC,
        show 2 * K + 1 + 1 = 2 * (K + 1) by ring]
      push_cast; ring
  have htend2 : Tendsto (fun K : ℕ ↦ ∑ m ∈ Finset.range K, coeffC β m * M ^ (2 * (m + 1)))
      atTop (𝓝 (∫ x : ℝ, -Real.log (1 + tanhHalf β x * M) ∂gaussianReal 0 1)) :=
    (htend.comp ((Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩) :
      Tendsto (fun K : ℕ ↦ 2 * K) atTop atTop)).congr fun K ↦ heval K
  have hts := ((hasSum_iff_tendsto_nat_of_nonneg
    (fun m ↦ mul_nonneg (coeffC_nonneg β m) (pow_even_nonneg M m)) _).mpr htend2).tsum_eq
  rw [integral_neg] at hts; linarith

private lemma hasSum_coeffC_mul_pow_four (β : ℝ) {r : ℝ} (hr : |r| ≤ 1) :
    HasSum (fun m : ℕ ↦ coeffC β m * r ^ (4 * (m + 1))) (-eaInterpCompensator β r) := by
  let f (m : ℕ) (x : ℝ) : ℝ := (tanhHalf β x * r ^ 2) ^ (2 * (m + 1)) / (2 * (m + 1) : ℝ)
  let S (N : ℕ) (x : ℝ) : ℝ := ∑ m ∈ Finset.range N, f m x
  have hmeas_S (N : ℕ) : AEStronglyMeasurable (S N) (gaussianReal 0 1) :=
    (Finset.measurable_sum (Finset.range N) fun m _ ↦ (((measurable_tanhHalf β).mul
      measurable_const).pow_const (2 * (m + 1))).div_const _).aestronglyMeasurable
  have hr2 : r ^ 2 ≤ 1 := by rw [← sq_abs] at *; nlinarith [abs_nonneg r]
  have hbound (N : ℕ) : ∀ᵐ x ∂gaussianReal 0 1, ‖S N x‖ ≤ |β| * |x| := ae_of_all _ fun x ↦ by
    have hhs := hasSum_pow_div_neg_half_log_one_sub_sq (abs_tanhHalf_lt_one β x)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun m _ ↦
      div_nonneg (pow_even_nonneg _ m) (by positivity))]
    calc S N x ≤ ∑ m ∈ Finset.range N, tanhHalf β x ^ (2 * (m + 1)) / (2 * (m + 1) : ℝ) :=
          Finset.sum_le_sum fun m _ ↦ div_le_div_of_nonneg_right (by
            rw [mul_pow]; exact mul_le_of_le_one_right (pow_even_nonneg _ m)
              (pow_le_one₀ (sq_nonneg _) hr2)) (by positivity)
      _ ≤ -((1 / 2 : ℝ) * Real.log (1 - tanhHalf β x ^ 2)) :=
          (hhs.summable.sum_le_tsum (Finset.range N) fun m _ ↦
            div_nonneg (pow_even_nonneg _ m) (by positivity)).trans_eq hhs.tsum_eq
      _ ≤ |β| * |x| := (neg_half_log_one_sub_tanhHalf_sq_le β x).trans_eq (abs_mul β x)
  have hlim : ∀ᵐ x ∂gaussianReal 0 1, Tendsto (fun N ↦ S N x) atTop
      (𝓝 (-((1 / 2 : ℝ) * Real.log (1 - (tanhHalf β x * r ^ 2) ^ 2)))) :=
    ae_of_all _ fun x ↦ (hasSum_pow_div_neg_half_log_one_sub_sq (by
      rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
      exact (mul_le_of_le_one_right (abs_nonneg _) hr2).trans_lt
        (abs_tanhHalf_lt_one β x))).tendsto_sum_nat
  have htend := tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ |β| * |x|) hmeas_S
    (integrable_abs_mul_gaussianReal β) hbound hlim
  have heval (N : ℕ) : ∫ x : ℝ, S N x ∂gaussianReal 0 1 =
      ∑ m ∈ Finset.range N, coeffC β m * r ^ (4 * (m + 1)) := by
    have hfm (m : ℕ) : f m = fun x ↦
        (r ^ (4 * (m + 1)) / (2 * (m + 1) : ℝ)) * tanhHalf β x ^ (2 * (m + 1)) := funext fun x ↦ by
      simp only [f, mul_pow, show (r ^ 2) ^ (2 * (m + 1)) = r ^ (4 * (m + 1)) by
        rw [← pow_mul]; ring_nf]; ring
    simp only [S]; rw [integral_finsetSum (Finset.range N) fun m _ ↦ by
      rw [hfm m]; exact (integrable_pow_tanhHalf β (2 * (m + 1))).const_mul _]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [hfm m, integral_const_mul, coeffC]; ring
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun m ↦ mul_nonneg (coeffC_nonneg β m) (by
    rw [show 4 * (m + 1) = 2 * (2 * (m + 1)) by ring, pow_mul]
    exact pow_nonneg (sq_nonneg _) _)) _).mpr ?_
  rw [eaInterpCompensator_def, ← integral_neg]; exact htend.congr fun N ↦ heval N

private lemma summable_coeffC (β : ℝ) : Summable (coeffC β) := by
  simpa using (hasSum_coeffC_mul_pow_four β (r := 1) (by norm_num)).summable

end MercatorSeries

/-! ### 3. Edge and cavity increments of the interpolating log-partition function -/

section BondIncrements

private def edgeExpect (n : ℕ) (β r : ℝ) (G : SimpleGraph (Fin n)) (b : Fin n → Fin n → Bool)
    (J : Sym2 (Fin n) → ℝ) (J' : Fin n → Fin n → ℝ) (ξ : Fin n → Fin n → Bool)
    (e₀ : Sym2 (Fin n)) : ℝ :=
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  ((2 : ℝ)⁻¹ ^ n * ∑ σ : Fin n → Bool,
    (∏ e ∈ G.edgeFinset, (1 + tanhHalf β (J e) * edgeSpinProd σ e)) *
      eaCavityWeight β r b J' ξ σ * edgeSpinProd σ e₀) /
    eaInterpNormPartition n β r G b J J' ξ

private def spinExpect (n : ℕ) (β r : ℝ) (G : SimpleGraph (Fin n)) (b : Fin n → Fin n → Bool)
    (J : Sym2 (Fin n) → ℝ) (J' : Fin n → Fin n → ℝ) (ξ : Fin n → Fin n → Bool)
    (u : Fin n) : ℝ :=
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  ((2 : ℝ)⁻¹ ^ n * ∑ σ : Fin n → Bool,
    (∏ e ∈ G.edgeFinset, (1 + tanhHalf β (J e) * edgeSpinProd σ e)) *
      eaCavityWeight β r b J' ξ σ * isingSpin (σ u)) /
    eaInterpNormPartition n β r G b J J' ξ

private lemma edgeFactor_pos {n : ℕ} (β x : ℝ) (σ : Fin n → Bool) (e : Sym2 (Fin n)) :
    0 < 1 + tanhHalf β x * edgeSpinProd σ e := by
  have h1 : |tanhHalf β x * edgeSpinProd σ e| < 1 := by
    rw [abs_mul, abs_edgeSpinProd, mul_one]; exact abs_tanhHalf_lt_one β x
  linarith [(abs_lt.mp h1).1]

private lemma abs_expect_le_one_of_abs_spin {n : ℕ} (β : ℝ) {r : ℝ} (hr : |r| ≤ 1)
    (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] (b : Fin n → Fin n → Bool)
    (J : Sym2 (Fin n) → ℝ) (J' : Fin n → Fin n → ℝ) (ξ : Fin n → Fin n → Bool)
    (s : (Fin n → Bool) → ℝ) (hs : ∀ σ, |s σ| = 1) :
    |((2 : ℝ)⁻¹ ^ n * ∑ σ : Fin n → Bool,
      (∏ e ∈ G.edgeFinset, (1 + tanhHalf β (J e) * edgeSpinProd σ e)) *
        eaCavityWeight β r b J' ξ σ * s σ) /
      eaInterpNormPartition n β r G b J J' ξ| ≤ 1 := by
  have hZpos := eaInterpNormPartition_pos n β hr G b J J' ξ
  rw [abs_div, abs_of_pos hZpos, div_le_one hZpos, abs_mul, abs_of_nonneg (by positivity),
    eaInterpNormPartition_def]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq
    (Finset.sum_congr rfl fun σ _ ↦ ?_)) (by positivity)
  have hnn : 0 ≤ (∏ e ∈ G.edgeFinset, (1 + tanhHalf β (J e) * edgeSpinProd σ e)) *
      eaCavityWeight β r b J' ξ σ :=
    mul_nonneg (Finset.prod_nonneg fun e _ ↦ (edgeFactor_pos β (J e) σ e).le)
      (eaCavityWeight_pos β hr b J' ξ σ).le
  rw [abs_mul, hs σ, mul_one, abs_of_nonneg hnn]

private lemma abs_edgeExpect_le_one (n : ℕ) (β : ℝ) {r : ℝ} (hr : |r| ≤ 1)
    (G : SimpleGraph (Fin n)) (b : Fin n → Fin n → Bool) (J : Sym2 (Fin n) → ℝ)
    (J' : Fin n → Fin n → ℝ) (ξ : Fin n → Fin n → Bool) (e₀ : Sym2 (Fin n)) :
    |edgeExpect n β r G b J J' ξ e₀| ≤ 1 :=
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  abs_expect_le_one_of_abs_spin β hr G b J J' ξ (fun σ ↦ edgeSpinProd σ e₀)
    (abs_edgeSpinProd · e₀)

private lemma abs_spinExpect_le_one (n : ℕ) (β : ℝ) {r : ℝ} (hr : |r| ≤ 1)
    (G : SimpleGraph (Fin n)) (b : Fin n → Fin n → Bool) (J : Sym2 (Fin n) → ℝ)
    (J' : Fin n → Fin n → ℝ) (ξ : Fin n → Fin n → Bool) (u : Fin n) :
    |spinExpect n β r G b J J' ξ u| ≤ 1 :=
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  abs_expect_le_one_of_abs_spin β hr G b J J' ξ (fun σ ↦ isingSpin (σ u))
    (fun σ ↦ abs_isingSpin (σ u))

private lemma measurable_boltzmannWeight_of {α : Type*} [MeasurableSpace α] (n : ℕ) (β r : ℝ)
    (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] (b : Fin n → Fin n → Bool) (σ : Fin n → Bool)
    {fJ : α → Sym2 (Fin n) → ℝ} {fJ' : α → Fin n → Fin n → ℝ} {fξ : α → Fin n → Fin n → Bool}
    (hJ : Measurable fJ) (hJ' : Measurable fJ') (hξ : Measurable fξ) :
    Measurable fun a ↦ (∏ e ∈ G.edgeFinset, (1 + tanhHalf β (fJ a e) * edgeSpinProd σ e)) *
      eaCavityWeight β r b (fJ' a) (fξ a) σ := by
  simp_rw [eaCavityWeight_def]
  refine (Finset.measurable_prod G.edgeFinset fun e _ ↦ measurable_const.add
    (((measurable_tanhHalf β).comp ((measurable_pi_apply e).comp hJ)).mul
      measurable_const)).mul
    (Finset.measurable_prod Finset.univ fun u _ ↦
      Finset.measurable_prod Finset.univ fun k _ ↦ ?_)
  by_cases hbuk : b u k
  · simp only [hbuk, ↓reduceIte]
    have h1 := (measurable_tanhHalf β).comp ((measurable_pi_apply k).comp
      ((measurable_pi_apply u).comp hJ'))
    have h2 := (measurable_of_countable isingSpin).comp ((measurable_pi_apply k).comp
      ((measurable_pi_apply u).comp hξ))
    exact measurable_const.add (((h1.mul measurable_const).mul h2).mul measurable_const)
  · simp only [hbuk]; exact measurable_const

private lemma measurable_expect_of {α : Type*} [MeasurableSpace α] (n : ℕ) (β r : ℝ)
    (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] (b : Fin n → Fin n → Bool)
    (s : (Fin n → Bool) → ℝ) {fJ : α → Sym2 (Fin n) → ℝ} {fJ' : α → Fin n → Fin n → ℝ}
    {fξ : α → Fin n → Fin n → Bool}
    (hJ : Measurable fJ) (hJ' : Measurable fJ') (hξ : Measurable fξ) :
    Measurable fun a ↦ ((2 : ℝ)⁻¹ ^ n * ∑ σ : Fin n → Bool,
      (∏ e ∈ G.edgeFinset, (1 + tanhHalf β (fJ a e) * edgeSpinProd σ e)) *
        eaCavityWeight β r b (fJ' a) (fξ a) σ * s σ) /
      eaInterpNormPartition n β r G b (fJ a) (fJ' a) (fξ a) := by
  have hbw (σ : Fin n → Bool) := measurable_boltzmannWeight_of n β r G b σ hJ hJ' hξ
  have hZ : Measurable fun a ↦ eaInterpNormPartition n β r G b (fJ a) (fJ' a) (fξ a) := by
    simp_rw [eaInterpNormPartition_def]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun σ _ ↦ hbw σ)
  exact (measurable_const.mul
    (Finset.measurable_sum Finset.univ fun σ _ ↦ (hbw σ).mul measurable_const)).div hZ

private lemma measurable_edgeExpect (n : ℕ) (β r : ℝ) (G : SimpleGraph (Fin n))
    (b : Fin n → Fin n → Bool) (e₀ : Sym2 (Fin n)) :
    Measurable fun p : DisorderSpace n ↦ edgeExpect n β r G b p.1 p.2.1 p.2.2 e₀ :=
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  measurable_expect_of n β r G b (fun σ ↦ edgeSpinProd σ e₀)
    measurable_fst (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)

private lemma measurable_spinExpect (n : ℕ) (β r : ℝ) (G : SimpleGraph (Fin n))
    (b : Fin n → Fin n → Bool) (u : Fin n) :
    Measurable fun p : DisorderSpace n ↦ spinExpect n β r G b p.1 p.2.1 p.2.2 u :=
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  measurable_expect_of n β r G b (fun σ ↦ isingSpin (σ u))
    measurable_fst (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)

private lemma measurable_edgeExpect_J (n : ℕ) (β r : ℝ) (G : SimpleGraph (Fin n))
    (b : Fin n → Fin n → Bool) (J : Sym2 (Fin n) → ℝ) (e₀ : Sym2 (Fin n)) :
    Measurable fun q : CavSpace n ↦ edgeExpect n β r G b J q.1 q.2 e₀ :=
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  measurable_expect_of n β r G b (fun σ ↦ edgeSpinProd σ e₀)
    measurable_const measurable_fst measurable_snd

private lemma measurable_spinExpect_J (n : ℕ) (β r : ℝ) (G : SimpleGraph (Fin n))
    (b : Fin n → Fin n → Bool) (J : Sym2 (Fin n) → ℝ) (u : Fin n) :
    Measurable fun q : CavSpace n ↦ spinExpect n β r G b J q.1 q.2 u :=
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  measurable_expect_of n β r G b (fun σ ↦ isingSpin (σ u))
    measurable_const measurable_fst measurable_snd

private def expectDisorder (n : ℕ) (H : DisorderFn n) : ℝ :=
  ∫ p : DisorderSpace n, H p.1 p.2.1 p.2.2 ∂μDisorder n

private lemma integrable_tsum_bounded {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (a : ℕ → ℝ) (ha0 : ∀ m, 0 ≤ a m) (ha_sum : Summable a)
    (H : ℕ → α → ℝ) (hH_meas : ∀ m, Measurable (H m))
    (hH_bdd : ∀ m x, 0 ≤ H m x ∧ H m x ≤ 1) :
    Integrable (fun x : α ↦ ∑' m : ℕ, a m * H m x) μ := by
  have hpt : ∀ x : α, Summable (fun m : ℕ ↦ a m * H m x) := fun x ↦
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (ha0 m) (hH_bdd m x).1)
      (fun m ↦ mul_le_of_le_one_right (ha0 m) (hH_bdd m x).2) ha_sum
  have haes : AEStronglyMeasurable (fun x : α ↦ ∑' m : ℕ, a m * H m x) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ (Finset.measurable_sum (Finset.range N) fun m _ ↦
        measurable_const.mul (hH_meas m)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ (hpt x).hasSum.tendsto_sum_nat)
  refine Integrable.of_bound haes (∑' m : ℕ, a m) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (tsum_nonneg fun m ↦ mul_nonneg (ha0 m) (hH_bdd m x).1)]
  exact (hpt x).tsum_le_tsum (fun m ↦ mul_le_of_le_one_right (ha0 m) (hH_bdd m x).2) ha_sum

private lemma expectDisorder_neg_tsum (n : ℕ) (a : ℕ → ℝ) (ha0 : ∀ m, 0 ≤ a m)
    (ha_sum : Summable a) (H : ℕ → DisorderFn n)
    (hH_meas : ∀ m, Measurable fun p : DisorderSpace n ↦ H m p.1 p.2.1 p.2.2)
    (hH_bdd : ∀ m J J' ξ, 0 ≤ H m J J' ξ ∧ H m J J' ξ ≤ 1) :
    (∫ J : Sym2 (Fin n) → ℝ,
        ∫ q : CavSpace n, (- ∑' m : ℕ, a m * H m J q.1 q.2) ∂μJ'ξ n ∂μJ_meas n) =
      - ∑' m : ℕ, a m * expectDisorder n (H m) := by
  let F_m (m : ℕ) (p : DisorderSpace n) : ℝ := a m * H m p.1 p.2.1 p.2.2
  have hF_le (m : ℕ) (p : DisorderSpace n) : ‖F_m m p‖ ≤ a m := by
    rw [Real.norm_of_nonneg (mul_nonneg (ha0 m) (hH_bdd m p.1 p.2.1 p.2.2).1)]
    exact mul_le_of_le_one_right (ha0 m) (hH_bdd m p.1 p.2.1 p.2.2).2
  have hF_int (m : ℕ) : Integrable (F_m m) (μDisorder n) :=
    Integrable.of_bound (measurable_const.mul (hH_meas m)).aestronglyMeasurable (a m)
      (ae_of_all _ (hF_le m))
  have hF_sum : Summable fun m : ℕ ↦ ∫ p, ‖F_m m p‖ ∂(μDisorder n) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun m ↦ (integral_mono (hF_int m).norm (integrable_const (a m)) (hF_le m)).trans
        (by simp)) ha_sum
  have htsum_int := integrable_tsum_bounded (μDisorder n) a ha0 ha_sum
    (fun m p ↦ H m p.1 p.2.1 p.2.2) hH_meas (fun m p ↦ hH_bdd m p.1 p.2.1 p.2.2)
  rw [← integral_prod (fun p ↦ -∑' m : ℕ, F_m m p) htsum_int.neg, integral_neg,
    ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  exact congr_arg Neg.neg (tsum_congr fun m ↦ integral_const_mul _ _)

private lemma abs_log_eaInterpNormPartition_le (n : ℕ) (β : ℝ) {r : ℝ} (hr : |r| ≤ 1)
    (G : SimpleGraph (Fin n)) [Fintype G.edgeSet] (b : Fin n → Fin n → Bool)
    (J : Sym2 (Fin n) → ℝ) (J' : Fin n → Fin n → ℝ) (ξ : Fin n → Fin n → Bool) :
    |Real.log (eaInterpNormPartition n β r G b J J' ξ)| ≤
      ((G.edgeFinset.card + n * n : ℕ) : ℝ) * Real.log 2 +
        (∑ e ∈ G.edgeFinset, |β| * |J e|) + ∑ v : Fin n, ∑ k : Fin n, |β| * |J' v k| := by
  have hlo := prod_exp_neg_abs_le_eaInterpNormPartition n β hr G b J J' ξ
  have hlo_pos : 0 < (∏ e ∈ G.edgeFinset, Real.exp (-|β * J e|)) *
      (∏ v : Fin n, ∏ k : Fin n, Real.exp (-|β * J' v k|)) := by positivity
  have h1 := Real.log_le_log hlo_pos hlo
  have h2 := Real.log_le_log (hlo_pos.trans_le hlo)
    (eaInterpNormPartition_le_two_pow n β hr G b J J' ξ)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_prod fun _ _ ↦ (Real.exp_pos _).ne',
    Real.log_prod fun _ _ ↦ (Finset.prod_pos fun _ _ ↦ Real.exp_pos _).ne'] at h1
  simp only [Real.log_prod (fun _ _ ↦ (Real.exp_pos _).ne'), Real.log_exp,
    Finset.sum_neg_distrib, abs_mul] at h1
  rw [Real.log_pow] at h2
  have hnn1 : 0 ≤ ((G.edgeFinset.card + n * n : ℕ) : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hnn2 : 0 ≤ ∑ e ∈ G.edgeFinset, |β| * |J e| := by positivity
  have hnn3 : 0 ≤ ∑ v : Fin n, ∑ k : Fin n, |β| * |J' v k| := by positivity
  rw [abs_le]; constructor <;> linarith

private lemma integrable_abs_mul_gaussian_eval {ι : Type*} [Fintype ι] (β : ℝ) (i : ι) :
    Integrable (fun x : ι → ℝ ↦ |β| * |x i|) (Measure.pi fun _ : ι ↦ gaussianReal 0 1) := by
  simpa [Function.comp_def] using
    (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).integrable_comp_of_integrable
      (integrable_abs_mul_gaussianReal β)

private lemma integrable_log_eaInterpNormPartition_J'xi (n : ℕ) (β : ℝ) {r : ℝ} (hr : |r| ≤ 1)
    (G : SimpleGraph (Fin n)) (b : Fin n → Fin n → Bool) (J : Sym2 (Fin n) → ℝ) :
    Integrable (fun q : CavSpace n ↦
      Real.log (eaInterpNormPartition n β r G b J q.1 q.2)) (μJ'ξ n) := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hint_J' (u k : Fin n) :
      Integrable (fun J' : Fin n → Fin n → ℝ ↦ |β| * |J' u k|) (μJ'_meas n) := by
    simpa [Function.comp_def] using
      (measurePreserving_eval (fun _ : Fin n ↦ μRow n) u).integrable_comp_of_integrable
        (integrable_abs_mul_gaussian_eval β k)
  have hmeas : Measurable fun q : CavSpace n ↦
      Real.log (eaInterpNormPartition n β r G b J q.1 q.2) :=
    ((measurable_eaInterpNormPartition n β r G b).comp
      (measurable_const.prodMk measurable_id)).log
  have hmaj : Integrable (fun q : CavSpace n ↦
      ((G.edgeFinset.card + n * n : ℕ) : ℝ) * Real.log 2 + (∑ e ∈ G.edgeFinset, |β| * |J e|) +
        ∑ u : Fin n, ∑ k : Fin n, |β| * |q.1 u k|) (μJ'ξ n) :=
    ((integrable_const _).add (integrable_const _)).add
      ((integrable_finsetSum Finset.univ fun u _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ hint_J' u k).comp_fst (μξ_meas n))
  exact hmaj.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ⟨J', ξ⟩ ↦ by
    rw [Real.norm_eq_abs]; exact abs_log_eaInterpNormPartition_le n β hr G b J J' ξ)

private lemma integrable_log_eaInterpNormPartition_J (n : ℕ) (β : ℝ) {r : ℝ} (hr : |r| ≤ 1)
    (G : SimpleGraph (Fin n)) (b : Fin n → Fin n → Bool) :
    Integrable (fun J : Sym2 (Fin n) → ℝ ↦ ∫ J' : Fin n → Fin n → ℝ,
      ∫ ξ : Fin n → Fin n → Bool,
        Real.log (eaInterpNormPartition n β r G b J J' ξ) ∂μξ_meas n ∂μJ'_meas n)
      (μJ_meas n) :=
  (integrable_log_eaInterpNormPartition n β hr G b).integral_prod_left.congr
    (ae_of_all _ fun J ↦ integral_prod
      (fun q : CavSpace n ↦ Real.log (eaInterpNormPartition n β r G b J q.1 q.2))
      (integrable_log_eaInterpNormPartition_J'xi n β hr G b J))

private lemma integral_gaussian_integral_log_one_add {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (β : ℝ) (M : α → ℝ)
    (hM_meas : Measurable M) (hM_bdd : ∀ a, |M a| ≤ 1) :
    (∫ x : ℝ, ∫ a : α, Real.log (1 + tanhHalf β x * M a) ∂μ ∂gaussianReal 0 1) =
      ∫ a : α, (- ∑' m : ℕ, coeffC β m * M a ^ (2 * (m + 1))) ∂μ := by
  have hmeas_prod : Measurable fun z : ℝ × α ↦ Real.log (1 + tanhHalf β z.1 * M z.2) :=
    (measurable_const.add
      (((measurable_tanhHalf β).comp measurable_fst).mul (hM_meas.comp measurable_snd))).log
  have hint_prod : Integrable (fun z : ℝ × α ↦ Real.log (1 + tanhHalf β z.1 * M z.2))
      ((gaussianReal 0 1).prod μ) :=
    ((integrable_abs_mul_gaussianReal β).comp_fst μ).mono' hmeas_prod.aestronglyMeasurable
      (ae_of_all _ fun ⟨x, a⟩ ↦ by
        rw [Real.norm_eq_abs, ← abs_mul β x]
        exact abs_log_one_add_tanhHalf_mul_le β x (M a) (hM_bdd a))
  rw [integral_integral_swap hint_prod]
  exact integral_congr_ae (ae_of_all _ fun a ↦
    integral_log_one_add_tanhHalf_mul_gaussianReal β (M a) (hM_bdd a))

private lemma graphEquivBool_symm_update_edgeFinset {n : ℕ}
    (ω₀ : EdgeBool n) (e₀ : nonDiagPairs (V := Fin n)) (hω : ω₀ e₀ = false)
    [Fintype (toGraph ω₀).edgeSet]
    [Fintype (toGraph (Function.update ω₀ e₀ true)).edgeSet] :
    e₀.1 ∉ (toGraph ω₀).edgeFinset ∧
      (toGraph (Function.update ω₀ e₀ true)).edgeFinset =
        insert e₀.1 (toGraph ω₀).edgeFinset := by
  have hnot : e₀.1 ∉ (toGraph ω₀).edgeFinset := by
    rw [SimpleGraph.mem_edgeFinset, mem_edgeSet_graphEquivBool_symm]
    rintro ⟨_, htrue⟩; exact absurd (hω.symm.trans htrue) Bool.false_ne_true
  refine ⟨hnot, Finset.ext fun e ↦ ?_⟩
  rw [Finset.mem_insert, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset,
    mem_edgeSet_graphEquivBool_symm, mem_edgeSet_graphEquivBool_symm]
  constructor
  · rintro ⟨h, hupd⟩; by_cases he : e = e₀.1
    · exact Or.inl he
    · exact Or.inr ⟨h, by
        rwa [Function.update_of_ne (fun hsub ↦ he (congrArg Subtype.val hsub))] at hupd⟩
  · rintro (rfl | ⟨h, htrue⟩)
    · exact ⟨e₀.2, by simp⟩
    · by_cases he : e = e₀.1
      · subst he; exact ⟨e₀.2, by simp⟩
      · exact ⟨h, by
          rwa [Function.update_of_ne (fun hsub ↦ he (congrArg Subtype.val hsub))]⟩

private lemma edgeExpect_update_J_eq {n : ℕ} (β r : ℝ) (G₀ : SimpleGraph (Fin n))
    [Fintype G₀.edgeSet] {e₀ : Sym2 (Fin n)} (he₀ : e₀ ∉ G₀.edgeFinset)
    (b : Fin n → Fin n → Bool) (J : Sym2 (Fin n) → ℝ) (x : ℝ)
    (J' : Fin n → Fin n → ℝ) (ξ : Fin n → Fin n → Bool) :
    edgeExpect n β r G₀ b (Function.update J e₀ x) J' ξ e₀ =
      edgeExpect n β r G₀ b J J' ξ e₀ := by
  let _ : Fintype G₀.edgeSet := Fintype.ofFinite G₀.edgeSet
  have he₀' : e₀ ∉ (@SimpleGraph.edgeFinset (Fin n) G₀ (Fintype.ofFinite G₀.edgeSet)) := by
    simpa [SimpleGraph.mem_edgeFinset] using he₀
  have hupd (σ : Fin n → Bool) :
      (∏ e ∈ (@SimpleGraph.edgeFinset (Fin n) G₀ (Fintype.ofFinite G₀.edgeSet)),
        (1 + tanhHalf β (Function.update J e₀ x e) * edgeSpinProd σ e)) =
      ∏ e ∈ (@SimpleGraph.edgeFinset (Fin n) G₀ (Fintype.ofFinite G₀.edgeSet)),
        (1 + tanhHalf β (J e) * edgeSpinProd σ e) :=
    Finset.prod_congr rfl fun e he ↦ by
      rw [Function.update_of_ne (fun h ↦ he₀' (by subst h; exact he))]
  rw [edgeExpect, edgeExpect, eaInterpNormPartition_def, eaInterpNormPartition_def]
  simp_rw [hupd]

private lemma integral_edge_diff_gaussian (n : ℕ) (β : ℝ) {r : ℝ} (hr : |r| ≤ 1)
    (ω₀ : EdgeBool n) (e₀ : nonDiagPairs (V := Fin n)) (hω : ω₀ e₀ = false)
    (b : Fin n → Fin n → Bool) (J : Sym2 (Fin n) → ℝ) :
    (∫ x : ℝ, (∫ J' : Fin n → Fin n → ℝ, ∫ ξ : Fin n → Fin n → Bool,
          Real.log (eaInterpNormPartition n β r (toGraph (Function.update ω₀ e₀ true)) b
            (Function.update J e₀.1 x) J' ξ) ∂μξ_meas n ∂μJ'_meas n -
        ∫ J' : Fin n → Fin n → ℝ, ∫ ξ : Fin n → Fin n → Bool,
          Real.log (eaInterpNormPartition n β r (toGraph ω₀) b
            (Function.update J e₀.1 x) J' ξ) ∂μξ_meas n ∂μJ'_meas n) ∂gaussianReal 0 1) =
      ∫ q : CavSpace n, (- ∑' m : ℕ, coeffC β m *
        edgeExpect n β r (toGraph ω₀) b J q.1 q.2 e₀.1 ^ (2 * (m + 1))) ∂μJ'ξ n := by
  let G₀ := toGraph ω₀; let G₁ := toGraph (Function.update ω₀ e₀ true)
  let _ : Fintype G₀.edgeSet := Fintype.ofFinite _; let _ : Fintype G₁.edgeSet := Fintype.ofFinite _
  obtain ⟨hnot, hins⟩ := graphEquivBool_symm_update_edgeFinset ω₀ e₀ hω
  have hinner (x : ℝ) : (∫ J', ∫ ξ, Real.log (eaInterpNormPartition n β r G₁ b
          (Function.update J e₀.1 x) J' ξ) ∂μξ_meas n ∂μJ'_meas n -
        ∫ J', ∫ ξ, Real.log (eaInterpNormPartition n β r G₀ b
          (Function.update J e₀.1 x) J' ξ) ∂μξ_meas n ∂μJ'_meas n) =
      ∫ q : CavSpace n,
        Real.log (1 + tanhHalf β x * edgeExpect n β r G₀ b J q.1 q.2 e₀.1) ∂μJ'ξ n := by
    let Jx := Function.update J e₀.1 x
    have h1 := integrable_log_eaInterpNormPartition_J'xi n β hr G₁ b Jx
    have h0 := integrable_log_eaInterpNormPartition_J'xi n β hr G₀ b Jx
    rw [← integral_prod _ h1, ← integral_prod _ h0, ← integral_sub h1 h0]
    refine integral_congr_ae (ae_of_all _ fun ⟨J', ξ⟩ ↦ ?_); dsimp only
    have hZ0pos := eaInterpNormPartition_pos n β hr G₀ b Jx J' ξ
    have hupdZ : eaInterpNormPartition n β r G₁ b Jx J' ξ =
        eaInterpNormPartition n β r G₀ b Jx J' ξ *
          (1 + tanhHalf β x * edgeExpect n β r G₀ b J J' ξ e₀.1) := by
      have hcancel : eaInterpNormPartition n β r G₀ b Jx J' ξ *
          (1 + tanhHalf β x * edgeExpect n β r G₀ b Jx J' ξ e₀.1) =
          eaInterpNormPartition n β r G₀ b Jx J' ξ + tanhHalf β x * ((2 : ℝ)⁻¹ ^ n *
            ∑ σ : Fin n → Bool,
              (∏ e ∈ G₀.edgeFinset, (1 + tanhHalf β (Jx e) * edgeSpinProd σ e)) *
                eaCavityWeight β r b J' ξ σ * edgeSpinProd σ e₀.1) := by
        rw [edgeExpect]; field_simp [hZ0pos.ne']
      rw [show edgeExpect n β r G₀ b J J' ξ e₀.1 = edgeExpect n β r G₀ b Jx J' ξ e₀.1 from
        (edgeExpect_update_J_eq β r G₀ hnot b J x J' ξ).symm, hcancel,
        eaInterpNormPartition_def, eaInterpNormPartition_def, hins]
      simp_rw [Finset.prod_insert hnot, add_mul, one_mul, Finset.sum_add_distrib, mul_add]
      dsimp only [Jx]; simp_rw [Function.update_self]
      congr 1; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ ↦ by ring
    have hfac_pos : 0 < 1 + tanhHalf β x * edgeExpect n β r G₀ b J J' ξ e₀.1 := by
      have hmul : |tanhHalf β x * edgeExpect n β r G₀ b J J' ξ e₀.1| < 1 := by
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _)
          (abs_edgeExpect_le_one n β hr _ b J J' ξ e₀.1)).trans_lt (abs_tanhHalf_lt_one β x)
      linarith [(abs_lt.mp hmul).1]
    rw [hupdZ, Real.log_mul hZ0pos.ne' hfac_pos.ne']; ring
  exact (integral_congr_ae (ae_of_all _ hinner)).trans (integral_gaussian_integral_log_one_add
    (μJ'ξ n) β (fun q ↦ edgeExpect n β r G₀ b J q.1 q.2 e₀.1)
    (measurable_edgeExpect_J n β r _ b J e₀.1)
    (fun q ↦ abs_edgeExpect_le_one n β hr _ b J q.1 q.2 e₀.1))

private lemma F_bool_update_edge_sub (n : ℕ) (β : ℝ) {r : ℝ} (hr : |r| ≤ 1)
    (ω₀ : EdgeBool n) (e₀ : nonDiagPairs (V := Fin n)) (hω : ω₀ e₀ = false) (b' : CavBool n) :
    F_bool n β r (Function.update ω₀ e₀ true) b' - F_bool n β r ω₀ b' =
      - ∑' m : ℕ, coeffC β m * expectDisorder n (fun J J' ξ ↦
        edgeExpect n β r (toGraph ω₀) (toCav b') J J' ξ e₀.1 ^ (2 * (m + 1))) := by
  let G₀ := toGraph ω₀; let G₁ := toGraph (Function.update ω₀ e₀ true); let b := toCav b'
  let g (G : SimpleGraph (Fin n)) (J : Sym2 (Fin n) → ℝ) : ℝ :=
    ∫ J', ∫ ξ, Real.log (eaInterpNormPartition n β r G b J J' ξ) ∂μξ_meas n ∂μJ'_meas n
  have hg_int (G : SimpleGraph (Fin n)) := integrable_log_eaInterpNormPartition_J n β hr G b
  have hupd : F_bool n β r (Function.update ω₀ e₀ true) b' - F_bool n β r ω₀ b' =
      ∫ J : Sym2 (Fin n) → ℝ, ∫ x : ℝ, (g G₁ (Function.update J e₀.1 x) -
        g G₀ (Function.update J e₀.1 x)) ∂gaussianReal 0 1 ∂μJ_meas n := by
    rw [show F_bool n β r (Function.update ω₀ e₀ true) b' - F_bool n β r ω₀ b' =
        ∫ J, (g G₁ J - g G₀ J) ∂μJ_meas n from (integral_sub (hg_int G₁) (hg_int G₀)).symm]
    exact (TauCeti.integral_integral_update_pi (fun _ : Sym2 (Fin n) ↦ gaussianReal 0 1)
      e₀.1 ((hg_int G₁).sub (hg_int G₀))).symm
  rw [hupd, integral_congr_ae (ae_of_all _ fun J ↦ integral_edge_diff_gaussian n β hr ω₀ e₀ hω b J)]
  exact expectDisorder_neg_tsum n (coeffC β) (coeffC_nonneg β) (summable_coeffC β)
    (fun m J J' ξ ↦ edgeExpect n β r G₀ b J J' ξ e₀.1 ^ (2 * (m + 1)))
    (fun m ↦ (measurable_edgeExpect n β r G₀ b e₀.1).pow_const _)
    (fun m J J' ξ ↦ ⟨pow_even_nonneg _ m,
      pow_even_le_one (abs_edgeExpect_le_one n β hr G₀ b J J' ξ e₀.1) m⟩)

private lemma eaCavityWeight_update_cavity (β r : ℝ) {n : ℕ} (b₀ : CavBool n) (u k : Fin n)
    (hb : b₀ (u, k) = false) (J' : Fin n → Fin n → ℝ) (ξ : Fin n → Fin n → Bool)
    (σ : Fin n → Bool) :
    eaCavityWeight β r (toCav (Function.update b₀ (u, k) true)) J' ξ σ =
      eaCavityWeight β r (toCav b₀) J' ξ σ *
        (1 + tanhHalf β (J' u k) * r * isingSpin (ξ u k) * isingSpin (σ u)) := by
  let fac (B : Fin n → Fin n → Bool) (v l : Fin n) : ℝ :=
    if B v l then 1 + tanhHalf β (J' v l) * r * isingSpin (ξ v l) * isingSpin (σ v) else 1
  have hsplit (B : Fin n → Fin n → Bool) : eaCavityWeight β r B J' ξ σ =
      (fac B u k * ∏ l ∈ Finset.univ.erase k, fac B u l) *
        ∏ v ∈ Finset.univ.erase u, ∏ l : Fin n, fac B v l := by
    rw [eaCavityWeight_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
      ← Finset.mul_prod_erase Finset.univ (fun l ↦ fac B u l) (Finset.mem_univ k)]
  rw [hsplit _, hsplit _]
  have h1 : toCav (Function.update b₀ (u, k) true) u k = true := by simp [toCav]
  have h0 : toCav b₀ u k = false := by simp [toCav, hb]
  have hrow : (∏ l ∈ Finset.univ.erase k, fac (toCav (Function.update b₀ (u, k) true)) u l) =
      ∏ l ∈ Finset.univ.erase k, fac (toCav b₀) u l := Finset.prod_congr rfl fun l hl ↦ by
    have hne : (u, l) ≠ (u, k) := fun h ↦ (Finset.mem_erase.mp hl).1 (Prod.ext_iff.mp h).2
    simp only [fac, toCav, Equiv.curry_apply, Function.curry_apply, Function.update_of_ne hne]
    split_ifs with h <;> simp [h]
  have hoth : (∏ v ∈ Finset.univ.erase u,
        ∏ l : Fin n, fac (toCav (Function.update b₀ (u, k) true)) v l) =
      ∏ v ∈ Finset.univ.erase u, ∏ l : Fin n, fac (toCav b₀) v l :=
    Finset.prod_congr rfl fun v hv ↦ Finset.prod_congr rfl fun l _ ↦ by
      have hne : (v, l) ≠ (u, k) := fun h ↦ (Finset.mem_erase.mp hv).1 (Prod.ext_iff.mp h).1
      simp only [fac, toCav, Equiv.curry_apply, Function.curry_apply, Function.update_of_ne hne]
      split_ifs with h <;> simp [h]
  rw [hrow, hoth]; simp only [fac, h1, h0, ↓reduceIte, Bool.false_eq_true, one_mul]; ring

private lemma spinExpect_update_J'_eq {n : ℕ} (β r : ℝ) (G : SimpleGraph (Fin n))
    (b₀ : CavBool n) {u k : Fin n} (hb : b₀ (u, k) = false) (J : Sym2 (Fin n) → ℝ)
    (J' : Fin n → Fin n → ℝ) (J₀ : Fin n → ℝ) (x : ℝ) (ξ : Fin n → Fin n → Bool) :
    spinExpect n β r G (toCav b₀) J (Function.update J' u (Function.update J₀ k x)) ξ u =
      spinExpect n β r G (toCav b₀) J (Function.update J' u J₀) ξ u := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hcw (σ : Fin n → Bool) :
      eaCavityWeight β r (toCav b₀) (Function.update J' u (Function.update J₀ k x)) ξ σ =
        eaCavityWeight β r (toCav b₀) (Function.update J' u J₀) ξ σ := by
    rw [eaCavityWeight_def, eaCavityWeight_def]
    refine Finset.prod_congr rfl fun v _ ↦ Finset.prod_congr rfl fun l _ ↦ ?_
    by_cases hvl : (v, l) = (u, k)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hvl
      have hB0 : toCav b₀ v l = false := by simp [toCav, hb]
      simp [hB0]
    · by_cases hvu : v = u
      · subst hvu; simp [Function.update_self, Function.update_of_ne (fun h ↦ hvl (Prod.ext rfl h))]
      · simp [Function.update_of_ne hvu]
  rw [spinExpect, spinExpect, eaInterpNormPartition_def, eaInterpNormPartition_def]
  simp_rw [hcw]

private lemma log_cavity_diff_eq {n : ℕ} (β : ℝ) {r : ℝ} (hr : |r| ≤ 1)
    (G : SimpleGraph (Fin n)) (b₀ : CavBool n) (u k : Fin n) (hb : b₀ (u, k) = false)
    (J : Sym2 (Fin n) → ℝ) (J' : Fin n → Fin n → ℝ) (ξ : Fin n → Fin n → Bool) :
    Real.log (eaInterpNormPartition n β r G (toCav (Function.update b₀ (u, k) true)) J J' ξ) -
      Real.log (eaInterpNormPartition n β r G (toCav b₀) J J' ξ) =
      Real.log (1 + tanhHalf β (J' u k) * (r * isingSpin (ξ u k) *
        spinExpect n β r G (toCav b₀) J J' ξ u)) := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hZ0pos := eaInterpNormPartition_pos n β hr G (toCav b₀) J J' ξ
  have hupdZ : eaInterpNormPartition n β r G (toCav (Function.update b₀ (u, k) true)) J J' ξ =
      eaInterpNormPartition n β r G (toCav b₀) J J' ξ * (1 + tanhHalf β (J' u k) *
        (r * isingSpin (ξ u k) * spinExpect n β r G (toCav b₀) J J' ξ u)) := by
    rw [show eaInterpNormPartition n β r G (toCav b₀) J J' ξ * (1 + tanhHalf β (J' u k) *
          (r * isingSpin (ξ u k) * spinExpect n β r G (toCav b₀) J J' ξ u)) =
        eaInterpNormPartition n β r G (toCav b₀) J J' ξ + tanhHalf β (J' u k) * r *
          isingSpin (ξ u k) * ((2 : ℝ)⁻¹ ^ n * ∑ σ : Fin n → Bool,
            (∏ e ∈ G.edgeFinset, (1 + tanhHalf β (J e) * edgeSpinProd σ e)) *
              eaCavityWeight β r (toCav b₀) J' ξ σ * isingSpin (σ u)) from by
        rw [spinExpect]; field_simp [hZ0pos.ne'],
      eaInterpNormPartition_def, eaInterpNormPartition_def]
    simp_rw [eaCavityWeight_update_cavity β r b₀ u k hb, mul_add, mul_one,
      Finset.sum_add_distrib, mul_add]
    congr 1; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by ring
  have hM : |r * isingSpin (ξ u k) * spinExpect n β r G (toCav b₀) J J' ξ u| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_isingSpin, mul_one]
    exact (mul_le_mul hr (abs_spinExpect_le_one n β hr G _ J J' ξ u) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  have hfac_pos : 0 < 1 + tanhHalf β (J' u k) * (r * isingSpin (ξ u k) *
      spinExpect n β r G (toCav b₀) J J' ξ u) := by
    have hmul : |tanhHalf β (J' u k) * (r * isingSpin (ξ u k) *
        spinExpect n β r G (toCav b₀) J J' ξ u)| < 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hM).trans_lt (abs_tanhHalf_lt_one β _)
    linarith [(abs_lt.mp hmul).1]
  rw [hupdZ, Real.log_mul hZ0pos.ne' hfac_pos.ne']; ring

private lemma integral_row_cavity_diff (n : ℕ) (β : ℝ) {r : ℝ} (hr : |r| ≤ 1)
    (G : SimpleGraph (Fin n)) (b₀ : CavBool n) (u k : Fin n) (hb : b₀ (u, k) = false)
    (J : Sym2 (Fin n) → ℝ) (J' : Fin n → Fin n → ℝ) :
    (∫ J₀ : Fin n → ℝ, ∫ ξ : Fin n → Fin n → Bool,
        (Real.log (eaInterpNormPartition n β r G (toCav (Function.update b₀ (u, k) true)) J
            (Function.update J' u J₀) ξ) -
          Real.log (eaInterpNormPartition n β r G (toCav b₀) J
            (Function.update J' u J₀) ξ)) ∂μξ_meas n ∂μRow n) =
      ∫ J₀ : Fin n → ℝ, ∫ ξ : Fin n → Fin n → Bool,
        (- ∑' m : ℕ, (coeffC β m * r ^ (2 * (m + 1))) *
          spinExpect n β r G (toCav b₀) J (Function.update J' u J₀) ξ u ^ (2 * (m + 1)))
        ∂μξ_meas n ∂μRow n := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let B₀ := toCav b₀; let B₁ := toCav (Function.update b₀ (u, k) true)
  let Δ (J₀ : Fin n → ℝ) (ξ : Fin n → Fin n → Bool) : ℝ :=
    Real.log (eaInterpNormPartition n β r G B₁ J (Function.update J' u J₀) ξ) -
      Real.log (eaInterpNormPartition n β r G B₀ J (Function.update J' u J₀) ξ)
  have hM_bdd (J₀ : Fin n → ℝ) (ξ : Fin n → Fin n → Bool) :
      |r * isingSpin (ξ u k) * spinExpect n β r G B₀ J (Function.update J' u J₀) ξ u| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_isingSpin, mul_one]
    exact (mul_le_mul hr (abs_spinExpect_le_one n β hr G _ J _ ξ u) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  have hh0_int : Integrable (fun J₀ : Fin n → ℝ ↦ ∫ ξ, Δ J₀ ξ ∂μξ_meas n) (μRow n) := by
    have hupd : Measurable fun J₀ : Fin n → ℝ ↦ Function.update J' u J₀ :=
      measurable_pi_iff.mpr fun v ↦ by
        by_cases hv : v = u
        · subst hv; simp only [Function.update_self]; exact measurable_id
        · simp [Function.update_of_ne hv, measurable_const]
    have hmeas_ξ (ξ : Fin n → Fin n → Bool) : Measurable fun J₀ : Fin n → ℝ ↦ Δ J₀ ξ :=
      ((measurable_eaInterpNormPartition n β r G _).comp
        (measurable_const.prodMk (hupd.prodMk measurable_const))).log.sub
        ((measurable_eaInterpNormPartition n β r G _).comp
          (measurable_const.prodMk (hupd.prodMk measurable_const))).log
    have hmeas : Measurable fun J₀ : Fin n → ℝ ↦ ∫ ξ, Δ J₀ ξ ∂μξ_meas n := by
      have : MeasurableSingletonClass (Fin n → Bool) := measurableSingletonClass_pi_of_finite
      have : MeasurableSingletonClass (Fin n → Fin n → Bool) :=
        measurableSingletonClass_pi_of_finite
      rw [show (fun J₀ : Fin n → ℝ ↦ ∫ ξ, Δ J₀ ξ ∂μξ_meas n) =
          fun J₀ ↦ ∑ ξ, (μξ_meas n).real {ξ} * Δ J₀ ξ from
          funext fun J₀ ↦ by rw [integral_fintype Integrable.of_finite]; rfl]
      exact Finset.measurable_sum Finset.univ fun ξ _ ↦ measurable_const.mul (hmeas_ξ ξ)
    refine (integrable_abs_mul_gaussian_eval β k).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun J₀ ↦ (norm_integral_le_integral_norm _).trans <|
        (integral_mono Integrable.of_finite (integrable_const (|β| * |J₀ k|)) fun ξ ↦ by
          dsimp only [Δ]
          rw [Real.norm_eq_abs, log_cavity_diff_eq β hr G b₀ u k hb J
            (Function.update J' u J₀) ξ, Function.update_self]
          exact (abs_log_one_add_tanhHalf_mul_le β (J₀ k) _ (hM_bdd J₀ ξ)).trans_eq
            (abs_mul β (J₀ k))).trans (by simp))
  rw [← TauCeti.integral_integral_update_pi (fun _ : Fin n ↦ gaussianReal 0 1) k hh0_int]
  refine integral_congr_ae (ae_of_all _ fun J₀ ↦ ?_)
  have hupd_x (x : ℝ) : (∫ ξ : Fin n → Fin n → Bool, Δ (Function.update J₀ k x) ξ ∂μξ_meas n) =
      ∫ ξ, Real.log (1 + tanhHalf β x * (r * isingSpin (ξ u k) *
        spinExpect n β r G B₀ J (Function.update J' u J₀) ξ u)) ∂μξ_meas n :=
    integral_congr_ae (ae_of_all _ fun ξ ↦ by
      dsimp only [Δ]
      rw [log_cavity_diff_eq β hr G b₀ u k hb J
          (Function.update J' u (Function.update J₀ k x)) ξ,
        Function.update_self, Function.update_self,
        spinExpect_update_J'_eq β r G b₀ hb J J' J₀ x ξ])
  simp_rw [hupd_x]
  refine (integral_gaussian_integral_log_one_add (μξ_meas n) β (fun ξ ↦ r * isingSpin (ξ u k) *
    spinExpect n β r G B₀ J (Function.update J' u J₀) ξ u) (measurable_of_countable _)
    (hM_bdd J₀)).trans (integral_congr_ae (ae_of_all _ fun ξ ↦ ?_))
  dsimp only; congr 1; refine tsum_congr fun m ↦ ?_
  rw [mul_pow, mul_pow,
    show isingSpin (ξ u k) ^ (2 * (m + 1)) = 1 by rw [pow_mul, isingSpin_sq, one_pow], mul_one]
  ring

private lemma F_bool_update_cavity_sub (n : ℕ) (β : ℝ) {r : ℝ} (hr : |r| ≤ 1)
    (ω : EdgeBool n) (b₀ : CavBool n) (ik : Fin n × Fin n) (hb : b₀ ik = false) :
    F_bool n β r ω (Function.update b₀ ik true) - F_bool n β r ω b₀ =
      - ∑' m : ℕ, (coeffC β m * r ^ (2 * (m + 1))) * expectDisorder n (fun J J' ξ ↦
        spinExpect n β r (toGraph ω) (toCav b₀) J J' ξ ik.1 ^ (2 * (m + 1))) := by
  rcases ik with ⟨u, k⟩
  let G := toGraph ω; let B₀ := toCav b₀; let B₁ := toCav (Function.update b₀ (u, k) true)
  let c (m : ℕ) : ℝ := coeffC β m * r ^ (2 * (m + 1))
  let S (m : ℕ) : DisorderFn n := fun J J' ξ ↦ spinExpect n β r G B₀ J J' ξ u ^ (2 * (m + 1))
  let h (J : Sym2 (Fin n) → ℝ) (J' : Fin n → Fin n → ℝ) : ℝ :=
    ∫ ξ : Fin n → Fin n → Bool, (Real.log (eaInterpNormPartition n β r G B₁ J J' ξ) -
      Real.log (eaInterpNormPartition n β r G B₀ J J' ξ)) ∂μξ_meas n
  have hrow_int (B : Fin n → Fin n → Bool) (J : Sym2 (Fin n) → ℝ) :
      Integrable (fun J' : Fin n → Fin n → ℝ ↦ ∫ ξ : Fin n → Fin n → Bool,
        Real.log (eaInterpNormPartition n β r G B J J' ξ) ∂μξ_meas n) (μJ'_meas n) :=
    (integrable_log_eaInterpNormPartition_J'xi n β hr G B J).integral_prod_left
  have hsub_J : F_bool n β r ω (Function.update b₀ (u, k) true) - F_bool n β r ω b₀ =
      ∫ J : Sym2 (Fin n) → ℝ, ∫ J' : Fin n → Fin n → ℝ, h J J' ∂μJ'_meas n ∂μJ_meas n := by
    dsimp only [F_bool, F_log, h]
    rw [← integral_sub (integrable_log_eaInterpNormPartition_J n β hr G B₁)
      (integrable_log_eaInterpNormPartition_J n β hr G B₀)]
    refine integral_congr_ae (ae_of_all _ fun J ↦ ?_); dsimp only
    rw [← integral_sub (hrow_int B₁ J) (hrow_int B₀ J)]
    exact integral_congr_ae (ae_of_all _ fun J' ↦
      (integral_sub Integrable.of_finite Integrable.of_finite).symm)
  have hc0 (m : ℕ) : 0 ≤ c m := mul_nonneg (coeffC_nonneg β m) (pow_even_nonneg r m)
  have hc_sum : Summable c := Summable.of_nonneg_of_le hc0
    (fun m ↦ mul_le_of_le_one_right (coeffC_nonneg β m) (pow_even_le_one hr m)) (summable_coeffC β)
  have hS_bdd (m : ℕ) J J' ξ : 0 ≤ S m J J' ξ ∧ S m J J' ξ ≤ 1 :=
    ⟨pow_even_nonneg _ m, pow_even_le_one (abs_spinExpect_le_one n β hr G B₀ J J' ξ u) m⟩
  have hJ'_eq (J : Sym2 (Fin n) → ℝ) : (∫ J' : Fin n → Fin n → ℝ, h J J' ∂μJ'_meas n) =
      ∫ q : CavSpace n, (- ∑' m : ℕ, c m * S m J q.1 q.2) ∂μJ'ξ n := by
    have hh_int : Integrable (h J) (μJ'_meas n) := ((hrow_int B₁ J).sub (hrow_int B₀ J)).congr
      (ae_of_all _ fun J' ↦ (integral_sub Integrable.of_finite Integrable.of_finite).symm)
    have hprod_int : Integrable (fun q : CavSpace n ↦ - ∑' m : ℕ, c m * S m J q.1 q.2) (μJ'ξ n) :=
      (integrable_tsum_bounded (μJ'ξ n) c hc0 hc_sum (fun m q ↦ S m J q.1 q.2)
        (fun m ↦ (measurable_spinExpect_J n β r G B₀ J u).pow_const _)
        (fun m q ↦ hS_bdd m J q.1 q.2)).neg
    rw [← TauCeti.integral_integral_update_pi (fun _ : Fin n ↦ μRow n) u hh_int]
    refine (integral_congr_ae (ae_of_all _ fun J' ↦
      integral_row_cavity_diff n β hr G b₀ u k hb J J')).trans ?_
    rw [TauCeti.integral_integral_update_pi (fun _ : Fin n ↦ μRow n) u hprod_int.integral_prod_left]
    exact (integral_prod (fun q : CavSpace n ↦ - ∑' m : ℕ, c m * S m J q.1 q.2) hprod_int).symm
  rw [hsub_J, integral_congr_ae (ae_of_all _ hJ'_eq)]
  exact expectDisorder_neg_tsum n c hc0 hc_sum S
    (fun m ↦ (measurable_spinExpect n β r G B₀ u).pow_const _) hS_bdd

end BondIncrements

/-! ### 4. Total-variation decoupling and replica completion of the square -/

section TVAndReplica

private lemma abs_sum_wBoolMinus_sub_sum_wBool_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (i : ι) (H : (ι → Bool) → ℝ)
    (hH : ∀ ω, 0 ≤ H ω ∧ H ω ≤ 1) :
    |∑ ω₀ : {ω : ι → Bool // ω i = false}, wBoolMinus i x ω₀.1 * H ω₀.1 -
        ∑ ω : ι → Bool, wBool x ω * H ω| ≤ x := by
  rw [sum_bool_split_update i (fun ω ↦ wBool x ω * H ω), ← Finset.sum_sub_distrib]
  have hterm (ω₀ : {ω : ι → Bool // ω i = false}) :
      wBoolMinus i x ω₀.1 * H ω₀.1 -
        (wBool x (Function.update ω₀.1 i true) * H (Function.update ω₀.1 i true) +
          wBool x ω₀.1 * H ω₀.1) =
        wBoolMinus i x ω₀.1 * (x * (H ω₀.1 - H (Function.update ω₀.1 i true))) := by
    rw [wBool_eq_ite_mul_wBoolMinus i x (Function.update ω₀.1 i true),
      wBool_eq_ite_mul_wBoolMinus i x ω₀.1, wBoolMinus_update, Function.update_self, ω₀.2]
    simp only [↓reduceIte, Bool.false_eq_true]; ring
  simp_rw [hterm]
  calc |∑ ω₀ : {ω : ι → Bool // ω i = false},
          wBoolMinus i x ω₀.1 * (x * (H ω₀.1 - H (Function.update ω₀.1 i true)))|
      ≤ ∑ ω₀ : {ω : ι → Bool // ω i = false}, wBoolMinus i x ω₀.1 * x := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω₀ _ ↦ ?_)
        have hwm := wBoolMinus_nonneg i hx0 hx1 ω₀.1
        have hgap : |H ω₀.1 - H (Function.update ω₀.1 i true)| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [(hH ω₀.1).1, (hH ω₀.1).2,
            (hH (Function.update ω₀.1 i true)).1, (hH (Function.update ω₀.1 i true)).2]
        rw [abs_mul, abs_mul, abs_of_nonneg hwm, abs_of_nonneg hx0]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hgap hx0) hwm
    _ = x := by rw [← Finset.sum_mul, sum_wBoolMinus, one_mul]

private lemma replica_completion_of_square {n : ℕ} (hn : 1 ≤ n) (M : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (r : ℝ) (σs : Fin M → (Fin n → Bool)) :
    -(p / (n : ℝ)) * (∑ e : nonDiagPairs (V := Fin n), ∏ a : Fin M, edgeSpinProd (σs a) e.1) +
        (((n : ℝ) - 1) * p / (n : ℝ)) * r ^ M * (∑ u : Fin n, ∏ a : Fin M, isingSpin (σs a u)) -
        (1 / 2 : ℝ) * (((n : ℝ) - 1) * p) * r ^ (2 * M) ≤ p / 2 := by
  let ρ : Fin n → Bool := fun u ↦ decide (0 < ∏ a : Fin M, isingSpin (σs a u))
  have hρ (u : Fin n) : isingSpin (ρ u) = ∏ a : Fin M, isingSpin (σs a u) := by
    have hsq : (∏ a : Fin M, isingSpin (σs a u)) ^ 2 = 1 := by
      rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun a _ ↦ isingSpin_sq (σs a u)
    rcases sq_eq_one_iff.mp hsq with h | h <;> [simp [ρ, h]; (simp [ρ, h]; norm_num)]
  have hedge_eq : (∑ e : nonDiagPairs (V := Fin n), ∏ a : Fin M, edgeSpinProd (σs a) e.1) =
      (1 / 2 : ℝ) * ((∑ u : Fin n, ∏ a : Fin M, isingSpin (σs a u)) ^ 2 - (n : ℝ)) := by
    have hterm : ∀ e : nonDiagPairs (V := Fin n),
        (∏ a : Fin M, edgeSpinProd (σs a) e.1) = edgeSpinProd ρ e.1 := fun ⟨e1, _⟩ ↦ by
      induction e1 using Sym2.ind with | _ u v =>
      simp only [edgeSpinProd_mk, Finset.prod_mul_distrib, hρ u, hρ v]
    simp_rw [hterm, Finset.sum_coe_sort (nonDiagPairs (V := Fin n)) (fun e ↦ edgeSpinProd ρ e)]
    rw [sum_nonDiagPairs_edgeSpinProd ρ, Fintype.card_fin]; simp_rw [hρ]
  let S : ℝ := ∑ u : Fin n, ∏ a : Fin M, isingSpin (σs a u); let Q : ℝ := S / (n : ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
  have halg : -(p / (n : ℝ)) * ((1 / 2 : ℝ) * (S ^ 2 - (n : ℝ))) +
        (((n : ℝ) - 1) * p / (n : ℝ)) * r ^ M * S -
        (1 / 2 : ℝ) * (((n : ℝ) - 1) * p) * r ^ (2 * M) =
      p / 2 - (1 / 2 : ℝ) * ((n : ℝ) - 1) * p * (Q - r ^ M) ^ 2 - (1 / 2 : ℝ) * p * Q ^ 2 := by
    rw [show r ^ (2 * M) = (r ^ M) ^ 2 by rw [mul_comm, pow_mul]]
    dsimp only [Q]; field_simp [hn_pos.ne']; ring
  rw [hedge_eq]; change _ ≤ p / 2; rw [halg]
  have hnn : 0 ≤ (1 / 2 : ℝ) * ((n : ℝ) - 1) * p * (Q - r ^ M) ^ 2 + (1 / 2 : ℝ) * p * Q ^ 2 := by
    positivity
  linarith

private lemma pointwise_replica_bound {n : ℕ} (hn : 1 ≤ n) (β : ℝ) {r : ℝ} (hr : |r| ≤ 1)
    {p : ℝ} (hp : 0 ≤ p) (G : SimpleGraph (Fin n)) (b : Fin n → Fin n → Bool)
    (J : Sym2 (Fin n) → ℝ) (J' : Fin n → Fin n → ℝ) (ξ : Fin n → Fin n → Bool) (m : ℕ) :
    -(p / (n : ℝ)) *
        (∑ e₀ : nonDiagPairs (V := Fin n), edgeExpect n β r G b J J' ξ e₀.1 ^ (2 * (m + 1))) +
      (((n : ℝ) - 1) * p / (n : ℝ)) * r ^ (2 * (m + 1)) *
        (∑ u : Fin n, spinExpect n β r G b J J' ξ u ^ (2 * (m + 1))) +
      -(1 / 2 : ℝ) * (((n : ℝ) - 1) * p) * r ^ (4 * (m + 1)) ≤ p / 2 := by
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let M : ℕ := 2 * (m + 1); let Z : ℝ := eaInterpNormPartition n β r G b J J' ξ
  have hZpos : 0 < Z := eaInterpNormPartition_pos n β hr G b J J' ξ
  let w (σ : Fin n → Bool) : ℝ :=
    ((2 : ℝ)⁻¹ ^ n * (∏ e ∈ G.edgeFinset, (1 + tanhHalf β (J e) * edgeSpinProd σ e)) *
      eaCavityWeight β r b J' ξ σ) / Z
  have hw0 (σ : Fin n → Bool) : 0 ≤ w σ := div_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (Finset.prod_nonneg fun e _ ↦ (edgeFactor_pos β (J e) σ e).le))
    (eaCavityWeight_pos β hr b J' ξ σ).le) hZpos.le
  have hw1 : ∑ σ : Fin n → Bool, w σ = 1 := by
    dsimp only [w]; simp_rw [mul_assoc]
    rw [← Finset.sum_div, ← Finset.mul_sum, ← eaInterpNormPartition_def n β r G b J J' ξ]
    exact div_self hZpos.ne'
  have hedge_eq (e₀ : Sym2 (Fin n)) :
      edgeExpect n β r G b J J' ξ e₀ = ∑ σ : Fin n → Bool, w σ * edgeSpinProd σ e₀ := by
    simp only [w, div_mul_eq_mul_div, ← Finset.sum_div, edgeExpect]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ ↦ by ring
  have hspin_eq (u : Fin n) :
      spinExpect n β r G b J J' ξ u = ∑ σ : Fin n → Bool, w σ * isingSpin (σ u) := by
    simp only [w, div_mul_eq_mul_div, ← Finset.sum_div, spinExpect]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ ↦ by ring
  let W (σs : Fin M → (Fin n → Bool)) : ℝ := ∏ a : Fin M, w (σs a)
  let Es (σs : Fin M → (Fin n → Bool)) : ℝ :=
    ∑ e : nonDiagPairs (V := Fin n), ∏ a : Fin M, edgeSpinProd (σs a) e.1
  let Ss (σs : Fin M → (Fin n → Bool)) : ℝ := ∑ u : Fin n, ∏ a : Fin M, isingSpin (σs a u)
  have hwM1 : ∑ σs : Fin M → (Fin n → Bool), W σs = 1 := by rw [← Fintype.sum_pow w M, hw1, one_pow]
  have hwM0 (σs) : 0 ≤ W σs := Finset.prod_nonneg fun a _ ↦ hw0 (σs a)
  have hedgeM : (∑ e : nonDiagPairs (V := Fin n), edgeExpect n β r G b J J' ξ e.1 ^ M) =
      ∑ σs, W σs * Es σs := by
    simp_rw [hedge_eq, Fintype.sum_pow, Finset.prod_mul_distrib]; rw [Finset.sum_comm]
    dsimp only [W, Es]; simp_rw [Finset.mul_sum]
  have hspinM : (∑ u : Fin n, spinExpect n β r G b J J' ξ u ^ M) = ∑ σs, W σs * Ss σs := by
    simp_rw [hspin_eq, Fintype.sum_pow, Finset.prod_mul_distrib]; rw [Finset.sum_comm]
    dsimp only [W, Ss]; simp_rw [Finset.mul_sum]
  have hconst : -(1 / 2 : ℝ) * (((n : ℝ) - 1) * p) * r ^ (4 * (m + 1)) =
      ∑ σs, W σs * (-(1 / 2 : ℝ) * (((n : ℝ) - 1) * p) * r ^ (2 * M)) := by
    rw [← Finset.sum_mul, hwM1, one_mul, show 2 * M = 4 * (m + 1) by dsimp [M]; ring]
  change -(p / (n : ℝ)) *
      (∑ e : nonDiagPairs (V := Fin n), edgeExpect n β r G b J J' ξ e.1 ^ M) +
    (((n : ℝ) - 1) * p / (n : ℝ)) * r ^ M * (∑ u : Fin n, spinExpect n β r G b J J' ξ u ^ M) +
    -(1 / 2 : ℝ) * (((n : ℝ) - 1) * p) * r ^ (4 * (m + 1)) ≤ p / 2
  rw [hedgeM, hspinM, hconst, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  calc ∑ σs, (-(p / (n : ℝ)) * (W σs * Es σs) +
          (((n : ℝ) - 1) * p / (n : ℝ)) * r ^ M * (W σs * Ss σs) +
          W σs * (-(1 / 2 : ℝ) * (((n : ℝ) - 1) * p) * r ^ (2 * M)))
      = ∑ σs, W σs * (-(p / (n : ℝ)) * Es σs +
          (((n : ℝ) - 1) * p / (n : ℝ)) * r ^ M * Ss σs -
          (1 / 2 : ℝ) * (((n : ℝ) - 1) * p) * r ^ (2 * M)) :=
        Finset.sum_congr rfl fun σs _ ↦ by ring
    _ ≤ ∑ σs, W σs * (p / 2) := Finset.sum_le_sum fun σs _ ↦
        mul_le_mul_of_nonneg_left (replica_completion_of_square hn M hp r σs) (hwM0 σs)
    _ = p / 2 := by rw [← Finset.sum_mul, hwM1, one_mul]

private lemma expectDisorder_bounds (n : ℕ) (H : DisorderFn n)
    (hH_bdd : ∀ J J' ξ, 0 ≤ H J J' ξ ∧ H J J' ξ ≤ 1) :
    0 ≤ expectDisorder n H ∧ expectDisorder n H ≤ 1 :=
  ⟨integral_nonneg fun p : DisorderSpace n ↦ (hH_bdd p.1 p.2.1 p.2.2).1,
   (integral_mono_of_nonneg (ae_of_all (μDisorder n) fun p ↦ (hH_bdd p.1 p.2.1 p.2.2).1)
     (integrable_const 1) (ae_of_all (μDisorder n) fun p ↦ (hH_bdd p.1 p.2.1 p.2.2).2)).trans
     (by simp)⟩

end TVAndReplica

/-! ### 5. Derivative of the polynomial interpolant and main Guerra bound -/

section MainBound

private def dEdgeDiff (n : ℕ) (β r tp tq : ℝ) : ℝ :=
  ∑ b' : CavBool n, wBool tq b' * ∑ e₀ : nonDiagPairs (V := Fin n),
    ∑ ω₀ : {ω : EdgeBool n // ω e₀ = false}, wBoolMinus e₀ tp ω₀.1 *
      (F_bool n β r (Function.update ω₀.1 e₀ true) b' - F_bool n β r ω₀.1 b')

private def dCavDiff (n : ℕ) (β r tp tq : ℝ) : ℝ :=
  ∑ ω : EdgeBool n, wBool tp ω * ∑ ik : Fin n × Fin n,
    ∑ b₀ : {b' : CavBool n // b' ik = false}, wBoolMinus ik tq b₀.1 *
      (F_bool n β r ω (Function.update b₀.1 ik true) - F_bool n β r ω b₀.1)

private def phiDeriv (n : ℕ) (β d r t : ℝ) : ℝ :=
  let p : ℝ := (eaEdgeProb d n : ℝ); let q : ℝ := (eaCavityProb d n : ℝ)
  (1 / (n : ℝ)) * (p * dEdgeDiff n β r (t * p) ((1 - t) * q) -
    q * dCavDiff n β r (t * p) ((1 - t) * q)) +
    (1 / 2 : ℝ) * (((n : ℝ) - 1) * p) * eaInterpCompensator β r

private lemma hasDerivAt_phiPoly (n : ℕ) (β d r t : ℝ) :
    HasDerivAt (phiPoly n β d r) (phiDeriv n β d r t) t := by
  let p : ℝ := (eaEdgeProb d n : ℝ); let q : ℝ := (eaCavityProb d n : ℝ)
  have hs1 : HasDerivAt (fun τ : ℝ ↦ τ * p) p t := by simpa using (hasDerivAt_id t).mul_const p
  have hs2 : HasDerivAt (fun τ : ℝ ↦ (1 - τ) * q) (-q) t :=
    (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const q).congr_deriv (by ring)
  have hsum : HasDerivAt (fun τ ↦ ∑ ω : EdgeBool n, ∑ b' : CavBool n,
        wBool (τ * p) ω * wBool ((1 - τ) * q) b' * F_bool n β r ω b')
      (∑ ω : EdgeBool n, ∑ b' : CavBool n, (dwBool (t * p) p ω * wBool ((1 - t) * q) b' +
          wBool (t * p) ω * dwBool ((1 - t) * q) (-q) b') * F_bool n β r ω b') t :=
    HasDerivAt.fun_sum fun ω _ ↦ HasDerivAt.fun_sum fun b' _ ↦
      ((hasDerivAt_wBool hs1 ω).mul (hasDerivAt_wBool hs2 b')).mul_const _
  have hcomp : HasDerivAt
      (fun τ : ℝ ↦ (1 / 2 : ℝ) * (1 - τ) * (((n : ℝ) - 1) * p) * eaInterpCompensator β r)
      (-((1 / 2 : ℝ) * (((n : ℝ) - 1) * p) * eaInterpCompensator β r)) t :=
    (((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul (1 / 2 : ℝ)).mul_const
      (((n : ℝ) - 1) * p * eaInterpCompensator β r)).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by dsimp; ring)).congr_deriv (by ring)
  refine ((hsum.const_mul (1 / (n : ℝ))).sub hcomp).congr_deriv ?_
  have hsplit : (∑ ω : EdgeBool n, ∑ b' : CavBool n,
        (dwBool (t * p) p ω * wBool ((1 - t) * q) b' +
          wBool (t * p) ω * dwBool ((1 - t) * q) (-q) b') * F_bool n β r ω b') =
      p * dEdgeDiff n β r (t * p) ((1 - t) * q) +
        (-q) * dCavDiff n β r (t * p) ((1 - t) * q) := by
    simp_rw [add_mul, Finset.sum_add_distrib]; congr 1
    · rw [Finset.sum_comm]; dsimp only [dEdgeDiff]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b' _ ↦ ?_
      rw [mul_left_comm, ← sum_dwBool_mul (t * p) p (fun ω ↦ F_bool n β r ω b'), Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ ↦ by ring
    · dsimp only [dCavDiff]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [mul_left_comm, ← sum_dwBool_mul ((1 - t) * q) (-q) (fun b' ↦ F_bool n β r ω b'),
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun b' _ ↦ by ring
  rw [hsplit]; dsimp only [phiDeriv, p, q]; ring

private def edgeMom (n : ℕ) (β r : ℝ) (m : ℕ) (ω : EdgeBool n) (b' : CavBool n)
    (e₀ : nonDiagPairs (V := Fin n)) : ℝ :=
  expectDisorder n fun J J' ξ ↦
    edgeExpect n β r (toGraph ω) (toCav b') J J' ξ e₀.1 ^ (2 * (m + 1))

private def spinMom (n : ℕ) (β r : ℝ) (m : ℕ) (ω : EdgeBool n) (b' : CavBool n) (u : Fin n) : ℝ :=
  expectDisorder n (fun J J' ξ ↦ spinExpect n β r (toGraph ω) (toCav b') J J' ξ u ^ (2 * (m + 1)))

private lemma edgeMom_bdd {n : ℕ} (β : ℝ) {r : ℝ} (hr : |r| ≤ 1) (m : ℕ)
    (ω : EdgeBool n) (b' : CavBool n) (e₀ : nonDiagPairs (V := Fin n)) :
    0 ≤ edgeMom n β r m ω b' e₀ ∧ edgeMom n β r m ω b' e₀ ≤ 1 :=
  expectDisorder_bounds n _ fun J J' ξ ↦
    ⟨pow_even_nonneg _ m, pow_even_le_one (abs_edgeExpect_le_one n β hr _ _ J J' ξ e₀.1) m⟩

private lemma spinMom_bdd {n : ℕ} (β : ℝ) {r : ℝ} (hr : |r| ≤ 1) (m : ℕ)
    (ω : EdgeBool n) (b' : CavBool n) (u : Fin n) :
    0 ≤ spinMom n β r m ω b' u ∧ spinMom n β r m ω b' u ≤ 1 :=
  expectDisorder_bounds n _ fun J J' ξ ↦
    ⟨pow_even_nonneg _ m, pow_even_le_one (abs_spinExpect_le_one n β hr _ _ J J' ξ u) m⟩

private def edgeSum (n : ℕ) (β r tp tq : ℝ) (m : ℕ) : ℝ :=
  ∑ b' : CavBool n, wBool tq b' * ∑ e₀ : nonDiagPairs (V := Fin n),
    ∑ ω₀ : {ω : EdgeBool n // ω e₀ = false}, wBoolMinus e₀ tp ω₀.1 * edgeMom n β r m ω₀.1 b' e₀

private def spinSum (n : ℕ) (β r tp tq : ℝ) (m : ℕ) : ℝ :=
  ∑ ω : EdgeBool n, wBool tp ω * ∑ ik : Fin n × Fin n,
    ∑ b₀ : {b' : CavBool n // b' ik = false}, wBoolMinus ik tq b₀.1 * spinMom n β r m ω b₀.1 ik.1

private def edgeJoint (n : ℕ) (β r tp tq : ℝ) (m : ℕ) : ℝ :=
  ∑ ω : EdgeBool n, ∑ b' : CavBool n, wBool tp ω * wBool tq b' *
    ∑ e₀ : nonDiagPairs (V := Fin n), edgeMom n β r m ω b' e₀

private def spinJoint (n : ℕ) (β r tp tq : ℝ) (m : ℕ) : ℝ :=
  ∑ ω : EdgeBool n, ∑ b' : CavBool n, wBool tp ω * wBool tq b' *
    ∑ ik : Fin n × Fin n, spinMom n β r m ω b' ik.1

private lemma hasSum_finset_weight_sum {ι : Type*} (s : Finset ι) (w : ι → ℝ) {a : ℕ → ℝ}
    {f : ι → ℕ → ℝ} {g : ι → ℝ} (h : ∀ i ∈ s, HasSum (fun m ↦ a m * f i m) (-g i)) :
    HasSum (fun m ↦ a m * ∑ i ∈ s, w i * f i m) (- ∑ i ∈ s, w i * g i) := by
  have hs := hasSum_sum fun i hi ↦ (h i hi).mul_left (w i)
  simp only [mul_neg, Finset.sum_neg_distrib] at hs
  refine hs.congr_fun fun m ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma hasSum_finset_mul_sum {ι : Type*} (s : Finset ι) {a : ℕ → ℝ}
    {f : ι → ℕ → ℝ} {g : ι → ℝ} (h : ∀ i ∈ s, HasSum (fun m ↦ a m * f i m) (-g i)) :
    HasSum (fun m ↦ a m * ∑ i ∈ s, f i m) (- ∑ i ∈ s, g i) := by
  simpa using hasSum_finset_weight_sum s (fun _ ↦ 1) h

private lemma phiDeriv_hasSum_edge {n : ℕ} (β : ℝ) {r : ℝ} (hr : |r| ≤ 1) (p tp tq : ℝ) :
    HasSum (fun m : ℕ ↦ coeffC β m * (-(p / (n : ℝ)) * edgeSum n β r tp tq m))
      ((1 / (n : ℝ)) * (p * dEdgeDiff n β r tp tq)) := by
  have h1 (b' : CavBool n) (e₀ : nonDiagPairs (V := Fin n))
      (ω₀ : {ω : EdgeBool n // ω e₀ = false}) :
      HasSum (fun m : ℕ ↦ coeffC β m * (wBoolMinus e₀ tp ω₀.1 * edgeMom n β r m ω₀.1 b' e₀))
        (-(wBoolMinus e₀ tp ω₀.1 *
          (F_bool n β r (Function.update ω₀.1 e₀ true) b' - F_bool n β r ω₀.1 b'))) := by
    have hsum : Summable fun m : ℕ ↦ coeffC β m * edgeMom n β r m ω₀.1 b' e₀ :=
      Summable.of_nonneg_of_le
        (fun m ↦ mul_nonneg (coeffC_nonneg β m) (edgeMom_bdd β hr m ω₀.1 b' e₀).1)
        (fun m ↦ mul_le_of_le_one_right (coeffC_nonneg β m) (edgeMom_bdd β hr m ω₀.1 b' e₀).2)
        (summable_coeffC β)
    have hs := hsum.hasSum.mul_left (wBoolMinus e₀ tp ω₀.1)
    rw [show wBoolMinus e₀ tp ω₀.1 * ∑' m : ℕ, coeffC β m * edgeMom n β r m ω₀.1 b' e₀ =
        -(wBoolMinus e₀ tp ω₀.1 * (F_bool n β r (Function.update ω₀.1 e₀ true) b' -
          F_bool n β r ω₀.1 b')) from by
      dsimp only [edgeMom]; rw [F_bool_update_edge_sub n β hr ω₀.1 e₀ ω₀.2 b']; ring] at hs
    exact hs.congr_fun fun m ↦ by ring
  have h4 := hasSum_finset_weight_sum Finset.univ (wBool tq) fun b' _ ↦
    hasSum_finset_mul_sum Finset.univ fun e₀ _ ↦
      hasSum_finset_mul_sum Finset.univ fun ω₀ _ ↦ h1 b' e₀ ω₀
  dsimp only [edgeSum, dEdgeDiff]
  rw [show (1 / (n : ℝ)) * (p * _) = ((1 / (n : ℝ)) * p) * (- - _) by rw [neg_neg, mul_assoc]]
  exact (h4.neg.mul_left ((1 / (n : ℝ)) * p)).congr_fun fun m ↦ by ring

private lemma phiDeriv_hasSum_cav {n : ℕ} (β : ℝ) {r : ℝ} (hr : |r| ≤ 1) (q tp tq : ℝ) :
    HasSum (fun m : ℕ ↦ coeffC β m * ((q / (n : ℝ)) * r ^ (2 * (m + 1)) * spinSum n β r tp tq m))
      (-(1 / (n : ℝ)) * (q * dCavDiff n β r tp tq)) := by
  have h1 (ω : EdgeBool n) (ik : Fin n × Fin n) (b₀ : {b' : CavBool n // b' ik = false}) :
      HasSum (fun m : ℕ ↦ (coeffC β m * r ^ (2 * (m + 1))) *
          (wBoolMinus ik tq b₀.1 * spinMom n β r m ω b₀.1 ik.1))
        (-(wBoolMinus ik tq b₀.1 *
          (F_bool n β r ω (Function.update b₀.1 ik true) - F_bool n β r ω b₀.1))) := by
    have hsum : Summable fun m : ℕ ↦ (coeffC β m * r ^ (2 * (m + 1))) *
        spinMom n β r m ω b₀.1 ik.1 := Summable.of_nonneg_of_le
      (fun m ↦ mul_nonneg (mul_nonneg (coeffC_nonneg β m) (pow_even_nonneg r m))
        (spinMom_bdd β hr m ω b₀.1 ik.1).1)
      (fun m ↦ (mul_le_of_le_one_right (mul_nonneg (coeffC_nonneg β m) (pow_even_nonneg r m))
        (spinMom_bdd β hr m ω b₀.1 ik.1).2).trans
        (mul_le_of_le_one_right (coeffC_nonneg β m) (pow_even_le_one hr m))) (summable_coeffC β)
    have hs := hsum.hasSum.mul_left (wBoolMinus ik tq b₀.1)
    rw [show wBoolMinus ik tq b₀.1 * ∑' m : ℕ, (coeffC β m * r ^ (2 * (m + 1))) *
          spinMom n β r m ω b₀.1 ik.1 = -(wBoolMinus ik tq b₀.1 *
          (F_bool n β r ω (Function.update b₀.1 ik true) - F_bool n β r ω b₀.1)) from by
      dsimp only [spinMom]; rw [F_bool_update_cavity_sub n β hr ω b₀.1 ik b₀.2]; ring] at hs
    exact hs.congr_fun fun m ↦ by ring
  have h4 := hasSum_finset_weight_sum Finset.univ (wBool tp) fun ω _ ↦
    hasSum_finset_mul_sum Finset.univ fun ik _ ↦
      hasSum_finset_mul_sum Finset.univ fun b₀ _ ↦ h1 ω ik b₀
  dsimp only [spinSum, dCavDiff]
  rw [show -(1 / (n : ℝ)) * (q * _) = (-(1 / (n : ℝ)) * q) * (- - _) by rw [neg_neg, mul_assoc]]
  exact (h4.neg.mul_left (-(1 / (n : ℝ)) * q)).congr_fun fun m ↦ by ring

private lemma sum_wBool_tv_err_le {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (M : (κ → Bool) → (ι → Bool) → ι → ℝ) (hM : ∀ a b i, 0 ≤ M a b i ∧ M a b i ≤ 1) :
    |(∑ a : κ → Bool, wBool x a * ∑ i : ι, ∑ b₀ : {b : ι → Bool // b i = false},
        wBoolMinus i y b₀.1 * M a b₀.1 i) -
      (∑ a : κ → Bool, ∑ b : ι → Bool, wBool x a * wBool y b * ∑ i : ι, M a b i)| ≤
      (Fintype.card ι : ℝ) * y := by
  let A (a : κ → Bool) (i : ι) :=
    ∑ b₀ : {b : ι → Bool // b i = false}, wBoolMinus i y b₀.1 * M a b₀.1 i
  let B (a : κ → Bool) (i : ι) := ∑ b : ι → Bool, wBool y b * M a b i
  have hid : (∑ a : κ → Bool, ∑ b : ι → Bool, wBool x a * wBool y b * ∑ i : ι, M a b i) =
      ∑ a : κ → Bool, wBool x a * ∑ i : ι, B a i := Finset.sum_congr rfl fun a _ ↦ by
    dsimp only [B]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hid, ← Finset.sum_sub_distrib]
  change |∑ a : κ → Bool, (wBool x a * ∑ i : ι, A a i - wBool x a * ∑ i : ι, B a i)| ≤ _
  calc |∑ a, (wBool x a * ∑ i, A a i - wBool x a * ∑ i, B a i)|
      ≤ ∑ a, wBool x a * |∑ i, (A a i - B a i)| := (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun a _ ↦ by rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
          abs_of_nonneg (wBool_nonneg hx0 hx1 a)])
    _ ≤ ∑ a, wBool x a * ((Fintype.card ι : ℝ) * y) := Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum fun i _ ↦ abs_sum_wBoolMinus_sub_sum_wBool_le hy0 hy1 i
            (fun b ↦ M a b i) (hM a · i)).trans_eq (by simp)) (wBool_nonneg hx0 hx1 a)
    _ = (Fintype.card ι : ℝ) * y := by rw [← Finset.sum_mul, sum_wBool, one_mul]

private lemma edge_tv_err_le {n : ℕ} (hn : 1 ≤ n) (β : ℝ) {r : ℝ} (hr : |r| ≤ 1)
    {p tp tq : ℝ} (hp0 : 0 ≤ p) (htp0 : 0 ≤ tp) (htp1 : tp ≤ 1) (htp_p : tp ≤ p)
    (htq0 : 0 ≤ tq) (htq1 : tq ≤ 1) (m : ℕ) :
    -(p / (n : ℝ)) * edgeSum n β r tp tq m - -(p / (n : ℝ)) * edgeJoint n β r tp tq m ≤
      (n : ℝ) * p ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hswap : edgeJoint n β r tp tq m = ∑ b' : CavBool n, ∑ ω : EdgeBool n,
      wBool tq b' * wBool tp ω * ∑ e₀ : nonDiagPairs (V := Fin n), edgeMom n β r m ω b' e₀ := by
    dsimp only [edgeJoint]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b' _ ↦ Finset.sum_congr rfl fun ω _ ↦ by ring
  have htv := sum_wBool_tv_err_le htq0 htq1 htp0 htp1
    (fun (b' : CavBool n) ω e₀ ↦ edgeMom n β r m ω b' e₀) (fun b' ω e₀ ↦ edgeMom_bdd β hr m ω b' e₀)
  rw [← hswap] at htv; change |edgeSum n β r tp tq m - edgeJoint n β r tp tq m| ≤ _ at htv
  have hch_le : (Fintype.card (nonDiagPairs (V := Fin n)) : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h2 : n.choose 2 ≤ n * n := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    rw [Fintype.card_coe, card_nonDiagPairs, Fintype.card_fin]
    exact (Nat.cast_le (α := ℝ).mpr h2).trans_eq (by push_cast; ring)
  calc -(p / (n : ℝ)) * edgeSum n β r tp tq m - -(p / (n : ℝ)) * edgeJoint n β r tp tq m
      = (p / (n : ℝ)) * (edgeJoint n β r tp tq m - edgeSum n β r tp tq m) := by ring
    _ ≤ (p / (n : ℝ)) * ((Fintype.card (nonDiagPairs (V := Fin n)) : ℝ) * tp) :=
        mul_le_mul_of_nonneg_left (by rw [abs_sub_comm] at htv; exact (le_abs_self _).trans htv)
          (div_nonneg hp0 hn_pos.le)
    _ ≤ (p / (n : ℝ)) * ((n : ℝ) ^ 2 * p) := by gcongr
    _ = (n : ℝ) * p ^ 2 := by field_simp [hn_pos.ne']

private lemma cav_tv_err_le {n : ℕ} (hn : 1 ≤ n) (β : ℝ) {r : ℝ} (hr : |r| ≤ 1)
    {p q tp tq : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hq_le_p : q ≤ p)
    (htp0 : 0 ≤ tp) (htp1 : tp ≤ 1) (htq0 : 0 ≤ tq) (htq1 : tq ≤ 1) (htq_p : tq ≤ p) (m : ℕ) :
    (q / (n : ℝ)) * r ^ (2 * (m + 1)) * spinSum n β r tp tq m -
      (q / (n : ℝ)) * r ^ (2 * (m + 1)) * spinJoint n β r tp tq m ≤ (n : ℝ) * p ^ 2 := by
  dsimp only [spinSum, spinJoint]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_nn : 0 ≤ r ^ (2 * (m + 1)) := pow_even_nonneg r m
  have htv := sum_wBool_tv_err_le htp0 htp1 htq0 htq1
    (fun (ω : EdgeBool n) b' ik ↦ spinMom n β r m ω b' ik.1)
    (fun ω b' ik ↦ spinMom_bdd β hr m ω b' ik.1)
  rw [← mul_sub]
  calc (q / (n : ℝ)) * r ^ (2 * (m + 1)) * _
      ≤ (q / (n : ℝ)) * r ^ (2 * (m + 1)) * ((Fintype.card (Fin n × Fin n) : ℝ) * tq) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans htv)
          (mul_nonneg (div_nonneg hq0 hn_pos.le) hr_nn)
    _ ≤ (p / (n : ℝ)) * 1 * ((n : ℝ) * (n : ℝ) * p) := by
        rw [Fintype.card_prod, Fintype.card_fin]; push_cast
        exact mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hq_le_p hn_pos.le)
          (pow_even_le_one hr m) hr_nn (div_nonneg hp0 hn_pos.le))
          (mul_le_mul_of_nonneg_left htq_p (by positivity)) (by positivity) (by positivity)
    _ = (n : ℝ) * p ^ 2 := by field_simp [hn_pos.ne']

private lemma mom_replica_le {n : ℕ} (hn : 1 ≤ n) (β : ℝ) {r : ℝ} (hr : |r| ≤ 1)
    {p q tp tq : ℝ} (hp0 : 0 ≤ p) (hq_eq : q = ((n : ℝ) - 1) * p / (n : ℝ))
    (htp0 : 0 ≤ tp) (htp1 : tp ≤ 1) (htq0 : 0 ≤ tq) (htq1 : tq ≤ 1) (m : ℕ) :
    -(p / (n : ℝ)) * edgeJoint n β r tp tq m +
      (q / (n : ℝ)) * r ^ (2 * (m + 1)) * spinJoint n β r tp tq m +
      (-(1 / 2 : ℝ) * (((n : ℝ) - 1) * p) * r ^ (4 * (m + 1))) ≤ p / 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let mainComp : ℝ := -(1 / 2 : ℝ) * (((n : ℝ) - 1) * p) * r ^ (4 * (m + 1))
  have hωb (ω : EdgeBool n) (b' : CavBool n) :
      -(p / (n : ℝ)) * (∑ e₀ : nonDiagPairs (V := Fin n), edgeMom n β r m ω b' e₀) +
        (q / (n : ℝ)) * r ^ (2 * (m + 1)) * (∑ ik : Fin n × Fin n, spinMom n β r m ω b' ik.1) +
        mainComp ≤ p / 2 := by
    let G := toGraph ω; let B := toCav b'
    have hiPow (s : DisorderSpace n → ℝ) (hm : Measurable s) (hb : ∀ d, |s d| ≤ 1) :
        Integrable (fun d ↦ s d ^ (2 * (m + 1))) (μDisorder n) :=
      Integrable.of_bound (hm.pow_const _).aestronglyMeasurable 1 (ae_of_all _ fun d ↦ by
        rw [Real.norm_of_nonneg (pow_even_nonneg _ m)]; exact pow_even_le_one (hb d) m)
    have hiE (e₀ : nonDiagPairs (V := Fin n)) := hiPow _ (measurable_edgeExpect n β r G B e₀.1)
      fun d ↦ abs_edgeExpect_le_one n β hr G B d.1 d.2.1 d.2.2 e₀.1
    have hiS (u : Fin n) := hiPow _ (measurable_spinExpect n β r G B u)
      fun d ↦ abs_spinExpect_le_one n β hr G B d.1 d.2.1 d.2.2 u
    have hsum_ik : (∑ ik : Fin n × Fin n, spinMom n β r m ω b' ik.1) =
        (n : ℝ) * ∑ u : Fin n, spinMom n β r m ω b' u := by
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    let fE (d : DisorderSpace n) : ℝ := -(p / (n : ℝ)) *
      ∑ e₀ : nonDiagPairs (V := Fin n), edgeExpect n β r G B d.1 d.2.1 d.2.2 e₀.1 ^ (2 * (m + 1))
    let fS (d : DisorderSpace n) : ℝ := (((n : ℝ) - 1) * p / (n : ℝ)) * r ^ (2 * (m + 1)) *
      ∑ u : Fin n, spinExpect n β r G B d.1 d.2.1 d.2.2 u ^ (2 * (m + 1))
    have hint1 : Integrable fE (μDisorder n) :=
      (integrable_finsetSum Finset.univ fun e₀ _ ↦ hiE e₀).const_mul _
    have hint2 : Integrable fS (μDisorder n) :=
      (integrable_finsetSum Finset.univ fun u _ ↦ hiS u).const_mul _
    have hint12 : Integrable (fun d ↦ fE d + fS d) (μDisorder n) := hint1.add hint2
    rw [show -(p / (n : ℝ)) * (∑ e₀ : nonDiagPairs (V := Fin n), edgeMom n β r m ω b' e₀) =
        ∫ d, fE d ∂μDisorder n from by
        dsimp only [edgeMom, expectDisorder, fE]
        rw [← integral_finsetSum Finset.univ fun e₀ _ ↦ hiE e₀, ← integral_const_mul],
      show (q / (n : ℝ)) * r ^ (2 * (m + 1)) * (∑ ik : Fin n × Fin n, spinMom n β r m ω b' ik.1) =
        ∫ d, fS d ∂μDisorder n from by
        rw [hsum_ik, show (q / (n : ℝ)) * r ^ (2 * (m + 1)) *
              ((n : ℝ) * ∑ u : Fin n, spinMom n β r m ω b' u) = (((n : ℝ) - 1) * p / (n : ℝ)) *
              r ^ (2 * (m + 1)) * ∑ u : Fin n, spinMom n β r m ω b' u by
            rw [← hq_eq]; field_simp [hn_pos.ne']]
        dsimp only [spinMom, expectDisorder, fS]
        rw [← integral_finsetSum Finset.univ fun u _ ↦ hiS u, ← integral_const_mul],
      show mainComp = ∫ _ : DisorderSpace n, mainComp ∂μDisorder n from by simp,
      ← integral_add hint1 hint2, ← integral_add hint12 (integrable_const mainComp)]
    exact (integral_mono (hint12.add (integrable_const mainComp)) (integrable_const (p / 2)) fun d ↦
      pointwise_replica_bound hn β hr hp0 G B d.1 d.2.1 d.2.2 m).trans (by simp)
  have hc3 (c : ℝ) : (∑ ω : EdgeBool n, ∑ b' : CavBool n, wBool tp ω * wBool tq b' * c) = c := by
    simp_rw [← Finset.sum_mul]; simp_rw [← Finset.mul_sum, sum_wBool, mul_one]
    rw [sum_wBool, one_mul]
  have hrew : -(p / (n : ℝ)) * edgeJoint n β r tp tq m +
        (q / (n : ℝ)) * r ^ (2 * (m + 1)) * spinJoint n β r tp tq m + mainComp =
      ∑ ω : EdgeBool n, ∑ b' : CavBool n, wBool tp ω * wBool tq b' *
        (-(p / (n : ℝ)) * (∑ e₀ : nonDiagPairs (V := Fin n), edgeMom n β r m ω b' e₀) +
          (q / (n : ℝ)) * r ^ (2 * (m + 1)) *
            (∑ ik : Fin n × Fin n, spinMom n β r m ω b' ik.1) + mainComp) := by
    dsimp only [edgeJoint, spinJoint]
    conv_lhs => rhs; rw [← hc3 mainComp]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b' _ ↦ by ring
  refine hrew.trans_le ((Finset.sum_le_sum fun ω _ ↦ Finset.sum_le_sum fun b' _ ↦
    mul_le_mul_of_nonneg_left (hωb ω b')
      (mul_nonneg (wBool_nonneg htp0 htp1 ω) (wBool_nonneg htq0 htq1 b'))).trans_eq (hc3 (p / 2)))

private lemma phiDeriv_le {n : ℕ} (hn : 1 ≤ n) (β d : ℝ) (_hd : 0 ≤ d) {r : ℝ} (hr : |r| ≤ 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    phiDeriv n β d r t ≤
      ((eaEdgeProb d n : ℝ) / 2 + 3 * (n : ℝ) * (eaEdgeProb d n : ℝ) ^ 2) * lBeta β := by
  let p : ℝ := (eaEdgeProb d n : ℝ); let q : ℝ := (eaCavityProb d n : ℝ)
  let tp := t * p; let tq := (1 - t) * q
  have hp0 : 0 ≤ p := (eaEdgeProb d n).2.1; have hp1 : p ≤ 1 := (eaEdgeProb d n).2.2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq_eq : q = ((n : ℝ) - 1) * p / (n : ℝ) := eaCavityProb_coe_of_pos hn
  have hq0 : 0 ≤ q := (eaCavityProb d n).2.1
  have hq_le_p : q ≤ p := by
    rw [hq_eq, mul_div_right_comm]
    exact mul_le_of_le_one_left hp0 ((div_le_one hn_pos).mpr (by linarith))
  have htp0 : 0 ≤ tp := mul_nonneg ht.1 hp0
  have htp_p : tp ≤ p := mul_le_of_le_one_left hp0 ht.2; have htp1 : tp ≤ 1 := htp_p.trans hp1
  have htq0 : 0 ≤ tq := mul_nonneg (sub_nonneg.mpr ht.2) hq0
  have htq_p : tq ≤ p := (mul_le_of_le_one_left hq0 (by linarith [ht.1])).trans hq_le_p
  have htq1 : tq ≤ 1 := htq_p.trans hp1
  have hCompHasSum : HasSum
      (fun m : ℕ ↦ coeffC β m * (-(1 / 2 : ℝ) * (((n : ℝ) - 1) * p) * r ^ (4 * (m + 1))))
      ((1 / 2 : ℝ) * (((n : ℝ) - 1) * p) * eaInterpCompensator β r) := by
    have h0 : HasSum
        (fun m : ℕ ↦ coeffC β m * (-(1 / 2 : ℝ) * (((n : ℝ) - 1) * p) * r ^ (4 * (m + 1))))
        (((1 / 2 : ℝ) * (((n : ℝ) - 1) * p)) * (-(-eaInterpCompensator β r))) :=
      ((hasSum_coeffC_mul_pow_four β hr).neg.mul_left _).congr_fun fun m ↦ by ring
    rwa [neg_neg] at h0
  have hTotHasSum : HasSum (fun m : ℕ ↦ coeffC β m * (-(p / (n : ℝ)) * edgeSum n β r tp tq m +
        (q / (n : ℝ)) * r ^ (2 * (m + 1)) * spinSum n β r tp tq m +
        -(1 / 2 : ℝ) * (((n : ℝ) - 1) * p) * r ^ (4 * (m + 1)))) (phiDeriv n β d r t) := by
    rw [show phiDeriv n β d r t = (1 / (n : ℝ)) * (p * dEdgeDiff n β r tp tq) +
        -(1 / (n : ℝ)) * (q * dCavDiff n β r tp tq) +
        (1 / 2 : ℝ) * (((n : ℝ) - 1) * p) * eaInterpCompensator β r from by
      dsimp only [phiDeriv]; ring]
    exact (((phiDeriv_hasSum_edge β hr p tp tq).add
      (phiDeriv_hasSum_cav β hr q tp tq)).add hCompHasSum).congr_fun fun m ↦ by ring
  have hterm_le (m : ℕ) : -(p / (n : ℝ)) * edgeSum n β r tp tq m +
        (q / (n : ℝ)) * r ^ (2 * (m + 1)) * spinSum n β r tp tq m +
        -(1 / 2 : ℝ) * (((n : ℝ) - 1) * p) * r ^ (4 * (m + 1)) ≤ p / 2 + 3 * (n : ℝ) * p ^ 2 := by
    have hnn_np2 : 0 ≤ (n : ℝ) * p ^ 2 := mul_nonneg hn_pos.le (sq_nonneg p)
    linarith [edge_tv_err_le hn β hr hp0 htp0 htp1 htp_p htq0 htq1 m,
      cav_tv_err_le hn β hr hp0 hq0 hq_le_p htp0 htp1 htq0 htq1 htq_p m,
      mom_replica_le hn β hr hp0 hq_eq htp0 htp1 htq0 htq1 m]
  have hRHS := (hasSum_coeffC_mul_pow_four β (r := 1) (by norm_num)).mul_right
    (p / 2 + 3 * (n : ℝ) * p ^ 2)
  simp only [one_pow, mul_one] at hRHS
  rw [show -eaInterpCompensator β 1 * (p / 2 + 3 * (n : ℝ) * p ^ 2) =
      (p / 2 + 3 * (n : ℝ) * p ^ 2) * lBeta β from by
    rw [eaInterpCompensator_def, ← integral_neg, mul_comm]
    congr 2; ext x; simp only [one_pow, mul_one]; ring] at hRHS
  exact hasSum_le (fun m ↦ mul_le_mul_of_nonneg_left (hterm_le m) (coeffC_nonneg β m))
    hTotHasSum hRHS

/-- Replica-symmetric Guerra interpolation upper bound comparing the `t = 1` quenched
normalized log-partition density on $G(n, p_n(d))$ with the `t = 0` single-site cavity free
energy density for `n ≥ 1`, `0 ≤ d`, and `0 ≤ r ≤ 1`. -/
theorem eaInterpFreeEnergy_one_le_zero_add {n : ℕ} (hn : 1 ≤ n) (β d : ℝ) (hd : 0 ≤ d)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    eaInterpFreeEnergy n β d r 1 ≤
      eaInterpFreeEnergy n β d r 0 +
        ((eaEdgeProb d n : ℝ) / 2 + 3 * (n : ℝ) * (eaEdgeProb d n : ℝ) ^ 2) *
          ∫ x : ℝ, (-(1 / 2 : ℝ) * Real.log (1 - tanhHalf β x ^ 2)) ∂gaussianReal 0 1 := by
  have hr : |r| ≤ 1 := by rwa [abs_of_nonneg hr0]
  let C : ℝ := ((eaEdgeProb d n : ℝ) / 2 + 3 * (n : ℝ) * (eaEdgeProb d n : ℝ) ^ 2) * lBeta β
  let ψ : ℝ → ℝ := fun t ↦ phiPoly n β d r t - C * t
  have hderiv (t : ℝ) : HasDerivAt ψ (phiDeriv n β d r t - C) t :=
    (hasDerivAt_phiPoly n β d r t).sub ((hasDerivAt_id t).const_mul C |>.congr_deriv (by ring))
  have hanti : AntitoneOn ψ (Set.Icc (0 : ℝ) 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt).continuousOn
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hderiv t).deriv]
        exact sub_nonpos.mpr (phiDeriv_le hn β d hd hr ⟨ht.1.le, ht.2.le⟩)
  have h01 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  change phiPoly n β d r 1 - C * 1 ≤ phiPoly n β d r 0 - C * 0 at h01
  rw [phiPoly_eq_eaInterpFreeEnergy β d r ⟨zero_le_one, le_rfl⟩,
    phiPoly_eq_eaInterpFreeEnergy β d r ⟨le_rfl, zero_le_one⟩, mul_one, mul_zero, sub_zero] at h01
  dsimp only [C, lBeta] at h01; linarith

end MainBound

end PaperLib.ProbabilityTheory
