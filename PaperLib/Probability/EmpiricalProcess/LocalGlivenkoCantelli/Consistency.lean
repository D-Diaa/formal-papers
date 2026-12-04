module

public import PaperLib.Probability.EmpiricalProcess.LocalGlivenkoCantelli.Measure
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Probability.Independence.BorelCantelli

/-!
# Uniform Consistency of the Bernoulli Empirical Mean and the Cohen–Kontorovich Theorem

Unconditional proof under standard Lean axioms of the Cohen–Kontorovich local Glivenko–Cantelli
theorem for product Bernoulli distributions on $\{0, 1\}^{\mathbb{N}}$: a parameter profile
$p : \mathbb{N} \to [0, 1]$ (`unitInterval`) lies in $\dot{\mathcal{L}} = \{p : T(p) < \infty\}$
(`PaperLib.ProbabilityTheory.IsInDotLGC`) if and only if the uniform $\ell_\infty$ risk
`PaperLib.ProbabilityTheory.mleUniformERisk n p` (equivalently
`PaperLib.ProbabilityTheory.mleUniformRisk n p`) of the empirical mean
`PaperLib.ProbabilityTheory.bernoulliMLE` converges to $0$ as $n \to \infty$.

Along the way we establish cylinder-event probability formulas, exact single-coordinate $L^2$
variance and sharp $L^1$ deviation bounds ($1 / (2 \sqrt{n})$) for `bernoulliMLE`, a Chebyshev
single-coordinate tail bound, sub-Gaussian MGF and one- and two-sided Hoeffding exponential tail
bounds $\mu_n(p)(|\hat{p}_{n, j} - p_j| > \varepsilon) \le 2 \exp(-2 n \varepsilon^2)$,
combinatorial binomial upper-tail bounds $\binom{n}{k} p_j^k \le (e n p_j / k)^k$, the sharp
almost-sure $\tfrac{1}{2}$ lower bound outside $\dot{\mathcal{L}}$, and full learnability
equivalences for `IsInDotLGC` and sublevel classes `lgcClassST s t` ($t < \infty$).

## Main declarations

- Cylinder probabilities & independence: `measure_allTrue_subset_bernoulliSampleMeasure`,
  `measure_allTrue_bernoulliSampleMeasure`, `iIndepSet_allTrue_bernoulliSampleMeasure`.
- Exact single-coordinate MSE, sharp $1 / (2 \sqrt{n})$ $L^1$ bounds, and coordinatewise
  consistency: `integral_sq_bernoulliMLE_sub`, `integral_sq_bernoulliMLE_sub_le`,
  `integral_abs_bernoulliMLE_sub_le_sqrt`, `integral_abs_bernoulliMLE_sub_le`,
  `lintegral_edist_bernoulliMLE_le`, `tendsto_integral_abs_bernoulliMLE_sub`,
  `tendsto_lintegral_edist_bernoulliMLE`.
- Chebyshev, sub-Gaussian / Hoeffding, and combinatorial binomial tail bounds:
  `measure_ge_abs_bernoulliMLE_sub_le`, `hasSubgaussianMGF_coordIndicator_sub`,
  `hasSubgaussianMGF_bernoulliMLE_sub`, `measure_ge_bernoulliMLE_sub_le_hoeffding`,
  `measure_ge_sub_bernoulliMLE_le_hoeffding`, `measure_ge_abs_bernoulliMLE_sub_le_hoeffding`,
  `measure_gt_abs_bernoulliMLE_sub_le_hoeffding`, `measure_card_true_ge_le_choose_mul_pow`,
  `measure_card_true_ge_le_exp_div_pow`.
- Necessity outside $\dot{\mathcal{L}}$: `ae_half_le_eSupDist_bernoulliMLE_of_not_isInDotLGC`,
  `half_le_mleUniformERisk_of_not_isInDotLGC`, `half_le_mleUniformRisk_of_not_isInDotLGC`,
  `isInDotLGC_of_tendsto_mleUniformERisk`, `isInDotLGC_of_tendsto_mleUniformRisk`.
- Sufficiency & Cohen–Kontorovich equivalences: `tendsto_mleUniformERisk_zero_of_isInDotLGC`,
  `tendsto_mleUniformRisk_zero_of_isInDotLGC`, `isInDotLGC_iff_tendsto_mleUniformERisk`,
  `isInDotLGC_iff_tendsto_mleUniformRisk`, `setOf_isInDotLGC_eq_setOf_tendsto_mleUniformERisk`,
  `setOf_isInDotLGC_eq_setOf_tendsto_mleUniformRisk`.
- Family learnability & witnesses: `subset_isInDotLGC_iff_isLearnableBy_bernoulliMLE`,
  `isLearnableBy_isInDotLGC_bernoulliMLE`, `isLearnableProfileFamily_isInDotLGC`,
  `isKernelLearnableFamily_isInDotLGC`, `isLearnableBy_lgcClassST_bernoulliMLE`,
  `isLearnableProfileFamily_lgcClassST`, `isKernelLearnableFamily_lgcClassST`,
  `tendsto_mleUniformERisk_geometricHalfProfile`, `half_le_mleUniformERisk_const_half`,
  `not_isLearnableBy_const_half_bernoulliMLE`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Cylinder Probabilities & Coordinate Independence -/

private lemma bernoulliMeasure_singleton_true (q : unitInterval) :
    bernoulliMeasure true false q ({true} : Set Bool) = ENNReal.ofReal (q : ℝ) := by
  rw [bernoulliMeasure_apply_of_mem_of_notMem q MeasurableSet.of_discrete
    (Set.mem_singleton true) (by simp), ENNReal.ofReal_eq_coe_nnreal q.2.1]; rfl

private lemma pi_bernoulliMeasure_allTrue (n : ℕ) (q : unitInterval) (s : Finset (Fin n)) :
    (Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false q)
        {y : Fin n → Bool | ∀ i ∈ s, y i = true} = ENNReal.ofReal ((q : ℝ) ^ s.card) := by
  have hset : {y : Fin n → Bool | ∀ i ∈ s, y i = true} =
      Set.univ.pi (fun i : Fin n ↦ if i ∈ s then ({true} : Set Bool) else Set.univ) := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    exact ⟨fun hy i ↦ by split_ifs with hi <;> [exact hy i hi; trivial],
      fun hy i hi ↦ by simpa [hi] using hy i⟩
  rw [hset, Measure.pi_pi]
  have hprod : (∏ i : Fin n,
        bernoulliMeasure true false q (if i ∈ s then ({true} : Set Bool) else Set.univ)) =
      ∏ _i ∈ s, ENNReal.ofReal (q : ℝ) := by
    rw [← Finset.prod_subset (Finset.subset_univ s)]
    · exact Finset.prod_congr rfl fun i hi ↦ by
        rw [show (if i ∈ s then ({true} : Set Bool) else Set.univ) = {true} by simp [hi],
          bernoulliMeasure_singleton_true]
    · exact fun i _ hi ↦ by simp [hi]
  rw [hprod, Finset.prod_const, ← ENNReal.ofReal_pow q.2.1]

private lemma measurable_sampleCol (n j : ℕ) :
    Measurable (fun (X : Fin n → ℕ → Bool) (i : Fin n) ↦ X i j) :=
  measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply j).comp (measurable_pi_apply i)

/-- Under `bernoulliSampleMeasure n p`, the event that coordinate $j$ equals `true` on every sample
index in $s \subseteq \mathrm{Fin}\,n$ has probability $p_j^{|s|}$. -/
theorem measure_allTrue_subset_bernoulliSampleMeasure (n : ℕ) (p : ℕ → unitInterval) (j : ℕ)
    (s : Finset (Fin n)) :
    bernoulliSampleMeasure n p {X | ∀ i ∈ s, X i j = true} =
      ENNReal.ofReal ((p j : ℝ) ^ s.card) := by
  have hlaw := (hasLaw_sampleCol_bernoulliSampleMeasure n p j).map_eq
  have hmeas : MeasurableSet {y : Fin n → Bool | ∀ i ∈ s, y i = true} :=
    MeasurableSet.of_discrete
  calc bernoulliSampleMeasure n p {X | ∀ i ∈ s, X i j = true}
      = ((bernoulliSampleMeasure n p).map (fun (X : Fin n → ℕ → Bool) (i : Fin n) ↦ X i j))
          {y : Fin n → Bool | ∀ i ∈ s, y i = true} :=
        (Measure.map_apply (measurable_sampleCol n j) hmeas).symm
    _ = ENNReal.ofReal ((p j : ℝ) ^ s.card) := by rw [hlaw]; exact pi_bernoulliMeasure_allTrue ..

/-- Under `bernoulliSampleMeasure n p`, the all-ones event on coordinate $j$ across all $n$ samples
has probability $p_j^n$. -/
theorem measure_allTrue_bernoulliSampleMeasure (n : ℕ) (p : ℕ → unitInterval) (j : ℕ) :
    bernoulliSampleMeasure n p {X | ∀ i : Fin n, X i j = true} =
      ENNReal.ofReal ((p j : ℝ) ^ n) := by
  simpa using measure_allTrue_subset_bernoulliSampleMeasure n p j Finset.univ

/-- Under `bernoulliSampleMeasure n p`, the all-ones events $\{X : \forall i, X^{(i)}_j =
\mathrm{true}\}$ are mutually independent across $j \in \mathbb{N}$. -/
theorem iIndepSet_allTrue_bernoulliSampleMeasure (n : ℕ) (p : ℕ → unitInterval) :
    iIndepSet (fun j : ℕ ↦ {X : Fin n → ℕ → Bool | ∀ i : Fin n, X i j = true})
      (bernoulliSampleMeasure n p) := by
  let S : Set (Fin n → Bool) := {y : Fin n → Bool | ∀ i : Fin n, y i = true}
  have hS : MeasurableSet S := MeasurableSet.of_discrete
  change iIndepSet (fun j ↦ (fun (X : Fin n → ℕ → Bool) (i : Fin n) ↦ X i j) ⁻¹' S) _
  rw [iIndepSet_iff_meas_biInter (fun j ↦ hS.preimage (measurable_sampleCol n j))]
  exact fun s ↦ (iIndepFun_sampleCol_bernoulliSampleMeasure n p).measure_inter_preimage_eq_mul s
    (fun _ _ ↦ hS)

/-! ### Exact MSE, Sharp $L^1$ Bounds, and Chebyshev / Binomial Tails -/

private lemma integral_indicator_allTrue_pi (n : ℕ) (q : unitInterval) (s : Finset (Fin n)) :
    ∫ y : Fin n → Bool,
      ({y : Fin n → Bool | ∀ i ∈ s, y i = true}.indicator (1 : (Fin n → Bool) → ℝ) y)
        ∂(Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false q) = (q : ℝ) ^ s.card := by
  rw [integral_indicator_one MeasurableSet.of_discrete, measureReal_def,
    pi_bernoulliMeasure_allTrue, ENNReal.toReal_ofReal (pow_nonneg q.2.1 s.card)]

/-- Exact single-coordinate mean squared error of `bernoulliMLE` for $n \ge 1$:
$\mathbb{E}[(\hat{p}_{n, j} - p_j)^2] = p_j (1 - p_j) / n$. -/
theorem integral_sq_bernoulliMLE_sub (p : ℕ → unitInterval) {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    ∫ X, ((bernoulliMLE n X j : ℝ) - (p j : ℝ)) ^ 2 ∂(bernoulliSampleMeasure n p) =
      (p j : ℝ) * (1 - (p j : ℝ)) / (n : ℝ) := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
  set q : unitInterval := p j
  let ν : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false q
  let f : Fin n → (Fin n → Bool) → ℝ := fun i y ↦ if y i then (1 : ℝ) else 0
  let g : (Fin n → Bool) → ℝ := fun y ↦ ((∑ i : Fin n, f i y) / (n : ℝ) - (q : ℝ)) ^ 2
  have hpush : ∫ X, ((bernoulliMLE n X j : ℝ) - (q : ℝ)) ^ 2 ∂(bernoulliSampleMeasure n p) =
      ∫ y, g y ∂ν := by
    have hlaw : (bernoulliSampleMeasure n p).map (fun X (i : Fin n) ↦ X i j) = ν :=
      (hasLaw_sampleCol_bernoulliSampleMeasure n p j).map_eq
    have heq : (fun X : Fin n → ℕ → Bool ↦ ((bernoulliMLE n X j : ℝ) - (q : ℝ)) ^ 2) =
        fun X ↦ g (fun i ↦ X i j) := funext fun X ↦ by simp [g, f, coe_bernoulliMLE_of_pos hn]
    rw [heq, ← hlaw, integral_map (measurable_sampleCol n j).aemeasurable
      (measurable_of_finite g).aestronglyMeasurable]
  rw [hpush]
  have hint_f : ∀ i : Fin n, ∫ y, f i y ∂ν = (q : ℝ) := fun i ↦ by
    have hind : f i =
        ({y : Fin n → Bool | ∀ r ∈ ({i} : Finset (Fin n)), y r = true}).indicator
          (1 : (Fin n → Bool) → ℝ) := funext fun y ↦ by cases hy : y i <;> simp [f, hy]
    rw [hind]; simpa [ν] using integral_indicator_allTrue_pi n q {i}
  have hint_mul : ∀ i i' : Fin n, ∫ y, f i y * f i' y ∂ν =
      if i = i' then (q : ℝ) else (q : ℝ) ^ 2 := fun i i' ↦ by
    have hind : (fun y ↦ f i y * f i' y) =
        ({y : Fin n → Bool | ∀ r ∈ ({i, i'} : Finset (Fin n)), y r = true}).indicator
          (1 : (Fin n → Bool) → ℝ) := funext fun y ↦ by
      cases hi : y i <;> cases hi' : y i' <;> simp [f, hi, hi']
    rw [hind, integral_indicator_allTrue_pi]
    by_cases h : i = i'
    · subst h; simp
    · simp [h, Finset.card_pair h]
  let htermFn : Fin n → Fin n → (Fin n → Bool) → ℝ :=
    fun i i' y ↦ f i y * f i' y - (q : ℝ) * f i y - (q : ℝ) * f i' y + (q : ℝ) ^ 2
  have hfactor : ∀ y : Fin n → Bool, g y = ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ i' : Fin n,
      htermFn i i' y := fun y ↦ by
    have hdiff : (∑ i : Fin n, f i y) / (n : ℝ) - (q : ℝ) =
        (∑ i : Fin n, (f i y - (q : ℝ))) / (n : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hne]
    change ((∑ i : Fin n, f i y) / (n : ℝ) - (q : ℝ)) ^ 2 = _
    rw [hdiff, div_pow, div_eq_inv_mul, sq (∑ i : Fin n, (f i y - (q : ℝ))), Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i' _ ↦ by dsimp [htermFn]; ring
  have hterm : ∀ i i' : Fin n, ∫ y, htermFn i i' y ∂ν =
      if i = i' then (q : ℝ) * (1 - (q : ℝ)) else 0 := fun i i' ↦ by
    have h123 : Integrable (fun y ↦ f i y * f i' y - (q : ℝ) * f i y - (q : ℝ) * f i' y) ν :=
      Integrable.of_finite
    have h12 : Integrable (fun y ↦ f i y * f i' y - (q : ℝ) * f i y) ν := Integrable.of_finite
    dsimp only [htermFn]
    rw [integral_add h123 (integrable_const _), integral_sub h12 Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
      hint_mul, hint_f, hint_f]
    split_ifs <;> ring
  calc ∫ y, g y ∂ν
      = ∫ y, ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ i' : Fin n, htermFn i i' y ∂ν :=
        integral_congr_ae (Eventually.of_forall hfactor)
    _ = ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ i' : Fin n, ∫ y, htermFn i i' y ∂ν := by
        rw [integral_const_mul, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦
          integral_finsetSum _ fun _ _ ↦ Integrable.of_finite
    _ = ((n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ i' : Fin n,
          (if i = i' then (q : ℝ) * (1 - (q : ℝ)) else 0) := by
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ hterm i i'
    _ = ((n : ℝ) ^ 2)⁻¹ * ((n : ℝ) * ((q : ℝ) * (1 - (q : ℝ)))) := by
        simp [Finset.sum_ite_eq, nsmul_eq_mul]
    _ = (q : ℝ) * (1 - (q : ℝ)) / (n : ℝ) := by field_simp [hne]

/-- Universal single-coordinate MSE upper bound $\mathbb{E}[(\hat{p}_{n, j} - p_j)^2] \le
1 / (4 n)$ for $n \ge 1$. -/
theorem integral_sq_bernoulliMLE_sub_le (p : ℕ → unitInterval) {n : ℕ} (hn : 1 ≤ n)
    (j : ℕ) :
    ∫ X, ((bernoulliMLE n X j : ℝ) - (p j : ℝ)) ^ 2 ∂(bernoulliSampleMeasure n p) ≤
      1 / (4 * (n : ℝ)) := by
  rw [integral_sq_bernoulliMLE_sub p hn j]
  have hq : (p j : ℝ) * (1 - (p j : ℝ)) ≤ 1 / 4 := by
    nlinarith [sq_nonneg ((p j : ℝ) - 1 / 2)]
  calc (p j : ℝ) * (1 - (p j : ℝ)) / (n : ℝ)
      ≤ (1 / 4) / (n : ℝ) := div_le_div_of_nonneg_right hq (Nat.cast_nonneg n)
    _ = 1 / (4 * (n : ℝ)) := by ring

private lemma measurable_bernoulliMLE_coord (n j : ℕ) :
    Measurable (fun X : Fin n → ℕ → Bool ↦ (bernoulliMLE n X j : ℝ)) :=
  (measurable_pi_apply j).comp (measurable_coe_bernoulliMLE n)

private lemma measurable_abs_bernoulliMLE_sub (p : ℕ → unitInterval) (n j : ℕ) :
    Measurable (fun X : Fin n → ℕ → Bool ↦ |(bernoulliMLE n X j : ℝ) - (p j : ℝ)|) :=
  continuous_abs.measurable.comp ((measurable_bernoulliMLE_coord n j).sub measurable_const)

private lemma abs_bernoulliMLE_sub_le_one (p : ℕ → unitInterval) (n j : ℕ)
    (X : Fin n → ℕ → Bool) : |(bernoulliMLE n X j : ℝ) - (p j : ℝ)| ≤ 1 :=
  abs_le.mpr ⟨by linarith [(bernoulliMLE n X j).2.1, (p j).2.2],
    by linarith [(bernoulliMLE n X j).2.2, (p j).2.1]⟩

private lemma integrable_abs_bernoulliMLE_sub (p : ℕ → unitInterval) (n j : ℕ) :
    Integrable (fun X ↦ |(bernoulliMLE n X j : ℝ) - (p j : ℝ)|)
      (bernoulliSampleMeasure n p) :=
  (integrable_const (1 : ℝ)).mono' (measurable_abs_bernoulliMLE_sub p n j).aestronglyMeasurable
    (Eventually.of_forall fun X ↦ by
      rw [Real.norm_eq_abs, abs_abs]; exact abs_bernoulliMLE_sub_le_one p n j X)

private lemma integrable_sq_bernoulliMLE_sub (p : ℕ → unitInterval) (n j : ℕ) :
    Integrable (fun X ↦ ((bernoulliMLE n X j : ℝ) - (p j : ℝ)) ^ 2)
      (bernoulliSampleMeasure n p) :=
  (integrable_const (1 : ℝ)).mono'
    (((measurable_bernoulliMLE_coord n j).sub measurable_const).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun X ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (abs_bernoulliMLE_sub_le_one p n j X))

/-- Sharp variance-controlled single-coordinate $L^1$ bound
$\mathbb{E}[|\hat{p}_{n, j} - p_j|] \le \sqrt{p_j (1 - p_j) / n}$ for $n \ge 1$. -/
theorem integral_abs_bernoulliMLE_sub_le_sqrt (p : ℕ → unitInterval) {n : ℕ} (hn : 1 ≤ n)
    (j : ℕ) :
    ∫ X, |(bernoulliMLE n X j : ℝ) - (p j : ℝ)| ∂(bernoulliSampleMeasure n p) ≤
      Real.sqrt ((p j : ℝ) * (1 - (p j : ℝ)) / (n : ℝ)) := by
  set μ := bernoulliSampleMeasure n p
  set Z : (Fin n → ℕ → Bool) → ℝ := fun X ↦ (bernoulliMLE n X j : ℝ) - (p j : ℝ)
  set v : ℝ := (p j : ℝ) * (1 - (p j : ℝ)) / (n : ℝ)
  have hv_nonneg : 0 ≤ v :=
    div_nonneg (mul_nonneg (p j).2.1 (sub_nonneg.mpr (p j).2.2)) (Nat.cast_nonneg n)
  have hsq : ∫ X, Z X ^ 2 ∂μ = v := integral_sq_bernoulliMLE_sub p hn j
  rcases hv_nonneg.eq_or_lt with hv0 | hv_pos
  · have hzero : (fun X ↦ Z X ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun X ↦ sq_nonneg (Z X))
        (integrable_sq_bernoulliMLE_sub p n j)).mp (hsq.trans hv0.symm)
    have habs0 : (fun X ↦ |Z X|) =ᵐ[μ] fun _ ↦ (0 : ℝ) :=
      hzero.mono fun X hX ↦ by simp [sq_eq_zero_iff.mp hX]
    rw [integral_congr_ae habs0, integral_zero]
    exact Real.sqrt_nonneg v
  · set c : ℝ := Real.sqrt v
    have hc_pos : 0 < c := Real.sqrt_pos.mpr hv_pos
    have hpt : ∀ X, |Z X| ≤ Z X ^ 2 / (2 * c) + c / 2 := fun X ↦ by
      have h2 : |Z X| * (2 * c) ≤ Z X ^ 2 + c ^ 2 := by
        nlinarith [sq_nonneg (|Z X| - c), sq_abs (Z X)]
      calc |Z X| ≤ (Z X ^ 2 + c ^ 2) / (2 * c) := (le_div_iff₀ (by positivity)).mpr h2
        _ = Z X ^ 2 / (2 * c) + c / 2 := by field_simp [hc_pos.ne']
    calc ∫ X, |Z X| ∂μ
        ≤ ∫ X, (Z X ^ 2 / (2 * c) + c / 2) ∂μ :=
          integral_mono (integrable_abs_bernoulliMLE_sub p n j)
            (((integrable_sq_bernoulliMLE_sub p n j).div_const (2 * c)).add (integrable_const _))
            hpt
      _ = (∫ X, Z X ^ 2 ∂μ) / (2 * c) + c / 2 := by
          rw [integral_add ((integrable_sq_bernoulliMLE_sub p n j).div_const (2 * c))
            (integrable_const _), integral_div, integral_const, probReal_univ, smul_eq_mul,
            one_mul]
      _ = c := by rw [hsq, ← Real.sq_sqrt hv_nonneg]; field_simp [hc_pos.ne']; ring

/-- Sharp universal single-coordinate $L^1$ bound
$\mathbb{E}[|\hat{p}_{n, j} - p_j|] \le 1 / (2 \sqrt{n})$ for $n \ge 1$. -/
theorem integral_abs_bernoulliMLE_sub_le (p : ℕ → unitInterval) {n : ℕ} (hn : 1 ≤ n)
    (j : ℕ) :
    ∫ X, |(bernoulliMLE n X j : ℝ) - (p j : ℝ)| ∂(bernoulliSampleMeasure n p) ≤
      1 / (2 * Real.sqrt n) := by
  have hq : (p j : ℝ) * (1 - (p j : ℝ)) ≤ 1 / 4 := by
    nlinarith [sq_nonneg ((p j : ℝ) - 1 / 2)]
  refine (integral_abs_bernoulliMLE_sub_le_sqrt p hn j).trans ?_
  calc Real.sqrt ((p j : ℝ) * (1 - (p j : ℝ)) / (n : ℝ))
      ≤ Real.sqrt ((1 / 4) / (n : ℝ)) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hq (Nat.cast_nonneg n))
    _ = 1 / (2 * Real.sqrt n) := by
        rw [div_div, Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- Extended-nonnegative single-coordinate $L^1$ bound
$\int^{-} \mathrm{edist}(\hat{p}_{n, j}, p_j) \le \mathrm{ofReal}(1 / (2 \sqrt{n}))$ for
$n \ge 1$. -/
theorem lintegral_edist_bernoulliMLE_le (p : ℕ → unitInterval) {n : ℕ} (hn : 1 ≤ n)
    (j : ℕ) :
    ∫⁻ X, edist (bernoulliMLE n X j : ℝ) (p j : ℝ) ∂(bernoulliSampleMeasure n p) ≤
      ENNReal.ofReal (1 / (2 * Real.sqrt n)) := by
  have heq : (fun X : Fin n → ℕ → Bool ↦ edist (bernoulliMLE n X j : ℝ) (p j : ℝ)) =
      fun X ↦ ENNReal.ofReal |(bernoulliMLE n X j : ℝ) - (p j : ℝ)| :=
    funext fun X ↦ by rw [edist_dist, Real.dist_eq]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal (integrable_abs_bernoulliMLE_sub p n j)
    (Eventually.of_forall fun _ ↦ abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (integral_abs_bernoulliMLE_sub_le p hn j)

/-- Coordinatewise $L^1$ consistency of `bernoulliMLE`: for every profile $p$ and coordinate $j$,
$\mathbb{E}[|\hat{p}_{n, j} - p_j|] \to 0$ as $n \to \infty$. -/
theorem tendsto_integral_abs_bernoulliMLE_sub (p : ℕ → unitInterval) (j : ℕ) :
    Tendsto
      (fun n ↦ ∫ X, |(bernoulliMLE n X j : ℝ) - (p j : ℝ)| ∂(bernoulliSampleMeasure n p))
      atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ ↦ 2 * Real.sqrt n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨⌈max 0 b⌉₊ ^ 2, fun n hn ↦ by
      have hb : max 0 b ≤ Real.sqrt n := by
        rw [← Real.sqrt_sq (le_max_left 0 b)]
        exact Real.sqrt_le_sqrt <|
          ((sq_le_sq₀ (le_max_left 0 b) (Nat.cast_nonneg _)).mpr (Nat.le_ceil _)).trans
            (by exact_mod_cast hn)
      linarith [le_max_right 0 b, Real.sqrt_nonneg n]⟩
  exact squeeze_zero' (Eventually.of_forall fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ integral_abs_bernoulliMLE_sub_le p hn j⟩)
    (tendsto_const_nhds.div_atTop hnat)

/-- Extended-nonnegative coordinatewise $L^1$ consistency of `bernoulliMLE`. -/
theorem tendsto_lintegral_edist_bernoulliMLE (p : ℕ → unitInterval) (j : ℕ) :
    Tendsto (fun n ↦ ∫⁻ X, edist (bernoulliMLE n X j : ℝ) (p j : ℝ)
        ∂(bernoulliSampleMeasure n p)) atTop (𝓝 0) := by
  have hof := (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_integral_abs_bernoulliMLE_sub p j)
  rw [ENNReal.ofReal_zero] at hof
  refine hof.congr fun n ↦ ?_
  rw [Function.comp_apply,
    ofReal_integral_eq_lintegral_ofReal (integrable_abs_bernoulliMLE_sub p n j)
      (Eventually.of_forall fun _ ↦ abs_nonneg _)]
  exact lintegral_congr fun X ↦ by rw [edist_dist, Real.dist_eq]

/-- Chebyshev single-coordinate tail bound for `bernoulliMLE`: for $n \ge 1$ and $\varepsilon > 0$,
$\mu_n(p)(|\hat{p}_{n, j} - p_j| \ge \varepsilon) \le 1 / (4 n \varepsilon^2)$. -/
theorem measure_ge_abs_bernoulliMLE_sub_le (p : ℕ → unitInterval) {n : ℕ} (hn : 1 ≤ n)
    (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    bernoulliSampleMeasure n p {X | ε ≤ |(bernoulliMLE n X j : ℝ) - (p j : ℝ)|} ≤
      ENNReal.ofReal (1 / (4 * (n : ℝ) * ε ^ 2)) := by
  set μ := bernoulliSampleMeasure n p
  set E : Set (Fin n → ℕ → Bool) := {X | ε ≤ |(bernoulliMLE n X j : ℝ) - (p j : ℝ)|}
  have hE : MeasurableSet E :=
    measurableSet_le measurable_const (measurable_abs_bernoulliMLE_sub p n j)
  have hmul : ENNReal.ofReal (ε ^ 2) * μ E ≤ ENNReal.ofReal (1 / (4 * (n : ℝ))) :=
    calc ENNReal.ofReal (ε ^ 2) * μ E
        = ∫⁻ _X in E, ENNReal.ofReal (ε ^ 2) ∂μ := by rw [setLIntegral_const]
      _ ≤ ∫⁻ X in E, ENNReal.ofReal (((bernoulliMLE n X j : ℝ) - (p j : ℝ)) ^ 2) ∂μ :=
          setLIntegral_mono' hE fun X hX ↦ ENNReal.ofReal_le_ofReal <| by
            rw [← sq_abs ((bernoulliMLE n X j : ℝ) - (p j : ℝ))]
            exact pow_le_pow_left₀ hε.le hX 2
      _ ≤ ∫⁻ X, ENNReal.ofReal (((bernoulliMLE n X j : ℝ) - (p j : ℝ)) ^ 2) ∂μ :=
          setLIntegral_le_lintegral E _
      _ = ENNReal.ofReal (∫ X, ((bernoulliMLE n X j : ℝ) - (p j : ℝ)) ^ 2 ∂μ) :=
          (ofReal_integral_eq_lintegral_ofReal (integrable_sq_bernoulliMLE_sub p n j)
            (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
      _ ≤ ENNReal.ofReal (1 / (4 * (n : ℝ))) :=
          ENNReal.ofReal_le_ofReal (integral_sq_bernoulliMLE_sub_le p hn j)
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε
  rw [show 1 / (4 * (n : ℝ) * ε ^ 2) = (1 / (4 * (n : ℝ))) / (ε ^ 2) by ring,
    ENNReal.ofReal_div_of_pos hε2_pos,
    ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hε2_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hmul

/-- Each centered single-sample Bernoulli coordinate indicator
$\mathbf{1}_{X^{(i)}_j = \mathrm{true}} - p_j$ has sub-Gaussian MGF with variance proxy $1 / 4$
under `bernoulliSampleMeasure n p`. -/
theorem hasSubgaussianMGF_coordIndicator_sub (p : ℕ → unitInterval) (n : ℕ) (i : Fin n)
    (j : ℕ) :
    HasSubgaussianMGF
      (fun X : Fin n → ℕ → Bool ↦ (if X i j then (1 : ℝ) else 0) - (p j : ℝ))
      (1 / 4 : ℝ≥0) (bernoulliSampleMeasure n p) := by
  set q : unitInterval := p j
  set f : (Fin n → ℕ → Bool) → ℝ := fun X ↦ (if X i j then (1 : ℝ) else 0) - (q : ℝ)
  have hf_meas : Measurable f :=
    ((measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      ((measurable_pi_apply j).comp (measurable_pi_apply i))).sub measurable_const
  have hf_mem : ∀ X, f X ∈ Set.Icc (-(q : ℝ)) (1 - (q : ℝ)) := fun X ↦ by
    cases h : X i j <;> simp [f, h]
  have hf_int : ∫ X, f X ∂(bernoulliSampleMeasure n p) = 0 := by
    let ν : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false q
    let g : (Fin n → Bool) → ℝ := fun y ↦ (if y i then (1 : ℝ) else 0) - (q : ℝ)
    have hlaw : (bernoulliSampleMeasure n p).map
        (fun (X : Fin n → ℕ → Bool) (r : Fin n) ↦ X r j) = ν :=
      (hasLaw_sampleCol_bernoulliSampleMeasure n p j).map_eq
    have hpush : ∫ X, f X ∂(bernoulliSampleMeasure n p) = ∫ y, g y ∂ν := by
      rw [← hlaw, integral_map (measurable_sampleCol n j).aemeasurable
        (measurable_of_finite g).aestronglyMeasurable]
    have hind : (fun y : Fin n → Bool ↦ if y i then (1 : ℝ) else 0) =
        ({y : Fin n → Bool | ∀ r ∈ ({i} : Finset (Fin n)), y r = true}).indicator
          (1 : (Fin n → Bool) → ℝ) := funext fun y ↦ by cases hy : y i <;> simp [hy]
    rw [hpush, integral_sub Integrable.of_finite (integrable_const _), hind,
      integral_indicator_allTrue_pi, integral_const, probReal_univ, smul_eq_mul, one_mul]
    simp
  have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hf_meas.aemeasurable
    (Eventually.of_forall hf_mem) hf_int
  have hparam : (‖(1 - (q : ℝ)) - -(q : ℝ)‖₊ / 2) ^ 2 = (1 / 4 : ℝ≥0) := by
    ext; simp [show (1 - (q : ℝ)) - -(q : ℝ) = 1 by ring]; norm_num
  rwa [hparam] at hsub

/-- For $n \ge 1$, the centered empirical mean $\hat{p}_{n, j} - p_j$ has sub-Gaussian MGF with
variance proxy $1 / (4 n)$ under `bernoulliSampleMeasure n p`. -/
theorem hasSubgaussianMGF_bernoulliMLE_sub (p : ℕ → unitInterval) {n : ℕ} (hn : 1 ≤ n)
    (j : ℕ) :
    HasSubgaussianMGF (fun X : Fin n → ℕ → Bool ↦ (bernoulliMLE n X j : ℝ) - (p j : ℝ))
      ((1 : ℝ≥0) / (4 * (n : ℝ≥0))) (bernoulliSampleMeasure n p) := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
  set f : Fin n → (Fin n → ℕ → Bool) → ℝ :=
    fun i X ↦ (if X i j then (1 : ℝ) else 0) - (p j : ℝ)
  have hindep : iIndepFun f (bernoulliSampleMeasure n p) := by
    rw [bernoulliSampleMeasure_def]
    exact iIndepFun_pi (X := fun (_ : Fin n) (x : ℕ → Bool) ↦
        (if x j then (1 : ℝ) else 0) - (p j : ℝ)) fun _ ↦
      (((measurable_of_finite (fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
        (measurable_pi_apply j)).sub measurable_const).aemeasurable
  have hsum : HasSubgaussianMGF (fun X ↦ ∑ i : Fin n, f i X)
      (∑ _i : Fin n, (1 / 4 : ℝ≥0)) (bernoulliSampleMeasure n p) :=
    HasSubgaussianMGF.sum_of_iIndepFun hindep fun i _ ↦
      hasSubgaussianMGF_coordIndicator_sub p n i j
  have hscaled : HasSubgaussianMGF (fun X ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i X)
      ((1 : ℝ≥0) / (4 * (n : ℝ≥0))) (bernoulliSampleMeasure n p) :=
    { integrable_exp_mul := fun t ↦ by
        simpa [mul_assoc] using hsum.integrable_exp_mul (t * (n : ℝ)⁻¹)
      mgf_le := fun t ↦ by
        rw [mgf_const_mul, mul_comm]
        refine (hsum.mgf_le (t * (n : ℝ)⁻¹)).trans_eq ?_
        congr 1
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
        field_simp [hne] }
  refine hscaled.congr (Eventually.of_forall fun X ↦ ?_)
  simp only [f, coe_bernoulliMLE_of_pos hn, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub, ← div_eq_inv_mul,
    mul_div_cancel_left₀ _ hne]

private lemma measure_ge_le_hoeffding_of_subgaussian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hX : HasSubgaussianMGF X ((1 : ℝ≥0) / (4 * (n : ℝ≥0))) μ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    μ {ω | ε ≤ X ω} ≤ ENNReal.ofReal (Real.exp (-2 * (n : ℝ) * ε ^ 2)) := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
  have hreal := hX.measure_ge_le hε
  have hexp : -ε ^ 2 / (2 * (((1 : ℝ≥0) / (4 * (n : ℝ≥0)) : ℝ≥0) : ℝ)) =
      -2 * (n : ℝ) * ε ^ 2 := by
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_mul, NNReal.coe_ofNat,
      NNReal.coe_natCast]
    field_simp [hne]; ring
  rw [hexp] at hreal
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans_le
    (ENNReal.ofReal_le_ofReal hreal)

/-- One-sided upper Hoeffding bound for `bernoulliMLE`: for $n \ge 1$ and $\varepsilon \ge 0$,
$\mu_n(p)(\hat{p}_{n, j} - p_j \ge \varepsilon) \le \exp(-2 n \varepsilon^2)$. -/
theorem measure_ge_bernoulliMLE_sub_le_hoeffding (p : ℕ → unitInterval) {n : ℕ} (hn : 1 ≤ n)
    (j : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    bernoulliSampleMeasure n p {X | ε ≤ (bernoulliMLE n X j : ℝ) - (p j : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-2 * (n : ℝ) * ε ^ 2)) :=
  measure_ge_le_hoeffding_of_subgaussian hn (hasSubgaussianMGF_bernoulliMLE_sub p hn j) hε

/-- One-sided lower Hoeffding bound for `bernoulliMLE`: for $n \ge 1$ and $\varepsilon \ge 0$,
$\mu_n(p)(p_j - \hat{p}_{n, j} \ge \varepsilon) \le \exp(-2 n \varepsilon^2)$. -/
theorem measure_ge_sub_bernoulliMLE_le_hoeffding (p : ℕ → unitInterval) {n : ℕ} (hn : 1 ≤ n)
    (j : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    bernoulliSampleMeasure n p {X | ε ≤ (p j : ℝ) - (bernoulliMLE n X j : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-2 * (n : ℝ) * ε ^ 2)) :=
  measure_ge_le_hoeffding_of_subgaussian hn
    ((hasSubgaussianMGF_bernoulliMLE_sub p hn j).neg.congr
      (Eventually.of_forall fun X ↦ by simp [Pi.neg_apply])) hε

/-- Two-sided Hoeffding bound for `bernoulliMLE`: for $n \ge 1$ and $\varepsilon \ge 0$,
$\mu_n(p)(|\hat{p}_{n, j} - p_j| \ge \varepsilon) \le 2 \exp(-2 n \varepsilon^2)$. -/
theorem measure_ge_abs_bernoulliMLE_sub_le_hoeffding (p : ℕ → unitInterval) {n : ℕ}
    (hn : 1 ≤ n) (j : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    bernoulliSampleMeasure n p {X | ε ≤ |(bernoulliMLE n X j : ℝ) - (p j : ℝ)|} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * (n : ℝ) * ε ^ 2)) := by
  have hsub : {X : Fin n → ℕ → Bool | ε ≤ |(bernoulliMLE n X j : ℝ) - (p j : ℝ)|} ⊆
      {X | ε ≤ (bernoulliMLE n X j : ℝ) - (p j : ℝ)} ∪
        {X | ε ≤ (p j : ℝ) - (bernoulliMLE n X j : ℝ)} := fun X hX ↦ by
    have hX' : ε ≤ |(bernoulliMLE n X j : ℝ) - (p j : ℝ)| := hX
    rcases le_abs.mp hX' with h | h
    · exact Or.inl h
    · exact Or.inr (by change ε ≤ (p j : ℝ) - (bernoulliMLE n X j : ℝ); linarith)
  calc bernoulliSampleMeasure n p {X | ε ≤ |(bernoulliMLE n X j : ℝ) - (p j : ℝ)|}
      ≤ bernoulliSampleMeasure n p ({X | ε ≤ (bernoulliMLE n X j : ℝ) - (p j : ℝ)} ∪
          {X | ε ≤ (p j : ℝ) - (bernoulliMLE n X j : ℝ)}) := measure_mono hsub
    _ ≤ bernoulliSampleMeasure n p {X | ε ≤ (bernoulliMLE n X j : ℝ) - (p j : ℝ)} +
          bernoulliSampleMeasure n p {X | ε ≤ (p j : ℝ) - (bernoulliMLE n X j : ℝ)} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-2 * (n : ℝ) * ε ^ 2)) +
          ENNReal.ofReal (Real.exp (-2 * (n : ℝ) * ε ^ 2)) :=
        add_le_add (measure_ge_bernoulliMLE_sub_le_hoeffding p hn j hε)
          (measure_ge_sub_bernoulliMLE_le_hoeffding p hn j hε)
    _ = ENNReal.ofReal (2 * Real.exp (-2 * (n : ℝ) * ε ^ 2)) := by
        rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _), two_mul]

/-- Strict two-sided Hoeffding bound for `bernoulliMLE`: for $n \ge 1$ and $\varepsilon \ge 0$,
$\mu_n(p)(|\hat{p}_{n, j} - p_j| > \varepsilon) \le 2 \exp(-2 n \varepsilon^2)$. -/
theorem measure_gt_abs_bernoulliMLE_sub_le_hoeffding (p : ℕ → unitInterval) {n : ℕ}
    (hn : 1 ≤ n) (j : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    bernoulliSampleMeasure n p {X | ε < |(bernoulliMLE n X j : ℝ) - (p j : ℝ)|} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * (n : ℝ) * ε ^ 2)) := by
  have hsub : {X : Fin n → ℕ → Bool | ε < |(bernoulliMLE n X j : ℝ) - (p j : ℝ)|} ⊆
      {X | ε ≤ |(bernoulliMLE n X j : ℝ) - (p j : ℝ)|} := fun X hX ↦ by
    have hX' : ε < |(bernoulliMLE n X j : ℝ) - (p j : ℝ)| := hX
    exact le_of_lt hX'
  exact (measure_mono hsub).trans (measure_ge_abs_bernoulliMLE_sub_le_hoeffding p hn j hε)

/-- Combinatorial binomial upper-tail bound: for every $n, k \in \mathbb{N}$,
$\mu_n(p)(\#\{i : X^{(i)}_j = \mathrm{true}\} \ge k) \le \binom{n}{k} p_j^k$. -/
theorem measure_card_true_ge_le_choose_mul_pow (n k : ℕ) (p : ℕ → unitInterval) (j : ℕ) :
    bernoulliSampleMeasure n p
        {X | k ≤ (Finset.univ.filter fun i : Fin n ↦ X i j = true).card} ≤
      ENNReal.ofReal ((n.choose k : ℝ) * (p j : ℝ) ^ k) := by
  have hsub : {X : Fin n → ℕ → Bool |
        k ≤ (Finset.univ.filter fun i : Fin n ↦ X i j = true).card} ⊆
      ⋃ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        {X | ∀ i ∈ s, X i j = true} := fun X hX ↦ by
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hX
    exact Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs_card⟩)
      fun i hi ↦ (Finset.mem_filter.mp (hs_sub hi)).2
  calc bernoulliSampleMeasure n p
        {X | k ≤ (Finset.univ.filter fun i : Fin n ↦ X i j = true).card}
      ≤ bernoulliSampleMeasure n p
          (⋃ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
            {X | ∀ i ∈ s, X i j = true}) := measure_mono hsub
    _ ≤ ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          bernoulliSampleMeasure n p {X | ∀ i ∈ s, X i j = true} :=
        measure_biUnion_finset_le _ _
    _ = ∑ _s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          ENNReal.ofReal ((p j : ℝ) ^ k) := Finset.sum_congr rfl fun s hs ↦ by
        rw [measure_allTrue_subset_bernoulliSampleMeasure, (Finset.mem_powersetCard.mp hs).2]
    _ = ENNReal.ofReal ((n.choose k : ℝ) * (p j : ℝ) ^ k) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- Exponential Stirling-type binomial upper-tail bound: for every $k \ge 1$,
$\mu_n(p)(\#\{i : X^{(i)}_j = \mathrm{true}\} \ge k) \le (e n p_j / k)^k$. -/
theorem measure_card_true_ge_le_exp_div_pow {n k : ℕ} (hk : 1 ≤ k) (p : ℕ → unitInterval)
    (j : ℕ) :
    bernoulliSampleMeasure n p
        {X | k ≤ (Finset.univ.filter fun i : Fin n ↦ X i j = true).card} ≤
      ENNReal.ofReal ((Real.exp 1 * (n : ℝ) * (p j : ℝ) / (k : ℝ)) ^ k) := by
  refine (measure_card_true_ge_le_choose_mul_pow n k p j).trans (ENNReal.ofReal_le_ofReal ?_)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hexp : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
    have h1 := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
    rwa [show Real.exp (k : ℝ) = (Real.exp 1) ^ k by rw [← Real.exp_nat_mul, mul_one]] at h1
  have hchoose : (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k :=
    calc (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := Nat.choose_le_pow_div k n
      _ = ((k : ℝ) ^ k / (k.factorial : ℝ)) * ((n : ℝ) / (k : ℝ)) ^ k := by
          rw [div_pow]; field_simp [hk_pos.ne']
      _ ≤ (Real.exp 1) ^ k * ((n : ℝ) / (k : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_right hexp (pow_nonneg (div_nonneg (Nat.cast_nonneg n) hk_pos.le) k)
      _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by rw [← mul_pow, mul_div_assoc']
  calc (n.choose k : ℝ) * (p j : ℝ) ^ k
      ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k * (p j : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hchoose (pow_nonneg (p j).2.1 k)
    _ = (Real.exp 1 * (n : ℝ) * (p j : ℝ) / (k : ℝ)) ^ k := by
        rw [← mul_pow, div_mul_eq_mul_div]

/-! ### Necessity: Almost-Sure $\tfrac{1}{2}$ Lower Bound Outside $\dot{\mathcal{L}}$ -/

private lemma ae_half_le_eSupDist_folded_of_not_isInDotLGC {p : ℕ → unitInterval}
    (hp : ¬ IsInDotLGC p) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ X ∂(bernoulliSampleMeasure n (fun j ↦ foldedProb (p j))),
      ENNReal.ofReal (1 / 2) ≤
        eSupDist (fun j ↦ (bernoulliMLE n X j : ℝ)) (fun j ↦ (foldedProb (p j) : ℝ)) := by
  set q : ℕ → unitInterval := fun j ↦ foldedProb (p j)
  have htop : lgcT p = ⊤ := eq_top_iff.mpr (not_lt.mp fun hlt ↦ hp ((isInDotLGC_iff p).mpr hlt))
  set A : ℕ → Set (Fin n → ℕ → Bool) := fun j ↦ {X | ∀ i : Fin n, X i j = true}
  have hA_meas : ∀ j : ℕ, MeasurableSet (A j) := fun j ↦
    (MeasurableSet.of_discrete (s := {y : Fin n → Bool | ∀ i : Fin n, y i = true})).preimage
      (measurable_sampleCol n j)
  have htsum : (∑' j : ℕ, bernoulliSampleMeasure n q (A j)) = ⊤ := by
    have heq : (fun j : ℕ ↦ bernoulliSampleMeasure n q (A j)) =
        fun j ↦ ENNReal.ofReal ((foldedProb (p j) : ℝ) ^ n) :=
      funext fun j ↦ measure_allTrue_bernoulliSampleMeasure n q j
    rw [heq]; exact tsum_ofReal_foldedProb_pow_eq_top_of_lgcT_eq_top htop hn
  have hunion : bernoulliSampleMeasure n q (⋃ j : ℕ, A j) = 1 :=
    (iIndepSet_allTrue_bernoulliSampleMeasure n q).measure_iUnion_eq_one_of_tsum_eq_top
      hA_meas htsum
  have hae : ∀ᵐ X ∂(bernoulliSampleMeasure n q), X ∈ ⋃ j : ℕ, A j :=
    mem_ae_iff.mpr ((prob_compl_eq_zero_iff (MeasurableSet.iUnion hA_meas)).mpr hunion)
  refine hae.mono fun X hX ↦ ?_
  rcases Set.mem_iUnion.mp hX with ⟨j, hj⟩
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
  have hmle : (bernoulliMLE n X j : ℝ) = 1 := by
    rw [coe_bernoulliMLE_of_pos hn,
      Finset.sum_congr rfl fun i _ ↦ show (if X i j then (1 : ℝ) else 0) = 1 by simp [hj i]]
    simp [div_self hne]
  refine le_trans ?_
    (edist_le_eSupDist (fun k ↦ (bernoulliMLE n X k : ℝ)) (fun k ↦ (q k : ℝ)) j)
  rw [hmle, edist_dist, Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  have hq : (q j : ℝ) ≤ 1 / 2 := foldedProb_le_half (p j)
  rw [abs_of_nonneg (by linarith)]; linarith

/-- Sharp almost-sure lower bound outside $\dot{\mathcal{L}}$: if $p \notin \dot{\mathcal{L}}$
($T(p) = \infty$), then for every $n \ge 1$,
$\sup_{j \in \mathbb{N}} |\hat{p}_{n, j}(X) - p_j| \ge \tfrac{1}{2}$ holds
$\mu_n(p)$-almost surely. -/
theorem ae_half_le_eSupDist_bernoulliMLE_of_not_isInDotLGC {p : ℕ → unitInterval}
    (hp : ¬ IsInDotLGC p) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ X ∂(bernoulliSampleMeasure n p),
      ENNReal.ofReal (1 / 2) ≤
        eSupDist (fun j ↦ (bernoulliMLE n X j : ℝ)) (fun j ↦ (p j : ℝ)) := by
  classical
  let s : ℕ → Bool := fun j ↦ decide ((p j : ℝ) ≤ 1 / 2)
  have hfold : (fun j ↦ foldedProb (p j)) = bernoulliReflection s p := funext fun j ↦ by
    by_cases h : (p j : ℝ) ≤ 1 / 2
    · rw [bernoulliReflection_apply_true p (decide_eq_true h), foldedProb_of_le_half h]
    · rw [bernoulliReflection_apply_false p (decide_eq_false h),
        foldedProb_of_half_le (le_of_not_ge h)]
  let flip : (Fin n → ℕ → Bool) → (Fin n → ℕ → Bool) :=
    fun X i j ↦ if s j then X i j else !X i j
  have hflip_meas : Measurable flip :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
      (measurable_of_finite (fun b : Bool ↦ if s j then b else !b)).comp
        ((measurable_pi_apply j).comp (measurable_pi_apply i))
  have hae_q := ae_half_le_eSupDist_folded_of_not_isInDotLGC hp hn
  rw [show bernoulliSampleMeasure n (fun j ↦ foldedProb (p j)) =
      (bernoulliSampleMeasure n p).map flip by
    rw [hfold]; exact (map_flip_bernoulliSampleMeasure n s p).symm] at hae_q
  have hpred_meas : MeasurableSet {Y : Fin n → ℕ → Bool | ENNReal.ofReal (1 / 2) ≤
      eSupDist (fun j ↦ (bernoulliMLE n Y j : ℝ)) (fun j ↦ (foldedProb (p j) : ℝ))} :=
    measurableSet_le measurable_const
      ((measurable_eSupDist_left _).comp (measurable_coe_bernoulliMLE n))
  refine ((ae_map_iff hflip_meas.aemeasurable hpred_meas).mp hae_q).mono fun X hX ↦ ?_
  have h1 : (fun j ↦ (foldedProb (p j) : ℝ)) = fun j ↦ (bernoulliReflection s p j : ℝ) :=
    funext fun j ↦ congrArg Subtype.val (congrFun hfold j)
  have heq :
      eSupDist (fun j ↦ (bernoulliMLE n (flip X) j : ℝ)) (fun j ↦ (foldedProb (p j) : ℝ)) =
      eSupDist (fun j ↦ (bernoulliMLE n X j : ℝ)) (fun j ↦ (p j : ℝ)) := by
    rw [h1, show bernoulliMLE n (flip X) = bernoulliReflection s (bernoulliMLE n X) from
      bernoulliMLE_flip hn s X]
    exact eSupDist_bernoulliReflection s (bernoulliMLE n X) p
  rwa [heq] at hX

/-- Uniform risk lower bound in `ℝ≥0∞`: if $p \notin \dot{\mathcal{L}}$, then
`ENNReal.ofReal (1 / 2) ≤ mleUniformERisk n p` for every $n \ge 1$. -/
theorem half_le_mleUniformERisk_of_not_isInDotLGC {p : ℕ → unitInterval} (hp : ¬ IsInDotLGC p)
    {n : ℕ} (hn : 1 ≤ n) : ENNReal.ofReal (1 / 2) ≤ mleUniformERisk n p := by
  rw [mleUniformERisk_def, detEstimatorUniformERisk_def]
  calc ENNReal.ofReal (1 / 2)
      = ∫⁻ _X, ENNReal.ofReal (1 / 2) ∂(bernoulliSampleMeasure n p) := by simp
    _ ≤ ∫⁻ X, eSupDist (fun j ↦ (bernoulliMLE n X j : ℝ)) (fun j ↦ (p j : ℝ))
          ∂(bernoulliSampleMeasure n p) :=
        lintegral_mono_ae (ae_half_le_eSupDist_bernoulliMLE_of_not_isInDotLGC hp hn)

/-- Uniform risk lower bound in `ℝ`: if $p \notin \dot{\mathcal{L}}$, then
$1 / 2 \le \Delta_n(p)$ for every $n \ge 1$. -/
theorem half_le_mleUniformRisk_of_not_isInDotLGC {p : ℕ → unitInterval} (hp : ¬ IsInDotLGC p)
    {n : ℕ} (hn : 1 ≤ n) : (1 / 2 : ℝ) ≤ mleUniformRisk n p := by
  rw [mleUniformRisk_eq_toReal]
  simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
    ENNReal.toReal_mono (mleUniformERisk_ne_top n p)
      (half_le_mleUniformERisk_of_not_isInDotLGC hp hn)

/-- Necessity direction of the Cohen–Kontorovich theorem (extended risk): if
`mleUniformERisk n p → 0`, then `IsInDotLGC p`. -/
theorem isInDotLGC_of_tendsto_mleUniformERisk {p : ℕ → unitInterval}
    (h : Tendsto (fun n ↦ mleUniformERisk n p) atTop (𝓝 0)) : IsInDotLGC p := by
  by_contra hp
  have hle : ENNReal.ofReal (1 / 2) ≤ 0 :=
    ge_of_tendsto h (eventually_atTop.mpr ⟨1, fun _ hn ↦
      half_le_mleUniformERisk_of_not_isInDotLGC hp hn⟩)
  exact not_lt_of_ge hle (ENNReal.ofReal_pos.mpr (by norm_num))

/-- Necessity direction of the Cohen–Kontorovich theorem (real risk): if
`mleUniformRisk n p → 0`, then `IsInDotLGC p`. -/
theorem isInDotLGC_of_tendsto_mleUniformRisk {p : ℕ → unitInterval}
    (h : Tendsto (fun n ↦ mleUniformRisk n p) atTop (𝓝 0)) : IsInDotLGC p := by
  refine isInDotLGC_of_tendsto_mleUniformERisk ?_
  have hof := (ENNReal.continuous_ofReal.tendsto 0).comp h
  rw [ENNReal.ofReal_zero] at hof
  exact hof.congr fun n ↦ by
    simp only [Function.comp_apply, mleUniformRisk_eq_toReal,
      ENNReal.ofReal_toReal (mleUniformERisk_ne_top n p)]

/-! ### Sufficiency: Uniform Consistency on $\dot{\mathcal{L}}$ -/

private lemma tail_coord_event_le {q : ℕ → unitInterval} {n m j : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hε : 0 < ε) (hmk : m ≤ ⌈(n : ℝ) * ε⌉₊)
    (hqj : (q j : ℝ) ≤ ε / (2 * Real.exp 1)) :
    bernoulliSampleMeasure n q {X | ε ≤ |(bernoulliMLE n X j : ℝ) - (q j : ℝ)|} ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (⌈(n : ℝ) * ε⌉₊ - m) *
        ((Real.exp 1 / ε) ^ m * (q j : ℝ) ^ m)) := by
  set k : ℕ := ⌈(n : ℝ) * ε⌉₊
  have hk_ge1 : 1 ≤ k := hm.trans hmk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_ge1
  have hq_nonneg : 0 ≤ (q j : ℝ) := (q j).2.1
  have hqj_lt : (q j : ℝ) < ε := by
    have hdenom : 1 < 2 * Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact hqj.trans_lt (by simpa using div_lt_div_of_pos_left hε (by norm_num) hdenom)
  have hsub : {X : Fin n → ℕ → Bool | ε ≤ |(bernoulliMLE n X j : ℝ) - (q j : ℝ)|} ⊆
      {X | k ≤ (Finset.univ.filter fun i : Fin n ↦ X i j = true).card} := fun X hX ↦ by
    have hX' : ε ≤ |(bernoulliMLE n X j : ℝ) - (q j : ℝ)| := hX
    have hmle_ge : ε ≤ (bernoulliMLE n X j : ℝ) := by
      have h0 : (0 : ℝ) ≤ (bernoulliMLE n X j : ℝ) := (bernoulliMLE n X j).2.1
      rcases le_or_gt 0 ((bernoulliMLE n X j : ℝ) - (q j : ℝ)) with hge | hlt
      · rw [abs_of_nonneg hge] at hX'; linarith
      · rw [abs_of_neg hlt] at hX'; linarith
    have hcard : (bernoulliMLE n X j : ℝ) =
        ((Finset.univ.filter fun i : Fin n ↦ X i j = true).card : ℝ) / (n : ℝ) := by
      rw [coe_bernoulliMLE_of_pos hn]; congr 1; simp [Finset.sum_boole]
    rw [hcard, le_div_iff₀ (Nat.cast_pos.mpr hn)] at hmle_ge
    exact Nat.ceil_le.mpr (by linarith)
  refine (measure_mono hsub).trans
    ((measure_card_true_ge_le_exp_div_pow hk_ge1 q j).trans (ENNReal.ofReal_le_ofReal ?_))
  have hratio :
      Real.exp 1 * (n : ℝ) * (q j : ℝ) / (k : ℝ) ≤ Real.exp 1 * (q j : ℝ) / ε := by
    rw [div_le_div_iff₀ hk_pos hε]
    calc Real.exp 1 * (n : ℝ) * (q j : ℝ) * ε
        = Real.exp 1 * (q j : ℝ) * ((n : ℝ) * ε) := by ring
      _ ≤ Real.exp 1 * (q j : ℝ) * (k : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.le_ceil ((n : ℝ) * ε)) (by positivity)
  have hhalf : Real.exp 1 * (q j : ℝ) / ε ≤ 1 / 2 := by
    rw [div_le_iff₀ hε]
    calc Real.exp 1 * (q j : ℝ) ≤ Real.exp 1 * (ε / (2 * Real.exp 1)) :=
          mul_le_mul_of_nonneg_left hqj (Real.exp_pos 1).le
      _ = 1 / 2 * ε := by field_simp [(Real.exp_pos 1).ne']
  calc (Real.exp 1 * (n : ℝ) * (q j : ℝ) / (k : ℝ)) ^ k
      ≤ (Real.exp 1 * (q j : ℝ) / ε) ^ k := pow_le_pow_left₀ (by positivity) hratio k
    _ = (Real.exp 1 * (q j : ℝ) / ε) ^ (k - m) * (Real.exp 1 * (q j : ℝ) / ε) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hmk]
    _ ≤ (1 / 2 : ℝ) ^ (k - m) * (Real.exp 1 * (q j : ℝ) / ε) ^ m :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hhalf (k - m)) (by positivity)
    _ = (1 / 2 : ℝ) ^ (k - m) * ((Real.exp 1 / ε) ^ m * (q j : ℝ) ^ m) := by
        congr 1; rw [← mul_pow, div_mul_eq_mul_div]

private lemma eventually_mleUniformERisk_folded_le {p : ℕ → unitInterval} (hp : IsInDotLGC p)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      mleUniformERisk n (fun j ↦ foldedProb (p j)) ≤ ENNReal.ofReal (2 * ε) := by
  set q : ℕ → unitInterval := fun j ↦ foldedProb (p j)
  obtain ⟨m, hm, hsum⟩ := (isInDotLGC_iff_exists_summable_foldedProb_pow p).mp hp
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp (tendsto_foldedProb_zero_of_isInDotLGC hp))
    (ε / (2 * Real.exp 1)) (by positivity)
  have hq_tail : ∀ j : ℕ, J ≤ j → (q j : ℝ) ≤ ε / (2 * Real.exp 1) := fun j hj ↦ by
    have hlt := hJ j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (q j).2.1] at hlt; exact hlt.le
  have hsum_tail : Summable (fun j : ℕ ↦ (q (j + J) : ℝ) ^ m) :=
    hsum.comp_injective (add_left_injective J)
  set S₁ : ℝ := ∑' j : ℕ, (q (j + J) : ℝ) ^ m
  have hpref_ev : ∀ᶠ n : ℕ in atTop, (J : ℝ) / (4 * (n : ℝ) * ε ^ 2) ≤ ε / 2 :=
    (tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).atTop_mul_const
        (sq_pos_of_pos hε))).eventually (ge_mem_nhds (half_pos hε))
  have hceil_atTop : Tendsto (fun n : ℕ ↦ ⌈(n : ℝ) * ε⌉₊ - m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun K ↦ ⟨⌈((K + m : ℕ) : ℝ) / ε⌉₊, fun n hn ↦ by
      have h1 : ((K + m : ℕ) : ℝ) ≤ (n : ℝ) * ε :=
        (div_le_iff₀ hε).mp <| (Nat.le_ceil _).trans (by exact_mod_cast hn)
      have h2 : K + m ≤ ⌈(n : ℝ) * ε⌉₊ := by exact_mod_cast (h1.trans (Nat.le_ceil _))
      omega⟩
  have htail_ev : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) ^ (⌈(n : ℝ) * ε⌉₊ - m) * ((Real.exp 1 / ε) ^ m * S₁) ≤ ε / 2 :=
    ((by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).comp hceil_atTop).mul_const ((Real.exp 1 / ε) ^ m * S₁) :
      Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (⌈(n : ℝ) * ε⌉₊ - m) *
        ((Real.exp 1 / ε) ^ m * S₁)) atTop (𝓝 0))).eventually (ge_mem_nhds (half_pos hε))
  have hm_ev : ∀ᶠ n : ℕ in atTop, m ≤ ⌈(n : ℝ) * ε⌉₊ :=
    eventually_atTop.mpr ⟨⌈(m : ℝ) / ε⌉₊, fun n hn ↦ by
      have h1 : (m : ℝ) ≤ (n : ℝ) * ε :=
        (div_le_iff₀ hε).mp <| (Nat.le_ceil _).trans (by exact_mod_cast hn)
      exact_mod_cast (h1.trans (Nat.le_ceil _))⟩
  filter_upwards [eventually_ge_atTop 1, hpref_ev, htail_ev, hm_ev] with n hn hpref htail hmk
  set μ := bernoulliSampleMeasure n q
  set B : ℕ → Set (Fin n → ℕ → Bool) :=
    fun j ↦ {X | ε ≤ |(bernoulliMLE n X j : ℝ) - (q j : ℝ)|}
  have hE_meas : MeasurableSet (⋃ j : ℕ, B j) :=
    MeasurableSet.iUnion fun j ↦
      measurableSet_le measurable_const (measurable_abs_bernoulliMLE_sub q n j)
  have hpt : ∀ X : Fin n → ℕ → Bool,
      eSupDist (fun j ↦ (bernoulliMLE n X j : ℝ)) (fun j ↦ (q j : ℝ)) ≤
        ENNReal.ofReal ε + (⋃ j : ℕ, B j).indicator 1 X := fun X ↦ by
    by_cases hX : X ∈ ⋃ j : ℕ, B j
    · rw [Set.indicator_of_mem hX, Pi.one_apply]
      exact (eSupDist_unitInterval_le_one (bernoulliMLE n X) q).trans le_add_self
    · rw [Set.indicator_of_notMem hX, add_zero]
      refine eSupDist_le_iff.mpr fun j ↦ ?_
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal
        (lt_of_not_ge fun hmem ↦ hX (Set.mem_iUnion.mpr ⟨j, hmem⟩)).le
  have hsplit :
      (⋃ j, B j) ⊆ (⋃ j ∈ Finset.range J, B j) ∪ (⋃ j, B (j + J)) := fun X hX ↦ by
    rcases Set.mem_iUnion.mp hX with ⟨j, hj⟩
    by_cases hlt : j < J
    · exact Or.inl (Set.mem_biUnion (Finset.mem_range.mpr hlt) hj)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨j - J, by rwa [Nat.sub_add_cancel (not_lt.mp hlt)]⟩)
  have hprefix : μ (⋃ j ∈ Finset.range J, B j) ≤ ENNReal.ofReal (ε / 2) :=
    calc μ (⋃ j ∈ Finset.range J, B j)
        ≤ ∑ j ∈ Finset.range J, μ (B j) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ Finset.range J, ENNReal.ofReal (1 / (4 * (n : ℝ) * ε ^ 2)) :=
          Finset.sum_le_sum fun j _ ↦ measure_ge_abs_bernoulliMLE_sub_le q hn j hε
      _ = ENNReal.ofReal ((J : ℝ) / (4 * (n : ℝ) * ε ^ 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg J)]; congr 1; ring
      _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal hpref
  have htail_meas : μ (⋃ j : ℕ, B (j + J)) ≤ ENNReal.ofReal (ε / 2) := by
    set c : ℝ := (1 / 2 : ℝ) ^ (⌈(n : ℝ) * ε⌉₊ - m) * (Real.exp 1 / ε) ^ m
    have hsum_scaled : Summable (fun j : ℕ ↦ c * (q (j + J) : ℝ) ^ m) := hsum_tail.mul_left c
    have hbd : ∀ j : ℕ, μ (B (j + J)) ≤ ENNReal.ofReal (c * (q (j + J) : ℝ) ^ m) :=
      fun j ↦ by
        simpa [c, mul_assoc] using
          tail_coord_event_le hn hm hε hmk (hq_tail (j + J) (Nat.le_add_left J j))
    have hnn : ∀ j : ℕ, 0 ≤ c * (q (j + J) : ℝ) ^ m := fun j ↦
      have := (q (j + J)).2.1; by positivity
    calc μ (⋃ j : ℕ, B (j + J)) ≤ ∑' j : ℕ, μ (B (j + J)) := measure_iUnion_le _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (c * (q (j + J) : ℝ) ^ m) := tsum_le_tsum hbd
      _ = ENNReal.ofReal (∑' j : ℕ, c * (q (j + J) : ℝ) ^ m) :=
          (ENNReal.ofReal_tsum_of_nonneg hnn hsum_scaled).symm
      _ = ENNReal.ofReal (c * S₁) := by rw [tsum_mul_left]
      _ ≤ ENNReal.ofReal (ε / 2) :=
          ENNReal.ofReal_le_ofReal (by simpa [c, mul_assoc] using htail)
  rw [mleUniformERisk_def, detEstimatorUniformERisk_def]
  calc ∫⁻ X, eSupDist (fun j ↦ (bernoulliMLE n X j : ℝ)) (fun j ↦ (q j : ℝ)) ∂μ
      ≤ ∫⁻ X, (ENNReal.ofReal ε + (⋃ j : ℕ, B j).indicator 1 X) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal ε + μ (⋃ j : ℕ, B j) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_one hE_meas]
    _ ≤ ENNReal.ofReal ε + (μ (⋃ j ∈ Finset.range J, B j) + μ (⋃ j : ℕ, B (j + J))) :=
        add_le_add le_rfl ((measure_mono hsplit).trans (measure_union_le _ _))
    _ ≤ ENNReal.ofReal ε + (ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2)) :=
        add_le_add le_rfl (add_le_add hprefix htail_meas)
    _ = ENNReal.ofReal (2 * ε) := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le,
          ← ENNReal.ofReal_add hε.le (by positivity)]; congr 1; ring

/-- Sufficiency direction of the Cohen–Kontorovich theorem (real risk): if `IsInDotLGC p`, then
`mleUniformRisk n p → 0` as $n \to \infty$. -/
theorem tendsto_mleUniformRisk_zero_of_isInDotLGC {p : ℕ → unitInterval} (hp : IsInDotLGC p) :
    Tendsto (fun n ↦ mleUniformRisk n p) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_mleUniformERisk_folded_le hp (ε := δ / 4) (by positivity)).and
      (eventually_ge_atTop 1))
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hbound, hn1⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mleUniformRisk_nonneg n p), mleUniformRisk_eq_toReal,
    ← mleUniformERisk_foldedProb hn1 p]
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_ofReal (by positivity)] at hle
  linarith

/-- Sufficiency direction of the Cohen–Kontorovich theorem (extended risk): if `IsInDotLGC p`,
then `mleUniformERisk n p → 0` as $n \to \infty$. -/
theorem tendsto_mleUniformERisk_zero_of_isInDotLGC {p : ℕ → unitInterval} (hp : IsInDotLGC p) :
    Tendsto (fun n ↦ mleUniformERisk n p) atTop (𝓝 0) := by
  have hof := (ENNReal.continuous_ofReal.tendsto 0).comp
    (tendsto_mleUniformRisk_zero_of_isInDotLGC hp)
  rw [ENNReal.ofReal_zero] at hof
  exact hof.congr fun n ↦ by
    simp only [Function.comp_apply, mleUniformRisk_eq_toReal,
      ENNReal.ofReal_toReal (mleUniformERisk_ne_top n p)]

/-! ### Cohen–Kontorovich Local Glivenko–Cantelli Theorem & Family Equivalences -/

/-- **Cohen–Kontorovich Local Glivenko–Cantelli Theorem** (extended risk): a parameter sequence
$p : \mathbb{N} \to [0, 1]$ lies in $\dot{\mathcal{L}}$ ($T(p) < \infty$) if and only if the
empirical mean's extended uniform $\ell_\infty$ risk tends to $0$. -/
theorem isInDotLGC_iff_tendsto_mleUniformERisk (p : ℕ → unitInterval) :
    IsInDotLGC p ↔ Tendsto (fun n ↦ mleUniformERisk n p) atTop (𝓝 0) :=
  ⟨tendsto_mleUniformERisk_zero_of_isInDotLGC, isInDotLGC_of_tendsto_mleUniformERisk⟩

/-- **Cohen–Kontorovich Local Glivenko–Cantelli Theorem** (real risk): $p \in \dot{\mathcal{L}}$
if and only if $\lim_{n \to \infty} \Delta_n(p) = 0$. -/
theorem isInDotLGC_iff_tendsto_mleUniformRisk (p : ℕ → unitInterval) :
    IsInDotLGC p ↔ Tendsto (fun n ↦ mleUniformRisk n p) atTop (𝓝 0) :=
  ⟨tendsto_mleUniformRisk_zero_of_isInDotLGC, isInDotLGC_of_tendsto_mleUniformRisk⟩

/-- Set-level characterization of $\dot{\mathcal{L}}$ via `mleUniformERisk`. -/
theorem setOf_isInDotLGC_eq_setOf_tendsto_mleUniformERisk :
    {p : ℕ → unitInterval | IsInDotLGC p} =
      {p : ℕ → unitInterval | Tendsto (fun n ↦ mleUniformERisk n p) atTop (𝓝 0)} :=
  Set.ext isInDotLGC_iff_tendsto_mleUniformERisk

/-- Set-level characterization of $\dot{\mathcal{L}}$ via `mleUniformRisk`. -/
theorem setOf_isInDotLGC_eq_setOf_tendsto_mleUniformRisk :
    {p : ℕ → unitInterval | IsInDotLGC p} =
      {p : ℕ → unitInterval | Tendsto (fun n ↦ mleUniformRisk n p) atTop (𝓝 0)} :=
  Set.ext isInDotLGC_iff_tendsto_mleUniformRisk

/-- A profile family $F \subseteq [0, 1]^{\mathbb{N}}$ is learnable by the empirical mean
`bernoulliMLE` if and only if $F \subseteq \dot{\mathcal{L}}$. -/
theorem subset_isInDotLGC_iff_isLearnableBy_bernoulliMLE (F : Set (ℕ → unitInterval)) :
    F ⊆ {p | IsInDotLGC p} ↔ IsLearnableBy F (fun n X j ↦ (bernoulliMLE n X j : ℝ)) := by
  rw [isLearnableBy_iff]
  refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · simpa only [← mleUniformERisk_def] using (isInDotLGC_iff_tendsto_mleUniformERisk p).mp (h hp)
  · exact (isInDotLGC_iff_tendsto_mleUniformERisk p).mpr
      (by simpa only [mleUniformERisk_def] using h p hp)

/-- The reflected LGC class $\dot{\mathcal{L}}$ is learnable by the empirical mean
`bernoulliMLE`. -/
theorem isLearnableBy_isInDotLGC_bernoulliMLE :
    IsLearnableBy {p | IsInDotLGC p} (fun n X j ↦ (bernoulliMLE n X j : ℝ)) :=
  (subset_isInDotLGC_iff_isLearnableBy_bernoulliMLE _).mp Subset.rfl

/-- The reflected LGC class $\dot{\mathcal{L}}$ is deterministically learnable. -/
theorem isLearnableProfileFamily_isInDotLGC : IsLearnableProfileFamily {p | IsInDotLGC p} :=
  isLearnableProfileFamily_iff.mpr ⟨fun n X j ↦ (bernoulliMLE n X j : ℝ),
    measurable_coe_bernoulliMLE, isLearnableBy_isInDotLGC_bernoulliMLE⟩

/-- The reflected LGC class $\dot{\mathcal{L}}$ is kernel-learnable. -/
theorem isKernelLearnableFamily_isInDotLGC : IsKernelLearnableFamily {p | IsInDotLGC p} :=
  isLearnableProfileFamily_isInDotLGC.isKernelLearnableFamily

/-- Every two-parameter sublevel class $\mathcal{P}_{s, t}$ with $t < \infty$ is learnable by
`bernoulliMLE`. -/
theorem isLearnableBy_lgcClassST_bernoulliMLE {s t : ℝ≥0∞} (ht : t < ⊤) :
    IsLearnableBy (lgcClassST s t) (fun n X j ↦ (bernoulliMLE n X j : ℝ)) :=
  (subset_isInDotLGC_iff_isLearnableBy_bernoulliMLE _).mp (lgcClassST_subset_isInDotLGC ht)

/-- Every two-parameter sublevel class $\mathcal{P}_{s, t}$ with $t < \infty$ is deterministically
learnable. -/
theorem isLearnableProfileFamily_lgcClassST {s t : ℝ≥0∞} (ht : t < ⊤) :
    IsLearnableProfileFamily (lgcClassST s t) :=
  isLearnableProfileFamily_isInDotLGC.mono (lgcClassST_subset_isInDotLGC ht)

/-- Every two-parameter sublevel class $\mathcal{P}_{s, t}$ with $t < \infty$ is
kernel-learnable. -/
theorem isKernelLearnableFamily_lgcClassST {s t : ℝ≥0∞} (ht : t < ⊤) :
    IsKernelLearnableFamily (lgcClassST s t) :=
  (isLearnableProfileFamily_lgcClassST ht).isKernelLearnableFamily

/-! ### Positive & Negative Witnesses -/

/-- Non-vacuity positive witness: on the strictly positive geometric profile
$p_j = 2^{-(j + 1)} \in \dot{\mathcal{L}}$, the empirical mean is uniformly consistent. -/
theorem tendsto_mleUniformERisk_geometricHalfProfile :
    Tendsto (fun n ↦ mleUniformERisk n geometricHalfProfile) atTop (𝓝 0) :=
  tendsto_mleUniformERisk_zero_of_isInDotLGC isInDotLGC_geometricHalfProfile

/-- Negative witness: on the constant midpoint profile $p_j \equiv 1 / 2 \notin \dot{\mathcal{L}}$,
the MLE risk stays at least $1 / 2$ for every $n \ge 1$. -/
theorem half_le_mleUniformERisk_const_half {n : ℕ} (hn : 1 ≤ n) :
    ENNReal.ofReal (1 / 2) ≤ mleUniformERisk n (fun _ ↦ halfUnit) :=
  half_le_mleUniformERisk_of_not_isInDotLGC not_isInDotLGC_const_half hn

/-- Negative witness: the constant midpoint singleton $\{1 / 2\}$ is not learnable by the
empirical mean `bernoulliMLE`. -/
theorem not_isLearnableBy_const_half_bernoulliMLE :
    ¬ IsLearnableBy {fun _ ↦ halfUnit} (fun n X j ↦ (bernoulliMLE n X j : ℝ)) := by
  rw [← subset_isInDotLGC_iff_isLearnableBy_bernoulliMLE]
  exact fun h ↦ not_isInDotLGC_const_half (h rfl)

end PaperLib.ProbabilityTheory
