/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.SimplexMixture.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Real.Sqrt
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Peters–Walker Multiplicative Iteration, KL–Pinsker Ascent, and Spectral Contraction

Multiplicative iteration, EM/KL–Pinsker monotonicity, and weighted spectral contraction for
simplex mixture log-likelihood maximization built on
`PaperLib.Optimization.FirstOrder.SimplexMixture.Basic`,
`TauCeti.InformationTheory.KullbackLeibler.Finite`, and
`TauCeti.InformationTheory.KullbackLeibler.Pinsker`:

1. **Peters–Walker multiplicative map (`psiBar`, `psiBarIter`)**: simplex invariance, active
   positive-response invariance, interior invariance, continuity, and KKT fixed-point equivalence.
2. **KL–Pinsker bridge and EM ascent**: exact bridge between discrete relative entropy on
   `IsProbDist.toPMF.toMeasure` and `TauCeti.klDiv_eq_ofReal_sum_log_singleton` /
   `TauCeti.two_mul_sq_measureReal_sub_le_klDiv`, KL lower bound for `psiBar`, strict likelihood
   ascent whenever `psiBar K w p ≠ p`, and vanishing step size `‖p_{s+1} - p_s‖ → 0`.
3. **Peters–Walker Jacobian and weighted spectral contraction**: Fréchet derivative `Id - Q` on
   `zeroSumSubspace ι`, `petersWalkerQ` invariance, `weightedInner` symmetry, Rayleigh spectrum
   contained in `[0, 1]` via exact Fisher sum-of-squares decomposition, and strict contraction
   `ρ ∈ [0, 1)` under weighted injectivity of `linearResponse K` on `zeroSumSubspace ι`.

## Main definitions

- `PaperLib.Optimization.SimplexMixture.psiBar`,
  `PaperLib.Optimization.SimplexMixture.psiBarIter`.
- `PaperLib.Optimization.SimplexMixture.zeroSumSubspace`,
  `PaperLib.Optimization.SimplexMixture.weightedInner`,
  `PaperLib.Optimization.SimplexMixture.petersWalkerQLinear`,
  `PaperLib.Optimization.SimplexMixture.petersWalkerQ`.

## Main results

- `PaperLib.Optimization.SimplexMixture.isProbDist_psiBar`,
  `PaperLib.Optimization.SimplexMixture.linearResponse_psiBar_pos`.
- `PaperLib.Optimization.SimplexMixture.klDiv_toPMF_toMeasure_eq_ofReal_sum`,
  `PaperLib.Optimization.SimplexMixture.two_mul_sq_sub_le_sum_mul_log_div`,
  `PaperLib.Optimization.SimplexMixture.two_mul_sq_psiBar_sub_le_mixtureLogLik_sub`,
  `PaperLib.Optimization.SimplexMixture.mixtureLogLik_lt_mixtureLogLik_psiBar_of_ne`,
  `PaperLib.Optimization.SimplexMixture.tendsto_psiBarIter_succ_sub_zero`.
- `PaperLib.Optimization.SimplexMixture.hasFDerivAt_psiBar_of_psiCoord_eq_one`,
  `PaperLib.Optimization.SimplexMixture.weightedInner_id_sub_petersWalkerQ_mem_Icc`,
  `PaperLib.Optimization.SimplexMixture.exists_lt_one_weightedInner_id_sub_petersWalkerQ_le`.

## References

- B. C. Peters, Jr. and H. F. Walker, *An Iterative Procedure for Obtaining Maximum-Likelihood
  Estimates of the Parameters for a Mixture of Normal Distributions*, SIAM Journal on Applied
  Mathematics 35 (1978), DOI: 10.1137/0135032.
- B. G. Lindsay, *The Geometry of Mixture Likelihoods: A General Theory*, The Annals of
  Statistics 11 (1983), DOI: 10.1214/aos/1176346059.
- C. F. J. Wu, *On the Convergence Properties of the EM Algorithm*, The Annals of
  Statistics 11 (1983), DOI: 10.1214/aos/1176346060.
- G. McLachlan and D. Peel, *Finite Mixture Models*, John Wiley & Sons (2000),
  DOI: 10.1002/0471721182.
- P. Billingsley, *Convergence of probability measures*, John Wiley & Sons (1999),
  DOI: 10.1002/9780470316962.
-/

public section

open Filter Finset MeasureTheory InformationTheory ProbabilityTheory
open scoped Topology ENNReal

namespace PaperLib.Optimization.SimplexMixture

/-! ### Peters–Walker multiplicative iteration and simplex invariance -/

section MultiplicativeIteration

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Peters–Walker multiplicative update `psiBar K w p j = p j * psiCoord K w p j`. -/
noncomputable def psiBar (K : κ → ι → ℝ) (w : κ → ℝ) (p : ι → ℝ) (j : ι) : ℝ :=
  p j * psiCoord K w p j

/-- Definitional unfolding of `psiBar`. -/
theorem psiBar_def (K : κ → ι → ℝ) (w : κ → ℝ) (p : ι → ℝ) :
    psiBar K w p = fun j ↦ p j * psiCoord K w p j := by rfl

/-- Coordinatewise evaluation of `psiBar`. -/
@[grind =]
lemma psiBar_apply (K : κ → ι → ℝ) (w : κ → ℝ) (p : ι → ℝ) (j : ι) :
    psiBar K w p j = p j * psiCoord K w p j := by rfl

/-- Discrete-time Peters–Walker multiplicative iteration starting from `p₀`. -/
noncomputable def psiBarIter (K : κ → ι → ℝ) (w : κ → ℝ) (p₀ : ι → ℝ) : ℕ → ι → ℝ
  | 0 => p₀
  | s + 1 => psiBar K w (psiBarIter K w p₀ s)

/-- Definitional unfolding of `psiBarIter`. -/
theorem psiBarIter_def (K : κ → ι → ℝ) (w : κ → ℝ) (p₀ : ι → ℝ) :
    psiBarIter K w p₀ = fun s ↦ Nat.rec p₀ (fun _ prev ↦ psiBar K w prev) s := by
  funext s
  induction s with
  | zero => rfl
  | succ s ih => simp only [psiBarIter, ih]

/-- Base step of `psiBarIter`. -/
@[simp, grind =]
lemma psiBarIter_zero (K : κ → ι → ℝ) (w : κ → ℝ) (p₀ : ι → ℝ) :
    psiBarIter K w p₀ 0 = p₀ := by rfl

/-- Recursive step of `psiBarIter`. -/
@[simp, grind =]
lemma psiBarIter_succ (K : κ → ι → ℝ) (w : κ → ℝ) (p₀ : ι → ℝ) (s : ℕ) :
    psiBarIter K w p₀ (s + 1) = psiBar K w (psiBarIter K w p₀ s) := by rfl

/-- Invariance of `{p | IsProbDist p}` under `psiBar`. -/
theorem isProbDist_psiBar (K : κ → ι → ℝ) {w : κ → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : 0 < ∑ i, w i) (hK_nn : ∀ i j, 0 ≤ K i j) {p : ι → ℝ} (hp : IsProbDist p)
    (hpos : ∀ i, w i ≠ 0 → 0 < linearResponse K p i) : IsProbDist (psiBar K w p) := by
  rw [isProbDist_iff]
  refine ⟨fun j ↦ mul_nonneg (hp.nonneg j) (psiCoord_nonneg hw_nn hw_sum.le hK_nn
      (fun i hi ↦ (hpos i hi).le) j), ?_⟩
  simp only [psiBar_apply]
  exact sum_mul_psiCoord_eq_one K hw_sum.ne' fun i hi ↦ (hpos i hi).ne'

/-- Invariance of active strict positivity `∀ i, w i ≠ 0 → 0 < linearResponse K · i` under
`psiBar`. -/
theorem linearResponse_psiBar_pos (K : κ → ι → ℝ) {w : κ → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : 0 < ∑ i, w i) (hK_nn : ∀ i j, 0 ≤ K i j) {p : ι → ℝ} (hp : IsProbDist p)
    (hpos : ∀ i, w i ≠ 0 → 0 < linearResponse K p i) :
    ∀ i, w i ≠ 0 → 0 < linearResponse K (psiBar K w p) i := fun i hwi ↦ by
  have hpi := hpos i hwi
  rw [linearResponse_apply] at hpi
  obtain ⟨j₀, _, hj₀⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun j _ ↦ mul_nonneg (hp.nonneg j) (hK_nn i j))).mp hpi
  have hpj₀ : 0 < p j₀ := by
    by_contra! hle
    have h0 : p j₀ = 0 := le_antisymm hle (hp.nonneg j₀)
    simp [h0] at hj₀
  have hKj₀ : 0 < K i j₀ := by
    by_contra! hle
    have h0 : K i j₀ = 0 := le_antisymm hle (hK_nn i j₀)
    simp [h0] at hj₀
  have hwi_pos : 0 < w i := lt_of_le_of_ne (hw_nn i) (Ne.symm hwi)
  have hterm_pos : 0 < w i * (K i j₀ / linearResponse K p i) :=
    mul_pos hwi_pos (div_pos hKj₀ (hpos i hwi))
  have hsum_le : w i * (K i j₀ / linearResponse K p i) ≤
      ∑ i', w i' * (K i' j₀ / linearResponse K p i') :=
    Finset.single_le_sum (f := fun i' ↦ w i' * (K i' j₀ / linearResponse K p i'))
      (fun i' _ ↦ by
        by_cases hi' : w i' = 0
        · simp [hi']
        · exact mul_nonneg (hw_nn i') (div_nonneg (hK_nn i' j₀) (hpos i' hi').le))
      (Finset.mem_univ i)
  have hpsi_pos : 0 < psiCoord K w p j₀ := by
    rw [psiCoord_apply]
    exact mul_pos (inv_pos.mpr hw_sum) (lt_of_lt_of_le hterm_pos hsum_le)
  have hbar_pos : 0 < psiBar K w p j₀ := mul_pos hpj₀ hpsi_pos
  have hnonneg : ∀ j, 0 ≤ psiBar K w p j * K i j := fun j ↦
    mul_nonneg ((isProbDist_psiBar K hw_nn hw_sum hK_nn hp hpos).nonneg j) (hK_nn i j)
  rw [linearResponse_apply]
  exact Finset.sum_pos' (fun j _ ↦ hnonneg j) ⟨j₀, Finset.mem_univ j₀, mul_pos hbar_pos hKj₀⟩

/-- Interior invariance: if every coordinate `j` is positively observed (`∃ i, 0 < w i ∧ 0 < K i j`)
and `∀ j, 0 < p j`, then `∀ j, 0 < psiBar K w p j`. -/
theorem psiBar_pos_of_pos (K : κ → ι → ℝ) {w : κ → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : 0 < ∑ i, w i) (hK_nn : ∀ i j, 0 ≤ K i j)
    (hobs : ∀ j, ∃ i, 0 < w i ∧ 0 < K i j) {p : ι → ℝ} (hp_pos : ∀ j, 0 < p j)
    (hpos : ∀ i, w i ≠ 0 → 0 < linearResponse K p i) (j : ι) : 0 < psiBar K w p j := by
  obtain ⟨i, hwi, hKij⟩ := hobs j
  have hle : w i * (K i j / linearResponse K p i) ≤
      ∑ i', w i' * (K i' j / linearResponse K p i') :=
    Finset.single_le_sum (f := fun i' ↦ w i' * (K i' j / linearResponse K p i'))
      (fun i' _ ↦ by
        by_cases hi' : w i' = 0
        · rw [hi', zero_mul]
        · exact mul_nonneg (hw_nn i') (div_nonneg (hK_nn i' j) (hpos i' hi').le))
      (Finset.mem_univ i)
  have hpsi_pos : 0 < psiCoord K w p j := by
    rw [psiCoord_apply]
    exact mul_pos (inv_pos.mpr hw_sum)
      (lt_of_lt_of_le (mul_pos hwi (div_pos hKij (hpos i hwi.ne'))) hle)
  exact mul_pos (hp_pos j) hpsi_pos

/-- Fixed points of `psiBar` among nonnegative vectors are characterized by `0 < p j → psiCoord K
w p j = 1`. -/
theorem psiBar_eq_self_iff (K : κ → ι → ℝ) (w : κ → ℝ) {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) :
    psiBar K w p = p ↔ ∀ j, 0 < p j → psiCoord K w p j = 1 := by
  refine ⟨fun h j hj ↦ ?_, fun h ↦ ?_⟩
  · have := congrFun h j
    rw [psiBar_apply] at this
    exact (mul_eq_left₀ hj.ne').mp this
  · ext j
    rw [psiBar_apply]
    rcases (hp j).eq_or_lt with hj0 | hjpos
    · simp [← hj0]
    · rw [h j hjpos, mul_one]

/-- Every `IsMixtureKKT` point is a fixed point of `psiBar`. -/
theorem isMixtureKKT_imp_psiBar_eq_self {K : κ → ι → ℝ} {w : κ → ℝ} {p : ι → ℝ}
    (hkkt : IsMixtureKKT K w p) : psiBar K w p = p :=
  (psiBar_eq_self_iff K w hkkt.1.nonneg).mpr hkkt.2.2

/-- On strictly positive distributions `∀ j, 0 < p j`, fixed points of `psiBar` coincide with
`IsMixtureKKT` points. -/
theorem psiBar_eq_self_iff_isMixtureKKT_of_pos (K : κ → ι → ℝ) {w : κ → ℝ} {p : ι → ℝ}
    (hp : IsProbDist p) (hp_pos : ∀ j, 0 < p j) : psiBar K w p = p ↔ IsMixtureKKT K w p := by
  rw [psiBar_eq_self_iff K w hp.nonneg, isMixtureKKT_iff]
  exact ⟨fun h ↦ ⟨hp, fun j ↦ (h j (hp_pos j)).le, h⟩, fun hkkt ↦ hkkt.2.2⟩

/-- Continuity of `psiBar K w` where all nonzero-weight linear responses do not vanish. -/
theorem continuousOn_psiBar (K : κ → ι → ℝ) (w : κ → ℝ) :
    ContinuousOn (psiBar K w) {p : ι → ℝ | ∀ i, w i ≠ 0 → linearResponse K p i ≠ 0} := by
  refine continuousOn_pi.mpr fun j ↦ ?_
  exact ((continuous_apply j).continuousOn.mul (continuousOn_psiCoord K w j)).congr fun _ _ ↦ rfl

/-- Every iterate `psiBarIter K w p₀ s` is a probability distribution with strictly positive
active linear responses. -/
theorem isProbDist_and_pos_psiBarIter (K : κ → ι → ℝ) {w : κ → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : 0 < ∑ i, w i) (hK_nn : ∀ i j, 0 ≤ K i j) {p₀ : ι → ℝ} (hp₀ : IsProbDist p₀)
    (hp₀_pos : ∀ i, w i ≠ 0 → 0 < linearResponse K p₀ i) (s : ℕ) :
    IsProbDist (psiBarIter K w p₀ s) ∧
      ∀ i, w i ≠ 0 → 0 < linearResponse K (psiBarIter K w p₀ s) i := by
  induction s with
  | zero => exact ⟨hp₀, hp₀_pos⟩
  | succ s ih =>
      exact ⟨isProbDist_psiBar K hw_nn hw_sum hK_nn ih.1 ih.2,
        linearResponse_psiBar_pos K hw_nn hw_sum hK_nn ih.1 ih.2⟩

lemma psiBarIter_pos_of_pos (K : κ → ι → ℝ) {w : κ → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : 0 < ∑ i, w i) (hK_nn : ∀ i j, 0 ≤ K i j) (hobs : ∀ j, ∃ i, 0 < w i ∧ 0 < K i j)
    {p₀ : ι → ℝ} (hp₀ : IsProbDist p₀) (hp₀_pos : ∀ j, 0 < p₀ j)
    (hp₀_resp : ∀ i, w i ≠ 0 → 0 < linearResponse K p₀ i) (s : ℕ) :
    ∀ j : ι, 0 < psiBarIter K w p₀ s j := by
  induction s with
  | zero => exact hp₀_pos
  | succ s ih =>
      exact fun j ↦ psiBar_pos_of_pos K hw_nn hw_sum hK_nn hobs ih
        (isProbDist_and_pos_psiBarIter K hw_nn hw_sum hK_nn hp₀ hp₀_resp s).2 j

end MultiplicativeIteration

/-! ### TauCeti KL–Pinsker bridge and EM ascent monotonicity -/

section KLPinskerAscent

variable {ι κ : Type*} [Fintype ι]

/-- Bridge from discrete relative entropy `klDiv (hq.toPMF.toMeasure) (hp.toPMF.toMeasure)` on
strictly positive reference distributions directly via `TauCeti.klDiv_eq_ofReal_sum_log_singleton`.
-/
theorem klDiv_toPMF_toMeasure_eq_ofReal_sum_of_pos [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {p q : ι → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) (hp_pos : ∀ j, 0 < p j) :
    klDiv (hq.toPMF.toMeasure) (hp.toPMF.toMeasure) =
      ENNReal.ofReal (∑ j, q j * Real.log (q j / p j)) := by
  have hν : ∀ j : ι, hp.toPMF.toMeasure {j} ≠ 0 := fun j ↦ by
    rw [hp.toPMF.toMeasure_apply_singleton j (measurableSet_singleton j), hp.toPMF_apply]
    simp [ENNReal.ofReal_eq_zero, (hp_pos j)]
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν, probReal_univ, probReal_univ]
  congr 1
  have hterm : ∀ j, (hq.toPMF.toMeasure).real {j} *
      Real.log ((hq.toPMF.toMeasure).real {j} / (hp.toPMF.toMeasure).real {j}) =
      q j * Real.log (q j / p j) := fun j ↦ by
    rw [Measure.real, Measure.real,
      hq.toPMF.toMeasure_apply_singleton j (measurableSet_singleton j),
      hp.toPMF.toMeasure_apply_singleton j (measurableSet_singleton j),
      hp.toReal_toPMF_apply j, hq.toReal_toPMF_apply j]
  simp only [hterm, add_sub_cancel_right]

/-- General discrete KL bridge under absolute continuity `∀ j, p j = 0 → q j = 0` (covering
boundary distributions such as `q = psiBar K w p`). -/
theorem klDiv_toPMF_toMeasure_eq_ofReal_sum [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {p q : ι → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) (habs : ∀ j, p j = 0 → q j = 0) :
    klDiv (hq.toPMF.toMeasure) (hp.toPMF.toMeasure) =
      ENNReal.ofReal (∑ j, q j * Real.log (q j / p j)) := by
  let μ := hq.toPMF.toMeasure
  let ν := hp.toPMF.toMeasure
  have hreal_eq : ∀ (r : ι → ℝ) (hr : IsProbDist r) (j : ι),
      (hr.toPMF.toMeasure).real {j} = r j := fun r hr j ↦ by
    rw [Measure.real, hr.toPMF.toMeasure_apply_singleton j (measurableSet_singleton j),
      hr.toReal_toPMF_apply]
  have hac : μ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hνj : ν {j} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hj)) hs
    have hpj : p j = 0 := by rw [← hreal_eq p hp j, Measure.real, hνj]; simp
    have hqj := habs j hpj
    rw [← hreal_eq q hq j, Measure.real] at hqj
    exact ((ENNReal.toReal_eq_zero_iff _).mp hqj).resolve_right (measure_ne_top μ _)
  rw [klDiv_of_ac_of_integrable hac Integrable.of_finite,
    integral_fintype (f := llr μ ν) (μ := μ) Integrable.of_finite,
    probReal_univ, probReal_univ, add_sub_cancel_right]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hpj : p j = 0
  · have hμj : μ.real {j} = 0 := by rw [hreal_eq q hq j, habs j hpj]
    simp [hpj, habs j hpj, hμj]
  · have hνne : ν {j} ≠ 0 := by
      intro h0
      apply hpj
      rw [← hreal_eq p hp j, Measure.real, h0]; simp
    simp only [smul_eq_mul]
    rw [Measure.llr_eq_log_real_div_real_singleton μ ν j hνne (measure_ne_top ν _),
      hreal_eq q hq j, hreal_eq p hp j]

private lemma sum_mul_log_div_nonneg {p q : ι → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (habs : ∀ j, p j = 0 → q j = 0) : 0 ≤ ∑ j, q j * Real.log (q j / p j) := by
  classical
  let s : Finset ι := Finset.univ.filter (fun j ↦ 0 < p j)
  have hs_ne : s.Nonempty := by
    obtain ⟨j₀, hj₀⟩ := hp.exists_pos
    exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  have hsum_q : ∑ j ∈ s, q j = 1 := by
    rw [← hq.sum_eq_one, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ 0 < p j)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ 0 < p j), q j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ habs j (le_antisymm (not_lt.mp (Finset.mem_filter.mp hj).2)
        (hp.nonneg j))
    linarith
  have hsum_p : ∑ j ∈ s, p j = 1 := by
    rw [← hp.sum_eq_one, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ 0 < p j)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ 0 < p j), p j = 0 :=
      Finset.sum_eq_zero fun j hj ↦
        le_antisymm (not_lt.mp (Finset.mem_filter.mp hj).2) (hp.nonneg j)
    linarith
  have hls := InformationTheory.sum_mul_log_div_le hs_ne
    (fun j _ ↦ hq.nonneg j) (fun j hj ↦ (Finset.mem_filter.mp hj).2)
  rw [hsum_q, hsum_p, div_one, Real.log_one, mul_zero] at hls
  have hfilt : ∑ j ∈ s, q j * Real.log (q j / p j) = ∑ j, q j * Real.log (q j / p j) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ 0 < p j)]
    have hzero : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ 0 < p j), q j * Real.log (q j / p j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [habs j (le_antisymm (not_lt.mp (Finset.mem_filter.mp hj).2) (hp.nonneg j))]
    linarith
  linarith

private theorem two_mul_sq_sub_le_sum_mul_log_div_meas [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {p q : ι → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (habs : ∀ j, p j = 0 → q j = 0) (j : ι) :
    2 * (q j - p j) ^ 2 ≤ ∑ k, q k * Real.log (q k / p k) := by
  have hpin := TauCeti.two_mul_sq_measureReal_sub_le_klDiv
    (μ := hq.toPMF.toMeasure) (ν := hp.toPMF.toMeasure) (measurableSet_singleton j)
  rw [klDiv_toPMF_toMeasure_eq_ofReal_sum hp hq habs,
    Measure.real, Measure.real,
    hq.toPMF.toMeasure_apply_singleton j (measurableSet_singleton j),
    hp.toPMF.toMeasure_apply_singleton j (measurableSet_singleton j),
    hp.toReal_toPMF_apply j, hq.toReal_toPMF_apply j] at hpin
  exact (ENNReal.ofReal_le_ofReal_iff (sum_mul_log_div_nonneg hp hq habs)).mp hpin

/-- **Coordinatewise discrete Pinsker inequality** deduced directly from
`TauCeti.two_mul_sq_measureReal_sub_le_klDiv` without needing a `MeasurableSpace` instance in
the signature. -/
theorem two_mul_sq_sub_le_sum_mul_log_div {p q : ι → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (habs : ∀ j, p j = 0 → q j = 0) (j : ι) :
    2 * (q j - p j) ^ 2 ≤ ∑ k, q k * Real.log (q k / p k) := by
  let _ : MeasurableSpace ι := ⊤
  let _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  exact two_mul_sq_sub_le_sum_mul_log_div_meas hp hq habs j

section EM

variable [Fintype κ]

/-- **EM / Jensen KL ascent lower bound**:
`(∑ i, w i) * ∑ j, psiBar K w p j * Real.log (psiBar K w p j / p j) ≤
mixtureLogLik K w (psiBar K w p) - mixtureLogLik K w p`. -/
theorem mul_sum_klDiv_psiBar_le_mixtureLogLik_sub (K : κ → ι → ℝ) {w : κ → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) (hK_nn : ∀ i j, 0 ≤ K i j) {p : ι → ℝ}
    (hp : IsProbDist p) (hpos : ∀ i, w i ≠ 0 → 0 < linearResponse K p i) :
    (∑ i, w i) * ∑ j, psiBar K w p j * Real.log (psiBar K w p j / p j) ≤
      mixtureLogLik K w (psiBar K w p) - mixtureLogLik K w p := by
  let q := psiBar K w p
  have hq : IsProbDist q := isProbDist_psiBar K hw_nn hw_sum hK_nn hp hpos
  have hq_pos : ∀ i, w i ≠ 0 → 0 < linearResponse K q i :=
    linearResponse_psiBar_pos K hw_nn hw_sum hK_nn hp hpos
  have hswap : (∑ i, w i) * ∑ j, q j * Real.log (q j / p j) =
      ∑ i, w i * ∑ j, (p j * K i j / linearResponse K p i) * Real.log (q j / p j) := by
    have hterm : ∀ j, (∑ i, w i) * (q j * Real.log (q j / p j)) =
        ∑ i, w i * ((p j * K i j / linearResponse K p i) * Real.log (q j / p j)) := fun j ↦ by
      rcases (hp.nonneg j).eq_or_lt with hj0 | _hjpos
      · simp [q, psiBar_apply, ← hj0]
      · have hbar_q : (∑ i, w i) * (p j * psiCoord K w p j) =
            ∑ i, w i * (p j * K i j / linearResponse K p i) := by
          rw [psiCoord_apply, ← mul_assoc, mul_comm (∑ i, w i) (p j), mul_assoc (p j),
            ← mul_assoc (∑ i, w i), mul_inv_cancel₀ hw_sum.ne', one_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        calc
          (∑ i, w i) * (q j * Real.log (q j / p j))
              = ((∑ i, w i) * (p j * psiCoord K w p j)) * Real.log (q j / p j) := by
                simp only [q, psiBar_apply]; ring
          _ = (∑ i, w i * (p j * K i j / linearResponse K p i)) * Real.log (q j / p j) := by
                rw [hbar_q]
          _ = ∑ i, w i * ((p j * K i j / linearResponse K p i) * Real.log (q j / p j)) := by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun i _ ↦ by ring
    calc
      (∑ i, w i) * ∑ j, q j * Real.log (q j / p j)
          = ∑ j, (∑ i, w i) * (q j * Real.log (q j / p j)) := Finset.mul_sum ..
      _ = ∑ j, ∑ i, w i * ((p j * K i j / linearResponse K p i) * Real.log (q j / p j)) :=
            Finset.sum_congr rfl fun j _ ↦ hterm j
      _ = ∑ i, ∑ j, w i * ((p j * K i j / linearResponse K p i) * Real.log (q j / p j)) :=
            Finset.sum_comm
      _ = ∑ i, w i * ∑ j, (p j * K i j / linearResponse K p i) * Real.log (q j / p j) :=
            Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
  rw [hswap, mixtureLogLik_def, mixtureLogLik_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hwi : w i = 0
  · simp [hwi]
  · have hpi := hpos i hwi
    have hqi := hq_pos i hwi
    have hwi_pos : 0 < w i := lt_of_le_of_ne (hw_nn i) (Ne.symm hwi)
    rw [← mul_sub, ← Real.log_div hqi.ne' hpi.ne']
    refine mul_le_mul_of_nonneg_left ?_ (hw_nn i)
    have hnorm_p : ∑ j, p j * K i j / linearResponse K p i = 1 := by
      rw [← Finset.sum_div, ← linearResponse_apply, div_self hpi.ne']
    have hnorm_q : ∑ j, q j * K i j / linearResponse K q i = 1 := by
      rw [← Finset.sum_div, ← linearResponse_apply, div_self hqi.ne']
    have hsub_le : ∑ j, (p j * K i j / linearResponse K p i) *
        (Real.log (q j / p j) - Real.log (linearResponse K q i / linearResponse K p i)) ≤
        ∑ j, (q j * K i j / linearResponse K q i - p j * K i j / linearResponse K p i) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hzero : p j * K i j = 0
      · simp only [hzero, zero_div, zero_mul, sub_zero]
        exact div_nonneg (mul_nonneg (hq.nonneg j) (hK_nn i j)) hqi.le
      · have hpj : 0 < p j := by
          by_contra! hp0
          simp [le_antisymm hp0 (hp.nonneg j)] at hzero
        have hKij : 0 < K i j := by
          by_contra! hK0
          simp [le_antisymm hK0 (hK_nn i j)] at hzero
        have hterm_pos : 0 < w i * (K i j / linearResponse K p i) :=
          mul_pos hwi_pos (div_pos hKij hpi)
        have hpsi_pos : 0 < psiCoord K w p j := by
          rw [psiCoord_apply]
          exact mul_pos (inv_pos.mpr hw_sum) (lt_of_lt_of_le hterm_pos (Finset.single_le_sum
            (f := fun i' ↦ w i' * (K i' j / linearResponse K p i'))
            (fun i' _ ↦ by
              by_cases hi' : w i' = 0
              · rw [hi', zero_mul]
              · exact mul_nonneg (hw_nn i') (div_nonneg (hK_nn i' j) (hpos i' hi').le))
            (Finset.mem_univ i)))
        have hqj_pos : 0 < q j := mul_pos hpj hpsi_pos
        have hratio_pos : 0 < (q j / p j) / (linearResponse K q i / linearResponse K p i) :=
          div_pos (div_pos hqj_pos hpj) (div_pos hqi hpi)
        have hlog := Real.log_le_sub_one_of_pos hratio_pos
        rw [Real.log_div (div_pos hqj_pos hpj).ne' (div_pos hqi hpi).ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog
          (div_nonneg (mul_nonneg hpj.le hKij.le) hpi.le)
        refine hmul.trans_eq ?_
        field_simp [hpj.ne', hpi.ne', hqi.ne']
    have hleft : ∑ j, (p j * K i j / linearResponse K p i) *
        (Real.log (q j / p j) - Real.log (linearResponse K q i / linearResponse K p i)) =
        (∑ j, (p j * K i j / linearResponse K p i) * Real.log (q j / p j)) -
          Real.log (linearResponse K q i / linearResponse K p i) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hnorm_p, one_mul]
    have hright : ∑ j, (q j * K i j / linearResponse K q i - p j * K i j / linearResponse K p i) =
        0 := by
      rw [Finset.sum_sub_distrib, hnorm_q, hnorm_p, sub_self]
    linarith

/-- **Quantitative Pinsker step bound**:
`2 * (∑ i, w i) * (psiBar K w p j - p j) ^ 2 ≤
mixtureLogLik K w (psiBar K w p) - mixtureLogLik K w p`. -/
theorem two_mul_sq_psiBar_sub_le_mixtureLogLik_sub (K : κ → ι → ℝ) {w : κ → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) (hK_nn : ∀ i j, 0 ≤ K i j) {p : ι → ℝ}
    (hp : IsProbDist p) (hpos : ∀ i, w i ≠ 0 → 0 < linearResponse K p i) (j : ι) :
    2 * (∑ i, w i) * (psiBar K w p j - p j) ^ 2 ≤
      mixtureLogLik K w (psiBar K w p) - mixtureLogLik K w p := by
  have hq := isProbDist_psiBar K hw_nn hw_sum hK_nn hp hpos
  have habs : ∀ k, p k = 0 → psiBar K w p k = 0 := fun k hk ↦ by simp [psiBar_apply, hk]
  have hpinsker := two_mul_sq_sub_le_sum_mul_log_div hp hq habs j
  have hem := mul_sum_klDiv_psiBar_le_mixtureLogLik_sub K hw_nn hw_sum hK_nn hp hpos
  calc
    2 * (∑ i, w i) * (psiBar K w p j - p j) ^ 2
        = (∑ i, w i) * (2 * (psiBar K w p j - p j) ^ 2) := by ring
    _ ≤ (∑ i, w i) * ∑ k, psiBar K w p k * Real.log (psiBar K w p k / p k) :=
          mul_le_mul_of_nonneg_left hpinsker hw_sum.le
    _ ≤ mixtureLogLik K w (psiBar K w p) - mixtureLogLik K w p := hem

/-- Monotonicity of `mixtureLogLik K w` along `psiBar`. -/
theorem mixtureLogLik_le_mixtureLogLik_psiBar (K : κ → ι → ℝ) {w : κ → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) (hK_nn : ∀ i j, 0 ≤ K i j) {p : ι → ℝ}
    (hp : IsProbDist p) (hpos : ∀ i, w i ≠ 0 → 0 < linearResponse K p i) :
    mixtureLogLik K w p ≤ mixtureLogLik K w (psiBar K w p) := by
  obtain ⟨j₀, _⟩ := hp.exists_pos
  have h := two_mul_sq_psiBar_sub_le_mixtureLogLik_sub K hw_nn hw_sum hK_nn hp hpos j₀
  have hsq : 0 ≤ 2 * (∑ i, w i) * (psiBar K w p j₀ - p j₀) ^ 2 := by positivity
  linarith

/-- **Strict likelihood increase** at every non-fixed point `psiBar K w p ≠ p`. -/
theorem mixtureLogLik_lt_mixtureLogLik_psiBar_of_ne (K : κ → ι → ℝ) {w : κ → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) (hK_nn : ∀ i j, 0 ≤ K i j) {p : ι → ℝ}
    (hp : IsProbDist p) (hpos : ∀ i, w i ≠ 0 → 0 < linearResponse K p i)
    (hne : psiBar K w p ≠ p) : mixtureLogLik K w p < mixtureLogLik K w (psiBar K w p) := by
  have hj : ∃ j, psiBar K w p j ≠ p j := by
    by_contra! hall
    exact hne (funext hall)
  obtain ⟨j₀, hj₀⟩ := hj
  have h := two_mul_sq_psiBar_sub_le_mixtureLogLik_sub K hw_nn hw_sum hK_nn hp hpos j₀
  have hpos_sq : 0 < 2 * (∑ i, w i) * (psiBar K w p j₀ - p j₀) ^ 2 :=
    mul_pos (mul_pos two_pos hw_sum) (sq_pos_of_ne_zero (sub_ne_zero.mpr hj₀))
  linarith

/-- Monotonicity of `mixtureLogLik K w` along `psiBarIter`. -/
theorem mixtureLogLik_psiBarIter_mono (K : κ → ι → ℝ) {w : κ → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : 0 < ∑ i, w i) (hK_nn : ∀ i j, 0 ≤ K i j) {p₀ : ι → ℝ} (hp₀ : IsProbDist p₀)
    (hp₀_pos : ∀ i, w i ≠ 0 → 0 < linearResponse K p₀ i) :
    Monotone (fun s ↦ mixtureLogLik K w (psiBarIter K w p₀ s)) := by
  refine monotone_nat_of_le_succ fun s ↦ ?_
  have hs := isProbDist_and_pos_psiBarIter K hw_nn hw_sum hK_nn hp₀ hp₀_pos s
  exact mixtureLogLik_le_mixtureLogLik_psiBar K hw_nn hw_sum hK_nn hs.1 hs.2

/-- Every iterate `psiBarIter K w p₀ s` remains in the compact level set `ascentLevelSet K w p₀`. -/
theorem psiBarIter_mem_ascentLevelSet (K : κ → ι → ℝ) {w : κ → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : 0 < ∑ i, w i) (hK_nn : ∀ i j, 0 ≤ K i j) {p₀ : ι → ℝ} (hp₀ : IsProbDist p₀)
    (hp₀_pos : ∀ i, w i ≠ 0 → 0 < linearResponse K p₀ i) (s : ℕ) :
    psiBarIter K w p₀ s ∈ ascentLevelSet K w p₀ := by
  have hs := isProbDist_and_pos_psiBarIter K hw_nn hw_sum hK_nn hp₀ hp₀_pos s
  exact ⟨hs.1, hs.2, mixtureLogLik_psiBarIter_mono K hw_nn hw_sum hK_nn hp₀ hp₀_pos (Nat.zero_le s)⟩

/-- Successive step norms `‖psiBarIter K w p₀ (s + 1) - psiBarIter K w p₀ s‖` tend to `0`. -/
theorem tendsto_psiBarIter_succ_sub_zero (K : κ → ι → ℝ) {w : κ → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : 0 < ∑ i, w i) (hK_nn : ∀ i j, 0 ≤ K i j) {p₀ : ι → ℝ} (hp₀ : IsProbDist p₀)
    (hp₀_pos : ∀ i, w i ≠ 0 → 0 < linearResponse K p₀ i) :
    Tendsto (fun s ↦ ‖psiBarIter K w p₀ (s + 1) - psiBarIter K w p₀ s‖) atTop (𝓝 0) := by
  let B : ℝ := 1 + ∑ i : κ, ∑ j : ι, K i j
  have hbdd : BddAbove (Set.range fun s ↦ mixtureLogLik K w (psiBarIter K w p₀ s)) := by
    refine ⟨(∑ i, w i) * Real.log B, ?_⟩
    rintro _ ⟨s, rfl⟩
    dsimp only
    have hs := isProbDist_and_pos_psiBarIter K hw_nn hw_sum hK_nn hp₀ hp₀_pos s
    rw [mixtureLogLik_def, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hwi : w i = 0
    · simp [hwi]
    · have h1 := linearResponse_le_sum hs.1 (hK_nn i)
      have h2 : ∑ j, K i j ≤ ∑ i', ∑ j, K i' j :=
        Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ hK_nn i' j)
          (Finset.mem_univ i)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (hs.2 i hwi) (by linarith)) (hw_nn i)
  have hconv := tendsto_atTop_ciSup
    (mixtureLogLik_psiBarIter_mono K hw_nn hw_sum hK_nn hp₀ hp₀_pos) hbdd
  have hdiff : Tendsto (fun s ↦ mixtureLogLik K w (psiBarIter K w p₀ (s + 1)) -
      mixtureLogLik K w (psiBarIter K w p₀ s)) atTop (𝓝 0) := by
    simpa [sub_self] using (hconv.comp (tendsto_add_atTop_nat 1)).sub hconv
  have hcoord : ∀ j, Tendsto (fun s ↦ |psiBarIter K w p₀ (s + 1) j - psiBarIter K w p₀ s j|)
      atTop (𝓝 0) := fun j ↦ by
    have hsq : Tendsto (fun s ↦ 2 * (∑ i, w i) *
        (psiBarIter K w p₀ (s + 1) j - psiBarIter K w p₀ s j) ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff
        (fun s ↦ by positivity) (fun s ↦ ?_)
      have hs := isProbDist_and_pos_psiBarIter K hw_nn hw_sum hK_nn hp₀ hp₀_pos s
      simpa only [psiBarIter_succ] using
        two_mul_sq_psiBar_sub_le_mixtureLogLik_sub K hw_nn hw_sum hK_nn hs.1 hs.2 j
    have hsq0 : Tendsto (fun s ↦ (psiBarIter K w p₀ (s + 1) j - psiBarIter K w p₀ s j) ^ 2)
        atTop (𝓝 0) := by
      have hmul : Tendsto (fun s ↦ (2 * ∑ i, w i)⁻¹ * (2 * (∑ i, w i) *
          (psiBarIter K w p₀ (s + 1) j - psiBarIter K w p₀ s j) ^ 2)) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_const_nhds (x := (2 * ∑ i, w i)⁻¹)).mul hsq
      refine hmul.congr fun s ↦ ?_
      have hne : (2 * ∑ i, w i) ≠ 0 := (mul_pos two_pos hw_sum).ne'
      field_simp [hne]
    simpa [Real.sqrt_sq_eq_abs] using hsq0.sqrt
  have hsum_zero : Tendsto (fun s ↦ ∑ j : ι, |psiBarIter K w p₀ (s + 1) j - psiBarIter K w p₀ s j|)
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.univ : Finset ι) fun j _ ↦ hcoord j
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero, norm_norm]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_zero
    (fun _ ↦ norm_nonneg _) fun s ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)]
  intro j
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun j' ↦ |psiBarIter K w p₀ (s + 1) j' - psiBarIter K w p₀ s j'|)
    (fun j' _ ↦ abs_nonneg _) (Finset.mem_univ j)

end EM

end KLPinskerAscent

/-! ### Peters–Walker Jacobian and weighted spectral contraction -/

section SpectralContraction

/-- Zero-sum tangent subspace `{u : ι → ℝ | ∑ j, u j = 0}` of the probability simplex. -/
@[expose] def zeroSumSubspace (ι : Type*) [Fintype ι] : Submodule ℝ (ι → ℝ) where
  carrier := {u : ι → ℝ | ∑ j, u j = 0}
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at *
    linarith
  zero_mem' := by simp
  smul_mem' c a ha := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at *
    simp [ha]

/-- Definitional unfolding of `zeroSumSubspace`. -/
theorem zeroSumSubspace_def (ι : Type*) [Fintype ι] :
    (zeroSumSubspace ι : Set (ι → ℝ)) = {u : ι → ℝ | ∑ j, u j = 0} := rfl

section WeightedInner

variable {ι : Type*} [Fintype ι]

/-- Membership characterization for `zeroSumSubspace`. -/
@[simp, grind =]
lemma mem_zeroSumSubspace_iff {u : ι → ℝ} : u ∈ zeroSumSubspace ι ↔ ∑ j, u j = 0 := Iff.rfl

/-- Weighted Fisher inner product `weightedInner p u v = ∑ j, u j * v j / p j` at `p`. -/
noncomputable def weightedInner (p u v : ι → ℝ) : ℝ := ∑ j, u j * v j / p j

/-- Definitional unfolding of `weightedInner`. -/
theorem weightedInner_def (p u v : ι → ℝ) : weightedInner p u v = ∑ j, u j * v j / p j := by rfl

/-- Coordinatewise expansion of `weightedInner`. -/
@[grind =]
lemma weightedInner_apply (p u v : ι → ℝ) : weightedInner p u v = ∑ j, u j * v j / p j := by rfl

lemma weightedInner_comm (p u v : ι → ℝ) : weightedInner p u v = weightedInner p v u := by
  simp only [weightedInner_apply, mul_comm]

lemma weightedInner_add_left (p u₁ u₂ v : ι → ℝ) :
    weightedInner p (u₁ + u₂) v = weightedInner p u₁ v + weightedInner p u₂ v := by
  simp only [weightedInner_apply, Pi.add_apply, add_mul, add_div, Finset.sum_add_distrib]

lemma weightedInner_smul_left (p : ι → ℝ) (c : ℝ) (u v : ι → ℝ) :
    weightedInner p (c • u) v = c * weightedInner p u v := by
  simp only [weightedInner_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

lemma weightedInner_self_nonneg {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (u : ι → ℝ) :
    0 ≤ weightedInner p u u := by
  rw [weightedInner_apply]
  exact Finset.sum_nonneg fun j _ ↦ div_nonneg (mul_self_nonneg (u j)) (hp j)

lemma weightedInner_self_eq_zero_iff {p : ι → ℝ} (hp : ∀ j, 0 < p j) (u : ι → ℝ) :
    weightedInner p u u = 0 ↔ u = 0 := by
  rw [weightedInner_apply, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    div_nonneg (mul_self_nonneg (u j)) (hp j).le]
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ by simp [h]⟩
  have hj := h j (Finset.mem_univ j)
  rw [div_eq_zero_iff, mul_self_eq_zero] at hj
  exact hj.resolve_right (hp j).ne'

/-- Cauchy–Schwarz inequality for `weightedInner p` when `∀ j, 0 ≤ p j`. -/
theorem weightedInner_cauchy_schwarz {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (u v : ι → ℝ) :
    weightedInner p u v ^ 2 ≤ weightedInner p u u * weightedInner p v v := by
  let a : ι → ℝ := fun j ↦ u j / Real.sqrt (p j)
  let b : ι → ℝ := fun j ↦ v j / Real.sqrt (p j)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) a b
  have hab : ∑ j, a j * b j = weightedInner p u v := Finset.sum_congr rfl fun j _ ↦ by
    simp only [a, b, div_mul_div_comm, ← sq, Real.sq_sqrt (hp j)]
  have haa : ∑ j, a j ^ 2 = weightedInner p u u := Finset.sum_congr rfl fun j _ ↦ by
    simp only [a]
    rw [div_pow, Real.sq_sqrt (hp j), sq]
  have hbb : ∑ j, b j ^ 2 = weightedInner p v v := Finset.sum_congr rfl fun j _ ↦ by
    simp only [b]
    rw [div_pow, Real.sq_sqrt (hp j), sq]
  simpa only [hab, haa, hbb] using hcs

end WeightedInner

section QOperator

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Underlying linear map for `petersWalkerQ`. -/
@[expose] noncomputable def petersWalkerQLinear (K : κ → ι → ℝ) (w : κ → ℝ) (p : ι → ℝ) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun u j := p j * ((∑ i, w i)⁻¹ * ∑ i, w i * (K i j * linearResponse K u i /
    linearResponse K p i ^ 2))
  map_add' u v := by
    ext j
    simp only [Pi.add_apply, linearResponse_add, mul_add, add_div, Finset.sum_add_distrib]
  map_smul' c u := by
    ext j
    simp only [Pi.smul_apply, linearResponse_smul, RingHom.id_apply, smul_eq_mul]
    have : ∀ i, w i * (K i j * (c * linearResponse K u i) / linearResponse K p i ^ 2) =
        c * (w i * (K i j * linearResponse K u i / linearResponse K p i ^ 2)) := fun i ↦ by ring
    simp only [this, ← Finset.mul_sum]; ring

/-- The continuous linear Fisher-information operator `Q` appearing in the Peters–Walker Jacobian
`Id - Q`. -/
noncomputable def petersWalkerQ (K : κ → ι → ℝ) (w : κ → ℝ) (p : ι → ℝ) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  (petersWalkerQLinear K w p).toContinuousLinearMap

/-- Definitional unfolding of `petersWalkerQ`. -/
theorem petersWalkerQ_def (K : κ → ι → ℝ) (w : κ → ℝ) (p : ι → ℝ) :
    petersWalkerQ K w p = (petersWalkerQLinear K w p).toContinuousLinearMap := by rfl

/-- Coordinatewise formula for `petersWalkerQ`. -/
@[grind =]
lemma petersWalkerQ_apply (K : κ → ι → ℝ) (w : κ → ℝ) (p u : ι → ℝ) (j : ι) :
    petersWalkerQ K w p u j = p j * ((∑ i, w i)⁻¹ *
      ∑ i, w i * (K i j * linearResponse K u i / linearResponse K p i ^ 2)) := by rfl

/-- Coordinate sum identity `∑ j, petersWalkerQ K w p u j = ∑ j, u j * psiCoord K w p j`. -/
theorem sum_petersWalkerQ (K : κ → ι → ℝ) {w : κ → ℝ} (hw_sum : ∑ i, w i ≠ 0) {p : ι → ℝ}
    (hp : ∀ i, w i ≠ 0 → linearResponse K p i ≠ 0) (u : ι → ℝ) :
    ∑ j, petersWalkerQ K w p u j = ∑ j, u j * psiCoord K w p j := by
  have h1 : ∑ j, petersWalkerQ K w p u j =
      (∑ i, w i)⁻¹ * ∑ i, w i * (linearResponse K u i / linearResponse K p i) := by
    simp only [petersWalkerQ_apply]
    calc
      (∑ j, p j * ((∑ i, w i)⁻¹ * ∑ i, w i *
          (K i j * linearResponse K u i / linearResponse K p i ^ 2)))
          = (∑ i, w i)⁻¹ * ∑ j, ∑ i, w i *
              ((p j * K i j) * linearResponse K u i / linearResponse K p i ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = (∑ i, w i)⁻¹ * ∑ i, w i *
            (linearResponse K p i * linearResponse K u i / linearResponse K p i ^ 2) := by
            rw [Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hterm : ∑ j, w i * (p j * K i j * linearResponse K u i /
                linearResponse K p i ^ 2) =
                w i * ((∑ j, p j * K i j) * linearResponse K u i / linearResponse K p i ^ 2) := by
              rw [Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
            simpa only [linearResponse_apply] using hterm
      _ = (∑ i, w i)⁻¹ * ∑ i, w i * (linearResponse K u i / linearResponse K p i) := by
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hwi : w i = 0
            · simp [hwi]
            · rw [sq, mul_div_mul_left _ _ (hp i hwi)]
  rw [h1, ← sum_mul_psiCoord_eq_dirDeriv K w p u hw_sum, ← mul_assoc,
    inv_mul_cancel₀ hw_sum, one_mul]

/-- Invariance of `zeroSumSubspace ι` under `petersWalkerQ` whenever `psiCoord = 1`. -/
lemma petersWalkerQ_mem_zeroSumSubspace (K : κ → ι → ℝ) {w : κ → ℝ} (hw_sum : ∑ i, w i ≠ 0)
    {p : ι → ℝ} (hp : ∀ i, w i ≠ 0 → linearResponse K p i ≠ 0)
    (hpsi : ∀ j, psiCoord K w p j = 1) {u : ι → ℝ} (hu : u ∈ zeroSumSubspace ι) :
    petersWalkerQ K w p u ∈ zeroSumSubspace ι := by
  rw [mem_zeroSumSubspace_iff, sum_petersWalkerQ K hw_sum hp u]
  have h1 : ∑ j, u j * psiCoord K w p j = ∑ j, u j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hpsi j, mul_one]
  rw [h1]
  exact mem_zeroSumSubspace_iff.mp hu

private noncomputable def linearResponseCLM (K : κ → ι → ℝ) (i : κ) : (ι → ℝ) →L[ℝ] ℝ :=
  ({ toFun := fun u ↦ linearResponse K u i
     map_add' := fun u v ↦ linearResponse_add K u v i
     map_smul' := fun c u ↦ linearResponse_smul K c u i } :
    (ι → ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap

omit [Fintype κ] in
private lemma linearResponseCLM_apply (K : κ → ι → ℝ) (i : κ) (u : ι → ℝ) :
    linearResponseCLM K i u = linearResponse K u i := rfl

private noncomputable def psiCoordFDeriv (K : κ → ι → ℝ) (w : κ → ℝ) (p : ι → ℝ) (j : ι) :
    (ι → ℝ) →L[ℝ] ℝ :=
  (∑ i, w i)⁻¹ • ∑ i : κ, (-(w i * K i j / linearResponse K p i ^ 2)) • linearResponseCLM K i

private lemma hasFDerivAt_psiCoord (K : κ → ι → ℝ) (w : κ → ℝ) {p : ι → ℝ}
    (hp : ∀ i, w i ≠ 0 → linearResponse K p i ≠ 0) (j : ι) :
    HasFDerivAt (fun q ↦ psiCoord K w q j) (psiCoordFDeriv K w p j) p := by
  have hterm : ∀ i ∈ (Finset.univ : Finset κ),
      HasFDerivAt (fun q : ι → ℝ ↦ w i * (K i j / linearResponse K q i))
        ((-(w i * K i j / linearResponse K p i ^ 2)) • linearResponseCLM K i) p := fun i _ ↦ by
    by_cases hwi : w i = 0
    · simpa [hwi] using hasFDerivAt_const (0 : ℝ) p
    · have hinv : HasFDerivAt (fun q : ι → ℝ ↦ (linearResponse K q i)⁻¹)
          ((-ContinuousLinearMap.mulLeftRight ℝ ℝ (linearResponse K p i)⁻¹
              (linearResponse K p i)⁻¹).comp (linearResponseCLM K i)) p :=
        (hasFDerivAt_inv' (hp i hwi)).comp p (linearResponseCLM K i).hasFDerivAt
      have hscaled := (hinv.const_mul (K i j)).const_mul (w i)
      refine (hscaled.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)
      · ext u
        simp only [smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
          ContinuousLinearMap.mulLeftRight_apply, smul_eq_mul, linearResponseCLM_apply]
        ring
      · simp [div_eq_mul_inv]
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) hterm
  simpa [psiCoord_def, psiCoordFDeriv] using hsum.const_mul (∑ i, w i)⁻¹

/-- Fréchet derivative of `psiBar K w` at any active-nonzero vector `p`. -/
theorem hasFDerivAt_psiBar (K : κ → ι → ℝ) (w : κ → ℝ) {p : ι → ℝ}
    (hp : ∀ i, w i ≠ 0 → linearResponse K p i ≠ 0) :
    HasFDerivAt (psiBar K w)
      (ContinuousLinearMap.pi
        (fun j ↦ psiCoord K w p j •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) -
        petersWalkerQ K w p) p := by
  refine hasFDerivAt_pi'.mpr fun j ↦ ?_
  have hmul := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j).hasFDerivAt.mul
    (hasFDerivAt_psiCoord K w hp j)
  refine hmul.congr_fderiv ?_
  ext u
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
    sub_apply, ContinuousLinearMap.pi_apply, psiCoordFDeriv, sum_apply, smul_eq_mul,
    petersWalkerQ_apply, linearResponseCLM_apply, Pi.sub_apply]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, add_comm, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- At any active-nonzero vector with `∀ j, psiCoord K w p j = 1`, the Fréchet derivative of
`psiBar K w` equals `Id - petersWalkerQ K w p`. -/
theorem hasFDerivAt_psiBar_of_psiCoord_eq_one (K : κ → ι → ℝ) (w : κ → ℝ) {p : ι → ℝ}
    (hp : ∀ i, w i ≠ 0 → linearResponse K p i ≠ 0) (hpsi : ∀ j, psiCoord K w p j = 1) :
    HasFDerivAt (psiBar K w) (ContinuousLinearMap.id ℝ (ι → ℝ) - petersWalkerQ K w p) p := by
  refine (hasFDerivAt_psiBar K w hp).congr_fderiv ?_
  ext u j
  simp only [sub_apply, Pi.sub_apply, ContinuousLinearMap.pi_apply, smul_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hpsi j, one_mul]

/-- Exact Fisher bilinear representation of `weightedInner p (petersWalkerQ K w p u) v`. -/
theorem weightedInner_petersWalkerQ (K : κ → ι → ℝ) (w : κ → ℝ) {p : ι → ℝ} (hp : ∀ j, p j ≠ 0)
    (u v : ι → ℝ) :
    weightedInner p (petersWalkerQ K w p u) v =
      (∑ i, w i)⁻¹ *
        ∑ i, w i * (linearResponse K u i * linearResponse K v i / linearResponse K p i ^ 2) := by
  rw [weightedInner_apply]
  have hterm : ∀ j, petersWalkerQ K w p u j * v j / p j = (∑ i, w i)⁻¹ *
      ∑ i, w i * (linearResponse K u i * (v j * K i j) / linearResponse K p i ^ 2) := fun j ↦ by
    rw [petersWalkerQ_apply, mul_assoc (p j), mul_div_cancel_left₀ _ (hp j)]
    rw [mul_comm _ (v j), ← mul_assoc, mul_comm (v j), mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  calc
    (∑ j, petersWalkerQ K w p u j * v j / p j)
        = (∑ i, w i)⁻¹ * ∑ j, ∑ i, w i *
            (linearResponse K u i * (v j * K i j) / linearResponse K p i ^ 2) := by
          simp_rw [hterm, ← Finset.mul_sum]
    _ = (∑ i, w i)⁻¹ * ∑ i, w i *
          (linearResponse K u i * linearResponse K v i / linearResponse K p i ^ 2) := by
          rw [Finset.sum_comm]; congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hinner : ∑ j, w i * (linearResponse K u i * (v j * K i j) /
              linearResponse K p i ^ 2) =
              w i * (linearResponse K u i * (∑ j, v j * K i j) / linearResponse K p i ^ 2) := by
            rw [Finset.mul_sum (s := Finset.univ), Finset.sum_div, Finset.mul_sum]
          simpa only [linearResponse_apply] using hinner

/-- Symmetry of `petersWalkerQ` with respect to `weightedInner p`. -/
theorem weightedInner_petersWalkerQ_comm (K : κ → ι → ℝ) (w : κ → ℝ) {p : ι → ℝ}
    (hp : ∀ j, p j ≠ 0) (u v : ι → ℝ) :
    weightedInner p (petersWalkerQ K w p u) v = weightedInner p u (petersWalkerQ K w p v) := by
  rw [weightedInner_petersWalkerQ K w hp u v, weightedInner_comm p u,
    weightedInner_petersWalkerQ K w hp v u]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Positive semidefiniteness of `petersWalkerQ` with respect to `weightedInner p`. -/
theorem weightedInner_petersWalkerQ_nonneg (K : κ → ι → ℝ) {w : κ → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : 0 ≤ ∑ i, w i) {p : ι → ℝ} (hp : ∀ j, p j ≠ 0) (u : ι → ℝ) :
    0 ≤ weightedInner p (petersWalkerQ K w p u) u := by
  rw [weightedInner_petersWalkerQ K w hp u u]
  exact mul_nonneg (inv_nonneg.mpr hw_sum) (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hw_nn i) (div_nonneg (mul_self_nonneg _) (sq_nonneg _)))

/-- Upper Rayleigh bound `weightedInner p (Q u) u ≤ weightedInner p u u` whenever
`∀ j, psiCoord K w p j ≤ 1`. -/
theorem weightedInner_petersWalkerQ_le (K : κ → ι → ℝ) {w : κ → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : 0 < ∑ i, w i) (hK_nn : ∀ i j, 0 ≤ K i j) {p : ι → ℝ} (hp : ∀ j, 0 < p j)
    (hresp : ∀ i, w i ≠ 0 → 0 < linearResponse K p i) (hpsi : ∀ j, psiCoord K w p j ≤ 1)
    (u : ι → ℝ) :
    weightedInner p (petersWalkerQ K w p u) u ≤ weightedInner p u u := by
  let sos : ℝ := (∑ i, w i)⁻¹ * ∑ i, w i * ∑ j, (p j * K i j / linearResponse K p i) *
      (u j / p j - linearResponse K u i / linearResponse K p i) ^ 2
  have hsos_nn : 0 ≤ sos := mul_nonneg (inv_nonneg.mpr hw_sum.le) (Finset.sum_nonneg fun i _ ↦ by
    by_cases hwi : w i = 0
    · simp [hwi]
    · exact mul_nonneg (hw_nn i) (Finset.sum_nonneg fun j _ ↦ mul_nonneg
        (div_nonneg (mul_nonneg (hp j).le (hK_nn i j)) (hresp i hwi).le) (sq_nonneg _)))
  have hinner_id : ∀ i : κ, w i ≠ 0 →
      (∑ j, (p j * K i j / linearResponse K p i) *
        (u j / p j - linearResponse K u i / linearResponse K p i) ^ 2) =
      (∑ j, (K i j / linearResponse K p i) * (u j ^ 2 / p j)) -
        (linearResponse K u i * linearResponse K u i / linearResponse K p i ^ 2) :=
      fun i hwi ↦ by
    have hr := (hresp i hwi).ne'
    have hsplit : ∀ j, (p j * K i j / linearResponse K p i) *
        (u j / p j - linearResponse K u i / linearResponse K p i) ^ 2 =
        (K i j / linearResponse K p i) * (u j ^ 2 / p j) -
        2 * (linearResponse K u i / linearResponse K p i ^ 2) * (u j * K i j) +
        (linearResponse K u i / linearResponse K p i) ^ 2 / linearResponse K p i *
          (p j * K i j) := fun j ↦ by
      have hpj := (hp j).ne'
      field_simp [hpj, hr]
      ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← linearResponse_apply]
    field_simp [hr]
    ring
  have hsum_id : weightedInner p (petersWalkerQ K w p u) u + sos =
      ∑ j, psiCoord K w p j * (u j ^ 2 / p j) := by
    have hterm : ∑ i, w i * (linearResponse K u i * linearResponse K u i / linearResponse K p i ^ 2)
        + ∑ i, w i * ∑ j, (p j * K i j / linearResponse K p i) *
            (u j / p j - linearResponse K u i / linearResponse K p i) ^ 2 =
        ∑ i, w i * ∑ j, (K i j / linearResponse K p i) * (u j ^ 2 / p j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hwi : w i = 0
      · simp [hwi]
      · rw [← mul_add, hinner_id i hwi, add_sub_cancel]
    have hswap : (∑ i, w i)⁻¹ * ∑ i, w i * ∑ j, (K i j / linearResponse K p i) *
        (u j ^ 2 / p j) = ∑ j, psiCoord K w p j * (u j ^ 2 / p j) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [psiCoord_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    calc
      weightedInner p (petersWalkerQ K w p u) u + sos
          = (∑ i, w i)⁻¹ * ((∑ i, w i * (linearResponse K u i * linearResponse K u i /
              linearResponse K p i ^ 2)) + ∑ i, w i * ∑ j, (p j * K i j / linearResponse K p i) *
              (u j / p j - linearResponse K u i / linearResponse K p i) ^ 2) := by
            rw [weightedInner_petersWalkerQ K w (fun j ↦ (hp j).ne') u u]
            dsimp only [sos]
            rw [mul_add]
      _ = (∑ i, w i)⁻¹ * ∑ i, w i * ∑ j, (K i j / linearResponse K p i) * (u j ^ 2 / p j) := by
            rw [hterm]
      _ = ∑ j, psiCoord K w p j * (u j ^ 2 / p j) := hswap
  have hle : ∑ j, psiCoord K w p j * (u j ^ 2 / p j) ≤ weightedInner p u u := by
    rw [weightedInner_apply]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simpa [sq] using mul_le_mul_of_nonneg_right (hpsi j) (div_nonneg (sq_nonneg _) (hp j).le)
  linarith

/-- The Rayleigh quotient of `Id - petersWalkerQ K w p` with respect to `weightedInner p` lies in
`[0, weightedInner p u u]`. -/
theorem weightedInner_id_sub_petersWalkerQ_mem_Icc (K : κ → ι → ℝ) {w : κ → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) (hK_nn : ∀ i j, 0 ≤ K i j) {p : ι → ℝ}
    (hp : ∀ j, 0 < p j) (hresp : ∀ i, w i ≠ 0 → 0 < linearResponse K p i)
    (hpsi : ∀ j, psiCoord K w p j ≤ 1) (u : ι → ℝ) :
    weightedInner p u (u - petersWalkerQ K w p u) ∈ Set.Icc 0 (weightedInner p u u) := by
  have hp_ne : ∀ j, p j ≠ 0 := fun j ↦ (hp j).ne'
  have hsub : weightedInner p u (u - petersWalkerQ K w p u) =
      weightedInner p u u - weightedInner p (petersWalkerQ K w p u) u := by
    rw [weightedInner_comm p u, sub_eq_add_neg, ← neg_one_smul ℝ (petersWalkerQ K w p u),
      weightedInner_add_left, weightedInner_smul_left]
    ring
  rw [hsub]
  exact ⟨sub_nonneg.mpr (weightedInner_petersWalkerQ_le K hw_nn hw_sum hK_nn hp hresp hpsi u),
    sub_le_self _ (weightedInner_petersWalkerQ_nonneg K hw_nn hw_sum.le hp_ne u)⟩

/-- **Weighted spectral contraction on `zeroSumSubspace ι`**: under weighted injectivity of
`linearResponse K`, `Id - petersWalkerQ K w p` is a strict contraction on `zeroSumSubspace ι` in
the `weightedInner p` norm with factor `ρ ∈ [0, 1)`. -/
theorem exists_lt_one_weightedInner_id_sub_petersWalkerQ_le (K : κ → ι → ℝ) {w : κ → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : 0 < ∑ i, w i) (hK_nn : ∀ i j, 0 ≤ K i j) {p : ι → ℝ}
    (hp : ∀ j, 0 < p j) (hresp : ∀ i, w i ≠ 0 → 0 < linearResponse K p i)
    (hpsi : ∀ j, psiCoord K w p j = 1)
    (hinj : ∀ u : ι → ℝ, ∑ j, u j = 0 → (∀ i, w i ≠ 0 → linearResponse K u i = 0) → u = 0) :
    ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ u ∈ zeroSumSubspace ι,
      weightedInner p u (u - petersWalkerQ K w p u) ≤ ρ * weightedInner p u u ∧
      weightedInner p (u - petersWalkerQ K w p u) (u - petersWalkerQ K w p u) ≤
        ρ ^ 2 * weightedInner p u u := by
  let T : (ι → ℝ) →L[ℝ] (ι → ℝ) := ContinuousLinearMap.id ℝ (ι → ℝ) - petersWalkerQ K w p
  let B : (ι → ℝ) → (ι → ℝ) → ℝ := fun x y ↦ weightedInner p x (T y)
  have hT_apply : ∀ y : ι → ℝ, T y = y - petersWalkerQ K w p y := fun _ ↦ rfl
  have hB_sub : ∀ x y : ι → ℝ, B x y =
      weightedInner p x y - weightedInner p (petersWalkerQ K w p y) x := fun x y ↦ by
    change weightedInner p x (T y) = _
    rw [hT_apply, weightedInner_comm p x, sub_eq_add_neg,
      ← neg_one_smul ℝ (petersWalkerQ K w p y), weightedInner_add_left,
      weightedInner_smul_left, weightedInner_comm p y x]
    ring
  have hB_comm : ∀ x y : ι → ℝ, B x y = B y x := fun x y ↦ by
    rw [hB_sub x y, hB_sub y x, weightedInner_comm p x y,
      weightedInner_petersWalkerQ_comm K w (fun j ↦ (hp j).ne') y x,
      weightedInner_comm p (petersWalkerQ K w p x) y]
  have hB_nn : ∀ x : ι → ℝ, 0 ≤ B x x := fun x ↦
    (weightedInner_id_sub_petersWalkerQ_mem_Icc K hw_nn hw_sum hK_nn hp hresp
      (fun j ↦ (hpsi j).le) x).1
  have hB_add : ∀ (x y : ι → ℝ) (t : ℝ), B (x + t • y) (x + t • y) =
      B x x + 2 * t * B x y + t ^ 2 * B y y := fun x y t ↦ by
    have hT_add : T (x + t • y) = T x + t • T y := by rw [map_add, map_smul]
    change weightedInner p (x + t • y) (T (x + t • y)) =
      weightedInner p x (T x) + 2 * t * weightedInner p x (T y) + t ^ 2 * weightedInner p y (T y)
    rw [hT_add, weightedInner_add_left, weightedInner_smul_left, weightedInner_comm p x,
      weightedInner_add_left, weightedInner_smul_left, weightedInner_comm p y,
      weightedInner_add_left, weightedInner_smul_left]
    have hcomm : weightedInner p (T x) y = weightedInner p x (T y) := by
      rw [weightedInner_comm p (T x) y]; exact hB_comm y x
    rw [hcomm, weightedInner_comm p (T x) x, weightedInner_comm p (T y) x,
      weightedInner_comm p (T y) y]
    ring
  have hB_cs : ∀ x y : ι → ℝ, B x y ^ 2 ≤ B x x * B y y := fun x y ↦ by
    by_cases hy : B y y = 0
    · have h0 : B x y = 0 := by
        by_contra hne
        have hneg := hB_nn (x + (-(B x x + 1) / (2 * B x y)) • y)
        rw [hB_add, hy] at hneg
        have hdiv : 2 * (-(B x x + 1) / (2 * B x y)) * B x y = -(B x x + 1) := by
          field_simp [hne]
        linarith
      simp [h0, hy]
    · have hy_pos : 0 < B y y := lt_of_le_of_ne (hB_nn y) (Ne.symm hy)
      have hmin := hB_nn (x + (-B x y / B y y) • y)
      rw [hB_add] at hmin
      have hsimp : B x x + 2 * (-B x y / B y y) * B x y + (-B x y / B y y) ^ 2 * B y y =
          (B x x * B y y - B x y ^ 2) / B y y := by
        field_simp [hy_pos.ne']; ring
      rw [hsimp, div_nonneg_iff] at hmin
      rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith
  let S : Set (ι → ℝ) := {u : ι → ℝ | u ∈ zeroSumSubspace ι ∧ weightedInner p u u = 1}
  have hS_comp : IsCompact S := by
    let Box : Set (ι → ℝ) := Set.univ.pi fun j ↦ Set.Icc (-Real.sqrt (p j)) (Real.sqrt (p j))
    have hBox_comp : IsCompact Box := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hS_sub : S ⊆ Box := fun u hu j _ ↦ by
      have hle_sum : u j ^ 2 / p j ≤ weightedInner p u u := by
        simpa [weightedInner_apply, sq] using Finset.single_le_sum
          (fun k _ ↦ div_nonneg (mul_self_nonneg (u k)) (hp k).le) (Finset.mem_univ j)
      have hsq_le : u j ^ 2 ≤ p j := by
        have h1 : u j ^ 2 / p j ≤ 1 := hle_sum.trans_eq hu.2
        exact (div_le_one (hp j)).mp h1
      have habs : |u j| ≤ Real.sqrt (p j) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq_le
      exact abs_le.mp habs
    have hsum_cont : Continuous (fun u : ι → ℝ ↦ ∑ j, u j) :=
      continuous_finsetSum Finset.univ fun j _ ↦ continuous_apply j
    have hw_cont : Continuous (fun u : ι → ℝ ↦ weightedInner p u u) := by
      simp only [weightedInner_def]
      exact continuous_finsetSum Finset.univ fun j _ ↦
        ((continuous_apply j : Continuous fun u : ι → ℝ ↦ u j).mul
          (continuous_apply j : Continuous fun u : ι → ℝ ↦ u j)).div_const (p j)
    have hS_closed : IsClosed S :=
      (isClosed_eq hsum_cont continuous_const).inter (isClosed_eq hw_cont continuous_const)
    exact hBox_comp.of_isClosed_subset hS_closed hS_sub
  by_cases hSne : S.Nonempty
  · have hB_cont : Continuous (fun u : ι → ℝ ↦ B u u) := by
      have hfun : (fun u : ι → ℝ ↦ B u u) = fun u ↦ ∑ j, u j * T u j / p j := rfl
      rw [hfun]
      exact continuous_finsetSum Finset.univ fun j _ ↦
        ((continuous_apply j).mul ((continuous_apply j).comp T.continuous)).div_const (p j)
    obtain ⟨u₀, hu₀, hu₀_max⟩ := hS_comp.exists_isMaxOn hSne hB_cont.continuousOn
    let ρ : ℝ := B u₀ u₀
    have hρ_nn : 0 ≤ ρ := hB_nn u₀
    have hQ_pos : 0 < weightedInner p (petersWalkerQ K w p u₀) u₀ := by
      refine lt_of_le_of_ne (weightedInner_petersWalkerQ_nonneg K hw_nn hw_sum.le
        (fun j ↦ (hp j).ne') u₀) (fun h0 ↦ ?_)
      rw [eq_comm, weightedInner_petersWalkerQ K w (fun j ↦ (hp j).ne') u₀ u₀, mul_eq_zero,
        inv_eq_zero, or_iff_right hw_sum.ne', Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          mul_nonneg (hw_nn i) (div_nonneg (mul_self_nonneg _) (sq_nonneg _))] at h0
      have hlin : ∀ i, w i ≠ 0 → linearResponse K u₀ i = 0 := fun i hwi ↦ by
        rcases mul_eq_zero.mp (h0 i (Finset.mem_univ i)) with hwi0 | hdiv
        · exact False.elim (hwi hwi0)
        · have hmul := (div_eq_zero_iff.mp hdiv).resolve_right (pow_ne_zero 2 (hresp i hwi).ne')
          exact mul_self_eq_zero.mp hmul
      have hu₀_zero := hinj u₀ (mem_zeroSumSubspace_iff.mp hu₀.1) hlin
      have h1 := hu₀.2
      simp [hu₀_zero, weightedInner_apply] at h1
    have hρ_lt : ρ < 1 := by
      have hsub := hB_sub u₀ u₀
      have hw1 := hu₀.2
      linarith
    have hB_le : ∀ u ∈ zeroSumSubspace ι, B u u ≤ ρ * weightedInner p u u := fun u hu ↦ by
      by_cases hu0 : u = 0
      · simp [B, hu0, weightedInner_apply]
      · have hwu_pos : 0 < weightedInner p u u :=
          lt_of_le_of_ne (weightedInner_self_nonneg (fun j ↦ (hp j).le) u)
            (fun h ↦ hu0 ((weightedInner_self_eq_zero_iff hp u).mp h.symm))
        let c : ℝ := (Real.sqrt (weightedInner p u u))⁻¹
        let v : ι → ℝ := c • u
        have hv_mem : v ∈ S := by
          refine ⟨(zeroSumSubspace ι).smul_mem c hu, ?_⟩
          have hscale : weightedInner p (c • u) (c • u) = c ^ 2 * weightedInner p u u := by
            rw [weightedInner_smul_left, weightedInner_comm p u, weightedInner_smul_left]
            ring
          rw [show v = c • u from rfl, hscale, inv_pow, Real.sq_sqrt hwu_pos.le,
            inv_mul_cancel₀ hwu_pos.ne']
        have hv_max : B v v ≤ ρ := hu₀_max hv_mem
        have hv_scale : B v v = c ^ 2 * B u u := by
          have hT_v : T (c • u) = c • T u := map_smul T c u
          change weightedInner p (c • u) (T (c • u)) = c ^ 2 * weightedInner p u (T u)
          rw [hT_v, weightedInner_smul_left, weightedInner_comm p u, weightedInner_smul_left,
            weightedInner_comm p (T u) u]
          ring
        rw [hv_scale, inv_pow, Real.sq_sqrt hwu_pos.le] at hv_max
        calc
          B u u = weightedInner p u u * ((weightedInner p u u)⁻¹ * B u u) := by
                field_simp [hwu_pos.ne']
          _ ≤ weightedInner p u u * ρ := mul_le_mul_of_nonneg_left hv_max hwu_pos.le
          _ = ρ * weightedInner p u u := mul_comm _ _
    refine ⟨ρ, ⟨hρ_nn, hρ_lt⟩, fun u hu ↦ ⟨hB_le u hu, ?_⟩⟩
    have hTu_mem : T u ∈ zeroSumSubspace ι := by
      rw [hT_apply]
      exact (zeroSumSubspace ι).sub_mem hu
        (petersWalkerQ_mem_zeroSumSubspace K hw_sum.ne' (fun i hi ↦ (hresp i hi).ne') hpsi hu)
    have hcs := hB_cs (T u) u
    have hsq_eq : B (T u) u = weightedInner p (T u) (T u) := rfl
    have hprod_le : B (T u) (T u) * B u u ≤
        (ρ * weightedInner p (T u) (T u)) * (ρ * weightedInner p u u) :=
      mul_le_mul (hB_le (T u) hTu_mem) (hB_le u hu) (hB_nn u)
        (mul_nonneg hρ_nn (weightedInner_self_nonneg (fun j ↦ (hp j).le) (T u)))
    have hquad : weightedInner p (T u) (T u) ^ 2 ≤
        (ρ ^ 2 * weightedInner p u u) * weightedInner p (T u) (T u) :=
      (hsq_eq ▸ hcs.trans hprod_le).trans_eq (by ring)
    change weightedInner p (T u) (T u) ≤ ρ ^ 2 * weightedInner p u u
    by_cases hTu0 : weightedInner p (T u) (T u) = 0
    · rw [hTu0]
      exact mul_nonneg (sq_nonneg ρ) (weightedInner_self_nonneg (fun j ↦ (hp j).le) u)
    · have hTu_pos : 0 < weightedInner p (T u) (T u) :=
        lt_of_le_of_ne (weightedInner_self_nonneg (fun j ↦ (hp j).le) (T u)) (Ne.symm hTu0)
      exact le_of_mul_le_mul_right (by simpa [sq] using hquad) hTu_pos
  · refine ⟨0, ⟨le_rfl, zero_lt_one⟩, fun u hu ↦ ?_⟩
    have hu0 : u = 0 := by
      by_contra hne
      have hwu_pos : 0 < weightedInner p u u :=
        lt_of_le_of_ne (weightedInner_self_nonneg (fun j ↦ (hp j).le) u)
          (fun h ↦ hne ((weightedInner_self_eq_zero_iff hp u).mp h.symm))
      let c : ℝ := (Real.sqrt (weightedInner p u u))⁻¹
      refine hSne ⟨c • u, (zeroSumSubspace ι).smul_mem c hu, ?_⟩
      rw [weightedInner_smul_left, weightedInner_comm p u, weightedInner_smul_left]
      have hc2 : c * (c * weightedInner p u u) = 1 := by
        simp only [c, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hwu_pos.le,
          inv_mul_cancel₀ hwu_pos.ne']
      exact hc2
    simp [hu0, weightedInner_apply]

end QOperator

end SpectralContraction

end PaperLib.Optimization.SimplexMixture
