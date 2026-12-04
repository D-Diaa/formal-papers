module

public import PaperLib.Probability.RandomWalk.LatticeHitting.Basic
public import PaperLib.Probability.RandomWalk.TorusWalk
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Torus Projection Monotonicity for Continuous-Time Lattice Hitting Times

This module defines the discrete- and continuous-time simple symmetric random walks on the discrete
torus `Fin d → ZMod L` as the canonical image of `latticeWalk d` under `intToTorus`, and proves
that projecting a lattice walk to the torus can only decrease the hitting time of `0` (i.e.,
increase the hitting probability by any fixed time horizon `t`).

## Main declarations

* `ProbabilityTheory.torusWalk`: discrete-time simple symmetric random walk Markov kernel on
  `Fin d → ZMod L`, defined via `Measure.additiveWalk` of the `intToTorus` pushforward of
  `latticeStepMeasure d`.
* `ProbabilityTheory.discreteTorusHittingZeroProb`: probability that `torusWalk d L` started at
  `x : Fin d → ZMod L` hits `0` within the first `n` steps.
* `ProbabilityTheory.torusHittingZeroProb`: Poisson-subordinated continuous-time hitting probability
  of `0` by time `t` on `Fin d → ZMod L` with edge conductance `r`.
* `ProbabilityTheory.discreteHittingZeroProb_le_discreteTorusHittingZeroProb`,
  `ProbabilityTheory.hittingTimeZeroProb_le_torusHittingZeroProb`: lattice-to-torus hitting
  probability monotonicity in discrete and continuous time.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TauCeti.Probability PaperLib.ProbabilityTheory
open scoped BigOperators ENNReal Finset Nat Real

namespace ProbabilityTheory

private lemma hasSum_poissonWeight_torus (lam : ℝ) :
    HasSum (fun n : ℕ ↦ Real.exp (-lam) * (lam ^ n / (n ! : ℝ))) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp lam).mul_left (Real.exp (-lam))
  simpa only [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] using h

/-- Discrete-time simple symmetric random walk Markov kernel on the discrete torus
`Fin d → ZMod L`, obtained as the additive random walk whose step distribution is the pushforward
of `latticeStepMeasure d` under `intToTorus`. -/
def torusWalk (d L : ℕ) : Kernel (Fin d → ZMod L) (Fin d → ZMod L) :=
  let _ : Countable (ZMod L) :=
    match L with | 0 => (inferInstance : Countable ℤ) | _ + 1 => inferInstance
  Measure.additiveWalk ((latticeStepMeasure d).map (intToTorus (d := d) (L := L)))

/-- Definitional expansion of `torusWalk`. -/
theorem torusWalk_def (d L : ℕ) :
    torusWalk d L =
      let _ : Countable (ZMod L) :=
        match L with | 0 => (inferInstance : Countable ℤ) | _ + 1 => inferInstance
      Measure.additiveWalk ((latticeStepMeasure d).map (intToTorus (d := d) (L := L))) := rfl

/-- `torusWalk d L` is a Markov kernel whenever `[NeZero d]`. -/
instance instIsMarkovKernelTorusWalk (d L : ℕ) [NeZero d] : IsMarkovKernel (torusWalk d L) := by
  rw [torusWalk_def]
  have : Countable (ZMod L) :=
    match L with | 0 => (inferInstance : Countable ℤ) | _ + 1 => inferInstance
  infer_instance

/-- Discrete-time probability that `torusWalk d L` started at `x : Fin d → ZMod L` hits `0`
within the first `n` steps. -/
def discreteTorusHittingZeroProb (d L n : ℕ) (x : Fin d → ZMod L) : ℝ :=
  if h : d = 0 then 1
  else
    have : NeZero d := ⟨h⟩
    (markovChainLaw (Measure.dirac x) (torusWalk d L)).real
      {w : ℕ → Fin d → ZMod L | ∃ k ≤ n, w k = 0}

/-- Definitional expansion of `discreteTorusHittingZeroProb`. -/
theorem discreteTorusHittingZeroProb_def (d L n : ℕ) (x : Fin d → ZMod L) :
    discreteTorusHittingZeroProb d L n x =
      if h : d = 0 then 1
      else
        have : NeZero d := ⟨h⟩
        (markovChainLaw (Measure.dirac x) (torusWalk d L)).real
          {w : ℕ → Fin d → ZMod L | ∃ k ≤ n, w k = 0} := rfl

/-- At `n = 0`, `discreteTorusHittingZeroProb d L 0 x` is `1` if `x = 0` and `0` otherwise. -/
@[simp, grind =]
theorem discreteTorusHittingZeroProb_zero_step (d L : ℕ) (x : Fin d → ZMod L) :
    discreteTorusHittingZeroProb d L 0 x = if x = 0 then 1 else 0 := by
  rw [discreteTorusHittingZeroProb_def]
  by_cases hd : d = 0
  · subst hd
    have hx0 : x = 0 := funext fun i ↦ Fin.elim0 i
    simp [hx0]
  · have : NeZero d := ⟨hd⟩
    simp only [hd, dite_false]
    have hset : {w : ℕ → Fin d → ZMod L | ∃ k ≤ 0, w k = 0} =
        (fun w : ℕ → Fin d → ZMod L ↦ w 0) ⁻¹' {0} := by
      ext w; simp
    rw [hset, measureReal_def, ← Measure.map_apply (measurable_pi_apply 0)
        (measurableSet_singleton 0), markovChainLaw_map_eval_zero,
      Measure.dirac_apply' _ (measurableSet_singleton 0)]
    by_cases hx : x = 0 <;> simp [hx]

/-- Nonnegativity of `discreteTorusHittingZeroProb`. -/
theorem discreteTorusHittingZeroProb_nonneg (d L n : ℕ) (x : Fin d → ZMod L) :
    0 ≤ discreteTorusHittingZeroProb d L n x := by
  rw [discreteTorusHittingZeroProb_def]
  by_cases hd : d = 0
  · simp [hd]
  · simp [hd, measureReal_nonneg]

/-- Upper bound `discreteTorusHittingZeroProb d L n x ≤ 1`. -/
theorem discreteTorusHittingZeroProb_le_one (d L n : ℕ) (x : Fin d → ZMod L) :
    discreteTorusHittingZeroProb d L n x ≤ 1 := by
  rw [discreteTorusHittingZeroProb_def]
  by_cases hd : d = 0
  · simp [hd]
  · have : NeZero d := ⟨hd⟩
    simp only [hd, dite_false, measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- Continuous-time hitting probability of `0` by time `t` on the discrete torus `Fin d → ZMod L`
with edge conductance `r`, defined via Poisson subordination of `torusWalk d L`. -/
def torusHittingZeroProb (d L : ℕ) (r t : ℝ) (x : Fin d → ZMod L) : ℝ :=
  if t < 0 then 0
  else
    let lam : ℝ := max (2 * (d : ℝ) * r * t) 0
    ∑' n : ℕ, Real.exp (-lam) * (lam ^ n / (n ! : ℝ)) * discreteTorusHittingZeroProb d L n x

/-- Definitional expansion of `torusHittingZeroProb`. -/
theorem torusHittingZeroProb_def (d L : ℕ) (r t : ℝ) (x : Fin d → ZMod L) :
    torusHittingZeroProb d L r t x =
      if t < 0 then 0
      else
        let lam : ℝ := max (2 * (d : ℝ) * r * t) 0
        ∑' n : ℕ, Real.exp (-lam) * (lam ^ n / (n ! : ℝ)) *
          discreteTorusHittingZeroProb d L n x := rfl

/-- For `t < 0`, `torusHittingZeroProb d L r t x = 0`. -/
@[simp, grind =]
theorem torusHittingZeroProb_of_neg (d L : ℕ) (r : ℝ) {t : ℝ} (ht : t < 0)
    (x : Fin d → ZMod L) : torusHittingZeroProb d L r t x = 0 := by
  simp [torusHittingZeroProb_def, ht]

/-- At time `t = 0`, `torusHittingZeroProb d L r 0 x` is `1` if `x = 0` and `0` otherwise. -/
@[simp, grind =]
theorem torusHittingZeroProb_zero_time (d L : ℕ) (r : ℝ) (x : Fin d → ZMod L) :
    torusHittingZeroProb d L r 0 x = if x = 0 then 1 else 0 := by
  rw [torusHittingZeroProb_def]
  simp only [lt_self_iff_false, ↓reduceIte, mul_zero, max_self, neg_zero, Real.exp_zero, one_mul]
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [hn]

private lemma summable_poisson_discreteTorusHitting (d L : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    (x : Fin d → ZMod L) :
    Summable fun n : ℕ ↦
      Real.exp (-lam) * (lam ^ n / (n ! : ℝ)) * discreteTorusHittingZeroProb d L n x :=
  (hasSum_poissonWeight_torus lam).summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (by positivity) (discreteTorusHittingZeroProb_nonneg d L n x))
    (fun n ↦ mul_le_of_le_one_right (by positivity)
      (discreteTorusHittingZeroProb_le_one d L n x))

/-- Nonnegativity of `torusHittingZeroProb`. -/
theorem torusHittingZeroProb_nonneg (d L : ℕ) (r t : ℝ) (x : Fin d → ZMod L) :
    0 ≤ torusHittingZeroProb d L r t x := by
  rw [torusHittingZeroProb_def]
  split_ifs with ht
  · exact le_rfl
  · refine tsum_nonneg fun n ↦ mul_nonneg ?_ (discreteTorusHittingZeroProb_nonneg d L n x)
    have hlam : 0 ≤ max (2 * (d : ℝ) * r * t) 0 := le_max_right _ _
    positivity

/-- Upper bound `torusHittingZeroProb d L r t x ≤ 1`. -/
theorem torusHittingZeroProb_le_one (d L : ℕ) (r t : ℝ) (x : Fin d → ZMod L) :
    torusHittingZeroProb d L r t x ≤ 1 := by
  rw [torusHittingZeroProb_def]
  split_ifs with ht
  · exact zero_le_one
  · set lam : ℝ := max (2 * (d : ℝ) * r * t) 0
    have hlam : 0 ≤ lam := le_max_right _ _
    rw [← (hasSum_poissonWeight_torus lam).tsum_eq]
    exact (summable_poisson_discreteTorusHitting d L hlam x).tsum_le_tsum
      (fun n ↦ mul_le_of_le_one_right (by positivity)
        (discreteTorusHittingZeroProb_le_one d L n x))
      (hasSum_poissonWeight_torus lam).summable

/-- Conductance time-rescaling identity on the discrete torus: for `0 < r`,
`torusHittingZeroProb d L r t x = torusHittingZeroProb d L 1 (r * t) x`. -/
theorem torusHittingZeroProb_scale (d L : ℕ) {r : ℝ} (hr : 0 < r) (t : ℝ)
    (x : Fin d → ZMod L) :
    torusHittingZeroProb d L r t x = torusHittingZeroProb d L 1 (r * t) x := by
  rw [torusHittingZeroProb_def, torusHittingZeroProb_def]
  by_cases ht : t < 0
  · simp [ht, mul_neg_of_pos_of_neg hr ht]
  · have hrt : ¬ r * t < 0 := not_lt.mpr (mul_nonneg hr.le (not_lt.mp ht))
    simp [ht, hrt, mul_one, mul_assoc]

/-- Discrete lattice-to-torus projection inequality: hitting `0` in `ℤ^d` within `n` steps implies
hitting `0` in `(ZMod L)^d` under `intToTorus`. -/
theorem discreteHittingZeroProb_le_discreteTorusHittingZeroProb (d L n : ℕ)
    (u : Fin d → ℤ) :
    discreteHittingZeroProb d n u ≤
      discreteTorusHittingZeroProb d L n (intToTorus (L := L) u) := by
  rw [discreteHittingZeroProb_def, discreteTorusHittingZeroProb_def]
  by_cases hd : d = 0
  · simp [hd]
  · have : NeZero d := ⟨hd⟩
    have : Countable (ZMod L) :=
      match L with | 0 => (inferInstance : Countable ℤ) | _ + 1 => inferInstance
    simp only [hd, dite_false]
    have hmap :
        (markovChainLaw (Measure.dirac u) (latticeWalk d)).map
            (fun w k ↦ intToTorus (L := L) (w k)) =
          markovChainLaw (Measure.dirac (intToTorus (L := L) u)) (torusWalk d L) := by
      have htrans (s : Fin d → ℤ) :
          (latticeWalk d s).map (intToTorus (L := L)) =
            torusWalk d L (intToTorus (L := L) s) := by
        rw [latticeWalk_apply, torusWalk_def, Measure.additiveWalk_apply,
          Measure.map_map Measurable.of_discrete Measurable.of_discrete,
          Measure.map_map Measurable.of_discrete Measurable.of_discrete]
        congr 1; funext z; ext i; simp [intToTorus_apply]
      rw [← Measure.map_dirac' Measurable.of_discrete u]
      exact Measure.markovChainLaw_map_comp (Measure.dirac u) (latticeWalk d) (torusWalk d L)
        Measurable.of_discrete htrans
    have hmeas_T : MeasurableSet {w : ℕ → Fin d → ZMod L | ∃ k ≤ n, w k = 0} := by
      have heq : {w : ℕ → Fin d → ZMod L | ∃ k ≤ n, w k = 0} =
          ⋃ k ∈ Finset.range (n + 1),
            (fun w : ℕ → Fin d → ZMod L ↦ w k) ⁻¹' {0} := by
        ext w; simp
      rw [heq]
      exact Finset.measurableSet_biUnion _ fun k _ ↦
        (measurableSet_singleton (0 : Fin d → ZMod L)).preimage (measurable_pi_apply k)
    have hmeas_proj : Measurable (fun (w : ℕ → Fin d → ℤ) (k : ℕ) ↦
        intToTorus (L := L) (w k)) :=
      measurable_pi_iff.mpr fun k ↦
        (Measurable.of_discrete (f := intToTorus (d := d) (L := L))).comp
          (measurable_pi_apply k)
    rw [measureReal_def, measureReal_def, ← hmap, Measure.map_apply hmeas_proj hmeas_T]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    rintro w ⟨k, hkn, hwk⟩
    refine ⟨k, hkn, ?_⟩
    ext i; simp [intToTorus_apply, hwk]

/-- Continuous-time lattice-to-torus projection inequality: for every dimension `d`, modulus `L`,
edge conductance `r`, time `t`, and starting site `u : Fin d → ℤ`,
`hittingTimeZeroProb d r t u ≤ torusHittingZeroProb d L r t (intToTorus (L := L) u)`. -/
theorem hittingTimeZeroProb_le_torusHittingZeroProb (d L : ℕ) (r t : ℝ) (u : Fin d → ℤ) :
    hittingTimeZeroProb d r t u ≤ torusHittingZeroProb d L r t (intToTorus (L := L) u) := by
  rw [hittingTimeZeroProb_def, torusHittingZeroProb_def]
  split_ifs with ht
  · exact le_rfl
  · set lam : ℝ := max (2 * (d : ℝ) * r * t) 0
    have hlam : 0 ≤ lam := le_max_right _ _
    refine ((hasSum_poissonWeight_torus lam).summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (by positivity) (discreteHittingZeroProb_nonneg d n u))
      (fun n ↦ mul_le_of_le_one_right (by positivity)
        (discreteHittingZeroProb_le_one d n u))).tsum_le_tsum
      (fun n ↦ mul_le_mul_of_nonneg_left
        (discreteHittingZeroProb_le_discreteTorusHittingZeroProb d L n u) (by positivity))
      (summable_poisson_discreteTorusHitting d L hlam (intToTorus (L := L) u))

/-- Concrete torus-projection witness: `0 < torusHittingZeroProb 1 4 1 1 (intToTorus ![1])`. -/
theorem torusHittingZeroProb_one_pos :
    0 < torusHittingZeroProb 1 4 1 1 (intToTorus (L := 4) (fun _ : Fin 1 ↦ (1 : ℤ))) :=
  hittingTimeZeroProb_one_pos_time_one_pos.trans_le
    (hittingTimeZeroProb_le_torusHittingZeroProb 1 4 1 1 (fun _ : Fin 1 ↦ (1 : ℤ)))

end ProbabilityTheory

end
