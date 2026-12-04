module

public import PaperLib.Probability.LevyProcess.BallTriplet

import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Characteristic Exponents and Forward Lévy–Khintchine Theorem for Lévy Processes

Develops the infinite divisibility of time-$t$ marginals, the canonical characteristic exponent
`ProbabilityTheory.levyCharExponent`, the forward Lévy–Khintchine representation theorem
extracting the unique unit-ball Lévy triplet `BallLevyTriplet.ofLevyProcess` of any Lévy process in
probability (`IsLevyProcessInProb`) on $\mathbb{R}^d$, and the almost-sure deterministic-drift
characterization of processes with purely imaginary characteristic exponent (Sato, *Lévy Processes
and Infinitely Divisible Distributions*, Cambridge Univ. Press, 1999, Theorem 8.1).

## Main declarations

* `ProbabilityTheory.IsLevyProcessInProb.isInfinitelyDivisible_eval`,
  `ProbabilityTheory.levyCharExponent`, `ProbabilityTheory.continuous_levyCharExponent`,
  `ProbabilityTheory.IsLevyProcessInProb.charFun_eq_exp_neg_mul`,
  `ProbabilityTheory.IsLevyProcessInProb.hasCharExponent`,
  `ProbabilityTheory.IsLevyProcessInProb.levyCharExponent_eq_of_charFun`.
* `ProbabilityTheory.BallLevyTriplet.ofLevyProcess`,
  `ProbabilityTheory.BallLevyTriplet.charExponent_ofLevyProcess`,
  `ProbabilityTheory.existsUnique_ballLevyTriplet_of_isLevyProcessInProb`,
  `ProbabilityTheory.IsLevyProcessInProb.charFun_eq_exp_neg_mul_ofLevyProcess`,
  `ProbabilityTheory.existsUnique_ballLevyTriplet_charFun_of_isLevyProcessInProb`.
* `ProbabilityTheory.IsLevyProcessInProb.re_levyCharExponent_nonneg`,
  `ProbabilityTheory.IsLevyProcessInProb.levyCharExponent_neg`,
  `ProbabilityTheory.IsLevyProcessInProb.re_levyCharExponent_eq_zero_iff`,
  `ProbabilityTheory.isLevyProcessInProb_drift_witness`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology ComplexConjugate

namespace ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Infinite divisibility and characteristic exponents of Lévy processes -/

section LevyProcessExponent

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

private lemma charFun_map_eq_integral_inner {P : Measure Ω} {Y : Ω → Euc d}
    (hY : Measurable Y) (z : Euc d) :
    charFun (Measure.map Y P) z = ∫ ω, Complex.exp (Complex.I * (⟪z, Y ω⟫ : ℂ)) ∂P := by
  rw [charFun_apply, integral_map hY.aemeasurable (by fun_prop)]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [real_inner_comm, mul_comm])

/-- Every time-$t$ marginal (`0 ≤ t`) of a Lévy process in probability on $\mathbb{R}^d$ is
infinitely divisible. -/
theorem IsLevyProcessInProb.isInfinitelyDivisible_eval
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsLevyProcessInProb P X) {t : ℝ} (ht : 0 ≤ t) :
    IsInfinitelyDivisible (Measure.map (X t) P) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  refine ⟨(Measure.isProbabilityMeasure_map_iff (hX.measurable_eval ht).aemeasurable).mpr hP,
    fun n hn ↦ ?_⟩
  have htn : 0 ≤ t / (n : ℝ) := div_nonneg ht (Nat.cast_nonneg n)
  let ν : Measure (Euc d) := Measure.map (X (t / (n : ℝ))) P
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hX.measurable_eval htn).aemeasurable).mpr hP
  refine ⟨ν, hν_prob, Measure.ext_of_charFun (funext fun u ↦ ?_)⟩
  rw [Measure.charFun_convolutionPower]
  let s : ℕ → ℝ≥0 := fun k ↦ ⟨(k : ℝ) * (t / (n : ℝ)), by positivity⟩
  have hs_mono : Monotone s := fun a b hab ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) htn
  let δ : Fin n → Ω → Euc d := fun k ω ↦ X (s k.succ) ω - X (s k.castSucc) ω
  have hδ_ind : iIndepFun δ P :=
    hX.hasIndepIncrements n (fun i : Fin (n + 1) ↦ s i) (fun i j hij ↦ hs_mono hij)
  have hδ_meas : ∀ k : Fin n, AEMeasurable (δ k) P := fun k ↦
    ((hX.measurable_eval (s k.succ).2).sub (hX.measurable_eval (s k.castSucc).2)).aemeasurable
  have hsum_ae : (fun ω ↦ ∑ k : Fin n, δ k ω) =ᵐ[P] X t := by
    filter_upwards [hX.ae_zero] with ω hω
    have h1 : (∑ k : Fin n, δ k ω) =
        ∑ k ∈ Finset.range n, (X (s (k + 1)) ω - X (s k) ω) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ X (s (k + 1)) ω - X (s k) ω) n]; rfl
    rw [h1, Finset.sum_range_sub (fun k : ℕ ↦ X (s k) ω) n]
    have hs0 : (s 0 : ℝ) = 0 := by change ((0 : ℕ) : ℝ) * (t / (n : ℝ)) = 0; simp
    have hsn : (s n : ℝ) = t := by
      change ((n : ℕ) : ℝ) * (t / (n : ℝ)) = t
      exact mul_div_cancel₀ t (Nat.cast_ne_zero.mpr hn.ne')
    rw [hs0, hsn, hω, sub_zero]
  have hchar_sum := congrFun (hδ_ind.charFun_map_fun_sum_eq_prod hδ_meas) u
  rw [Measure.map_congr hsum_ae, Finset.prod_apply] at hchar_sum
  rw [hchar_sum]
  have hlaw_k : ∀ k : Fin n, Measure.map (δ k) P = ν := fun k ↦ by
    have hsub := hX.map_sub_eq (s k.1).2
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k.1)) htn)
    rw [Nat.succ_eq_add_one] at hsub
    change Measure.map (fun ω ↦ X (↑(k.1 + 1) * (t / ↑n)) ω - X (↑(s k.1)) ω) P = ν
    exact hsub.trans (congrArg (fun r : ℝ ↦ Measure.map (X r) P) (by
      change ((k.1 + 1 : ℕ) : ℝ) * (t / (n : ℝ)) - ((k.1 : ℕ) : ℝ) * (t / (n : ℝ)) = t / (n : ℝ)
      simp; ring))
  simp_rw [hlaw_k, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Canonical characteristic exponent $\psi : \mathbb{R}^d \to \mathbb{C}$ of a process $X$ under
$P$, defined as `-hX1.logCharFun` when `Measure.map (X 1) P` is infinitely divisible and `0`
otherwise. -/
def levyCharExponent (P : Measure Ω) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) → ℂ :=
  let _ := Classical.propDecidable (IsInfinitelyDivisible (Measure.map (X 1) P))
  if hX1 : IsInfinitelyDivisible (Measure.map (X 1) P) then -hX1.logCharFun else 0

/-- Defining equation for `ProbabilityTheory.levyCharExponent`. -/
theorem levyCharExponent_def (P : Measure Ω) (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) :
    levyCharExponent P X =
      let _ := Classical.propDecidable (IsInfinitelyDivisible (Measure.map (X 1) P))
      if hX1 : IsInfinitelyDivisible (Measure.map (X 1) P) then -hX1.logCharFun else 0 :=
  by rfl

/-- Evaluation of `levyCharExponent P X` when `Measure.map (X 1) P` is infinitely divisible. -/
theorem levyCharExponent_of_isInfinitelyDivisible {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX1 : IsInfinitelyDivisible (Measure.map (X 1) P)) :
    levyCharExponent P X = -hX1.logCharFun := by
  classical
  rw [levyCharExponent_def, dite_eq_left hX1]

/-- Evaluation of `levyCharExponent P X` when `Measure.map (X 1) P` is not infinitely divisible. -/
theorem levyCharExponent_of_not_isInfinitelyDivisible {P : Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX1 : ¬ IsInfinitelyDivisible (Measure.map (X 1) P)) :
    levyCharExponent P X = 0 := by
  classical
  rw [levyCharExponent_def, dite_eq_right hX1]

/-- Continuity of `levyCharExponent P X`. -/
@[fun_prop] theorem continuous_levyCharExponent (P : Measure Ω)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) :
    Continuous (levyCharExponent P X) := by
  by_cases hX1 : IsInfinitelyDivisible (Measure.map (X 1) P)
  · rw [levyCharExponent_of_isInfinitelyDivisible hX1]; exact hX1.continuous_logCharFun.neg
  · rw [levyCharExponent_of_not_isInfinitelyDivisible hX1]; exact continuous_const

@[simp, grind =] theorem levyCharExponent_zero (P : Measure Ω)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin d)) : levyCharExponent P X 0 = 0 := by
  by_cases hX1 : IsInfinitelyDivisible (Measure.map (X 1) P)
  · rw [levyCharExponent_of_isInfinitelyDivisible hX1]; simp
  · rw [levyCharExponent_of_not_isInfinitelyDivisible hX1]; rfl

private lemma norm_cexp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ 2 * |θ| := by
  by_cases hθ : |θ| ≤ 1
  · simpa [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs] using
      Complex.norm_exp_sub_one_le (x := Complex.I * (θ : ℂ))
        (by simpa [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs] using hθ)
  · calc ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖
        ≤ ‖Complex.exp (Complex.I * (θ : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
      _ ≤ 2 * |θ| := by linarith [not_le.mp hθ]

private lemma continuousOn_charFun_eval {P : Measure Ω} {X : ℝ → Ω → Euc d}
    (hX : IsLevyProcessInProb P X) (z : Euc d) :
    ContinuousOn (fun t : ℝ ↦ charFun (Measure.map (X t) P) z) (Ici 0) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let δ : ℝ := ε / (8 * (‖z‖ + 1))
  have hδ : 0 < δ := by positivity
  have hstoch := (ENNReal.tendsto_toReal (by finiteness : (0 : ℝ≥0∞) ≠ ⊤)).comp
    (hX.tendsto_measure_norm_sub_gt ht hδ)
  rw [ENNReal.toReal_zero] at hstoch
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp ((Metric.tendsto_nhds.mp hstoch) (ε / 4) (by positivity)))
  refine ⟨η, hη, fun s hs_mem hs_dist ↦ ?_⟩
  have hs_meas : (P {ω | δ < ‖X s ω - X t ω‖}).toReal < ε / 4 := by
    have h1 := hball hs_dist hs_mem
    rw [Real.dist_eq, sub_zero, Function.comp_apply, abs_of_nonneg ENNReal.toReal_nonneg] at h1
    exact h1
  rw [Complex.dist_eq, charFun_map_eq_integral_inner (hX.measurable_eval hs_mem) z,
    charFun_map_eq_integral_inner (hX.measurable_eval ht) z]
  have hint_fn : ∀ {r : ℝ}, 0 ≤ r →
      Integrable (fun ω ↦ Complex.exp (Complex.I * (⟪z, X r ω⟫ : ℂ))) P := fun {r} hr ↦
    Integrable.of_bound ((by fun_prop : Continuous fun x : Euc d ↦
      Complex.exp (Complex.I * (⟪z, x⟫ : ℂ))).aestronglyMeasurable.comp_measurable
      (hX.measurable_eval hr)) 1 (ae_of_all _ fun ω ↦ by
        rw [mul_comm]; exact (Complex.norm_exp_ofReal_mul_I _).le)
  rw [← integral_sub (hint_fn hs_mem) (hint_fn ht)]
  let A : Set Ω := {ω | δ < ‖X s ω - X t ω‖}
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const ((hX.measurable_eval hs_mem).sub (hX.measurable_eval ht)).norm
  have hbound : ∀ ω, ‖Complex.exp (Complex.I * (⟪z, X s ω⟫ : ℂ)) -
      Complex.exp (Complex.I * (⟪z, X t ω⟫ : ℂ))‖ ≤
      2 * ‖z‖ * δ + A.indicator (fun _ ↦ (2 : ℝ)) ω := fun ω ↦ by
    have hfac : ‖Complex.exp (Complex.I * (⟪z, X s ω⟫ : ℂ)) -
        Complex.exp (Complex.I * (⟪z, X t ω⟫ : ℂ))‖ =
        ‖Complex.exp (Complex.I * (⟪z, X s ω - X t ω⟫ : ℂ)) - 1‖ := by
      have heq : Complex.exp (Complex.I * (⟪z, X s ω⟫ : ℂ)) -
          Complex.exp (Complex.I * (⟪z, X t ω⟫ : ℂ)) =
          Complex.exp (Complex.I * (⟪z, X t ω⟫ : ℂ)) *
            (Complex.exp (Complex.I * (⟪z, X s ω - X t ω⟫ : ℂ)) - 1) := by
        rw [inner_sub_right, Complex.ofReal_sub, mul_sub, mul_sub, Complex.exp_sub,
          mul_div_cancel₀ _ (Complex.exp_ne_zero _), mul_one]
      rw [heq, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hfac]
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      have h2 : ‖Complex.exp (Complex.I * (⟪z, X s ω - X t ω⟫ : ℂ)) - 1‖ ≤ 2 :=
        (norm_sub_le _ _).trans
          (by rw [mul_comm, Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)
      linarith [mul_nonneg (mul_nonneg zero_le_two (norm_nonneg z)) hδ.le]
    · rw [Set.indicator_of_notMem hω, add_zero]
      calc ‖Complex.exp (Complex.I * (⟪z, X s ω - X t ω⟫ : ℂ)) - 1‖
          ≤ 2 * |⟪z, X s ω - X t ω⟫| := norm_cexp_I_mul_sub_one_le _
        _ ≤ 2 * (‖z‖ * ‖X s ω - X t ω‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
        _ ≤ 2 * ‖z‖ * δ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (not_lt.mp hω) (norm_nonneg z)) zero_le_two
  calc ‖∫ ω, (Complex.exp (Complex.I * (⟪z, X s ω⟫ : ℂ)) -
        Complex.exp (Complex.I * (⟪z, X t ω⟫ : ℂ))) ∂P‖
      ≤ ∫ ω, ‖Complex.exp (Complex.I * (⟪z, X s ω⟫ : ℂ)) -
          Complex.exp (Complex.I * (⟪z, X t ω⟫ : ℂ))‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (2 * ‖z‖ * δ + A.indicator (fun _ ↦ (2 : ℝ)) ω) ∂P :=
          integral_mono ((hint_fn hs_mem).sub (hint_fn ht)).norm
            ((integrable_const _).add ((integrable_const (2 : ℝ)).indicator hA)) hbound
    _ = 2 * ‖z‖ * δ + 2 * (P A).toReal := by
          rw [integral_add (integrable_const _) ((integrable_const (2 : ℝ)).indicator hA),
            integral_const, probReal_univ, smul_eq_mul, one_mul, integral_indicator hA,
            setIntegral_const, smul_eq_mul, measureReal_def, mul_comm (P A).toReal 2]
    _ < ε := by
          have hzd : 2 * ‖z‖ * δ < ε / 4 := by
            dsimp only [δ]
            rw [show 2 * ‖z‖ * (ε / (8 * (‖z‖ + 1))) = (‖z‖ * ε) / (4 * (‖z‖ + 1)) by
              field_simp; ring, div_lt_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          linarith

private lemma charFun_map_zero_of_isLevyProcessInProb {P : Measure Ω} {X : ℝ → Ω → Euc d}
    (hX : IsLevyProcessInProb P X) (u : Euc d) :
    charFun (Measure.map (X 0) P) u = 1 := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hmap0 : Measure.map (X 0) P = Measure.dirac 0 := by
    rw [Measure.map_congr hX.ae_zero, Measure.map_const, measure_univ, one_smul]
  simp [hmap0]

private lemma charFun_map_add_of_isLevyProcessInProb {P : Measure Ω} {X : ℝ → Ω → Euc d}
    (hX : IsLevyProcessInProb P X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u : Euc d) :
    charFun (Measure.map (X (a + b)) P) u =
      charFun (Measure.map (X a) P) u * charFun (Measure.map (X b) P) u := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hind : IndepFun (X a) (fun ω ↦ X (a + b) ω - X a ω) P :=
    hX.hasIndepIncrements.indepFun_eval_sub (bot_le : (0 : ℝ≥0) ≤ ⟨a, ha⟩)
      (show (⟨a, ha⟩ : ℝ≥0) ≤ ⟨a + b, add_nonneg ha hb⟩ from le_add_of_nonneg_right hb) hX.ae_zero
  have hprod := congrFun (hind.charFun_map_fun_add_eq_mul
    (hX.measurable_eval ha).aemeasurable
    ((hX.measurable_eval (add_nonneg ha hb)).sub (hX.measurable_eval ha)).aemeasurable) u
  have hsum_fn : (fun ω ↦ X a ω + (X (a + b) - X a) ω) = X (a + b) := by ext ω i; simp
  have hsub_map : Measure.map (X (a + b) - X a) P = Measure.map (X b) P := by
    rw [show X (a + b) - X a = fun ω ↦ X (a + b) ω - X a ω from rfl,
      hX.map_sub_eq ha (le_add_of_nonneg_right hb), add_sub_cancel_left]
  rwa [hsum_fn, hsub_map] at hprod

private lemma charFun_map_nat_of_isLevyProcessInProb {P : Measure Ω} {X : ℝ → Ω → Euc d}
    (hX : IsLevyProcessInProb P X) (k : ℕ) (u : Euc d) :
    charFun (Measure.map (X (k : ℝ)) P) u = (charFun (Measure.map (X 1) P) u) ^ k := by
  induction k with
  | zero => simp [charFun_map_zero_of_isLevyProcessInProb hX u]
  | succ k ih =>
    rw [Nat.cast_succ, charFun_map_add_of_isLevyProcessInProb hX (Nat.cast_nonneg k) zero_le_one,
      ih, pow_succ]

private lemma charFun_map_rat_of_isLevyProcessInProb {P : Measure Ω} {X : ℝ → Ω → Euc d}
    (hX : IsLevyProcessInProb P X) (q : ℚ) (hq : 0 ≤ q) (u : Euc d) :
    charFun (Measure.map (X (q : ℝ)) P) u = Complex.exp (-(q : ℂ) * levyCharExponent P X u) := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hX1 := hX.isInfinitelyDivisible_eval zero_le_one
  let τ₀ : LevyTriplet d := LevyTriplet.ofInfinitelyDivisible hX1
  let m : ℕ := q.num.toNat; let n : ℕ := q.den
  have hn : 0 < n := q.pos
  have hm_coe : (m : ℚ) = q.num := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  have hmq_real : (n : ℝ) * (q : ℝ) = (m : ℝ) := by
    exact_mod_cast (by rw [mul_comm, hm_coe, ← Rat.mul_den_eq_num] : ((n : ℚ) * q : ℚ) = m)
  have hpow_q : ∀ (k : ℕ) (v : Euc d),
      charFun (Measure.map (X ((k : ℝ) * (q : ℝ))) P) v =
        (charFun (Measure.map (X (q : ℝ)) P) v) ^ k := fun k v ↦ by
    induction k with
    | zero => simp [charFun_map_zero_of_isLevyProcessInProb hX v]
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul,
        charFun_map_add_of_isLevyProcessInProb hX
          (mul_nonneg (Nat.cast_nonneg k) (Rat.cast_nonneg.mpr hq)) (Rat.cast_nonneg.mpr hq),
        ih, pow_succ]
  have hμ_m := hX.isInfinitelyDivisible_eval (Nat.cast_nonneg m)
  have hμ_q := hX.isInfinitelyDivisible_eval (Rat.cast_nonneg.mpr hq)
  let _ := hμ_q.isProbabilityMeasure
  let q₀ : ℝ≥0 := ⟨(q : ℝ), Rat.cast_nonneg.mpr hq⟩
  have hroot1 : (Measure.map (X (q : ℝ)) P).convolutionPower n = Measure.map (X (m : ℝ)) P :=
    Measure.ext_of_charFun (funext fun v ↦ by
      rw [Measure.charFun_convolutionPower, ← hpow_q n v, hmq_real])
  have hroot2 : (levyKhintchineSemigroup τ₀ q₀).convolutionPower n = Measure.map (X (m : ℝ)) P :=
    Measure.ext_of_charFun (funext fun v ↦ by
      rw [Measure.charFun_convolutionPower, charFun_levyKhintchineSemigroup, ← Complex.exp_nat_mul,
        charFun_map_nat_of_isLevyProcessInProb hX m v, ← hX1.exp_logCharFun v,
        ← levyKhintchineExponent_ofInfinitelyDivisible hX1, ← Complex.exp_nat_mul]
      congr 1
      have hmq_c : ((n : ℕ) : ℂ) * ((q₀ : ℝ) : ℂ) = ((m : ℕ) : ℂ) := by
        change ((n : ℕ) : ℂ) * ((q : ℝ) : ℂ) = ((m : ℕ) : ℂ); exact_mod_cast hmq_real
      rw [← mul_assoc, hmq_c])
  rw [hμ_m.root_unique hn hroot1 hroot2, charFun_levyKhintchineSemigroup,
    levyKhintchineExponent_ofInfinitelyDivisible hX1, levyCharExponent_of_isInfinitelyDivisible hX1]
  have hq0 : ((q₀ : ℝ) : ℂ) = (q : ℂ) := rfl
  rw [hq0, Pi.neg_apply]
  congr 1
  ring

/-- Characteristic function identity $\mathbb{E}[e^{i\langle z, X_t\rangle}] =
e^{-t\,\psi(z)}$ for every Lévy process in probability $X$ and all $t \ge 0$, $z \in \mathbb{R}^d$.
-/
theorem IsLevyProcessInProb.charFun_eq_exp_neg_mul
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsLevyProcessInProb P X) {t : ℝ} (ht : 0 ≤ t)
    (z : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, Complex.exp (Complex.I * (⟪z, X t ω⟫ : ℂ)) ∂P =
      Complex.exp (-(t : ℂ) * levyCharExponent P X z) := by
  rw [← charFun_map_eq_integral_inner (hX.measurable_eval ht) z]
  obtain ⟨q, -, hq_gt, hq_lim⟩ :=
    Rat.denseRange_cast.exists_seq_strictAnti_tendsto Rat.cast_strictMono.monotone t
  have hq_nhds : Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝[Ici 0] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_lim
      (.of_forall fun n ↦ ht.trans (hq_gt n).le)
  have hlim1 : Tendsto (fun n ↦ Complex.exp (-((q n : ℝ) : ℂ) * levyCharExponent P X z)) atTop
      (𝓝 (charFun (Measure.map (X t) P) z)) :=
    (((continuousOn_charFun_eval hX z t ht).tendsto).comp hq_nhds).congr fun n ↦ by
      simpa using charFun_map_rat_of_isLevyProcessInProb hX (q n)
        (Rat.cast_nonneg.mp (ht.trans (hq_gt n).le)) z
  have hlim2 : Tendsto (fun n ↦ Complex.exp (-((q n : ℝ) : ℂ) * levyCharExponent P X z)) atTop
      (𝓝 (Complex.exp (-(t : ℂ) * levyCharExponent P X z))) :=
    ((by fun_prop : Continuous fun s : ℝ ↦
      Complex.exp (-(s : ℂ) * levyCharExponent P X z)).continuousAt.tendsto).comp hq_lim
  exact tendsto_nhds_unique hlim1 hlim2

/-- Every Lévy process in probability has `levyCharExponent P X` as its characteristic exponent. -/
theorem IsLevyProcessInProb.hasCharExponent
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsLevyProcessInProb P X) :
    HasCharExponent P X (levyCharExponent P X) :=
  ⟨hX.isProbabilityMeasure, fun _ ht z ↦ hX.charFun_eq_exp_neg_mul ht z⟩

/-- Uniqueness of the characteristic exponent of a Lévy process in probability: any function
$\psi : \mathbb{R}^d \to \mathbb{C}$ satisfying $\mathbb{E}[e^{i\langle z, X_t\rangle}] =
e^{-t\,\psi(z)}$ for all $t \ge 0$ and $z \in \mathbb{R}^d$ equals `levyCharExponent P X`. -/
theorem IsLevyProcessInProb.levyCharExponent_eq_of_charFun
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsLevyProcessInProb P X) {ψ : EuclideanSpace ℝ (Fin d) → ℂ}
    (hchar : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ z,
      ∫ ω, Complex.exp (Complex.I * (⟪z, X t ω⟫ : ℂ)) ∂P = Complex.exp (-(t : ℂ) * ψ z)) :
    levyCharExponent P X = ψ := by
  ext z
  let w : ℂ := ψ z - levyCharExponent P X z
  have hexp : ∀ t : ℝ, 0 ≤ t → Complex.exp (-(t : ℂ) * w) = 1 := fun t ht ↦ by
    rw [show -(t : ℂ) * w = -(t : ℂ) * ψ z - -(t : ℂ) * levyCharExponent P X z by
      dsimp only [w]; ring, Complex.exp_sub, (hchar ht z).symm.trans
      (hX.charFun_eq_exp_neg_mul ht z), div_self (Complex.exp_ne_zero _)]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (by simpa using hexp 1 zero_le_one)
  by_cases hk0 : k = 0
  · rw [hk0, Int.cast_zero, zero_mul] at hk
    exact (sub_eq_zero.mp (neg_eq_zero.mp hk)).symm
  · exfalso
    have hk_pos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk0)
    let t : ℝ := 1 / (2 * |(k : ℝ)|)
    have ht : 0 ≤ t := by positivity
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (hexp t ht)
    have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hmul_c : ((t : ℂ) * (k : ℂ)) * (2 * Real.pi * Complex.I) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      calc ((t : ℂ) * (k : ℂ)) * (2 * Real.pi * Complex.I)
          = (t : ℂ) * ((k : ℂ) * (2 * Real.pi * Complex.I)) := mul_assoc _ _ _
        _ = (t : ℂ) * (-w) := by rw [← hk]
        _ = -(t : ℂ) * w := by ring
        _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
    have htk_r : t * (k : ℝ) = (m : ℝ) := by exact_mod_cast mul_right_cancel₀ h2pi hmul_c
    have habs : |(m : ℝ)| = 1 / 2 := by
      rw [← htk_r, abs_mul, abs_of_nonneg ht]; dsimp only [t]; field_simp [hk_pos.ne']
    have hnat : ((Int.natAbs m : ℕ) : ℝ) = 1 / 2 := by
      have h1 : ((Int.natAbs m : ℤ) : ℝ) = |(m : ℝ)| := by
        rw [← Int.abs_eq_natAbs, Int.cast_abs]
      simpa using h1.trans habs
    have hnat2 : 2 * Int.natAbs m = 1 := by
      exact_mod_cast (by linarith : 2 * ((Int.natAbs m : ℕ) : ℝ) = 1)
    omega

/-! ### Forward Lévy–Khintchine representation and drift rigidity -/

/-- Canonical unit-ball Lévy triplet `BallLevyTriplet d` extracted from a Lévy process in
probability `hX : IsLevyProcessInProb P X`. -/
def BallLevyTriplet.ofLevyProcess {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsLevyProcessInProb P X) : BallLevyTriplet d :=
  BallLevyTriplet.ofLevyTriplet
    (LevyTriplet.ofInfinitelyDivisible (hX.isInfinitelyDivisible_eval zero_le_one))

/-- Defining equation for `ProbabilityTheory.BallLevyTriplet.ofLevyProcess`. -/
theorem BallLevyTriplet.ofLevyProcess_def {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsLevyProcessInProb P X) :
    BallLevyTriplet.ofLevyProcess hX =
      BallLevyTriplet.ofLevyTriplet
        (LevyTriplet.ofInfinitelyDivisible (hX.isInfinitelyDivisible_eval zero_le_one)) := by rfl

@[simp, grind =] theorem BallLevyTriplet.charExponent_ofLevyProcess
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsLevyProcessInProb P X) :
    (BallLevyTriplet.ofLevyProcess hX).charExponent = levyCharExponent P X := by
  ext z
  have hX1 := hX.isInfinitelyDivisible_eval zero_le_one
  rw [BallLevyTriplet.ofLevyProcess_def, BallLevyTriplet.charExponent_ofLevyTriplet,
    levyKhintchineExponent_ofInfinitelyDivisible hX1,
    levyCharExponent_of_isInfinitelyDivisible hX1]
  rfl

/-- **Lévy–Khintchine Representation Theorem (forward direction)**: every Lévy process in
probability `X` on $\mathbb{R}^d$ admits a unique unit-ball Lévy triplet `τ : BallLevyTriplet d`
whose characteristic exponent equals `levyCharExponent P X`. -/
theorem existsUnique_ballLevyTriplet_of_isLevyProcessInProb
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsLevyProcessInProb P X) :
    ∃! τ : BallLevyTriplet d, levyCharExponent P X = τ.charExponent :=
  ⟨BallLevyTriplet.ofLevyProcess hX, (BallLevyTriplet.charExponent_ofLevyProcess hX).symm,
    fun _ hτ' ↦ BallLevyTriplet.charExponent_injective
      (hτ'.symm.trans (BallLevyTriplet.charExponent_ofLevyProcess hX).symm)⟩

/-- Characteristic function representation of `IsLevyProcessInProb` in terms of
`BallLevyTriplet.ofLevyProcess hX`. -/
theorem IsLevyProcessInProb.charFun_eq_exp_neg_mul_ofLevyProcess
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsLevyProcessInProb P X) {t : ℝ} (ht : 0 ≤ t)
    (z : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, Complex.exp (Complex.I * (⟪z, X t ω⟫ : ℂ)) ∂P =
      Complex.exp (-(t : ℂ) * (BallLevyTriplet.ofLevyProcess hX).charExponent z) := by
  rw [BallLevyTriplet.charExponent_ofLevyProcess]; exact hX.charFun_eq_exp_neg_mul ht z

/-- Joint existence and uniqueness of the unit-ball Lévy triplet representing both
`levyCharExponent P X` and the time-$t$ characteristic functions of `X`. -/
theorem existsUnique_ballLevyTriplet_charFun_of_isLevyProcessInProb
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsLevyProcessInProb P X) :
    ∃! τ : BallLevyTriplet d, levyCharExponent P X = τ.charExponent ∧
      ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ z,
        ∫ ω, Complex.exp (Complex.I * (⟪z, X t ω⟫ : ℂ)) ∂P =
          Complex.exp (-(t : ℂ) * τ.charExponent z) :=
  ⟨BallLevyTriplet.ofLevyProcess hX,
    ⟨(BallLevyTriplet.charExponent_ofLevyProcess hX).symm,
      fun _ ht z ↦ hX.charFun_eq_exp_neg_mul_ofLevyProcess ht z⟩,
    fun _ ⟨hτ', _⟩ ↦ BallLevyTriplet.charExponent_injective
      (hτ'.symm.trans (BallLevyTriplet.charExponent_ofLevyProcess hX).symm)⟩

/-- Nonnegativity of `(levyCharExponent P X z).re` for any `IsLevyProcessInProb P X`. -/
theorem IsLevyProcessInProb.re_levyCharExponent_nonneg
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsLevyProcessInProb P X) (z : EuclideanSpace ℝ (Fin d)) :
    0 ≤ (levyCharExponent P X z).re := by
  rw [← BallLevyTriplet.charExponent_ofLevyProcess hX]
  exact (BallLevyTriplet.ofLevyProcess hX).re_charExponent_nonneg z

/-- Hermitian symmetry `levyCharExponent P X (-z) = star (levyCharExponent P X z)` for any
`IsLevyProcessInProb P X`. -/
theorem IsLevyProcessInProb.levyCharExponent_neg
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsLevyProcessInProb P X) (z : EuclideanSpace ℝ (Fin d)) :
    levyCharExponent P X (-z) = star (levyCharExponent P X z) := by
  rw [← BallLevyTriplet.charExponent_ofLevyProcess hX]
  exact (BallLevyTriplet.ofLevyProcess hX).charExponent_neg z

/-- Zero-real-part rigidity for `IsLevyProcessInProb`: `(levyCharExponent P X z).re = 0` for
all $z$ if and only if $X_t = t \cdot \gamma$ almost surely for all $t \ge 0$ for some
$\gamma \in \mathbb{R}^d$. -/
theorem IsLevyProcessInProb.re_levyCharExponent_eq_zero_iff
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsLevyProcessInProb P X) :
    (∀ z, (levyCharExponent P X z).re = 0) ↔
      ∃ γ : EuclideanSpace ℝ (Fin d), ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ᵐ ω ∂P, X t ω = t • γ := by
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  constructor
  · intro hz
    let τ := BallLevyTriplet.ofLevyProcess hX
    obtain ⟨hcov, hlevy⟩ := (BallLevyTriplet.re_charExponent_eq_zero_iff τ).mp
      fun z ↦ by simpa [τ] using hz z
    refine ⟨τ.drift, fun t ht ↦ ?_⟩
    have hmap : Measure.map (X t) P = Measure.dirac (t • τ.drift) :=
      Measure.ext_of_charFun (funext fun z ↦ by
        have hint_eq : (∫ a : Ω, Complex.exp ((⟪X t a, z⟫ : ℝ) * Complex.I) ∂P) =
            ∫ ω : Ω, Complex.exp (Complex.I * (⟪z, X t ω⟫ : ℂ)) ∂P :=
          integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [real_inner_comm, mul_comm])
        rw [charFun_apply, integral_map (hX.measurable_eval ht).aemeasurable (by fun_prop),
          hint_eq, hX.charFun_eq_exp_neg_mul_ofLevyProcess ht z, τ.charExponent_eq z, hcov, hlevy]
        simp only [Matrix.zero_mulVec, dotProduct_zero, mul_zero, Complex.ofReal_zero, zero_sub,
          integral_zero_measure, add_zero, charFun_dirac, inner_smul_left, Complex.ofReal_mul]
        congr 1; simp only [conj_trivial]; ring)
    rw [ae_iff]
    have hcompl : {ω : Ω | ¬ X t ω = t • τ.drift} = (X t) ⁻¹' ({t • τ.drift}ᶜ) := rfl
    rw [hcompl, ← Measure.map_apply (hX.measurable_eval ht) isClosed_singleton.measurableSet.compl,
      hmap]; simp
  · rintro ⟨γ, hγ⟩
    have hexp : levyCharExponent P X = fun z ↦ -Complex.I * (⟪γ, z⟫ : ℂ) :=
      hX.levyCharExponent_eq_of_charFun fun t ht z ↦ by
        have hcongr : (fun ω ↦ Complex.exp (Complex.I * (⟪z, X t ω⟫ : ℂ))) =ᵐ[P]
            fun _ ↦ Complex.exp (Complex.I * (⟪z, t • γ⟫ : ℂ)) := by
          filter_upwards [hγ ht] with ω hω; rw [hω]
        rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul,
          inner_smul_right, real_inner_comm z γ, Complex.ofReal_mul]
        congr 1; ring
    intro z; rw [hexp]; simp

/-- Positive witness: deterministic nonzero linear drift $X_t = t \cdot e_0$ (`d ≥ 1`) on
`(ℝ, Measure.dirac 0)` is a Lévy process in probability with purely imaginary nonzero
characteristic exponent. -/
theorem isLevyProcessInProb_drift_witness (d : ℕ) [NeZero d] :
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ)
    let P : Measure ℝ := Measure.dirac 0
    let X : ℝ → ℝ → EuclideanSpace ℝ (Fin d) := fun t _ ↦ t • e₀
    IsLevyProcessInProb P X ∧ (∀ z, (levyCharExponent P X z).re = 0) ∧
      levyCharExponent P X ≠ 0 := by
  let e₀ : Euc d := EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ)
  let P : Measure ℝ := Measure.dirac 0
  let X : ℝ → ℝ → Euc d := fun t _ ↦ t • e₀
  have hX : IsLevyProcessInProb P X := (isLevyProcess_mul_const e₀).isLevyProcessInProb
  refine ⟨hX,
    hX.re_levyCharExponent_eq_zero_iff.mpr ⟨e₀, fun t _ ↦ ae_of_all _ fun _ ↦ rfl⟩, fun h0 ↦ ?_⟩
  have h1 := hX.charFun_eq_exp_neg_mul zero_le_one e₀
  rw [h0] at h1
  simp only [Pi.zero_apply, mul_zero, Complex.exp_zero, P, X] at h1
  rw [integral_dirac, show ⟪e₀, (1 : ℝ) • e₀⟫ = 1 by simp [e₀], Complex.ofReal_one, mul_one] at h1
  have h1' : Complex.exp (((1 : ℝ) : ℂ) * Complex.I) = 1 := by simpa using h1
  rw [Complex.exp_ofReal_mul_I] at h1'
  have him := congrArg Complex.im h1'
  rw [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.I_re,
    Complex.I_im, Complex.one_im] at him
  linarith [Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])]

end LevyProcessExponent

end ProbabilityTheory

end
end
