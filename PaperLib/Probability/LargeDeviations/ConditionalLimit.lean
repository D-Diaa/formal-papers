module

public import PaperLib.Probability.LargeDeviations.GibbsConditioning
public import PaperLib.Probability.LargeDeviations.Sanov
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# The Conditional Limit Theorem on Finite Alphabet Spaces

Formalization of the finite-alphabet Conditional Limit Theorem (Csiszár 1984; Cover and Thomas,
*Elements of Information Theory*, Chapter 11) linking Sanov-type large deviations on the
probability simplex over a finite alphabet `X` to convergence of the conditioned empirical measure
and single-coordinate marginal law.

## Main declarations

- **Coordinate exchangeability on permutation-invariant events**:
  - `ProbabilityTheory.pi_coord_eq_inter_eq_of_permInvariant`
  - `ProbabilityTheory.pi_coord_zero_inter_eq_sum_empiricalMeasureOfFintype`
  - `ProbabilityTheory.cond_pi_coord_zero_eq_empiricalMeasureOfFintype`
  - `ProbabilityTheory.cond_pi_coord_zero_eq_integral_empiricalMeasureOfFintype`
- **Empirical measure & first-coordinate convergence**:
  - `ProbabilityTheory.conditionalLimitTheorem_empiricalMeasure_of_typeApprox`
  - `ProbabilityTheory.tendsto_cond_firstCoord_of_tendsto_empiricalMeasure`
  - `ProbabilityTheory.conditionalLimitTheorem_firstCoord_of_typeApprox`
  - `ProbabilityTheory.conditionalLimitTheorem_firstCoord_of_convex_typeApprox`
  - `ProbabilityTheory.conditionalLimitTheorem_firstCoord_of_interior_eq`
  - `ProbabilityTheory.conditionalLimitTheorem_firstCoord_of_iIndepFun_typeApprox`
  - `ProbabilityTheory.conditionalLimitTheorem_firstCoord_of_iIndepFun_interior_eq`
-/

public section

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory Set
open TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory

section Exchangeability

variable {X : Type*} [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Coordinate exchangeability of `Measure.pi`: for any permutation-invariant event
`A ⊆ X^{n+1}`, any coordinate `i : Fin (n + 1)`, and any symbol `a : X`,
the product measure of `{x ∈ A | x 0 = a}` equals that of `{x ∈ A | x i = a}`. -/
theorem pi_coord_eq_inter_eq_of_permInvariant (Q : ProbabilityMeasure X) {n : ℕ}
    {A : Set (Fin (n + 1) → X)}
    (hA : ∀ σ : Equiv.Perm (Fin (n + 1)), ∀ x : Fin (n + 1) → X, x ∘ σ ∈ A ↔ x ∈ A)
    (i : Fin (n + 1)) (a : X) :
    Measure.pi (fun _ : Fin (n + 1) ↦ (Q : Measure X)) ({x | x 0 = a} ∩ A) =
      Measure.pi (fun _ : Fin (n + 1) ↦ (Q : Measure X)) ({x | x i = a} ∩ A) := by
  classical
  cases nonempty_fintype X
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i
  let e : (Fin (n + 1) → X) ≃ (Fin (n + 1) → X) := Equiv.piCongrLeft' (fun _ ↦ X) σ
  have he_apply (x : Fin (n + 1) → X) : e x = x ∘ σ := rfl
  have hS0 : ({x : Fin (n + 1) → X | x 0 = a} ∩ A) =
      ↑(Finset.univ.filter fun x : Fin (n + 1) → X ↦ x 0 = a ∧ x ∈ A) := by ext; simp
  have hSi : ({x : Fin (n + 1) → X | x i = a} ∩ A) =
      ↑(Finset.univ.filter fun x : Fin (n + 1) → X ↦ x i = a ∧ x ∈ A) := by ext; simp
  rw [hS0, hSi, ← sum_measure_singleton, ← sum_measure_singleton]
  refine Finset.sum_equiv e (fun x ↦ ?_) (fun x _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, he_apply, Function.comp_apply,
      hA σ x, and_congr_left_iff]
    intro _; rw [show σ i = 0 from Equiv.swap_apply_right 0 i]
  · simp only [Measure.pi_singleton, he_apply, Function.comp_apply]
    exact (Fintype.prod_equiv σ (fun j ↦ (Q : Measure X) {x (σ j)})
      (fun j ↦ (Q : Measure X) {x j}) fun _ ↦ rfl).symm

/-- By coordinate exchangeability, for any permutation-invariant event `A ⊆ X^{n+1}` and any
`a : X`, the joint product mass of `{x ∈ A | x 0 = a}` equals the sum over `x ∈ A` of
`(Q^{⊗(n+1)}) {x} * (empiricalMeasureOfFintype x) {a}`. -/
theorem pi_coord_zero_inter_eq_sum_empiricalMeasureOfFintype (Q : ProbabilityMeasure X) {n : ℕ}
    [Fintype (Fin (n + 1) → X)] {A : Set (Fin (n + 1) → X)} [DecidablePred (· ∈ A)]
    (hA : ∀ σ : Equiv.Perm (Fin (n + 1)), ∀ x : Fin (n + 1) → X, x ∘ σ ∈ A ↔ x ∈ A)
    (a : X) :
    Measure.pi (fun _ : Fin (n + 1) ↦ (Q : Measure X)) ({x | x 0 = a} ∩ A) =
      ∑ x ∈ Finset.univ.filter (· ∈ A),
        Measure.pi (fun _ : Fin (n + 1) ↦ (Q : Measure X)) {x} *
          (empiricalMeasureOfFintype x : Measure X) {a} := by
  classical
  let μ := Measure.pi fun _ : Fin (n + 1) ↦ (Q : Measure X)
  have hmul : ((n + 1 : ℕ) : ℝ≥0∞) * μ ({x | x 0 = a} ∩ A) =
      ((n + 1 : ℕ) : ℝ≥0∞) * ∑ x ∈ Finset.univ.filter (· ∈ A),
        μ {x} * (empiricalMeasureOfFintype x : Measure X) {a} := by
    calc ((n + 1 : ℕ) : ℝ≥0∞) * μ ({x | x 0 = a} ∩ A)
        = ∑ _i : Fin (n + 1), μ ({x | x 0 = a} ∩ A) := by simp
      _ = ∑ i : Fin (n + 1), μ ({x | x i = a} ∩ A) :=
          Finset.sum_congr rfl fun i _ ↦ pi_coord_eq_inter_eq_of_permInvariant Q hA i a
      _ = ∑ i : Fin (n + 1), ∑ x ∈ Finset.univ.filter (· ∈ A),
            if x i = a then μ {x} else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hSi : ({x : Fin (n + 1) → X | x i = a} ∩ A) =
              ↑((Finset.univ.filter (· ∈ A)).filter fun x ↦ x i = a) := by
            ext x; simp [and_comm]
          rw [hSi, ← sum_measure_singleton, Finset.sum_filter]
      _ = ∑ x ∈ Finset.univ.filter (· ∈ A),
            ∑ i : Fin (n + 1), if x i = a then μ {x} else 0 := Finset.sum_comm
      _ = ((n + 1 : ℕ) : ℝ≥0∞) * ∑ x ∈ Finset.univ.filter (· ∈ A),
            μ {x} * (empiricalMeasureOfFintype x : Measure X) {a} := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [empiricalMeasureOfFintype_apply (measurableSet_singleton a), Fintype.card_fin,
            ← mul_assoc, mul_comm ((n + 1 : ℕ) : ℝ≥0∞) (μ {x}), mul_assoc,
            ← mul_assoc ((n + 1 : ℕ) : ℝ≥0∞),
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
              (ENNReal.natCast_ne_top _),
            one_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hxa : x i = a <;> simp [hxa]
  exact (ENNReal.mul_right_inj (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    (ENNReal.natCast_ne_top _)).mp hmul

/-- Real-valued conditional first-coordinate identity (finite-sum form): for any
permutation-invariant event `A ⊆ X^{n+1}`, the conditional probability of `x 0 = a` given `A`
equals the normalized sum over `x ∈ A` of `(Q^{⊗(n+1)}).real {x} * (empiricalMeasureOfFintype
x).real {a}`. -/
theorem cond_pi_coord_zero_eq_empiricalMeasureOfFintype (Q : ProbabilityMeasure X) {n : ℕ}
    [Fintype (Fin (n + 1) → X)] {A : Set (Fin (n + 1) → X)} [DecidablePred (· ∈ A)]
    (hA : ∀ σ : Equiv.Perm (Fin (n + 1)), ∀ x : Fin (n + 1) → X, x ∘ σ ∈ A ↔ x ∈ A)
    (a : X) :
    ((Measure.pi fun _ : Fin (n + 1) ↦ (Q : Measure X))[|A]).real {x | x 0 = a} =
      (((Measure.pi fun _ : Fin (n + 1) ↦ (Q : Measure X)).real A)⁻¹) *
        ∑ x ∈ Finset.univ.filter (· ∈ A),
          (Measure.pi fun _ : Fin (n + 1) ↦ (Q : Measure X)).real {x} *
            (empiricalMeasureOfFintype x : Measure X).real {a} := by
  rw [measureReal_def, ProbabilityTheory.cond_apply .of_discrete, Set.inter_comm A,
    pi_coord_zero_inter_eq_sum_empiricalMeasureOfFintype Q hA a,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ENNReal.toReal_mul, measureReal_def, measureReal_def]

/-- Conditional expectation identity for the first coordinate under coordinate exchangeability:
for any permutation-invariant event `A ⊆ X^{n+1}`, the conditional probability of `x 0 = a` given
`A` equals the conditional expectation of `(empiricalMeasureOfFintype x).real {a}` given `A`. -/
theorem cond_pi_coord_zero_eq_integral_empiricalMeasureOfFintype (Q : ProbabilityMeasure X)
    {n : ℕ} {A : Set (Fin (n + 1) → X)}
    (hA : ∀ σ : Equiv.Perm (Fin (n + 1)), ∀ x : Fin (n + 1) → X, x ∘ σ ∈ A ↔ x ∈ A)
    (a : X) :
    ((Measure.pi fun _ : Fin (n + 1) ↦ (Q : Measure X))[|A]).real {x | x 0 = a} =
      ∫ x, (empiricalMeasureOfFintype x : Measure X).real {a}
        ∂((Measure.pi fun _ : Fin (n + 1) ↦ (Q : Measure X))[|A]) := by
  classical
  cases nonempty_fintype X
  rw [cond_pi_coord_zero_eq_empiricalMeasureOfFintype Q hA a,
    integral_fintype Integrable.of_finite]
  simp_rw [smul_eq_mul, measureReal_def, ProbabilityTheory.cond_apply .of_discrete,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ A <;> simp [hx]

end Exchangeability

section ConditionalLimit

variable {X : Type*} [Finite X] [TopologicalSpace X] [DiscreteTopology X]
  [MeasurableSpace X] [BorelSpace X]

private lemma tendsto_inv_add_one_mul_log_add_two :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹ * Real.log (n + 2 : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.log (n + 2 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) :=
    (by simpa [Real.rpow_one] using
      Real.tendsto_pow_log_div_mul_add_atTop (a := 1) (b := 0) 1 one_ne_zero :
        Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 (1 + 0)) :=
    (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n ↦ by
      have : (n + 1 : ℝ) ≠ 0 := by positivity
      field_simp; ring
  refine (zero_mul (1 + 0 : ℝ) ▸ h1.mul h2).congr fun n ↦ ?_
  have : (n + 1 : ℝ) ≠ 0 := by positivity
  have : (n + 2 : ℝ) ≠ 0 := by positivity
  field_simp

private lemma log_ennreal_add_two (n : ℕ) :
    ENNReal.log (n + 2 : ℝ≥0∞) = (Real.log ((n : ℝ) + 2) : EReal) := by
  have hbase : ((n + 2 : ℕ) : ℝ≥0∞) = (n + 2 : ℝ≥0∞) := by push_cast; rfl
  rw [ENNReal.log_pos_real (hbase ▸ Nat.cast_ne_zero.mpr (by omega))
    (hbase ▸ ENNReal.natCast_ne_top _), ← hbase, ENNReal.toReal_natCast, Nat.cast_add,
    Nat.cast_ofNat]

private lemma ereal_inv_mul_log_bound (c : ℝ) (n : ℕ) (s : ℝ≥0∞) :
    ((c * (((n + 1 : ℝ))⁻¹ * Real.log (n + 2 : ℝ)) : ℝ) : EReal) + (-((s : EReal))) =
      (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ((c : EReal) * ENNReal.log (n + 2 : ℝ≥0∞) + (-((n + 1 : ℝ) : EReal) * (s : EReal))) := by
  have hspd : (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) = ((((n + 1 : ℝ))⁻¹ : ℝ) : EReal) := by
    push_cast; rfl
  rw [hspd, log_ennreal_add_two, ← EReal.coe_mul]
  rcases eq_top_or_lt_top s with rfl | hlt
  · rw [EReal.coe_ennreal_top,
      EReal.mul_top_of_neg (by rw [← EReal.coe_neg]; exact EReal.coe_lt_coe_iff.mpr (by linarith)),
      EReal.neg_top, EReal.add_bot, EReal.add_bot,
      EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity))]
  · rw [(EReal.coe_ennreal_toReal hlt.ne).symm,
      show ((c * Real.log ((n : ℝ) + 2) : ℝ) : EReal) +
        (-((n + 1 : ℝ) : EReal) * (s.toReal : EReal)) =
        ((c * Real.log ((n : ℝ) + 2) - (n + 1 : ℝ) * s.toReal : ℝ) : EReal) by
        rw [← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_add]; congr 1; ring,
      show ((c * (((n + 1 : ℝ))⁻¹ * Real.log (n + 2 : ℝ)) : ℝ) : EReal) + (-((s.toReal : EReal))) =
        ((c * (((n + 1 : ℝ))⁻¹ * Real.log ((n : ℝ) + 2)) - s.toReal : ℝ) : EReal) by
        rw [← EReal.coe_neg, ← EReal.coe_add, sub_eq_add_neg],
      ← EReal.coe_mul]
    congr 1; have : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp

private lemma liminf_log_map_empiricalMeasure_ge_of_typeApprox [Nonempty X]
    (Q : ProbabilityMeasure X) {E : Set (ProbabilityMeasure X)} {Pstar : ProbabilityMeasure X}
    (happrox : ∃ Pseq : ℕ → ProbabilityMeasure X,
      (∀ᶠ n in atTop, Pseq n ∈ E ∩ empiricalTypes X n) ∧
      Tendsto (fun n ↦ sanovRate Q (Pseq n)) atTop (𝓝 (sanovRate Q Pstar))) :
    -((sanovRate Q Pstar : EReal)) ≤
      liminf (fun n : ℕ ↦ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
        ENNReal.log (((Measure.pi fun _ : Fin (n + 1) ↦ (Q : Measure X)).map
          empiricalMeasureOfFintype) E)) atTop := by
  cases nonempty_fintype X
  rcases happrox with ⟨Pseq, hmem, hrate⟩
  let err : ℕ → ℝ := fun n ↦ (Fintype.card X : ℝ) * (((n + 1 : ℝ))⁻¹ * Real.log (n + 2 : ℝ))
  have hpoly : Tendsto err atTop (𝓝 0) := by
    simpa [err, mul_zero] using tendsto_const_nhds.mul tendsto_inv_add_one_mul_log_add_two
  have hspd_nonneg : ∀ n : ℕ, (0 : EReal) ≤ (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) :=
    fun n ↦ EReal.coe_nonneg.mpr (((n + 1 : ℝ≥0))⁻¹).coe_nonneg
  have hev_le : ∀ᶠ n : ℕ in atTop,
      ((-err n : ℝ) : EReal) + (-((sanovRate Q (Pseq n) : EReal))) ≤
        (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) *
          ENNReal.log (((Measure.pi fun _ : Fin (n + 1) ↦ (Q : Measure X)).map
            empiricalMeasureOfFintype) E) := by
    filter_upwards [hmem] with n ⟨hnE, hnT⟩
    have hmeas_ge : Measure.pi (fun _ : Fin (n + 1) ↦ (Q : Measure X))
        (typeClass n (Pseq n)) ≤
        ((Measure.pi fun _ : Fin (n + 1) ↦ (Q : Measure X)).map
          empiricalMeasureOfFintype) E := by
      refine (measure_mono (s := typeClass n (Pseq n))
        (t := empiricalMeasureOfFintype ⁻¹' E) fun x hx ↦ ?_).trans
        (Measure.le_map_apply measurable_empiricalMeasureOfFintype.aemeasurable E)
      rw [Set.mem_preimage, mem_typeClass_iff.mp hx]; exact hnE
    have hlog_ge := (log_pi_typeClass_bounds Q hnT).1.trans (ENNReal.log_monotone hmeas_ge)
    rw [show (-err n : ℝ) =
        (-(Fintype.card X : ℝ)) * (((n + 1 : ℝ))⁻¹ * Real.log (n + 2 : ℝ)) by
        dsimp only [err]; ring,
      ereal_inv_mul_log_bound (-(Fintype.card X : ℝ)) n (sanovRate Q (Pseq n)),
      EReal.coe_neg]
    exact mul_le_mul_of_nonneg_left hlog_ge (hspd_nonneg n)
  have hlim_neg_err : liminf (fun n ↦ ((-err n : ℝ) : EReal)) atTop = 0 := by
    simpa using (EReal.tendsto_coe.2 hpoly.neg).liminf_eq
  have hlim_neg_rate : liminf (fun n ↦ -((sanovRate Q (Pseq n) : EReal))) atTop =
      -((sanovRate Q Pstar : EReal)) :=
    (((continuous_neg.comp continuous_coe_ennreal_ereal).tendsto _).comp hrate).liminf_eq
  refine (by rw [hlim_neg_rate, hlim_neg_err, zero_add] :
    -((sanovRate Q Pstar : EReal)) =
      liminf (fun n ↦ ((-err n : ℝ) : EReal)) atTop +
        liminf (fun n ↦ -((sanovRate Q (Pseq n) : EReal))) atTop).trans_le ?_
  exact EReal.le_liminf_add.trans (liminf_le_liminf hev_le)

private lemma eventually_map_empiricalMeasure_pos_of_typeApprox [Nonempty X]
    (Q : ProbabilityMeasure X) {E : Set (ProbabilityMeasure X)} {Pstar : ProbabilityMeasure X}
    (hfin : sanovRate Q Pstar ≠ ∞)
    (happrox : ∃ Pseq : ℕ → ProbabilityMeasure X,
      (∀ᶠ n in atTop, Pseq n ∈ E ∩ empiricalTypes X n) ∧
      Tendsto (fun n ↦ sanovRate Q (Pseq n)) atTop (𝓝 (sanovRate Q Pstar))) :
    ∀ᶠ n : ℕ in atTop,
      0 < ((Measure.pi fun _ : Fin (n + 1) ↦ (Q : Measure X)).map
        empiricalMeasureOfFintype) E := by
  have hlb := liminf_log_map_empiricalMeasure_ge_of_typeApprox Q happrox
  have hlt :
      ((-((sanovRate Q Pstar).toReal + 1) : ℝ) : EReal) < -((sanovRate Q Pstar : EReal)) := by
    rw [← EReal.coe_ennreal_toReal hfin, ← EReal.coe_neg]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  filter_upwards [Filter.eventually_lt_of_lt_liminf (hlt.trans_le hlb)] with n hn
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero] at h0
  have hpos : (0 : EReal) < (((((n + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) :=
    EReal.coe_pos.2 (by positivity)
  rw [h0, ENNReal.log_zero, EReal.mul_bot_of_pos hpos] at hn
  exact not_lt_bot hn

/-- **Conditional Limit Theorem for empirical measures (type-approximation form).** If `E` is a
closed set of probability measures on a finite discrete Borel space `X` with unique `I`-projection
`Pstar ∈ E` (`sanovRate Q Pstar ≠ ∞`) approximated in divergence by empirical types in `E`, then for
every open neighborhood `U` of `Pstar`, the conditional law of the empirical measure given
`empiricalMeasureOfFintype x ∈ E` concentrates on `U`. -/
theorem conditionalLimitTheorem_empiricalMeasure_of_typeApprox [Nonempty X]
    (Q : ProbabilityMeasure X) {E U : Set (ProbabilityMeasure X)} {Pstar : ProbabilityMeasure X}
    (hE : IsClosed E) (hU : IsOpen U) (hPstarU : Pstar ∈ U)
    (hmin : sanovRate Q Pstar = ⨅ ν ∈ E, sanovRate Q ν)
    (huniq : ∀ ν ∈ E, sanovRate Q ν = sanovRate Q Pstar → ν = Pstar)
    (hfin : sanovRate Q Pstar ≠ ∞)
    (happrox : ∃ Pseq : ℕ → ProbabilityMeasure X,
      (∀ᶠ n in atTop, Pseq n ∈ E ∩ empiricalTypes X n) ∧
      Tendsto (fun n ↦ sanovRate Q (Pseq n)) atTop (𝓝 (sanovRate Q Pstar))) :
    Tendsto (fun n : ℕ ↦ ((Measure.pi fun _ : Fin (n + 1) ↦ (Q : Measure X)).map
      empiricalMeasureOfFintype)[Uᶜ | E]) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ ((Measure.pi fun _ : Fin (n + 1) ↦ (Q : Measure X)).map
      empiricalMeasureOfFintype)[U | E]) atTop (𝓝 1) := by
  let P : ℕ → Measure (ProbabilityMeasure X) := fun n ↦
    (Measure.pi fun _ : Fin (n + 1) ↦ (Q : Measure X)).map empiricalMeasureOfFintype
  have hP_prob (n : ℕ) : IsProbabilityMeasure (P n) :=
    ⟨by rw [Measure.map_apply measurable_empiricalMeasureOfFintype MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have hLDP := hasLDP_empiricalMeasure_polish Q
  have hI := isGoodRateFunction_sanovRate Q
  have hcl : closure E = E := hE.closure_eq
  have hgap : sanovRate Q Pstar < ⨅ ν ∈ Uᶜ ∩ E, sanovRate Q ν := by
    have hg := lt_iInf_sdiff_of_isGoodRateFunction hI (Γ := E) hU
      (by rwa [hcl, ← hmin]) (fun ν ⟨hνE, hνeq⟩ ↦ by
        rw [hcl] at hνE hνeq
        exact (huniq ν hνE (hνeq.trans hmin.symm)) ▸ hPstarU)
    rwa [hcl, ← hmin, Set.sdiff_eq, Set.inter_comm] at hg
  let β : ℝ≥0∞ := ⨅ ν ∈ Uᶜ ∩ E, sanovRate Q ν
  obtain ⟨c, hc_pos, hc_le⟩ : ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c ≤ β - sanovRate Q Pstar := by
    by_cases htop : β - sanovRate Q Pstar = ∞
    · exact ⟨1, zero_lt_one, htop ▸ le_top⟩
    · exact ⟨(β - sanovRate Q Pstar).toReal,
        ENNReal.toReal_pos (tsub_pos_of_lt hgap).ne' htop,
        by rw [ENNReal.ofReal_toReal htop]⟩
  let ε : ℕ → ℝ≥0 := fun n ↦ ((n + 1 : ℝ≥0))⁻¹
  let u (n : ℕ) : EReal := ((ε n : ℝ) : EReal) * ENNReal.log (P n (Uᶜ ∩ E))
  let v (n : ℕ) : EReal := ((ε n : ℝ) : EReal) * ENNReal.log (P n E)
  have hlb_v : -((sanovRate Q Pstar : EReal)) ≤ liminf v atTop :=
    liminf_log_map_empiricalMeasure_ge_of_typeApprox Q happrox
  have hv_le0 : liminf v atTop ≤ 0 := (liminf_le_liminf (Eventually.of_forall fun n ↦
    mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.2 (ε n).coe_nonneg)
      (ENNReal.log_le_zero_iff.2 prob_le_one))).trans_eq (liminf_const 0)
  have hv_bot : liminf v atTop ≠ ⊥ := ne_bot_of_le_ne_bot
    (by rw [ne_eq, EReal.neg_eq_bot_iff, EReal.coe_ennreal_eq_top_iff]; exact hfin) hlb_v
  have hub_u : limsup u atTop ≤ -((β : EReal)) :=
    hLDP.upper_bound (Uᶜ ∩ E) (hU.isClosed_compl.inter hE)
  have h1 : limsup (fun n ↦ -v n) atTop = -liminf v atTop := by
    have h := congrArg Neg.neg (EReal.liminf_neg (f := atTop) (v := fun n ↦ -v n))
    have hnn : -(fun n ↦ -v n) = v := funext fun n ↦ neg_neg (v n)
    rw [hnn, neg_neg] at h; exact h.symm
  have hadd := EReal.limsup_add_le (f := atTop) (u := u) (v := fun n ↦ -v n)
    (Or.inr (h1 ▸ mt (by simp) hv_bot))
    (Or.inr (h1 ▸ mt (by simp) (ne_top_of_le_ne_top EReal.zero_ne_top hv_le0)))
  have hev_pos := eventually_map_empiricalMeasure_pos_of_typeApprox Q hfin happrox
  have heq_log : (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (P n (Uᶜ ∩ E) / P n E)) =ᶠ[atTop]
      fun n ↦ u n + (-v n) := by
    filter_upwards [hev_pos] with n hpn
    have hε_pos : (0 : EReal) < ((ε n : ℝ) : EReal) := EReal.coe_pos.2 (by positivity)
    rw [div_eq_mul_inv, ENNReal.log_mul_add, ENNReal.log_inv,
      ENNReal.log_pos_real' (ENNReal.toReal_pos hpn.ne' (measure_ne_top (P n) E))]
    rcases ENNReal.trichotomy (P n (Uᶜ ∩ E)) with h0 | htop | ha
    · dsimp only [u]
      rw [h0, ENNReal.log_zero, EReal.bot_add, EReal.mul_bot_of_pos hε_pos, EReal.bot_add]
    · exact absurd htop (measure_ne_top (P n) _)
    · rw [ENNReal.log_pos_real' ha]
      dsimp only [u, v]
      rw [ENNReal.log_pos_real' ha,
        ENNReal.log_pos_real' (ENNReal.toReal_pos hpn.ne' (measure_ne_top (P n) E))]
      norm_cast; ring
  have hsup_le : limsup (fun n ↦ ((ε n : ℝ) : EReal) * ENNReal.log (P n (Uᶜ ∩ E) / P n E)) atTop ≤
      ((-c : ℝ) : EReal) := by
    rw [limsup_congr heq_log]
    refine (h1 ▸ hadd).trans ((EReal.sub_le_sub hub_u hlb_v).trans ?_)
    rw [sub_eq_add_neg, neg_neg]
    have hdiff : -((β : EReal)) + (sanovRate Q Pstar : EReal) ≤
        -((((β - sanovRate Q Pstar : ℝ≥0∞)) : EReal)) := by
      by_cases hβ : β = ∞
      · rw [hβ, ENNReal.top_sub hfin, EReal.coe_ennreal_top, EReal.neg_top, EReal.bot_add]
      · rw [← EReal.coe_ennreal_toReal (ne_top_of_le_ne_top hβ tsub_le_self),
          ENNReal.toReal_sub_of_le hgap.le hβ, ← EReal.coe_ennreal_toReal hfin,
          ← EReal.coe_ennreal_toReal hβ]
        norm_cast; exact le_of_eq (by ring)
    refine hdiff.trans ?_
    rw [EReal.coe_neg, EReal.neg_le_neg_iff, ← max_eq_left hc_pos.le, ← EReal.coe_ennreal_ofReal]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 hc_le
  have hzero : Tendsto (fun n ↦ P n (Uᶜ ∩ E) / P n E) atTop (𝓝 0) := by
    have hev : ∀ᶠ n in atTop, ((ε n : ℝ) : EReal) * ENNReal.log (P n (Uᶜ ∩ E) / P n E) <
        ((-(c / 2) : ℝ) : EReal) :=
      Filter.eventually_lt_of_limsup_lt (hsup_le.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith)))
    rw [ENNReal.tendsto_nhds_zero]; intro δ hδ
    have hδ_r : 0 < (min δ 1).toReal := ENNReal.toReal_pos (lt_min hδ zero_lt_one).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
    let B : ℝ := max 1 (-Real.log (min δ 1).toReal + 1)
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let η : ℝ := (c / 2) / (2 * B); have hη_pos : 0 < η := by positivity
    have hη_bd : -(c / 2) / η < Real.log (min δ 1).toReal := by
      rw [show -(c / 2) / η = -(2 * B) by dsimp only [η]; field_simp [hc_pos.ne']]
      linarith [le_max_right (1 : ℝ) (-Real.log (min δ 1).toReal + 1)]
    have hε_zero : Tendsto (fun n ↦ (ε n : ℝ)) atTop (𝓝 0) := by
      simpa [ε, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    filter_upwards [hev, hε_zero.eventually (Iio_mem_nhds hη_pos)] with n hlog hεn
    refine le_trans ?_ (min_le_left δ 1)
    have hn_r : 0 < (ε n : ℝ) := by positivity
    have hlog_lt : ENNReal.log (P n (Uᶜ ∩ E) / P n E) <
        ((-(c / 2) / (ε n : ℝ) : ℝ) : EReal) := by
      cases hL : ENNReal.log (P n (Uᶜ ∩ E) / P n E) with
      | bot => exact EReal.bot_lt_coe _
      | top =>
        rw [hL, EReal.mul_top_of_pos (EReal.coe_pos.2 hn_r)] at hlog
        exact (not_top_lt hlog).elim
      | coe r =>
        rw [hL, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hlog
        rw [EReal.coe_lt_coe_iff, lt_div_iff₀ hn_r, mul_comm]; exact hlog
    have hdiv : -(c / 2) / (ε n : ℝ) ≤ -(c / 2) / η := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) hn_r hεn.le
    exact (ENNReal.log_lt_log_iff.1 <| by
      rw [ENNReal.log_pos_real' hδ_r]
      exact hlog_lt.trans (EReal.coe_lt_coe_iff.2 (hdiv.trans_lt hη_bd))).le
  have hone : Tendsto (fun n ↦ P n (U ∩ E) / P n E) atTop (𝓝 1) := by
    have heq : (fun n ↦ P n (U ∩ E) / P n E) =ᶠ[atTop] fun n ↦ 1 - P n (Uᶜ ∩ E) / P n E := by
      filter_upwards [hev_pos] with n hn
      have hsplit : P n (U ∩ E) + P n (Uᶜ ∩ E) = P n E := by
        have h := measure_inter_add_sdiff (μ := P n) E hU.measurableSet
        rwa [Set.inter_comm E U, Set.sdiff_eq, Set.inter_comm E Uᶜ] at h
      have hadd1 : P n (U ∩ E) / P n E + P n (Uᶜ ∩ E) / P n E = 1 := by
        rw [← ENNReal.add_div, hsplit, ENNReal.div_self hn.ne' (measure_ne_top _ _)]
      exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top
        ((ENNReal.div_le_div_right (measure_mono Set.inter_subset_right) _).trans_eq
          (ENNReal.div_self hn.ne' (measure_ne_top _ _)))) hadd1
    have hsub1 : Tendsto (fun n ↦ (1 : ℝ≥0∞) - P n (Uᶜ ∩ E) / P n E) atTop (𝓝 ((1 : ℝ≥0∞) - 0)) :=
      ENNReal.Tendsto.sub tendsto_const_nhds hzero (Or.inl ENNReal.one_ne_top)
    rw [tsub_zero] at hsub1; exact hsub1.congr' heq.symm
  simp_rw [ProbabilityTheory.cond_apply' hU.isClosed_compl.measurableSet,
    ProbabilityTheory.cond_apply' hU.measurableSet, Set.inter_comm E Uᶜ, Set.inter_comm E U,
    ← ENNReal.div_eq_inv_mul]
  exact ⟨hzero, hone⟩

private lemma continuous_real_singleton (a : X) :
    Continuous (fun ν : ProbabilityMeasure X ↦ (ν : Measure X).real {a}) := by
  have : CompactSpace X := Finite.compactSpace
  let f : C(X, ℝ) := ⟨({a} : Set X).indicator (1 : X → ℝ), continuous_of_discreteTopology⟩
  refine (ProbabilityMeasure.continuous_integral_continuousMap (X := X) f).congr fun ν ↦ ?_
  dsimp only [f, ContinuousMap.coe_mk]
  exact integral_indicator_one (measurableSet_singleton a)

/-- Deduction of first-coordinate marginal convergence from concentration of the conditioned
empirical measure around `Pstar`. -/
theorem tendsto_cond_firstCoord_of_tendsto_empiricalMeasure (Q : ProbabilityMeasure X)
    {E : Set (ProbabilityMeasure X)} {Pstar : ProbabilityMeasure X}
    (hE : IsClosed E)
    (hpos : ∀ᶠ n : ℕ in atTop,
      0 < ((Measure.pi fun _ : Fin (n + 1) ↦ (Q : Measure X)).map
        empiricalMeasureOfFintype) E)
    (hconc : ∀ U : Set (ProbabilityMeasure X), IsOpen U → Pstar ∈ U →
      Tendsto (fun n : ℕ ↦ ((Measure.pi fun _ : Fin (n + 1) ↦ (Q : Measure X)).map
        empiricalMeasureOfFintype)[Uᶜ | E]) atTop (𝓝 0))
    (a : X) :
    Tendsto (fun n : ℕ ↦
      ((Measure.pi fun _ : Fin (n + 1) ↦ (Q : Measure X))[|empiricalMeasureOfFintype ⁻¹' E]).real
        {x | x 0 = a}) atTop (𝓝 ((Pstar : Measure X).real {a})) ∧
    Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin (n + 1) ↦ (Q : Measure X))[{x | x 0 = a} |
        empiricalMeasureOfFintype ⁻¹' E]) atTop (𝓝 ((Pstar : Measure X) {a})) := by
  classical
  cases nonempty_fintype X
  let μ (n : ℕ) := Measure.pi fun _ : Fin (n + 1) ↦ (Q : Measure X)
  let M (n : ℕ) := (μ n).map empiricalMeasureOfFintype
  let A (n : ℕ) : Set (Fin (n + 1) → X) := empiricalMeasureOfFintype ⁻¹' E
  have hA_perm (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → X) :
      x ∘ σ ∈ A n ↔ x ∈ A n := by simp [A]
  have hreal : Tendsto (fun n : ℕ ↦ ((μ n)[|A n]).real {x | x 0 = a}) atTop
      (𝓝 ((Pstar : Measure X).real {a})) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    let U : Set (ProbabilityMeasure X) :=
      {ν | |(ν : Measure X).real {a} - (Pstar : Measure X).real {a}| < ε / 2}
    have hU : IsOpen U :=
      isOpen_lt ((continuous_real_singleton a).sub continuous_const).abs continuous_const
    have hPstarU : Pstar ∈ U := by simp [U, hε2]
    have hU_conc : Tendsto (fun n ↦ ((M n)[Uᶜ | E]).toReal) atTop (𝓝 0) := by
      rw [← ENNReal.toReal_zero]
      exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hconc U hU hPstarU)
    obtain ⟨N, hN⟩ :=
      (hpos.and (hU_conc.eventually (Metric.ball_mem_nhds 0 hε2))).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hpos_n, hUc_n⟩ := hN n hn
    rw [Real.dist_0_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] at hUc_n
    rw [Real.dist_eq, cond_pi_coord_zero_eq_empiricalMeasureOfFintype Q (hA_perm n) a]
    have hMA : (μ n).real (A n) = (M n).real E := by
      rw [measureReal_def, measureReal_def,
        Measure.map_apply measurable_empiricalMeasureOfFintype hE.measurableSet]
    have hA_pos : 0 < (μ n).real (A n) := by
      rw [hMA, measureReal_def]; exact ENNReal.toReal_pos hpos_n.ne' (measure_ne_top _ _)
    have hsum_A : ∑ x ∈ Finset.univ.filter (· ∈ A n), (μ n).real {x} = (μ n).real (A n) := by
      have h1 : (μ n) (A n) = ∑ x ∈ Finset.univ.filter (· ∈ A n), (μ n) {x} := by
        have hAn_eq : A n = ↑(Finset.univ.filter (· ∈ A n)) := by ext; simp
        conv_lhs => rw [hAn_eq, ← sum_measure_singleton]
      rw [measureReal_def, h1, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl
    have hsum_Uc : ∑ x ∈ Finset.univ.filter (· ∈ A n),
        (if empiricalMeasureOfFintype x ∈ Uᶜ then (μ n).real {x} else 0) =
        (M n).real (Uᶜ ∩ E) := by
      let S := (Finset.univ.filter (· ∈ A n)).filter fun x ↦ empiricalMeasureOfFintype x ∈ Uᶜ
      have hpre : empiricalMeasureOfFintype ⁻¹' (Uᶜ ∩ E) = (S : Set (Fin (n + 1) → X)) := by
        ext x; simp [S, A, and_comm]
      have h1 : (M n) (Uᶜ ∩ E) = ∑ x ∈ S, (μ n) {x} := by
        rw [Measure.map_apply measurable_empiricalMeasureOfFintype
          (hU.isClosed_compl.inter hE).measurableSet, hpre, ← sum_measure_singleton]
      symm; rw [measureReal_def, h1, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _,
        Finset.sum_filter]; rfl
    have hdiff : ((μ n).real (A n))⁻¹ *
        (∑ x ∈ Finset.univ.filter (· ∈ A n),
          (μ n).real {x} * (empiricalMeasureOfFintype x : Measure X).real {a}) -
        (Pstar : Measure X).real {a} =
        ((μ n).real (A n))⁻¹ *
          ∑ x ∈ Finset.univ.filter (· ∈ A n),
            (μ n).real {x} *
              ((empiricalMeasureOfFintype x : Measure X).real {a} -
                (Pstar : Measure X).real {a}) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_A, mul_sub]
      rw [← mul_assoc, inv_mul_cancel₀ hA_pos.ne', one_mul]
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hA_pos)]
    have hbd_sum : |∑ x ∈ Finset.univ.filter (· ∈ A n),
        (μ n).real {x} *
          ((empiricalMeasureOfFintype x : Measure X).real {a} -
            (Pstar : Measure X).real {a})| ≤
        (ε / 2) * (μ n).real (A n) + (M n).real (Uᶜ ∩ E) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← hsum_A, Finset.mul_sum, ← hsum_Uc, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [abs_mul, abs_of_nonneg measureReal_nonneg]
      by_cases hxU : empiricalMeasureOfFintype x ∈ U
      · have hlt : |(empiricalMeasureOfFintype x : Measure X).real {a} -
            (Pstar : Measure X).real {a}| < ε / 2 := hxU
        have hnotUc : empiricalMeasureOfFintype x ∉ Uᶜ := not_not_intro hxU
        simp only [hnotUc, ↓reduceIte, add_zero]
        nlinarith [(measureReal_nonneg : 0 ≤ (μ n).real {x})]
      · have hxUc : empiricalMeasureOfFintype x ∈ Uᶜ := hxU
        simp only [hxUc, ↓reduceIte]
        have h1 : |(empiricalMeasureOfFintype x : Measure X).real {a} -
            (Pstar : Measure X).real {a}| ≤ 1 := by
          have h01 (ν : ProbabilityMeasure X) :
              0 ≤ (ν : Measure X).real {a} ∧ (ν : Measure X).real {a} ≤ 1 :=
            ⟨measureReal_nonneg, by
              rw [ProbabilityMeasure.measureReal_eq_coe_coeFn]
              exact_mod_cast ν.apply_le_one {a}⟩
          exact abs_le.mpr ⟨by linarith [(h01 (empiricalMeasureOfFintype x)).1, (h01 Pstar).2],
            by linarith [(h01 (empiricalMeasureOfFintype x)).2, (h01 Pstar).1]⟩
        nlinarith [(measureReal_nonneg : 0 ≤ (μ n).real {x})]
    have hcond_Uc : ((μ n).real (A n))⁻¹ * (M n).real (Uᶜ ∩ E) = ((M n)[Uᶜ | E]).toReal := by
      rw [hMA, ProbabilityTheory.cond_apply' hU.isClosed_compl.measurableSet, Set.inter_comm E Uᶜ,
        ENNReal.toReal_mul, ENNReal.toReal_inv, measureReal_def, measureReal_def]
    calc ((μ n).real (A n))⁻¹ * |∑ x ∈ Finset.univ.filter (· ∈ A n),
          (μ n).real {x} *
            ((empiricalMeasureOfFintype x : Measure X).real {a} -
              (Pstar : Measure X).real {a})|
        ≤ ((μ n).real (A n))⁻¹ * ((ε / 2) * (μ n).real (A n) + (M n).real (Uᶜ ∩ E)) :=
          mul_le_mul_of_nonneg_left hbd_sum (inv_pos.mpr hA_pos).le
      _ = ε / 2 + ((M n)[Uᶜ | E]).toReal := by
          rw [mul_add, ← mul_assoc, mul_comm ((μ n).real (A n))⁻¹, mul_assoc,
            inv_mul_cancel₀ hA_pos.ne', mul_one, hcond_Uc]
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  refine ⟨hreal, ?_⟩
  have hofReal := (ENNReal.continuous_ofReal.tendsto _).comp hreal
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hofReal
  refine hofReal.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- **Conditional Limit Theorem (type-approximation form).** For i.i.d. coordinates
`x ~ Q^{⊗(n+1)}` on a finite discrete Borel space `X` and a closed set `E ⊆ P(X)` with unique
`I`-projection `Pstar ∈ E` (`sanovRate Q Pstar ≠ ∞`) approximated by empirical types in `E`,
the conditional first-coordinate law converges to `Pstar`. -/
theorem conditionalLimitTheorem_firstCoord_of_typeApprox [Nonempty X] (Q : ProbabilityMeasure X)
    {E : Set (ProbabilityMeasure X)} {Pstar : ProbabilityMeasure X}
    (hE : IsClosed E)
    (hmin : sanovRate Q Pstar = ⨅ ν ∈ E, sanovRate Q ν)
    (huniq : ∀ ν ∈ E, sanovRate Q ν = sanovRate Q Pstar → ν = Pstar)
    (hfin : sanovRate Q Pstar ≠ ∞)
    (happrox : ∃ Pseq : ℕ → ProbabilityMeasure X,
      (∀ᶠ n in atTop, Pseq n ∈ E ∩ empiricalTypes X n) ∧
      Tendsto (fun n ↦ sanovRate Q (Pseq n)) atTop (𝓝 (sanovRate Q Pstar)))
    (a : X) :
    Tendsto (fun n : ℕ ↦
      ((Measure.pi fun _ : Fin (n + 1) ↦ (Q : Measure X))[|empiricalMeasureOfFintype ⁻¹' E]).real
        {x | x 0 = a}) atTop (𝓝 ((Pstar : Measure X).real {a})) ∧
    Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin (n + 1) ↦ (Q : Measure X))[{x | x 0 = a} |
        empiricalMeasureOfFintype ⁻¹' E]) atTop (𝓝 ((Pstar : Measure X) {a})) :=
  tendsto_cond_firstCoord_of_tendsto_empiricalMeasure Q hE
    (eventually_map_empiricalMeasure_pos_of_typeApprox Q hfin happrox)
    (fun _ hU hPstarU ↦
      (conditionalLimitTheorem_empiricalMeasure_of_typeApprox Q hE hU hPstarU hmin huniq hfin
        happrox).1)
    a

/-- **Conditional Limit Theorem (closed convex type-approximation form).** When `E ⊆ P(X)` is
closed and convex, any minimizer `Pstar ∈ E` of `sanovRate Q` with `sanovRate Q Pstar ≠ ∞` is
unique, and the conditional first-coordinate law converges to `Pstar`. -/
theorem conditionalLimitTheorem_firstCoord_of_convex_typeApprox [Nonempty X]
    (Q : ProbabilityMeasure X) {E : Set (ProbabilityMeasure X)} {Pstar : ProbabilityMeasure X}
    (hE : IsClosed E) (hconv : Convex ℝ≥0 (ProbabilityMeasure.toMeasure '' E))
    (hPstar : Pstar ∈ E) (hmin : sanovRate Q Pstar = ⨅ ν ∈ E, sanovRate Q ν)
    (hfin : sanovRate Q Pstar ≠ ∞)
    (happrox : ∃ Pseq : ℕ → ProbabilityMeasure X,
      (∀ᶠ n in atTop, Pseq n ∈ E ∩ empiricalTypes X n) ∧
      Tendsto (fun n ↦ sanovRate Q (Pseq n)) atTop (𝓝 (sanovRate Q Pstar)))
    (a : X) :
    Tendsto (fun n : ℕ ↦
      ((Measure.pi fun _ : Fin (n + 1) ↦ (Q : Measure X))[|empiricalMeasureOfFintype ⁻¹' E]).real
        {x | x 0 = a}) atTop (𝓝 ((Pstar : Measure X).real {a})) ∧
    Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin (n + 1) ↦ (Q : Measure X))[{x | x 0 = a} |
        empiricalMeasureOfFintype ⁻¹' E]) atTop (𝓝 ((Pstar : Measure X) {a})) :=
  conditionalLimitTheorem_firstCoord_of_typeApprox Q hE hmin
    (fun _ hνE hνeq ↦ eq_of_sanovRate_eq_iInf_of_convex hconv hνE hPstar
      (hνeq.trans hmin) hmin (hmin ▸ hfin))
    hfin happrox a

/-- **Conditional Limit Theorem (regular interior form).** When `E ⊆ P(X)` is closed and convex
with `⨅ ν ∈ interior E, sanovRate Q ν = sanovRate Q Pstar < ∞`, the conditional first-coordinate
law converges to `Pstar`. -/
theorem conditionalLimitTheorem_firstCoord_of_interior_eq (Q : ProbabilityMeasure X)
    {E : Set (ProbabilityMeasure X)} {Pstar : ProbabilityMeasure X}
    (hE : IsClosed E) (hconv : Convex ℝ≥0 (ProbabilityMeasure.toMeasure '' E))
    (hPstar : Pstar ∈ E) (hmin : sanovRate Q Pstar = ⨅ ν ∈ E, sanovRate Q ν)
    (hreg : (⨅ ν ∈ interior E, sanovRate Q ν) = sanovRate Q Pstar)
    (hfin : sanovRate Q Pstar ≠ ∞) (a : X) :
    Tendsto (fun n : ℕ ↦
      ((Measure.pi fun _ : Fin (n + 1) ↦ (Q : Measure X))[|empiricalMeasureOfFintype ⁻¹' E]).real
        {x | x 0 = a}) atTop (𝓝 ((Pstar : Measure X).real {a})) ∧
    Tendsto (fun n : ℕ ↦
      (Measure.pi fun _ : Fin (n + 1) ↦ (Q : Measure X))[{x | x 0 = a} |
        empiricalMeasureOfFintype ⁻¹' E]) atTop (𝓝 ((Pstar : Measure X) {a})) := by
  have hcl : closure E = E := hE.closure_eq
  have hpos : ∀ᶠ n : ℕ in atTop,
      0 < ((Measure.pi fun _ : Fin (n + 1) ↦ (Q : Measure X)).map
        empiricalMeasureOfFintype) E :=
    eventually_measure_pos_of_hasLDP (hasLDP_empiricalMeasure_polish Q)
      (Eventually.of_forall fun _ ↦ inv_pos.2 (by positivity)) (hreg.symm ▸ hfin)
  refine tendsto_cond_firstCoord_of_tendsto_empiricalMeasure Q hE hpos (fun U hU hPstarU ↦ ?_) a
  exact (gibbsConditioning_unique_polish Q hU hPstarU (hcl.symm ▸ hmin)
    (fun ν hνcl hνeq ↦ eq_of_sanovRate_eq_iInf_of_convex hconv (hcl ▸ hνcl) hPstar
      (hνeq.trans hmin) hmin (hmin ▸ hfin)) hreg hfin).2.1

private lemma cond_iIndepFun_firstCoord_eq_pi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → X} {Q : ProbabilityMeasure X}
    (hind : iIndepFun Y P) (hY : ∀ k, HasLaw (Y k) (Q : Measure X) P)
    {E : Set (ProbabilityMeasure X)} (hE : IsClosed E) (n : ℕ) (a : X) :
    P[{ω | Y 0 ω = a} | {ω | empiricalMeasure (fun k ↦ Y k ω) n ∈ E}] =
      (Measure.pi fun _ : Fin (n + 1) ↦ (Q : Measure X))[{x | x 0 = a} |
        empiricalMeasureOfFintype ⁻¹' E] := by
  have _ : Nonempty X := nonempty_of_isProbabilityMeasure (Q : Measure X)
  let φ : Ω → Fin (n + 1) → X := fun ω i ↦ Y i ω
  have hpi : HasLaw φ (Measure.pi fun _ : Fin (n + 1) ↦ (Q : Measure X)) P :=
    (hind.precomp Fin.val_injective).hasLaw_pi fun i : Fin (n + 1) ↦ hY i
  have hEmp : ∀ ω, empiricalMeasure (fun k ↦ Y k ω) n = empiricalMeasureOfFintype (φ ω) := by
    intro ω
    refine ProbabilityMeasure.toMeasure_injective ?_
    rw [empiricalMeasure_toMeasure, empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
    exact (Fin.sum_univ_eq_sum_range
      (fun i ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (Y i ω)) (n + 1)).symm
  have hpreE : {ω | empiricalMeasure (fun k ↦ Y k ω) n ∈ E} =
      φ ⁻¹' (empiricalMeasureOfFintype ⁻¹' E) := by
    ext ω; simp [hEmp ω]
  have hpreA : {ω | Y 0 ω = a} = φ ⁻¹' {x | x 0 = a} := by ext ω; simp [φ]
  let sE : Set (Fin (n + 1) → X) := empiricalMeasureOfFintype ⁻¹' E
  let sA : Set (Fin (n + 1) → X) := {x : Fin (n + 1) → X | x 0 = a}
  have hmE : MeasurableSet sE := hE.measurableSet.preimage measurable_empiricalMeasureOfFintype
  have hmA : MeasurableSet sA := (measurableSet_singleton a).preimage (measurable_pi_apply 0)
  have hnE : NullMeasurableSet (φ ⁻¹' sE) P := hpi.aemeasurable.nullMeasurable hmE
  rw [hpreE, hpreA, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
    Measure.restrict_apply₀' hnE, ← Set.preimage_inter, Set.inter_comm sA sE,
    ← Measure.map_apply_of_aemeasurable hpi.aemeasurable hmE,
    ← Measure.map_apply_of_aemeasurable hpi.aemeasurable (hmE.inter hmA), hpi.map_eq]
  exact (ProbabilityTheory.cond_apply hmE _ sA).symm

/-- **Conditional Limit Theorem for i.i.d. random variables (type-approximation form).** For
i.i.d. `X`-valued random variables `(Y_k)` with common law `Q` on a probability space `(Ω, P)`,
and a closed convex set `E ⊆ P(X)` with minimizer `Pstar ∈ E` approximated by empirical types,
`P(Y 0 = a | L_n ∈ E) → Pstar {a}`. -/
theorem conditionalLimitTheorem_firstCoord_of_iIndepFun_typeApprox {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → X} {Q : ProbabilityMeasure X} [Nonempty X]
    (hind : iIndepFun Y P) (hY : ∀ k, HasLaw (Y k) (Q : Measure X) P)
    {E : Set (ProbabilityMeasure X)} {Pstar : ProbabilityMeasure X}
    (hE : IsClosed E) (hconv : Convex ℝ≥0 (ProbabilityMeasure.toMeasure '' E))
    (hPstar : Pstar ∈ E) (hmin : sanovRate Q Pstar = ⨅ ν ∈ E, sanovRate Q ν)
    (hfin : sanovRate Q Pstar ≠ ∞)
    (happrox : ∃ Pseq : ℕ → ProbabilityMeasure X,
      (∀ᶠ n in atTop, Pseq n ∈ E ∩ empiricalTypes X n) ∧
      Tendsto (fun n ↦ sanovRate Q (Pseq n)) atTop (𝓝 (sanovRate Q Pstar)))
    (a : X) :
    Tendsto (fun n : ℕ ↦
      (P[{ω | Y 0 ω = a} | {ω | empiricalMeasure (fun k ↦ Y k ω) n ∈ E}]).toReal)
      atTop (𝓝 ((Pstar : Measure X).real {a})) ∧
    Tendsto (fun n : ℕ ↦
      P[{ω | Y 0 ω = a} | {ω | empiricalMeasure (fun k ↦ Y k ω) n ∈ E}])
      atTop (𝓝 ((Pstar : Measure X) {a})) := by
  have hpi := conditionalLimitTheorem_firstCoord_of_convex_typeApprox Q hE hconv hPstar hmin hfin
    happrox a
  have hEq (n : ℕ) : P[{ω | Y 0 ω = a} | {ω | empiricalMeasure (fun k ↦ Y k ω) n ∈ E}] =
      (Measure.pi fun _ : Fin (n + 1) ↦ (Q : Measure X))[{x | x 0 = a} |
        empiricalMeasureOfFintype ⁻¹' E] :=
    cond_iIndepFun_firstCoord_eq_pi hind hY hE n a
  simp_rw [hEq, ← measureReal_def]
  exact hpi

/-- **Conditional Limit Theorem for i.i.d. random variables (regular interior form).** For i.i.d.
`X`-valued random variables `(Y_k)` with common law `Q`, and a closed convex set `E ⊆ P(X)` with
regular minimizer `Pstar ∈ E` (`⨅ ν ∈ interior E, sanovRate Q ν = sanovRate Q Pstar < ∞`),
`P(Y 0 = a | L_n ∈ E) → Pstar {a}`. -/
theorem conditionalLimitTheorem_firstCoord_of_iIndepFun_interior_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ℕ → Ω → X} {Q : ProbabilityMeasure X}
    (hind : iIndepFun Y P) (hY : ∀ k, HasLaw (Y k) (Q : Measure X) P)
    {E : Set (ProbabilityMeasure X)} {Pstar : ProbabilityMeasure X}
    (hE : IsClosed E) (hconv : Convex ℝ≥0 (ProbabilityMeasure.toMeasure '' E))
    (hPstar : Pstar ∈ E) (hmin : sanovRate Q Pstar = ⨅ ν ∈ E, sanovRate Q ν)
    (hreg : (⨅ ν ∈ interior E, sanovRate Q ν) = sanovRate Q Pstar)
    (hfin : sanovRate Q Pstar ≠ ∞) (a : X) :
    Tendsto (fun n : ℕ ↦
      (P[{ω | Y 0 ω = a} | {ω | empiricalMeasure (fun k ↦ Y k ω) n ∈ E}]).toReal)
      atTop (𝓝 ((Pstar : Measure X).real {a})) ∧
    Tendsto (fun n : ℕ ↦
      P[{ω | Y 0 ω = a} | {ω | empiricalMeasure (fun k ↦ Y k ω) n ∈ E}])
      atTop (𝓝 ((Pstar : Measure X) {a})) := by
  have hpi := conditionalLimitTheorem_firstCoord_of_interior_eq Q hE hconv hPstar hmin hreg hfin a
  have hEq (n : ℕ) : P[{ω | Y 0 ω = a} | {ω | empiricalMeasure (fun k ↦ Y k ω) n ∈ E}] =
      (Measure.pi fun _ : Fin (n + 1) ↦ (Q : Measure X))[{x | x 0 = a} |
        empiricalMeasureOfFintype ⁻¹' E] :=
    cond_iIndepFun_firstCoord_eq_pi hind hY hE n a
  simp_rw [hEq, ← measureReal_def]
  exact hpi

end ConditionalLimit

end ProbabilityTheory

end
