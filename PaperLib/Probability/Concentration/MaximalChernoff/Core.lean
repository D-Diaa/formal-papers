module

public import PaperLib.Probability.Concentration.SequentialChernoff

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Process.Adapted

/-!
# Maximal and Varying-Rate Sequential Chernoff Inequalities (Core Theory)

This module develops two reusable families of exponential concentration inequalities on probability
spaces `(Ω, mΩ, P)` extending `PaperLib.Probability.Concentration.SequentialChernoff` and
`PaperLib.Probability.Concentration.MultiplicativeChernoff`:

1. **Varying-parameter sequential Chernoff bounds**: for an adapted `[0, 1]`-valued sequence
   `J : ℕ → Ω → ℝ` wrt a filtration `ℋ : ℕ → MeasurableSpace Ω` and weights `p j ∈ [0, 1]`
   (`j < n`), `ProbabilityTheory.condExp_exp_mul_sum_range_le`,
   `ProbabilityTheory.measureReal_sum_range_ge_le_exp_of_condExp_le_seq` (upper tail), and
   `ProbabilityTheory.measureReal_sum_range_le_le_exp_of_le_condExp_seq` (lower tail).
2. **Maximal sequential and independent Chernoff bounds (Doob's maximal exponential inequality)**:
   via a nonnegative stopped exponential supermartingale on `A k \ A (k + 1)`,
   `ProbabilityTheory.measureReal_max_sum_range_ge_le_exp`,
   `ProbabilityTheory.measureReal_max_sum_range_le_le_exp`, and independent specializations
   `ProbabilityTheory.iIndepFun.measureReal_max_sum_range_ge_le_exp` and
   `ProbabilityTheory.iIndepFun.measureReal_max_sum_range_le_le_exp`.

## Main declarations

- `ProbabilityTheory.condExp_exp_mul_sum_range_le`,
  `ProbabilityTheory.measureReal_sum_range_ge_le_exp_of_condExp_le_seq`,
  `ProbabilityTheory.measureReal_sum_range_le_le_exp_of_le_condExp_seq`
- `ProbabilityTheory.measureReal_max_sum_range_ge_le_exp`,
  `ProbabilityTheory.measureReal_max_sum_range_le_le_exp`,
  `ProbabilityTheory.iIndepFun.measureReal_max_sum_range_ge_le_exp`,
  `ProbabilityTheory.iIndepFun.measureReal_max_sum_range_le_le_exp`
-/

@[expose] public section

open MeasureTheory Real Set
open scoped ProbabilityTheory

namespace ProbabilityTheory

/-! ### Filtration, measurability, and MGF helpers -/

section Helpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma le_of_step_mono {ℋ : ℕ → MeasurableSpace Ω}
    (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1)) {i j : ℕ} (hij : i ≤ j) : ℋ i ≤ ℋ j := by
  induction hij with | refl => exact le_rfl | step _ ih => exact ih.trans (hℋ_mono _)

private lemma subset_of_step {A : ℕ → Set Ω} (hA : ∀ k, A (k + 1) ⊆ A k)
    {i j : ℕ} (hij : i ≤ j) : A j ⊆ A i := by
  induction hij with | refl => exact Subset.rfl | step _ ih => exact (hA _).trans ih

private lemma stronglyMeasurable_sum_range {ℋ : ℕ → MeasurableSpace Ω}
    (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1)) {J : ℕ → Ω → ℝ}
    (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j)) (n : ℕ) :
    StronglyMeasurable[ℋ n] (fun ω ↦ ∑ j ∈ Finset.range n, J j ω) :=
  Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
    (hJ_meas j).mono (le_of_step_mono hℋ_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))

private lemma measurableSet_forall_le {ℋ : ℕ → MeasurableSpace Ω}
    (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1)) {J : ℕ → Ω → ℝ}
    (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    {R : ℕ → ℝ → Prop} (hR : ∀ m, MeasurableSet {s : ℝ | R m s}) (k : ℕ) :
    MeasurableSet[ℋ k] {ω | ∀ m ≤ k, R m (∑ j ∈ Finset.range m, J j ω)} := by
  rw [show {ω | ∀ m ≤ k, R m (∑ j ∈ Finset.range m, J j ω)} =
      ⋂ m ∈ Finset.Iic k, {ω | R m (∑ j ∈ Finset.range m, J j ω)} from by ext ω; simp]
  exact Finset.measurableSet_biInter _ fun m hm ↦ (hR m).preimage
    ((stronglyMeasurable_sum_range hℋ_mono hJ_meas m).mono
      (le_of_step_mono hℋ_mono (Finset.mem_Iic.mp hm))).measurable

private lemma integrable_exp_mul_sum_range [IsFiniteMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {J : ℕ → Ω → ℝ}
    (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (n : ℕ) :
    Integrable (fun ω ↦ Real.exp (t * ∑ j ∈ Finset.range n, J j ω)) P := by
  refine Integrable.of_bound
    (Real.continuous_exp.comp_stronglyMeasurable
      (((stronglyMeasurable_sum_range hℋ_mono hJ_meas n).mono (hℋ_le n)).const_mul
        t)).aestronglyMeasurable
    (Real.exp (|t| * (n : ℝ))) ?_
  filter_upwards [(Filter.eventually_all_finset (Finset.range n)).mpr fun j _ ↦ hJ01 j] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hnn : 0 ≤ ∑ j ∈ Finset.range n, J j ω := Finset.sum_nonneg fun j hj ↦ (hω j hj).1
  have hle : ∑ j ∈ Finset.range n, J j ω ≤ (n : ℝ) := by
    simpa using Finset.sum_le_card_nsmul (Finset.range n) (fun j ↦ J j ω) 1
      fun j hj ↦ (hω j hj).2
  exact Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_right (le_abs_self t) hnn).trans
      (mul_le_mul_of_nonneg_left hle (abs_nonneg t)))

private lemma integrable_exp_mul_step [IsFiniteMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {J : ℕ → Ω → ℝ}
    (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (k : ℕ) :
    Integrable (fun ω ↦ Real.exp (t * J k ω)) P := by
  simpa using integrable_exp_mul_sum_range (fun j ↦ hℋ_mono (k + j)) (fun j ↦ hℋ_le (k + j))
    (fun j ↦ hJ_meas (k + j)) (fun j ↦ hJ01 (k + j)) t 1

private lemma condExp_exp_mul_le_of_condExp_le [IsFiniteMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_le : ∀ j, ℋ j ≤ mΩ) {J : ℕ → Ω → ℝ}
    (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1)
    {u q : ℝ} (hu : 0 ≤ u) (j : ℕ) (hcond : ∀ᵐ ω ∂P, P[J j | ℋ j] ω ≤ q) :
    P[fun ω ↦ Real.exp (u * J j ω) | ℋ j] ≤ᵐ[P] fun _ ↦ 1 + q * (Real.exp u - 1) := by
  have hexp_nn : 0 ≤ Real.exp u - 1 := sub_nonneg.mpr (Real.one_le_exp hu)
  filter_upwards [condExp_exp_mul_le_one_add_condExp_mul_exp_sub_one (hℋ_le j)
    ((hJ_meas j).mono (hℋ_le (j + 1))).aemeasurable (hJ01 j) u, hcond] with ω h1 h2
  exact h1.trans (by gcongr)

private lemma condExp_exp_neg_mul_le_of_le_condExp [IsFiniteMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_le : ∀ j, ℋ j ≤ mΩ) {J : ℕ → Ω → ℝ}
    (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1)
    {u q : ℝ} (hu : 0 ≤ u) (j : ℕ) (hcond : ∀ᵐ ω ∂P, q ≤ P[J j | ℋ j] ω) :
    P[fun ω ↦ Real.exp (-u * J j ω) | ℋ j] ≤ᵐ[P] fun _ ↦ 1 + q * (Real.exp (-u) - 1) := by
  have hexp_np : Real.exp (-u) - 1 ≤ 0 :=
    sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))
  filter_upwards [condExp_exp_mul_le_one_add_condExp_mul_exp_sub_one (hℋ_le j)
    ((hJ_meas j).mono (hℋ_le (j + 1))).aemeasurable (hJ01 j) (-u), hcond] with ω h1 h2
  linarith [mul_le_mul_of_nonpos_right h2 hexp_np]

private lemma one_le_exp_neg_mul_one_sub_add_mul_exp {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (t : ℝ) : 1 ≤ Real.exp (-t * p) * (1 - p + p * Real.exp t) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    (sub_nonneg.mpr hp.2) hp.1 (sub_add_cancel 1 p)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  calc (1 : ℝ) = Real.exp (-t * p) * Real.exp (t * p) := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    _ ≤ Real.exp (-t * p) * (1 - p + p * Real.exp t) :=
        mul_le_mul_of_nonneg_left (by rw [mul_comm t p]; exact hconv) (Real.exp_pos _).le

end Helpers

/-! ### Varying-parameter sequential Chernoff bounds -/

section VaryingSequentialChernoff

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Varying-parameter sequential conditional MGF bound**: for an adapted `[0, 1]`-valued
sequence `J` and deterministic weights `p j ∈ [0, 1]` (`j < n`), if
`P[exp (t * J j) | ℋ j] ≤ 1 + p j * (exp t - 1)` a.e. for all `j < n`, then
`P[exp (t * ∑ j ∈ range n, J j) | ℋ 0] ≤ᵐ[P] exp ((∑ j ∈ range n, p j) * (exp t - 1))`. -/
theorem condExp_exp_mul_sum_range_le [IsFiniteMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {J : ℕ → Ω → ℝ}
    (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1)
    {p : ℕ → ℝ} (n : ℕ) (hp01 : ∀ j < n, p j ∈ Set.Icc (0 : ℝ) 1) (t : ℝ)
    (hstep : ∀ j < n, P[fun ω ↦ Real.exp (t * J j ω) | ℋ j] ≤ᵐ[P]
      fun _ ↦ 1 + p j * (Real.exp t - 1)) :
    P[fun ω ↦ Real.exp (t * ∑ j ∈ Finset.range n, J j ω) | ℋ 0] ≤ᵐ[P]
      fun _ ↦ Real.exp ((∑ j ∈ Finset.range n, p j) * (Real.exp t - 1)) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_mul, Real.exp_zero]
    rw [condExp_const (hℋ_le 0)]
  | succ n ih =>
    have hIH := ih (fun j hj ↦ hp01 j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj))
    let F : Ω → ℝ := fun ω ↦ Real.exp (t * ∑ j ∈ Finset.range n, J j ω)
    let G : Ω → ℝ := fun ω ↦ Real.exp (t * J n ω)
    have hprod_eq : (fun ω ↦ Real.exp (t * ∑ j ∈ Finset.range (n + 1), J j ω)) = F * G := by
      ext ω; simp only [F, G, Pi.mul_apply, Finset.sum_range_succ, mul_add, Real.exp_add]
    have hF_int : Integrable F P := integrable_exp_mul_sum_range hℋ_mono hℋ_le hJ_meas hJ01 t n
    have hprod_int : Integrable (F * G) P :=
      hprod_eq ▸ integrable_exp_mul_sum_range hℋ_mono hℋ_le hJ_meas hJ01 t (n + 1)
    set c : ℝ := 1 + p n * (Real.exp t - 1)
    have hpn := hp01 n (Nat.lt_succ_self n)
    have hc_nn : 0 ≤ c := by
      dsimp only [c]; linarith [sub_nonneg.mpr hpn.2, mul_nonneg hpn.1 (Real.exp_pos t).le]
    have hstep_n : P[F * G | ℋ n] ≤ᵐ[P] c • F := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left
        (Real.continuous_exp.comp_stronglyMeasurable
          ((stronglyMeasurable_sum_range hℋ_mono hJ_meas n).const_mul t))
        hprod_int (integrable_exp_mul_step hℋ_mono hℋ_le hJ_meas hJ01 t n),
        hstep n (Nat.lt_succ_self n)] with ω h1 h2
      rw [h1, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      exact (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans_eq (mul_comm _ _)
    have htower : P[F * G | ℋ 0] =ᵐ[P] P[P[F * G | ℋ n] | ℋ 0] :=
      (condExp_condExp_of_le (le_of_step_mono hℋ_mono (Nat.zero_le n)) (hℋ_le n)).symm
    rw [hprod_eq]
    filter_upwards [htower, condExp_mono (m := ℋ 0) integrable_condExp (hF_int.const_mul c) hstep_n,
      condExp_smul (m := ℋ 0) (μ := P) c F, hIH] with ω h1 h2 h3 h4
    have h3' : P[c • F | ℋ 0] ω = c * P[F | ℋ 0] ω := h3
    calc P[F * G | ℋ 0] ω = P[P[F * G | ℋ n] | ℋ 0] ω := h1
      _ ≤ c * P[F | ℋ 0] ω := by rw [← h3']; exact h2
      _ ≤ c * Real.exp ((∑ j ∈ Finset.range n, p j) * (Real.exp t - 1)) :=
          mul_le_mul_of_nonneg_left h4 hc_nn
      _ ≤ Real.exp (p n * (Real.exp t - 1)) *
            Real.exp ((∑ j ∈ Finset.range n, p j) * (Real.exp t - 1)) :=
          mul_le_mul_of_nonneg_right
            (by linarith [Real.add_one_le_exp (p n * (Real.exp t - 1))]) (Real.exp_pos _).le
      _ = Real.exp ((∑ j ∈ Finset.range (n + 1), p j) * (Real.exp t - 1)) := by
          rw [← Real.exp_add, Finset.sum_range_succ]; congr 1; ring

private lemma measureReal_event_le_of_condExp_exp_le [IsProbabilityMeasure P]
    {m₀ : MeasurableSpace Ω} (hm₀ : m₀ ≤ mΩ) {E : Set Ω} (hE : MeasurableSet[mΩ] E)
    {S : Ω → ℝ} {t B : ℝ} (hS_int : Integrable (fun ω ↦ Real.exp (t * S ω)) P)
    (hMGF : P[fun ω ↦ Real.exp (t * S ω) | m₀] ≤ᵐ[P] fun _ ↦ B)
    {θ : ℝ} (hdom : ∀ ω ∈ E, Real.exp (t * θ) ≤ Real.exp (t * S ω)) :
    P.real E ≤ Real.exp (-(t * θ)) * B := by
  have hpt : E.indicator (1 : Ω → ℝ) ≤ᵐ[P]
      Real.exp (-(t * θ)) • (fun ω ↦ Real.exp (t * S ω)) := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul]; by_cases hω : ω ∈ E
    · simp only [Set.indicator_of_mem hω, Pi.one_apply]
      calc (1 : ℝ) = Real.exp (-(t * θ)) * Real.exp (t * θ) := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        _ ≤ Real.exp (-(t * θ)) * Real.exp (t * S ω) :=
            mul_le_mul_of_nonneg_left (hdom ω hω) (Real.exp_pos _).le
    · simp only [Set.indicator_of_notMem hω]
      exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hce_E : P[E.indicator (1 : Ω → ℝ) | m₀] ≤ᵐ[P] fun _ ↦ Real.exp (-(t * θ)) * B := by
    filter_upwards [condExp_mono (m := m₀) ((integrable_const (1 : ℝ)).indicator hE)
        (hS_int.const_mul _) hpt,
      condExp_smul (m := m₀) (μ := P) (Real.exp (-(t * θ))) (fun ω ↦ Real.exp (t * S ω)),
      hMGF] with ω h1 h2 h3
    have h2' : P[Real.exp (-(t * θ)) • (fun ω' ↦ Real.exp (t * S ω')) | m₀] ω =
        Real.exp (-(t * θ)) * P[fun ω' ↦ Real.exp (t * S ω') | m₀] ω := h2
    calc P[E.indicator (1 : Ω → ℝ) | m₀] ω
        ≤ Real.exp (-(t * θ)) * P[fun ω' ↦ Real.exp (t * S ω') | m₀] ω := by
          rw [← h2']; exact h1
      _ ≤ Real.exp (-(t * θ)) * B := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
  rw [← show ∫ ω, P[E.indicator (1 : Ω → ℝ) | m₀] ω ∂P = P.real E from by
      rw [integral_condExp hm₀, integral_indicator_one hE],
    ← show ∫ _ω, Real.exp (-(t * θ)) * B ∂P = Real.exp (-(t * θ)) * B from by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]]
  exact integral_mono_ae integrable_condExp (integrable_const _) hce_E

/-- **Varying-parameter sequential upper-tail Chernoff bound**: for an adapted `[0, 1]`-valued
sequence `J` with `P[J j | ℋ j] ≤ p j` a.e. (`p j ∈ [0, 1]`) for `j < n`, if `0 < μ`,
`∑ j ∈ range n, p j ≤ μ`, and `0 ≤ τ`, then
`P.real {ω | μ + τ ≤ ∑ j ∈ range n, J j ω} ≤ exp (-(τ ^ 2 / (2 * (μ + τ / 3))))`. -/
theorem measureReal_sum_range_ge_le_exp_of_condExp_le_seq [IsProbabilityMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {J : ℕ → Ω → ℝ}
    (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1)
    {p : ℕ → ℝ} (n : ℕ) (hp01 : ∀ j < n, p j ∈ Set.Icc (0 : ℝ) 1)
    (hcond : ∀ j < n, ∀ᵐ ω ∂P, P[J j | ℋ j] ω ≤ p j)
    {μ τ : ℝ} (hμ : 0 < μ) (hsum : ∑ j ∈ Finset.range n, p j ≤ μ) (hτ : 0 ≤ τ) :
    P.real {ω | μ + τ ≤ ∑ j ∈ Finset.range n, J j ω} ≤
      Real.exp (-(τ ^ 2 / (2 * (μ + τ / 3)))) := by
  set u : ℝ := Real.log (1 + τ / μ)
  have hu : 0 ≤ u := Real.log_nonneg (by linarith [div_nonneg hτ hμ.le])
  have hmgf : P[fun ω ↦ Real.exp (u * ∑ j ∈ Finset.range n, J j ω) | ℋ 0] ≤ᵐ[P]
      fun _ ↦ Real.exp (μ * (Real.exp u - 1)) :=
    (condExp_exp_mul_sum_range_le hℋ_mono hℋ_le hJ_meas hJ01 n hp01 u
      fun j hj ↦ condExp_exp_mul_le_of_condExp_le hℋ_le hJ_meas hJ01 hu j (hcond j hj)).trans
      (Filter.Eventually.of_forall fun _ ↦ Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hsum (sub_nonneg.mpr (Real.one_le_exp hu))))
  have htail := measureReal_event_le_of_condExp_exp_le (hℋ_le 0)
    (measurableSet_le measurable_const
      ((stronglyMeasurable_sum_range hℋ_mono hJ_meas n).mono (hℋ_le n)).measurable)
    (integrable_exp_mul_sum_range hℋ_mono hℋ_le hJ_meas hJ01 u n) hmgf
    fun ω (hω : μ + τ ≤ ∑ j ∈ Finset.range n, J j ω) ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hu)
  have hq : 0 < 1 + τ / μ := by positivity
  rw [show Real.exp (-(u * (μ + τ))) * Real.exp (μ * (Real.exp u - 1)) =
      Real.exp (-μ * bennettRate (τ / μ)) from by
    rw [← Real.exp_add]; congr 1; dsimp only [u]; rw [Real.exp_log hq, bennettRate_def]
    field_simp [hμ.ne']; ring] at htail
  exact htail.trans ((exp_neg_mul_bennettRate_div_le hμ hτ).trans_eq (by congr 1; ring))

/-- **Varying-parameter sequential lower-tail Chernoff bound**: for an adapted `[0, 1]`-valued
sequence `J` with `p j ≤ P[J j | ℋ j]` a.e. (`p j ∈ [0, 1]`) for `j < n`, if `0 < μ`,
`μ ≤ ∑ j ∈ range n, p j`, and `0 ≤ τ`, then
`P.real {ω | ∑ j ∈ range n, J j ω ≤ μ - τ} ≤ exp (-(τ ^ 2 / (2 * μ)))`. -/
theorem measureReal_sum_range_le_le_exp_of_le_condExp_seq [IsProbabilityMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {J : ℕ → Ω → ℝ}
    (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1)
    {p : ℕ → ℝ} (n : ℕ) (hp01 : ∀ j < n, p j ∈ Set.Icc (0 : ℝ) 1)
    (hcond : ∀ j < n, ∀ᵐ ω ∂P, p j ≤ P[J j | ℋ j] ω)
    {μ τ : ℝ} (hμ : 0 < μ) (hsum : μ ≤ ∑ j ∈ Finset.range n, p j) (hτ : 0 ≤ τ) :
    P.real {ω | ∑ j ∈ Finset.range n, J j ω ≤ μ - τ} ≤
      Real.exp (-(τ ^ 2 / (2 * μ))) := by
  set u : ℝ := τ / μ; have hu : 0 ≤ u := div_nonneg hτ hμ.le
  have hmgf : P[fun ω ↦ Real.exp (-u * ∑ j ∈ Finset.range n, J j ω) | ℋ 0] ≤ᵐ[P]
      fun _ ↦ Real.exp (μ * (Real.exp (-u) - 1)) :=
    (condExp_exp_mul_sum_range_le hℋ_mono hℋ_le hJ_meas hJ01 n hp01 (-u)
      fun j hj ↦ condExp_exp_neg_mul_le_of_le_condExp hℋ_le hJ_meas hJ01 hu j (hcond j hj)).trans
      (Filter.Eventually.of_forall fun _ ↦ Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_right hsum
          (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)))))
  have htail := measureReal_event_le_of_condExp_exp_le (hℋ_le 0)
    (measurableSet_le
      ((stronglyMeasurable_sum_range hℋ_mono hJ_meas n).mono (hℋ_le n)).measurable
      measurable_const)
    (integrable_exp_mul_sum_range hℋ_mono hℋ_le hJ_meas hJ01 (-u) n) hmgf
    fun ω (hω : ∑ j ∈ Finset.range n, J j ω ≤ μ - τ) ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hω (neg_nonpos.mpr hu))
  refine htail.trans ?_
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have htaylor : Real.exp (-u) - 1 ≤ -u + u ^ 2 / 2 := by
    linarith [exp_neg_le_one_sub_add_sq_div_two hu]
  calc -(-u * (μ - τ)) + μ * (Real.exp (-u) - 1)
      ≤ u * (μ - τ) + μ * (-u + u ^ 2 / 2) := by
          linarith [mul_le_mul_of_nonneg_left htaylor hμ.le]
    _ = -(τ ^ 2 / (2 * μ)) := by dsimp only [u]; field_simp [hμ.ne']; ring

end VaryingSequentialChernoff

/-! ### Maximal sequential and independent Chernoff bounds -/

section MaximalChernoff

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma integrable_exp_sub_mul_sum_range [IsFiniteMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {J : ℕ → Ω → ℝ}
    (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) (t p φ : ℝ) (k : ℕ) :
    Integrable
      (fun ω ↦ Real.exp (t * (∑ j ∈ Finset.range k, J j ω - (k : ℝ) * p) - (k : ℝ) * φ)) P := by
  rw [show (fun ω ↦ Real.exp (t * (∑ j ∈ Finset.range k, J j ω - (k : ℝ) * p) - (k : ℝ) * φ)) =
      fun ω ↦ Real.exp (-t * (k : ℝ) * p - (k : ℝ) * φ) *
        Real.exp (t * ∑ j ∈ Finset.range k, J j ω) from by
    ext ω; rw [← Real.exp_add]; congr 1; ring]
  exact (integrable_exp_mul_sum_range hℋ_mono hℋ_le hJ_meas hJ01 t k).const_mul _

private lemma not_prop_succ_of_mem_diff {Q : ℕ → Ω → Prop} {k : ℕ} {ω : Ω}
    (hω : ω ∈ {ω | ∀ m ≤ k, Q m ω} \ {ω | ∀ m ≤ k + 1, Q m ω}) : ¬ Q (k + 1) ω :=
  fun hsucc ↦ hω.2 fun m hm ↦ (Nat.le_succ_iff_eq_or_le.mp hm).elim (fun h ↦ h ▸ hsucc) (hω.1 m)

private lemma exists_mem_sdiff_of_notMem {A : ℕ → Set Ω} (hA0 : A 0 = Set.univ)
    {n : ℕ} {ω : Ω} (hAn : ω ∉ A n) : ∃ k < n, ω ∈ A k \ A (k + 1) := by
  induction n with
  | zero => exact False.elim (hAn (hA0 ▸ Set.mem_univ ω))
  | succ n ih =>
    by_cases hn : ω ∈ A n
    · exact ⟨n, Nat.lt_succ_self n, hn, hAn⟩
    · obtain ⟨k, hk, hmem⟩ := ih hn; exact ⟨k, Nat.lt_succ_of_lt hk, hmem⟩

private lemma measureReal_compl_eq_sum_diff (P : Measure Ω) [IsFiniteMeasure P]
    {A : ℕ → Set Ω} (hA0 : A 0 = Set.univ) (hA_anti : ∀ k, A (k + 1) ⊆ A k)
    (hA_meas : ∀ k, MeasurableSet[mΩ] (A k)) (n : ℕ) :
    P.real (A n)ᶜ = ∑ k ∈ Finset.range n, P.real (A k \ A (k + 1)) := by
  let E : ℕ → Set Ω := fun k ↦ A k \ A (k + 1)
  have hunion : (⋃ k ∈ Finset.range n, E k) = (A n)ᶜ := by
    ext ω; simp only [E, Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_compl_iff]
    exact ⟨fun ⟨k, hk, _, h2⟩ hAn ↦ h2 (subset_of_step hA_anti hk hAn),
      exists_mem_sdiff_of_notMem hA0⟩
  have hdisj : (Finset.range n : Set ℕ).PairwiseDisjoint E := by
    intro i _ j _ hij; refine Set.disjoint_left.mpr fun ω hi hj ↦ ?_
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hi.2 (subset_of_step hA_anti hlt hj.1)
    · exact hij rfl
    · exact hj.2 (subset_of_step hA_anti hgt hi.1)
  rw [← hunion, measureReal_biUnion_finset hdisj (fun k _ ↦ (hA_meas k).diff (hA_meas (k + 1)))]

private lemma measureReal_exists_le_zero_eq_zero {P : Measure Ω} {J : ℕ → Ω → ℝ}
    (R : ℕ → ℝ → Prop) (h0 : ¬ R 0 0) :
    P.real {ω | ∃ m ≤ (0 : ℕ), R m (∑ j ∈ Finset.range m, J j ω)} = 0 := by
  rw [show {ω | ∃ m ≤ (0 : ℕ), R m (∑ j ∈ Finset.range m, J j ω)} = ∅ from by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro m hm; obtain rfl : m = 0 := Nat.le_zero.mp hm; simpa using h0, measureReal_empty]

private lemma measureReal_compl_stopped_le_exp [IsProbabilityMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {A : ℕ → Set Ω} (hA0 : A 0 = Set.univ)
    (hA_anti : ∀ k, A (k + 1) ⊆ A k) (hA_meas : ∀ k, MeasurableSet[ℋ k] (A k))
    {J : ℕ → Ω → ℝ} (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (t : ℝ) (n : ℕ)
    (hstep : ∀ j < n, P[fun ω ↦ Real.exp (t * J j ω) | ℋ j] ≤ᵐ[P]
      fun _ ↦ 1 - p + p * Real.exp t)
    (B : ℝ)
    (hhit : ∀ k < n, ∀ ω ∈ A k \ A (k + 1),
      B ≤ t * (∑ j ∈ Finset.range (k + 1), J j ω - ((k + 1 : ℕ) : ℝ) * p)) :
    P.real (A n)ᶜ ≤ Real.exp (-B) * (Real.exp (-t * p) * (1 - p + p * Real.exp t)) ^ n := by
  set c : ℝ := Real.exp (-t * p) * (1 - p + p * Real.exp t)
  have hc1 : 1 ≤ c := one_le_exp_neg_mul_one_sub_add_mul_exp hp t
  have hc_pos : 0 < c := by linarith
  have hbase_pos : 0 < 1 - p + p * Real.exp t := pos_of_mul_pos_right hc_pos (Real.exp_pos _).le
  set φ : ℝ := Real.log c; have hφ_nn : 0 ≤ φ := Real.log_nonneg hc1
  have hexp_φ : Real.exp φ = c := Real.exp_log hc_pos
  let f : ℕ → Ω → ℝ := fun k ω ↦
    Real.exp (t * (∑ j ∈ Finset.range k, J j ω - (k : ℝ) * p) - (k : ℝ) * φ)
  let M : ℕ → Ω → ℝ := fun k ↦ (A k).indicator (f k)
  have hf_meas : ∀ k, StronglyMeasurable[ℋ k] (f k) := fun k ↦
    Real.continuous_exp.comp_stronglyMeasurable
      ((((stronglyMeasurable_sum_range hℋ_mono hJ_meas k).add_const (-((k : ℝ) * p))).const_mul
        t).add_const (-((k : ℝ) * φ)))
  have hf_int : ∀ k, Integrable (f k) P := fun k ↦
    integrable_exp_sub_mul_sum_range hℋ_mono hℋ_le hJ_meas hJ01 t p φ k
  have hM_int : ∀ k, Integrable (M k) P := fun k ↦ (hf_int k).indicator (hℋ_le k _ (hA_meas k))
  let E : ℕ → Set Ω := fun k ↦ A k \ A (k + 1)
  have hE_meas : ∀ k, MeasurableSet[mΩ] (E k) := fun k ↦
    (hℋ_le k _ (hA_meas k)).diff (hℋ_le (k + 1) _ (hA_meas (k + 1)))
  have hsplit : ∀ k, (A k).indicator (f (k + 1)) = M (k + 1) + (E k).indicator (f (k + 1)) := by
    intro k; ext ω; simp only [M, E, Pi.add_apply]
    by_cases h1 : ω ∈ A (k + 1)
    · simp [Set.indicator_of_mem (hA_anti k h1), h1, Set.notMem_sdiff_of_mem h1]
    · by_cases h2 : ω ∈ A k <;> simp [h1, h2]
  have hsuper : ∀ k < n, ∫ ω, (A k).indicator (f (k + 1)) ω ∂P ≤ ∫ ω, M k ω ∂P := by
    intro k hk
    let g : Ω → ℝ := fun ω ↦ Real.exp (t * J k ω - t * p - φ)
    have hfg : (A k).indicator (f (k + 1)) = M k * g := by
      ext ω; by_cases hω : ω ∈ A k
      · simp only [M, f, g, Pi.mul_apply, Set.indicator_of_mem hω, ← Real.exp_add]
        congr 1; rw [Finset.sum_range_succ, Nat.cast_succ]; ring
      · simp [M, Set.indicator_of_notMem hω]
    have hg_eq : g = Real.exp (-t * p - φ) • (fun ω ↦ Real.exp (t * J k ω)) := by
      ext ω; simp only [g, Pi.smul_apply, smul_eq_mul, ← Real.exp_add]; congr 1; ring
    have hcg : P[g | ℋ k] ≤ᵐ[P] fun _ ↦ (1 : ℝ) := by
      rw [hg_eq]
      filter_upwards [condExp_smul (m := ℋ k) (μ := P) (Real.exp (-t * p - φ))
        (fun ω ↦ Real.exp (t * J k ω)), hstep k hk] with ω h1 h2
      have h1' : P[Real.exp (-t * p - φ) • (fun ω' ↦ Real.exp (t * J k ω')) | ℋ k] ω =
          Real.exp (-t * p - φ) * P[fun ω' ↦ Real.exp (t * J k ω') | ℋ k] ω := h1
      calc P[Real.exp (-t * p - φ) • (fun ω' ↦ Real.exp (t * J k ω')) | ℋ k] ω
          ≤ Real.exp (-t * p - φ) * (1 - p + p * Real.exp t) := by
            rw [h1']; exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = 1 := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, hexp_φ]; dsimp only [c]
            field_simp [hbase_pos.ne']
    have hce_le : P[(A k).indicator (f (k + 1)) | ℋ k] ≤ᵐ[P] M k := by
      rw [hfg]
      filter_upwards [condExp_mul_of_stronglyMeasurable_left ((hf_meas k).indicator (hA_meas k))
        (hfg ▸ (hf_int (k + 1)).indicator (hℋ_le k _ (hA_meas k)))
        (hg_eq ▸ (integrable_exp_mul_step hℋ_mono hℋ_le hJ_meas hJ01 t k).const_mul _),
        hcg] with ω h1 h2
      rw [h1, Pi.mul_apply]
      exact (mul_le_mul_of_nonneg_left h2
        (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) ω)).trans_eq (mul_one _)
    rw [← integral_condExp (hℋ_le k)]
    exact integral_mono_ae integrable_condExp (hM_int k) hce_le
  have hhit_sum : ∑ k ∈ Finset.range n, ∫ ω, (E k).indicator (f (k + 1)) ω ∂P ≤ 1 := by
    have hterm : ∀ k ∈ Finset.range n,
        ∫ ω, (E k).indicator (f (k + 1)) ω ∂P ≤ ∫ ω, M k ω ∂P - ∫ ω, M (k + 1) ω ∂P := by
      intro k hk
      have hadd : ∫ ω, (A k).indicator (f (k + 1)) ω ∂P =
          ∫ ω, M (k + 1) ω ∂P + ∫ ω, (E k).indicator (f (k + 1)) ω ∂P := by
        rw [hsplit k]; exact integral_add (hM_int (k + 1)) ((hf_int (k + 1)).indicator (hE_meas k))
      linarith [hsuper k (Finset.mem_range.mp hk)]
    have hM0 : ∫ ω, M 0 ω ∂P = 1 := by
      rw [show M 0 = fun _ ↦ (1 : ℝ) from by ext ω; simp [M, f, hA0],
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hMn_nn : 0 ≤ ∫ ω, M n ω ∂P :=
      integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) ω
    calc ∑ k ∈ Finset.range n, ∫ ω, (E k).indicator (f (k + 1)) ω ∂P
        ≤ ∑ k ∈ Finset.range n, (∫ ω, M k ω ∂P - ∫ ω, M (k + 1) ω ∂P) :=
          Finset.sum_le_sum hterm
      _ = ∫ ω, M 0 ω ∂P - ∫ ω, M n ω ∂P := Finset.sum_range_sub' (fun k ↦ ∫ ω, M k ω ∂P) n
      _ ≤ 1 := by linarith
  have hhit_low :
      P.real (A n)ᶜ * Real.exp (B - (n : ℝ) * φ) ≤
        ∑ k ∈ Finset.range n, ∫ ω, (E k).indicator (f (k + 1)) ω ∂P := by
    rw [measureReal_compl_eq_sum_diff P hA0 hA_anti (fun k ↦ hℋ_le k _ (hA_meas k)) n,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    rw [← show ∫ ω, (E k).indicator (fun _ ↦ Real.exp (B - (n : ℝ) * φ)) ω ∂P =
        P.real (E k) * Real.exp (B - (n : ℝ) * φ) from by
      rw [integral_indicator (hE_meas k), setIntegral_const, smul_eq_mul]]
    refine integral_mono ((integrable_const _).indicator (hE_meas k))
      ((hf_int (k + 1)).indicator (hE_meas k)) fun ω ↦ ?_
    by_cases hω : ω ∈ E k
    · simp only [Set.indicator_of_mem hω, f, Real.exp_le_exp]
      linarith [hhit k hk_lt ω hω, mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_lt) hφ_nn]
    · simp [Set.indicator_of_notMem hω]
  have hprod_le : P.real (A n)ᶜ * Real.exp (B - (n : ℝ) * φ) ≤ 1 := hhit_low.trans hhit_sum
  calc P.real (A n)ᶜ
      = (P.real (A n)ᶜ * Real.exp (B - (n : ℝ) * φ)) * Real.exp (-(B - (n : ℝ) * φ)) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp (-(B - (n : ℝ) * φ)) :=
        mul_le_mul_of_nonneg_right hprod_le (Real.exp_pos _).le
    _ = Real.exp (-B) * (Real.exp (-t * p) * (1 - p + p * Real.exp t)) ^ n := by
        rw [one_mul, neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_nat_mul φ n, hexp_φ,
          mul_comm]

/-- **Maximal sequential upper-tail Chernoff bound (Doob's maximal exponential inequality)**:
for an adapted `[0, 1]`-valued sequence `J` with `P[J j | ℋ j] ≤ p` a.e. (`j < n`), `0 < p`,
and `0 ≤ τ`, `P.real {ω | ∃ m ≤ n, m * p + τ ≤ ∑ j ∈ range m, J j ω}` is at most
`exp (-(τ ^ 2 / (2 * (n * p + τ / 3))))`. -/
theorem measureReal_max_sum_range_ge_le_exp [IsProbabilityMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {J : ℕ → Ω → ℝ}
    (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) {p τ : ℝ} (hp : 0 < p) (hτ : 0 ≤ τ)
    (n : ℕ) (hcond : ∀ j < n, ∀ᵐ ω ∂P, P[J j | ℋ j] ω ≤ p) :
    P.real {ω | ∃ m ≤ n, (m : ℝ) * p + τ ≤ ∑ j ∈ Finset.range m, J j ω} ≤
      Real.exp (-(τ ^ 2 / (2 * ((n : ℝ) * p + τ / 3)))) := by
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · simp [measureReal_le_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [measureReal_exists_le_zero_eq_zero (fun m s ↦ (m : ℝ) * p + τ ≤ s) (by simp; linarith)]
    exact (Real.exp_pos _).le
  rcases lt_or_ge 1 p with hp1 | hp1
  · have hae_le1 : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range n, J j ω ≤ 1 :=
      (Filter.eventually_all_finset (Finset.range n)).mpr fun j _ ↦ (hJ01 j).mono fun _ h ↦ h.2
    have hnull : P {ω | ∃ m ≤ n, (m : ℝ) * p + τ ≤ ∑ j ∈ Finset.range m, J j ω} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae_le1)
      simp only [Set.mem_ofPred_eq, not_forall, not_le]
      by_contra hall; push Not at hall; obtain ⟨m, hmn, hm_ge⟩ := hω
      have hsum_le : ∑ j ∈ Finset.range m, J j ω ≤ (m : ℝ) := by
        simpa using Finset.sum_le_card_nsmul (Finset.range m) (fun j ↦ J j ω) 1
          fun j hj ↦ hall j (Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le hmn))
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp at hm_ge; linarith
      · linarith [lt_mul_of_one_lt_right (Nat.cast_pos.mpr hm_pos) hp1]
    rw [measureReal_def, hnull, ENNReal.toReal_zero]; exact (Real.exp_pos _).le
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  set ε : ℝ := τ / (n : ℝ); have hε : 0 ≤ ε := div_nonneg hτ_pos.le hn_pos_real.le
  set u : ℝ := Real.log (1 + ε / p)
  have hu : 0 ≤ u := Real.log_nonneg (by linarith [div_nonneg hε hp.le])
  have hexp_nn : 0 ≤ Real.exp u - 1 := sub_nonneg.mpr (Real.one_le_exp hu)
  let A : ℕ → Set Ω := fun k ↦ {ω | ∀ m ≤ k, ∑ j ∈ Finset.range m, J j ω < (m : ℝ) * p + τ}
  have hA0 : A 0 = Set.univ := by ext ω; simp [A, hτ_pos]
  have hstep : ∀ j < n, P[fun ω ↦ Real.exp (u * J j ω) | ℋ j] ≤ᵐ[P]
      fun _ ↦ 1 - p + p * Real.exp u := fun j hj ↦ by
    filter_upwards [condExp_exp_mul_le_of_condExp_le hℋ_le hJ_meas hJ01 hu j
      (hcond j hj)] with ω h1; linarith
  have hhit : ∀ k < n, ∀ ω ∈ A k \ A (k + 1),
      u * τ ≤ u * (∑ j ∈ Finset.range (k + 1), J j ω - ((k + 1 : ℕ) : ℝ) * p) := by
    intro k _ ω hω
    change ω ∈ {ω | ∀ m ≤ k, ∑ j ∈ Finset.range m, J j ω < (m : ℝ) * p + τ} \
      {ω | ∀ m ≤ k + 1, ∑ j ∈ Finset.range m, J j ω < (m : ℝ) * p + τ} at hω
    have hnot := not_prop_succ_of_mem_diff hω; rw [not_lt] at hnot
    exact mul_le_mul_of_nonneg_left (by linarith) hu
  have hbound := measureReal_compl_stopped_le_exp hℋ_mono hℋ_le hA0
    (fun k _ hω m hm ↦ hω m (Nat.le_succ_of_le hm))
    (measurableSet_forall_le hℋ_mono hJ_meas (fun _ ↦ measurableSet_Iio))
    hJ_meas hJ01 ⟨hp.le, hp1⟩ u n hstep (u * τ) hhit
  rw [show (A n)ᶜ = {ω | ∃ m ≤ n, (m : ℝ) * p + τ ≤ ∑ j ∈ Finset.range m, J j ω} from by
    ext ω; simp [A]] at hbound
  refine hbound.trans ?_
  have hnn : 0 ≤ Real.exp (-u * (p + ε)) * (1 - p + p * Real.exp u) :=
    mul_nonneg (Real.exp_pos _).le (by linarith [mul_nonneg hp.le hexp_nn])
  rw [show Real.exp (-(u * τ)) * (Real.exp (-u * p) * (1 - p + p * Real.exp u)) ^ n =
      (Real.exp (-u * (p + ε)) * (1 - p + p * Real.exp u)) ^ n from by
    simp only [mul_pow, ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
    congr 2; dsimp only [ε]; field_simp [hn_pos_real.ne']; ring]
  calc (Real.exp (-u * (p + ε)) * (1 - p + p * Real.exp u)) ^ n
      ≤ Real.exp (-p * bennettRate (ε / p)) ^ n :=
        pow_le_pow_left₀ hnn (exp_neg_log_mul_one_sub_add_mul_exp_pos_le_bennettRate hp hε) n
    _ ≤ Real.exp (-ε ^ 2 / (2 * p + 2 * ε / 3)) ^ n :=
        pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_mul_bennettRate_div_le hp hε) n
    _ = Real.exp (-(τ ^ 2 / (2 * ((n : ℝ) * p + τ / 3)))) := by
        rw [← Real.exp_nat_mul]; congr 1; dsimp only [ε]
        have h1 : 2 * p + 2 * (τ / (n : ℝ)) / 3 ≠ 0 := by positivity
        have h2 : 2 * ((n : ℝ) * p + τ / 3) ≠ 0 := by positivity
        field_simp [hn_pos_real.ne', h1, h2]

/-- **Maximal sequential lower-tail Chernoff bound (Doob's maximal exponential inequality)**:
for an adapted `[0, 1]`-valued sequence `J` with `p ≤ P[J j | ℋ j]` a.e. (`j < n`), `0 < p ≤ 1`,
and `0 ≤ τ`, `P.real {ω | ∃ m ≤ n, ∑ j ∈ range m, J j ω ≤ m * p - τ}` is at most
`exp (-(τ ^ 2 / (2 * (n * p))))`. -/
theorem measureReal_max_sum_range_le_le_exp [IsProbabilityMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {J : ℕ → Ω → ℝ}
    (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) {p τ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hτ : 0 ≤ τ) (n : ℕ) (hcond : ∀ j < n, ∀ᵐ ω ∂P, p ≤ P[J j | ℋ j] ω) :
    P.real {ω | ∃ m ≤ n, ∑ j ∈ Finset.range m, J j ω ≤ (m : ℝ) * p - τ} ≤
      Real.exp (-(τ ^ 2 / (2 * ((n : ℝ) * p)))) := by
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · simp [measureReal_le_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [measureReal_exists_le_zero_eq_zero (fun m s ↦ s ≤ (m : ℝ) * p - τ) (by simp; linarith)]
    exact (Real.exp_pos _).le
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  set ε : ℝ := τ / (n : ℝ); have hε : 0 ≤ ε := div_nonneg hτ_pos.le hn_pos_real.le
  set u : ℝ := ε / p; have hu : 0 ≤ u := div_nonneg hε hp0.le
  let A : ℕ → Set Ω := fun k ↦ {ω | ∀ m ≤ k, (m : ℝ) * p - τ < ∑ j ∈ Finset.range m, J j ω}
  have hA0 : A 0 = Set.univ := by ext ω; simp [A, hτ_pos]
  have hstep : ∀ j < n, P[fun ω ↦ Real.exp (-u * J j ω) | ℋ j] ≤ᵐ[P]
      fun _ ↦ 1 - p + p * Real.exp (-u) := fun j hj ↦ by
    filter_upwards [condExp_exp_neg_mul_le_of_le_condExp hℋ_le hJ_meas hJ01 hu j
      (hcond j hj)] with ω h1; linarith
  have hhit : ∀ k < n, ∀ ω ∈ A k \ A (k + 1),
      u * τ ≤ -u * (∑ j ∈ Finset.range (k + 1), J j ω - ((k + 1 : ℕ) : ℝ) * p) := by
    intro k _ ω hω
    change ω ∈ {ω | ∀ m ≤ k, (m : ℝ) * p - τ < ∑ j ∈ Finset.range m, J j ω} \
      {ω | ∀ m ≤ k + 1, (m : ℝ) * p - τ < ∑ j ∈ Finset.range m, J j ω} at hω
    have hnot := not_prop_succ_of_mem_diff hω; rw [not_lt] at hnot
    have hsub : τ ≤ -(∑ j ∈ Finset.range (k + 1), J j ω - ((k + 1 : ℕ) : ℝ) * p) := by linarith
    exact (mul_le_mul_of_nonneg_left hsub hu).trans_eq (by ring)
  have hbound := measureReal_compl_stopped_le_exp hℋ_mono hℋ_le hA0
    (fun k _ hω m hm ↦ hω m (Nat.le_succ_of_le hm))
    (measurableSet_forall_le hℋ_mono hJ_meas (fun _ ↦ measurableSet_Ioi))
    hJ_meas hJ01 ⟨hp0.le, hp1⟩ (-u) n hstep (u * τ) hhit
  rw [show (A n)ᶜ = {ω | ∃ m ≤ n, ∑ j ∈ Finset.range m, J j ω ≤ (m : ℝ) * p - τ} from by
    ext ω; simp [A]] at hbound
  refine hbound.trans ?_
  have hnn : 0 ≤ Real.exp (u * (p - ε)) * (1 - p + p * Real.exp (-u)) :=
    mul_nonneg (Real.exp_pos _).le
      (by linarith [sub_nonneg.mpr hp1, mul_nonneg hp0.le (Real.exp_pos (-u)).le])
  rw [show Real.exp (-(u * τ)) * (Real.exp (-(-u) * p) * (1 - p + p * Real.exp (-u))) ^ n =
      (Real.exp (u * (p - ε)) * (1 - p + p * Real.exp (-u))) ^ n from by
    simp only [mul_pow, ← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
    congr 2; dsimp only [ε]; field_simp [hn_pos_real.ne']; ring]
  calc (Real.exp (u * (p - ε)) * (1 - p + p * Real.exp (-u))) ^ n
      ≤ Real.exp (-(ε ^ 2 / (2 * p))) ^ n :=
        pow_le_pow_left₀ hnn (exp_mul_one_sub_add_mul_exp_neg_le hp0 hε) n
    _ = Real.exp (-(τ ^ 2 / (2 * ((n : ℝ) * p)))) := by
        rw [← Real.exp_nat_mul]; congr 1; dsimp only [ε]; field_simp [hn_pos_real.ne', hp0.ne']

namespace iIndepFun

variable {X : ℕ → Ω → ℝ}

private lemma measureReal_exists_sum_range_congr {X Y : ℕ → Ω → ℝ}
    (hXY : ∀ j, X j =ᵐ[P] Y j) (R : ℕ → ℝ → Prop) (n : ℕ) :
    P.real {ω | ∃ m ≤ n, R m (∑ j ∈ Finset.range m, X j ω)} =
      P.real {ω | ∃ m ≤ n, R m (∑ j ∈ Finset.range m, Y j ω)} := by
  refine measureReal_congr ?_
  filter_upwards [(Filter.eventually_all_finset (Finset.range n)).mpr fun j _ ↦ hXY j] with ω hω
  refine exists_congr fun m ↦ and_congr_right fun hm ↦ ?_
  rw [Finset.sum_congr rfl fun j hj ↦
    hω j (Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le hm))]

private lemma natStepFiltration_props (h_indep : iIndepFun X P)
    (hX : ∀ j, AEMeasurable (X j) P) (hX01 : ∀ j, ∀ᵐ ω ∂P, X j ω ∈ Set.Icc (0 : ℝ) 1) :
    let Y : ℕ → Ω → ℝ := fun j ↦ (hX j).mk (X j)
    let hY_sm : ∀ j, StronglyMeasurable (Y j) := fun j ↦ (hX j).measurable_mk.stronglyMeasurable
    let ℋ : ℕ → MeasurableSpace Ω := fun k ↦
      match k with | 0 => ⊥ | k + 1 => Filtration.natural Y hY_sm k
    (∀ j, X j =ᵐ[P] Y j) ∧ (∀ j, ℋ j ≤ ℋ (j + 1)) ∧ (∀ j, ℋ j ≤ mΩ) ∧
    (∀ j, StronglyMeasurable[ℋ (j + 1)] (Y j)) ∧
    (∀ j, ∀ᵐ ω ∂P, Y j ω ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ j, P[Y j | ℋ j] =ᵐ[P] fun _ ↦ ∫ ω, X j ω ∂P) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  let Y : ℕ → Ω → ℝ := fun j ↦ (hX j).mk (X j)
  have hY_sm : ∀ j, StronglyMeasurable (Y j) := fun j ↦ (hX j).measurable_mk.stronglyMeasurable
  have hXY : ∀ j, X j =ᵐ[P] Y j := fun j ↦ (hX j).ae_eq_mk
  have hY_indep : iIndepFun Y P := h_indep.congr hXY
  let ℋ : ℕ → MeasurableSpace Ω | 0 => ⊥ | k + 1 => Filtration.natural Y hY_sm k
  refine ⟨hXY, ?_, ?_, fun j ↦ Filtration.stronglyAdapted_natural hY_sm j, ?_, ?_⟩
  · intro j; cases j with
    | zero => exact bot_le
    | succ k => exact (Filtration.natural Y hY_sm).mono (Nat.le_succ k)
  · intro j; cases j with
    | zero => exact bot_le
    | succ k => exact (Filtration.natural Y hY_sm).le k
  · intro j; filter_upwards [hX01 j, hXY j] with ω h1 h2
    have h2' : (hX j).mk (X j) ω = X j ω := h2.symm; rwa [h2']
  · intro j
    have hce : P[Y j | ℋ j] =ᵐ[P] fun _ ↦ ∫ ω, Y j ω ∂P := by
      cases j with
      | zero =>
        exact condExp_indep_eq (hY_sm 0).measurable.comap_le bot_le
          (comap_measurable (Y 0)).stronglyMeasurable (indep_bot_right _)
      | succ k =>
        exact hY_indep.condExp_natural_ae_eq_of_lt hY_sm (Nat.lt_succ_self k)
    exact hce.trans (Filter.Eventually.of_forall fun _ ↦ (integral_congr_ae (hXY j)).symm)

/-- **Maximal independent upper-tail Chernoff bound**: for mutually independent `[0, 1]`-valued
random variables `(X j)` with `∫ ω, X j ω ∂P ≤ p` for `j < n` (`0 < p`, `0 ≤ τ`),
`P.real {ω | ∃ m ≤ n, m * p + τ ≤ ∑ j ∈ range m, X j ω}` is at most
`exp (-(τ ^ 2 / (2 * (n * p + τ / 3))))`. -/
theorem measureReal_max_sum_range_ge_le_exp (h_indep : iIndepFun X P)
    (hX : ∀ j, AEMeasurable (X j) P)
    (hX01 : ∀ j, ∀ᵐ ω ∂P, X j ω ∈ Set.Icc (0 : ℝ) 1) {p τ : ℝ} (hp : 0 < p) (hτ : 0 ≤ τ)
    (n : ℕ) (hmean : ∀ j < n, ∫ ω, X j ω ∂P ≤ p) :
    P.real {ω | ∃ m ≤ n, (m : ℝ) * p + τ ≤ ∑ j ∈ Finset.range m, X j ω} ≤
      Real.exp (-(τ ^ 2 / (2 * ((n : ℝ) * p + τ / 3)))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  obtain ⟨hXY, hℋ_mono, hℋ_le, hY_meas, hY01, hce⟩ := natStepFiltration_props h_indep hX hX01
  rw [measureReal_exists_sum_range_congr hXY (fun m s ↦ (m : ℝ) * p + τ ≤ s) n]
  exact ProbabilityTheory.measureReal_max_sum_range_ge_le_exp hℋ_mono hℋ_le hY_meas hY01 hp hτ n
    fun j hj ↦ (hce j).mono fun _ hω ↦ hω ▸ hmean j hj

/-- **Maximal independent lower-tail Chernoff bound**: for mutually independent `[0, 1]`-valued
random variables `(X j)` with `p ≤ ∫ ω, X j ω ∂P` for `j < n` (`0 < p ≤ 1`, `0 ≤ τ`),
`P.real {ω | ∃ m ≤ n, ∑ j ∈ range m, X j ω ≤ m * p - τ}` is at most
`exp (-(τ ^ 2 / (2 * (n * p))))`. -/
theorem measureReal_max_sum_range_le_le_exp (h_indep : iIndepFun X P)
    (hX : ∀ j, AEMeasurable (X j) P)
    (hX01 : ∀ j, ∀ᵐ ω ∂P, X j ω ∈ Set.Icc (0 : ℝ) 1) {p τ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hτ : 0 ≤ τ) (n : ℕ) (hmean : ∀ j < n, p ≤ ∫ ω, X j ω ∂P) :
    P.real {ω | ∃ m ≤ n, ∑ j ∈ Finset.range m, X j ω ≤ (m : ℝ) * p - τ} ≤
      Real.exp (-(τ ^ 2 / (2 * ((n : ℝ) * p)))) := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  obtain ⟨hXY, hℋ_mono, hℋ_le, hY_meas, hY01, hce⟩ := natStepFiltration_props h_indep hX hX01
  rw [measureReal_exists_sum_range_congr hXY (fun m s ↦ s ≤ (m : ℝ) * p - τ) n]
  exact ProbabilityTheory.measureReal_max_sum_range_le_le_exp hℋ_mono hℋ_le hY_meas hY01 hp0 hp1
    hτ n fun j hj ↦ (hce j).mono fun _ hω ↦ hω ▸ hmean j hj

end iIndepFun

end MaximalChernoff

end ProbabilityTheory
