module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.StochasticApproximation.MartingaleDifference
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Martingale.BorelCantelli
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Process.LimitProcess
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Probability.Independence.InfinitePi

/-!
# `L²` Martingale Orthogonality, Kronecker Strong Law, and Lévy Conditional Borel–Cantelli

This module develops discrete-time (`ℕ`) `L²` martingale strong laws and conditional Borel–Cantelli
theory under standard Lean axioms in `namespace MeasureTheory`:

1. **`L²` Martingale Orthogonality and Kronecker Strong Law**: increment orthogonality
   `cov[ΔM_i, ΔM_j; P] = 0` (`i ≠ j`), telescoping variance decomposition
   `Var[M_n - M_m; P] = ∑_{k=m}^{n-1} Var[ΔM_k; P]`, and almost-sure convergence
   `(b_n)⁻¹ * (M_n - M_0) → 0` under `∑ Var(ΔM_k) / b_k² < ∞` via Kronecker's lemma and `L²`
   martingale convergence.
2. **Lévy's Second Conditional Borel–Cantelli Lemma**: almost-sure set equality
   `{∑ 1_{A_{n+1}} = ∞} =ᵐ[μ] {∑ μ[1_{A_{n+1}} | ℱ_n] = ∞}`, extended `ℝ≥0∞` `tsum = ⊤` and
   `limsup` equivalences, and Dubins–Freedman ratio convergence to `1` on the divergence locus.
3. **Non-Vacuity and Sharpness Witnesses**: nontrivial Rademacher martingale Kronecker SLLN
   witness with `∑ Var(ΔM_k) = ∞` yet `(n + 1)⁻¹ M_n → 0` a.e., and conditional Borel–Cantelli
   regime-separation witness on `Bool`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology MeasureTheory ProbabilityTheory

namespace MeasureTheory

/-! ### 1. `L²` Martingale Increment Orthogonality and Kronecker Strong Law -/

section L2OrthogonalityAndKronecker

private lemma sum_range_eq_sub_sum_diff (x b : ℕ → ℝ) (n : ℕ) (hb : ∀ k, b k ≠ 0) :
    ∑ k ∈ Finset.range n, x k =
      b n * (∑ k ∈ Finset.range n, x k / b k) -
        ∑ k ∈ Finset.range n, (b (k + 1) - b k) * (∑ j ∈ Finset.range (k + 1), x j / b j) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih,
      Finset.sum_range_succ (f := fun k ↦ (b (k + 1) - b k) * _),
      Finset.sum_range_succ (f := fun k ↦ x k / b k)]
    linear_combination -(mul_div_cancel₀ (x m) (hb m))

private lemma kronecker_tendsto_inv_mul_sum_range_zero {x b : ℕ → ℝ} {L : ℝ}
    (hb0 : 0 < b 0) (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop)
    (hu : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, x k / b k) atTop (𝓝 L)) :
    Tendsto (fun n ↦ (b n)⁻¹ * ∑ k ∈ Finset.range n, x k) atTop (𝓝 0) := by
  let u : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, x k / b k
  have hb_pos : ∀ n, 0 < b n := fun n ↦ hb0.trans_le (hb_mono (Nat.zero_le n))
  have hdecomp : ∀ n, (b n)⁻¹ * ∑ k ∈ Finset.range n, x k = (u n - L) + b 0 * L * (b n)⁻¹ -
      (b n)⁻¹ * ∑ k ∈ Finset.range n, (b (k + 1) - b k) * (u (k + 1) - L) := fun n ↦ by
    have h2 : ∑ k ∈ Finset.range n, (b (k + 1) - b k) * (u (k + 1) - L) =
        (∑ k ∈ Finset.range n, (b (k + 1) - b k) * u (k + 1)) - (b n - b 0) * L := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_range_sub]
    rw [sum_range_eq_sub_sum_diff x b n fun k ↦ (hb_pos k).ne', h2]
    field_simp [(hb_pos n).ne']; ring
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ :=
    Metric.tendsto_atTop.mp (hu.comp (tendsto_add_atTop_nat 1)) (ε / 3) (by linarith)
  let C : ℝ := ∑ k ∈ Finset.range K, (b (k + 1) - b k) * |u (k + 1) - L|
  have hrem_lim : Tendsto (fun n ↦ |u n - L| + (|b 0 * L| + C) * (b n)⁻¹) atTop (𝓝 0) := by
    simpa [sub_self] using (hu.sub_const L).abs.add
      ((tendsto_inv_atTop_zero.comp hb_top).const_mul (|b 0 * L| + C))
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hrem_lim (2 * ε / 3) (by linarith)
  refine ⟨max K N₁, fun n hn ↦ ?_⟩
  have hnK : K ≤ n := le_of_max_le_left hn
  have hbn_pos : 0 < b n := hb_pos n
  have hbn_inv : 0 ≤ (b n)⁻¹ := inv_nonneg.mpr hbn_pos.le
  have hhead : |∑ k ∈ Finset.range K, (b (k + 1) - b k) * (u (k + 1) - L)| ≤ C :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hb_mono (Nat.le_succ k)))])
  have htail : |∑ k ∈ Finset.Ico K n, (b (k + 1) - b k) * (u (k + 1) - L)| ≤ (ε / 3) * b n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.Ico K n, |(b (k + 1) - b k) * (u (k + 1) - L)|
        ≤ ∑ k ∈ Finset.Ico K n, (b (k + 1) - b k) * (ε / 3) := Finset.sum_le_sum fun k hk ↦ by
          have hbk : 0 ≤ b (k + 1) - b k := sub_nonneg.mpr (hb_mono (Nat.le_succ k))
          rw [abs_mul, abs_of_nonneg hbk]
          exact mul_le_mul_of_nonneg_left
            ((Real.dist_eq _ _ ▸ hK k (Finset.mem_Ico.mp hk).1).le) hbk
      _ = (b n - b K) * (ε / 3) := by rw [← Finset.sum_mul, Finset.sum_Ico_sub b hnK]
      _ ≤ (ε / 3) * b n := by nlinarith [hb_pos K]
  have hterm3 : |(b n)⁻¹ * ∑ k ∈ Finset.range n, (b (k + 1) - b k) * (u (k + 1) - L)| ≤
      C * (b n)⁻¹ + ε / 3 := by
    rw [abs_mul, abs_of_nonneg hbn_inv, ← Finset.sum_range_add_sum_Ico _ hnK]
    exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hhead htail))
      hbn_inv).trans_eq (by field_simp [hbn_pos.ne'])
  have hrem_lt : |u n - L| + (|b 0 * L| + C) * (b n)⁻¹ < 2 * ε / 3 := by
    refine (le_abs_self _).trans_lt ?_
    simpa only [Real.dist_eq, sub_zero] using hN₁ n (le_of_max_le_right hn)
  have htri : |(u n - L) + b 0 * L * (b n)⁻¹ -
      (b n)⁻¹ * ∑ k ∈ Finset.range n, (b (k + 1) - b k) * (u (k + 1) - L)| ≤
      |u n - L| + |b 0 * L| * (b n)⁻¹ +
        |(b n)⁻¹ * ∑ k ∈ Finset.range n, (b (k + 1) - b k) * (u (k + 1) - L)| :=
    (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (by
      rw [abs_mul, abs_of_nonneg hbn_inv])) le_rfl)
  rw [Real.dist_eq, sub_zero, hdecomp n]; linarith

private lemma kronecker_tendsto_inv_mul_sum_range_succ_zero {x b : ℕ → ℝ} {L : ℝ}
    (hb0 : 0 < b 0) (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop)
    (hu : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, x k / b k) atTop (𝓝 L)) :
    Tendsto (fun n ↦ (b n)⁻¹ * ∑ k ∈ Finset.range (n + 1), x k) atTop (𝓝 0) := by
  have h1 := kronecker_tendsto_inv_mul_sum_range_zero hb0 hb_mono hb_top hu
  have h2 : Tendsto (fun n ↦ x n / b n) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Finset.sum_range_succ_sub_sum, sub_self] using
      (hu.comp (tendsto_add_atTop_nat 1)).sub hu
  have hsum := h1.add h2
  rw [add_zero] at hsum
  exact hsum.congr fun n ↦ by rw [Finset.sum_range_succ, mul_add, div_eq_inv_mul]

private lemma martingale_integral_sub_eq_zero
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ P) (k : ℕ) :
    ∫ ω, (M (k + 1) ω - M k ω) ∂P = 0 := by
  rw [integral_sub (hM.integrable (k + 1)) (hM.integrable k)]
  have heq : ∫ ω, M k ω ∂P = ∫ ω, M (k + 1) ω ∂P := by
    simpa using hM.setIntegral_eq (Nat.le_succ k) MeasurableSet.univ
  linarith

private lemma martingale_integral_mul_increments_eq_zero_of_lt
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ P)
    (hL2 : ∀ n, MemLp (M n) 2 P) {i j : ℕ} (hij : i < j) :
    ∫ ω, (M (i + 1) ω - M i ω) * (M (j + 1) ω - M j ω) ∂P = 0 := by
  have hi_sm : StronglyMeasurable[ℱ j] (fun ω ↦ M (i + 1) ω - M i ω) :=
    ((hM.stronglyAdapted (i + 1)).mono (ℱ.mono (by omega))).sub
      ((hM.stronglyAdapted i).mono (ℱ.mono (by omega)))
  have hprod_int : Integrable (fun ω ↦ (M (i + 1) ω - M i ω) * (M (j + 1) ω - M j ω)) P :=
    ((hL2 (i + 1)).sub (hL2 i)).integrable_mul ((hL2 (j + 1)).sub (hL2 j))
  have hcond_zero : P[fun ω ↦ M (j + 1) ω - M j ω | ℱ j] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub (hM.integrable (j + 1)) (hM.integrable j) (ℱ j),
      hM.condExp_ae_eq (Nat.le_succ j),
      (condExp_of_stronglyMeasurable (ℱ.le j) (hM.stronglyAdapted j)
        (hM.integrable j)).eventuallyEq] with ω hsub h1 h2
    change P[M (j + 1) - M j | ℱ j] ω = 0; rw [hsub, Pi.sub_apply]; simp [h1, h2]
  rw [← integral_condExp (ℱ.le j)]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hi_sm hprod_int
    ((hM.integrable (j + 1)).sub (hM.integrable j)), hcond_zero] with ω hmul hz
  change P[(fun x ↦ M (i + 1) x - M i x) * (fun x ↦ M (j + 1) x - M j x) | ℱ j] ω = 0
  rw [hmul, Pi.mul_apply, hz, Pi.zero_apply, mul_zero]

/-- **`L²` Martingale Increment Orthogonality**: for a square-integrable real-valued martingale
`M` on a finite measure space and distinct indices `i ≠ j`, the increments `M (i + 1) - M i` and
`M (j + 1) - M j` have zero covariance:
`cov[fun ω ↦ M (i + 1) ω - M i ω, fun ω ↦ M (j + 1) ω - M j ω; P] = 0`. -/
theorem martingale_increments_covariance_eq_zero
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ P)
    (hL2 : ∀ n, MemLp (M n) 2 P) {i j : ℕ} (hij : i ≠ j) :
    cov[fun ω ↦ M (i + 1) ω - M i ω, fun ω ↦ M (j + 1) ω - M j ω; P] = 0 := by
  have hcov_eq : ∀ a b : ℕ, a < b →
      cov[fun ω ↦ M (a + 1) ω - M a ω, fun ω ↦ M (b + 1) ω - M b ω; P] = 0 := fun a b hab ↦ by
    simp only [covariance, martingale_integral_sub_eq_zero hM a,
      martingale_integral_sub_eq_zero hM b, sub_zero]
    exact martingale_integral_mul_increments_eq_zero_of_lt hM hL2 hab
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hcov_eq i j hlt
  · rw [covariance_comm]; exact hcov_eq j i hgt

/-- **`L²` Martingale Telescoping Variance Identity**: for a square-integrable real-valued
martingale `M` on a finite measure space and `m ≤ n`,
`Var[fun ω ↦ M n ω - M m ω; P] = ∑ k ∈ Finset.Ico m n, Var[fun ω ↦ M (k + 1) ω - M k ω; P]`. -/
theorem martingale_variance_sub_eq_sum_increments
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ P)
    (hL2 : ∀ n, MemLp (M n) 2 P) {m n : ℕ} (hmn : m ≤ n) :
    Var[fun ω ↦ M n ω - M m ω; P] =
      ∑ k ∈ Finset.Ico m n, Var[fun ω ↦ M (k + 1) ω - M k ω; P] := by
  let Δ : ℕ → Ω → ℝ := fun k ω ↦ M (k + 1) ω - M k ω
  have hΔ_L2 : ∀ k ∈ Finset.Ico m n, MemLp (Δ k) 2 P := fun k _ ↦ (hL2 (k + 1)).sub (hL2 k)
  have htel : (fun ω ↦ M n ω - M m ω) = fun ω ↦ ∑ k ∈ Finset.Ico m n, Δ k ω := by
    ext ω; dsimp only [Δ]
    rw [Finset.sum_Ico_eq_add_neg _ hmn, Finset.sum_range_sub fun k ↦ M k ω,
      Finset.sum_range_sub fun k ↦ M k ω, neg_sub, sub_add_sub_cancel]
  rw [htel, variance_fun_sum' hΔ_L2]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_eq_single i]
  · exact covariance_self (hΔ_L2 i hi).aemeasurable
  · intro j _ hji; exact martingale_increments_covariance_eq_zero hM hL2 hji.symm
  · intro hi_not; exact False.elim (hi_not hi)

/-- **`L²` Martingale Variance Identity from Time `0`**: for a square-integrable real-valued
martingale `M` on a finite measure space and `n : ℕ`,
`Var[fun ω ↦ M n ω - M 0 ω; P] = ∑ k ∈ Finset.range n, Var[fun ω ↦ M (k + 1) ω - M k ω; P]`. -/
theorem martingale_variance_sub_zero_eq_sum_increments
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ P)
    (hL2 : ∀ n, MemLp (M n) 2 P) (n : ℕ) :
    Var[fun ω ↦ M n ω - M 0 ω; P] =
      ∑ k ∈ Finset.range n, Var[fun ω ↦ M (k + 1) ω - M k ω; P] := by
  simpa only [Nat.Ico_zero_eq_range] using
    martingale_variance_sub_eq_sum_increments hM hL2 (Nat.zero_le n)

/-- **Martingale Strong Law of Large Numbers (Kronecker–Kolmogorov Criterion)**: let `M` be a
square-integrable real-valued martingale on a finite measure space `(Ω, ℱ, P)` and let
`b : ℕ → ℝ` satisfy `0 < b 0`, `Monotone b`, and `Tendsto b atTop atTop`. If
`Summable (fun k ↦ Var[fun ω ↦ M (k + 1) ω - M k ω; P] / b k ^ 2)`, then `P`-almost surely
`Tendsto (fun n ↦ (b n)⁻¹ * (M n ω - M 0 ω)) atTop (𝓝 0)`. -/
theorem martingale_kronecker_strongLaw
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ P)
    (hL2 : ∀ n, MemLp (M n) 2 P) {b : ℕ → ℝ}
    (hb0 : 0 < b 0) (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop)
    (hsum : Summable (fun k ↦ Var[fun ω ↦ M (k + 1) ω - M k ω; P] / b k ^ 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (b n)⁻¹ * (M n ω - M 0 ω)) atTop (𝓝 0) := by
  let d : ℕ → Ω → ℝ := fun k ω ↦ M (k + 1) ω - M k ω
  have hd_cond : ∀ k, P[d k | ℱ k] =ᵐ[P] 0 := fun k ↦ by
    filter_upwards [condExp_sub (hM.integrable (k + 1)) (hM.integrable k) (ℱ k),
      hM.condExp_ae_eq (Nat.le_succ k),
      (condExp_of_stronglyMeasurable (ℱ.le k) (hM.stronglyAdapted k)
        (hM.integrable k)).eventuallyEq] with ω hsub h1 h2
    change P[M (k + 1) - M k | ℱ k] ω = 0; rw [hsub, Pi.sub_apply]; simp [h1, h2]
  have hd : IsMartingaleDifference d ℱ P := isMartingaleDifference_iff.mpr
    ⟨fun k ↦ (hM.stronglyAdapted (k + 1)).sub
        ((hM.stronglyAdapted k).mono (ℱ.mono (Nat.le_succ k))),
      fun k ↦ (hM.integrable (k + 1)).sub (hM.integrable k), hd_cond⟩
  let w : ℕ → Ω → ℝ := fun k _ ↦ (b k)⁻¹
  have hw_sm : StronglyAdapted ℱ w := fun _ ↦ stronglyMeasurable_const
  have hd_L2 : ∀ k, MemLp (d k) 2 P := fun k ↦ (hL2 (k + 1)).sub (hL2 k)
  have hw_L2 : ∀ k, MemLp (fun ω ↦ w k ω • d k ω) 2 P := fun k ↦ (hd_L2 k).const_mul (b k)⁻¹
  let Z : ℕ → Ω → ℝ := weightedNoiseSum w d
  have hZ_mart : Martingale Z ℱ P :=
    hd.martingale_weightedNoiseSum hw_sm fun k ↦ (hw_L2 k).integrable one_le_two
  set S : ℝ := ∑' k, Var[d k; P] / b k ^ 2
  have hZ_L1_bdd : ⨆ n, eLpNorm (Z n) 1 P < ∞ := by
    let R : ℝ≥0 := ((S + P.real Set.univ) / 2).toNNReal
    refine lt_of_le_of_lt (iSup_le (a := (R : ℝ≥0∞)) fun n ↦ ?_) ENNReal.coe_lt_top
    have hZ_L2 : MemLp (Z n) 2 P := memLp_weightedNoiseSum hw_L2 n
    have hZ_int := hZ_L2.integrable one_le_two
    have hZ_sq : Integrable (fun ω ↦ Z n ω ^ 2) P := by
      simpa only [Real.norm_eq_abs, sq_abs] using hZ_L2.integrable_norm_pow (by norm_num)
    have hsq_le : ∫ ω, Z n ω ^ 2 ∂P ≤ S := by
      have h1 : ∫ ω, Z n ω ^ 2 ∂P = ∑ k ∈ Finset.range n, Var[d k; P] / b k ^ 2 := by
        simpa only [Real.norm_eq_abs, sq_abs] using
          (hd.integral_norm_weightedNoiseSum_sq_eq hw_sm hw_L2 n).trans <|
            Finset.sum_congr rfl fun k _ ↦ by
              have hvar := variance_of_integral_eq_zero (hd_L2 k).aemeasurable
                (martingale_integral_sub_eq_zero hM k)
              dsimp only [w]; rw [integral_const_mul, hvar]
              simp only [Real.norm_eq_abs, sq_abs]; ring
      rw [h1]
      exact sum_le_hasSum _ (fun k _ ↦ div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hsum.hasSum
    have h_amgm : ∫ ω, ‖Z n ω‖ ∂P ≤ (S + P.real Set.univ) / 2 := by
      have h_add : Integrable (fun ω ↦ Z n ω ^ 2 + 1) P := hZ_sq.add (integrable_const 1)
      have hpt : ∀ ω, ‖Z n ω‖ ≤ (Z n ω ^ 2 + 1) / 2 := fun ω ↦ by
        rw [Real.norm_eq_abs]; linarith [sq_nonneg (|Z n ω| - 1), sq_abs (Z n ω)]
      refine (integral_mono hZ_int.norm (h_add.div_const 2) hpt).trans ?_
      rw [integral_div, integral_add hZ_sq (integrable_const 1)]
      simp only [integral_const, smul_eq_mul, mul_one]; linarith
    rw [eLpNorm_one_eq_lintegral_eNorm hZ_int.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hZ_int]
    exact (ENNReal.ofReal_le_ofReal h_amgm).trans
      (by rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (Real.le_coe_toNNReal _))
  filter_upwards [hZ_mart.submartingale.ae_tendsto_limitProcess hZ_L1_bdd] with ω hω
  have hsum_lim : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, d k ω / b k) atTop
      (𝓝 (ℱ.limitProcess Z P ω)) := hω.congr fun n ↦ by
    simp only [Z, weightedNoiseSum_def, w, smul_eq_mul, div_eq_mul_inv, mul_comm]
  refine (kronecker_tendsto_inv_mul_sum_range_zero hb0 hb_mono hb_top hsum_lim).congr fun n ↦ ?_
  rw [Finset.sum_range_sub (fun k ↦ M k ω) n]

end L2OrthogonalityAndKronecker

/-! ### 2. Lévy's Second Conditional Borel–Cantelli Lemma and Dubins–Freedman Ratio -/

section LevyConditionalBorelCantelli

private noncomputable def condEventProb {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (s : ℕ → Set Ω) (k : ℕ) : Ω → ℝ :=
  μ[(s (k + 1)).indicator (1 : Ω → ℝ) | ℱ k]

private noncomputable def cumCondEventProb {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (s : ℕ → Set Ω) (n : ℕ) : Ω → ℝ :=
  ∑ k ∈ Finset.range n, condEventProb ℱ μ s k

private lemma cumCondEventProb_apply {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (s : ℕ → Set Ω) (n : ℕ) (ω : Ω) :
    cumCondEventProb ℱ μ s n ω = ∑ k ∈ Finset.range n, condEventProb ℱ μ s k ω := by
  rw [cumCondEventProb, Finset.sum_apply]

private lemma cumCondEventProb_succ {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (s : ℕ → Set Ω) (n : ℕ) :
    cumCondEventProb ℱ μ s (n + 1) = cumCondEventProb ℱ μ s n + condEventProb ℱ μ s n := by
  rw [cumCondEventProb, Finset.sum_range_succ, ← cumCondEventProb]

private lemma condEventProb_nonneg_ae {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (s : ℕ → Set Ω) (k : ℕ) :
    0 ≤ᵐ[μ] condEventProb ℱ μ s k :=
  condExp_nonneg (ae_of_all _ fun _ ↦ Set.indicator_apply_nonneg fun _ ↦ zero_le_one)

private lemma condEventProb_le_one_ae {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {s : ℕ → Set Ω}
    (hs : ∀ n, MeasurableSet[ℱ n] (s n)) (k : ℕ) :
    condEventProb ℱ μ s k ≤ᵐ[μ] (1 : Ω → ℝ) := by
  have hind_int : Integrable ((s (k + 1)).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (ℱ.le (k + 1) _ (hs (k + 1)))
  have hle : (s (k + 1)).indicator (1 : Ω → ℝ) ≤ᵐ[μ] (fun _ ↦ (1 : ℝ)) :=
    ae_of_all _ fun ω ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω
  have hmono := condExp_mono (m := ℱ k) hind_int (integrable_const (1 : ℝ)) hle
  rwa [condExp_const (ℱ.le k) (1 : ℝ)] at hmono

private lemma mem_limsup_iff_not_summable_indicator {Ω : Type*} (A : ℕ → Set Ω) (ω : Ω) :
    ω ∈ limsup A atTop ↔ ¬ Summable (fun n ↦ (A (n + 1)).indicator (1 : Ω → ℝ) ω) := by
  rw [mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
  constructor
  · intro hfreq hsum
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hsum.tendsto_atTop_zero.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2))
    obtain ⟨m, hm_ge, hm_mem⟩ := hfreq (N + 1)
    have hlt := hN (m - 1) (by omega)
    rw [show (m - 1) + 1 = m by omega, Set.indicator_of_mem hm_mem, Pi.one_apply] at hlt
    norm_num at hlt
  · intro hnsum N
    by_contra! hnot
    refine hnsum (summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ ?_)
    rw [Finset.mem_range, not_lt] at hn
    exact Set.indicator_of_notMem (hnot (n + 1) (by omega)) _

private lemma not_summable_iff_tsum_ofReal_eq_top {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    ¬ Summable f ↔ (∑' n : ℕ, ENNReal.ofReal (f n)) = ⊤ := by
  let g : ℕ → ℝ≥0 := fun n ↦ ⟨f n, hf n⟩
  have hcoe : (fun n ↦ ENNReal.ofReal (f n)) = fun n ↦ (g n : ℝ≥0∞) := by
    ext n; exact ENNReal.ofReal_eq_coe_nnreal (hf n)
  rw [hcoe, ← not_iff_not, not_not, ← Ne.eq_def, ENNReal.tsum_coe_ne_top_iff_summable,
    ← NNReal.summable_coe]
  rfl

private lemma ae_mem_limsup_atTop_iff_not_summable_condEventProb
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {s : ℕ → Set Ω} (hs : ∀ n, MeasurableSet[ℱ n] (s n)) :
    ∀ᵐ ω ∂μ, ω ∈ limsup s atTop ↔ ¬ Summable (fun k ↦ condEventProb ℱ μ s k ω) := by
  filter_upwards [ae_mem_limsup_atTop_iff μ hs,
    ae_all_iff.mpr (condEventProb_nonneg_ae ℱ μ s)] with ω hlim hnn
  rw [hlim, not_summable_iff_tendsto_nat_atTop_of_nonneg hnn]; rfl

/-- **Lévy's Second Conditional Borel–Cantelli Lemma**: for an adapted sequence of events
`A : ℕ → Set Ω` on a finite measure space `(Ω, ℱ, μ)`, the event where `∑ 1_{A_{n+1}}` diverges
agrees `μ`-almost everywhere with the event where `∑ μ[1_{A_{n+1}} | ℱ_n]` diverges:
`{ω | ¬ Summable (fun n ↦ (A (n + 1)).indicator 1 ω)} =ᵐ[μ]
{ω | ¬ Summable (fun n ↦ μ[(A (n + 1)).indicator 1 | ℱ n] ω)}`. -/
theorem conditionalBorelCantelli_levy
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet[ℱ n] (A n)) :
    {ω | ¬ Summable (fun n ↦ (A (n + 1)).indicator (1 : Ω → ℝ) ω)} =ᵐ[μ]
      {ω | ¬ Summable (fun n ↦ μ[(A (n + 1)).indicator (1 : Ω → ℝ) | ℱ n] ω)} := by
  refine Filter.eventuallyEqSet_iff.mpr ?_
  filter_upwards [ae_mem_limsup_atTop_iff_not_summable_condEventProb (μ := μ) hA] with ω hω
  simp only [← mem_limsup_iff_not_summable_indicator A ω, hω, condEventProb]

/-- **Lévy's Second Conditional Borel–Cantelli Lemma (`ℝ≥0∞` Series Form)**: for an adapted
sequence of events `A : ℕ → Set Ω` on a finite measure space,
`{ω | (∑' n : ℕ, (A (n + 1)).indicator (1 : Ω → ℝ≥0∞) ω) = ⊤} =ᵐ[μ]
{ω | (∑' n : ℕ, ENNReal.ofReal (μ[(A (n + 1)).indicator (1 : Ω → ℝ) | ℱ n] ω)) = ⊤}`. -/
theorem conditionalBorelCantelli_levy_tsum_ennreal
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet[ℱ n] (A n)) :
    {ω | (∑' n : ℕ, (A (n + 1)).indicator (1 : Ω → ℝ≥0∞) ω) = ⊤} =ᵐ[μ]
      {ω | (∑' n : ℕ, ENNReal.ofReal (μ[(A (n + 1)).indicator (1 : Ω → ℝ) | ℱ n] ω)) = ⊤} := by
  have hlevy : ∀ᵐ ω ∂μ, ¬ Summable (fun n ↦ (A (n + 1)).indicator (1 : Ω → ℝ) ω) ↔
      ¬ Summable (fun n ↦ μ[(A (n + 1)).indicator (1 : Ω → ℝ) | ℱ n] ω) := by
    simpa only [Set.mem_ofPred_eq] using
      Filter.eventuallyEqSet_iff.mp (conditionalBorelCantelli_levy (μ := μ) hA)
  refine Filter.eventuallyEqSet_iff.mpr ?_
  filter_upwards [hlevy, ae_all_iff.mpr (condEventProb_nonneg_ae ℱ μ A)] with ω hiff hnn
  have hnn' : ∀ n, 0 ≤ μ[(A (n + 1)).indicator (1 : Ω → ℝ) | ℱ n] ω := hnn
  have hind_eq : ∀ n, (A (n + 1)).indicator (1 : Ω → ℝ≥0∞) ω =
      ENNReal.ofReal ((A (n + 1)).indicator (1 : Ω → ℝ) ω) := fun n ↦ by
    by_cases hmem : ω ∈ A (n + 1) <;> simp [hmem]
  simp_rw [hind_eq]
  rw [← not_summable_iff_tsum_ofReal_eq_top
    (fun n ↦ Set.indicator_apply_nonneg (s := A (n + 1)) (f := (1 : Ω → ℝ)) fun _ ↦ zero_le_one),
    ← not_summable_iff_tsum_ofReal_eq_top hnn']
  exact hiff

/-- **Lévy's Second Conditional Borel–Cantelli Lemma (`limsup` Set Equality)**:
`limsup A atTop =ᵐ[μ] {ω | ¬ Summable (fun n ↦ μ[(A (n + 1)).indicator 1 | ℱ n] ω)}`. -/
theorem conditionalBorelCantelli_levy_limsup
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet[ℱ n] (A n)) :
    limsup A atTop =ᵐ[μ]
      {ω | ¬ Summable (fun n ↦ μ[(A (n + 1)).indicator (1 : Ω → ℝ) | ℱ n] ω)} := by
  refine Filter.eventuallyEqSet_iff.mpr ?_
  filter_upwards [ae_mem_limsup_atTop_iff_not_summable_condEventProb (μ := μ) hA] with ω hω
  simpa only [Set.mem_ofPred_eq, condEventProb] using hω

/-- **Lévy's Second Conditional Borel–Cantelli Lemma (`limsup` to `ℝ≥0∞` `tsum = ⊤`)**:
`limsup A atTop =ᵐ[μ]
{ω | (∑' n : ℕ, ENNReal.ofReal (μ[(A (n + 1)).indicator 1 | ℱ n] ω)) = ⊤}`. -/
theorem conditionalBorelCantelli_levy_limsup_ennreal
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet[ℱ n] (A n)) :
    limsup A atTop =ᵐ[μ]
      {ω | (∑' n : ℕ, ENNReal.ofReal (μ[(A (n + 1)).indicator (1 : Ω → ℝ) | ℱ n] ω)) = ⊤} := by
  refine Filter.eventuallyEqSet_iff.mpr ?_
  filter_upwards [ae_mem_limsup_atTop_iff_not_summable_condEventProb (μ := μ) hA,
    ae_all_iff.mpr (condEventProb_nonneg_ae ℱ μ A)] with ω hω hnn
  rw [hω]
  exact not_summable_iff_tsum_ofReal_eq_top hnn

private noncomputable def invCumMaxProb {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (s : ℕ → Set Ω) (k : ℕ) (ω : Ω) : ℝ :=
  (1 + ∑ j ∈ Finset.range (k + 1), max 0 (condEventProb ℱ μ s j ω))⁻¹

private noncomputable def condEventIncrement {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (s : ℕ → Set Ω) (k : ℕ) (ω : Ω) : ℝ :=
  (s (k + 1)).indicator (1 : Ω → ℝ) ω - condEventProb ℱ μ s k ω

private noncomputable def weightedCondMartingale {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (s : ℕ → Set Ω) : ℕ → Ω → ℝ :=
  weightedNoiseSum (invCumMaxProb ℱ μ s) (condEventIncrement ℱ μ s)

private lemma stronglyMeasurable_inv_one_add_sum {Ω : Type*} (m : MeasurableSpace Ω)
    {k : ℕ} {f : ℕ → Ω → ℝ} (hf : ∀ j ∈ Finset.range k, StronglyMeasurable[m] (f j)) :
    StronglyMeasurable[m] (fun ω ↦ (1 + ∑ j ∈ Finset.range k, max 0 (f j ω))⁻¹) := by
  have hsum : Measurable (fun ω ↦ ∑ j ∈ Finset.range k, max 0 (f j ω)) :=
    Finset.measurable_sum _ fun j hj ↦ measurable_const.max (hf j hj).measurable
  exact (measurable_const.add hsum).inv.stronglyMeasurable

private lemma stronglyAdapted_invCumMaxProb {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (s : ℕ → Set Ω) :
    StronglyAdapted ℱ (invCumMaxProb ℱ μ s) := fun k ↦
  stronglyMeasurable_inv_one_add_sum (ℱ k) fun _ hj ↦
    stronglyMeasurable_condExp.mono (ℱ.mono (Finset.mem_range_succ_iff.mp hj))

private lemma invCumMaxProb_pos {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (s : ℕ → Set Ω) (k : ℕ) (ω : Ω) :
    0 < invCumMaxProb ℱ μ s k ω :=
  inv_pos.mpr (by
    have hnn : 0 ≤ ∑ j ∈ Finset.range (k + 1), max 0 (condEventProb ℱ μ s j ω) :=
      Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
    linarith)

private lemma invCumMaxProb_le_one {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (s : ℕ → Set Ω) (k : ℕ) (ω : Ω) :
    invCumMaxProb ℱ μ s k ω ≤ 1 :=
  inv_le_one_of_one_le₀ (by
    have hnn : 0 ≤ ∑ j ∈ Finset.range (k + 1), max 0 (condEventProb ℱ μ s j ω) :=
      Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
    linarith)

private lemma isMartingaleDifference_condEventIncrement {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {s : ℕ → Set Ω}
    (hs : ∀ n, MeasurableSet[ℱ n] (s n)) :
    IsMartingaleDifference (condEventIncrement ℱ μ s) ℱ μ := by
  have hind_int : ∀ k, Integrable ((s (k + 1)).indicator (1 : Ω → ℝ)) μ := fun k ↦
    (integrable_const (1 : ℝ)).indicator (ℱ.le (k + 1) _ (hs (k + 1)))
  refine isMartingaleDifference_iff.mpr
    ⟨fun k ↦ (stronglyMeasurable_one.indicator (hs (k + 1))).sub
        (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ k))),
      fun k ↦ (hind_int k).sub integrable_condExp, fun k ↦ ?_⟩
  change μ[(s (k + 1)).indicator (1 : Ω → ℝ) - condEventProb ℱ μ s k | ℱ k] =ᵐ[μ] 0
  refine (condExp_sub (hind_int k) integrable_condExp (ℱ k)).trans ?_
  have hce : μ[condEventProb ℱ μ s k | ℱ k] = condEventProb ℱ μ s k :=
    condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp integrable_condExp
  exact ae_of_all _ fun ω ↦ by
    rw [Pi.sub_apply, Pi.zero_apply]
    change condEventProb ℱ μ s k ω - μ[condEventProb ℱ μ s k | ℱ k] ω = 0
    rw [hce, sub_self]

private lemma condEventIncrement_abs_le_ae {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {s : ℕ → Set Ω}
    (hs : ∀ n, MeasurableSet[ℱ n] (s n)) (k : ℕ) :
    ∀ᵐ ω ∂μ, |condEventIncrement ℱ μ s k ω| ≤ 1 := by
  filter_upwards [condEventProb_nonneg_ae ℱ μ s k,
    condEventProb_le_one_ae (ℱ := ℱ) (μ := μ) hs k] with ω h0 h1
  simp only [Pi.zero_apply, Pi.one_apply] at h0 h1
  rw [condEventIncrement, abs_le]
  by_cases hmem : ω ∈ s (k + 1) <;>
    simp only [Set.indicator, hmem, ↓reduceIte, Pi.one_apply] <;>
    exact ⟨by linarith, by linarith⟩

private lemma memLp_two_weightedStep {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {s : ℕ → Set Ω}
    (hs : ∀ n, MeasurableSet[ℱ n] (s n)) (k : ℕ) :
    MemLp (fun ω ↦ invCumMaxProb ℱ μ s k ω • condEventIncrement ℱ μ s k ω) 2 μ := by
  have hd_sm : StronglyMeasurable[ℱ (k + 1)] (condEventIncrement ℱ μ s k) :=
    (isMartingaleDifference_condEventIncrement (μ := μ) hs).stronglyMeasurable_succ k
  have hmeas : StronglyMeasurable
      (fun ω ↦ invCumMaxProb ℱ μ s k ω • condEventIncrement ℱ μ s k ω) :=
    (((stronglyAdapted_invCumMaxProb ℱ μ s k).mono (ℱ.mono (Nat.le_succ k))).smul hd_sm).mono
      (ℱ.le (k + 1))
  refine MemLp.of_bound hmeas.aestronglyMeasurable 1 ?_
  filter_upwards [condEventIncrement_abs_le_ae hs k] with ω hω
  rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (invCumMaxProb_pos ℱ μ s k ω)]
  exact (mul_le_mul_of_nonneg_right (invCumMaxProb_le_one ℱ μ s k ω) (abs_nonneg _)).trans
    (by rwa [one_mul])

private lemma sum_maxProb_div_sq_le_one (p : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n,
        max 0 (p k) / (1 + ∑ j ∈ Finset.range (k + 1), max 0 (p j)) ^ 2 ≤ 1 := by
  let A : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range m, max 0 (p j)
  have hA_nn : ∀ m, 0 ≤ A m := fun m ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
  have hstep : ∀ k ∈ Finset.range n,
      max 0 (p k) / (1 + A (k + 1)) ^ 2 ≤ (1 + A k)⁻¹ - (1 + A (k + 1))⁻¹ := fun k _ ↦ by
    have hAk : 0 < 1 + A k := by linarith [hA_nn k]
    have hAk1_eq : 1 + A (k + 1) = 1 + A k + max 0 (p k) := by
      simp only [A, Finset.sum_range_succ]; ring
    have hp0 : 0 ≤ max 0 (p k) := le_max_left 0 _
    have hAk1 : 0 < 1 + A (k + 1) := by linarith
    have hdiff : (1 + A k)⁻¹ - (1 + A (k + 1))⁻¹ =
        max 0 (p k) / ((1 + A k) * (1 + A (k + 1))) := by
      field_simp [hAk.ne', hAk1.ne']; linarith
    rw [hdiff]
    exact div_le_div_of_nonneg_left hp0 (mul_pos hAk hAk1) (by nlinarith)
  calc ∑ k ∈ Finset.range n, max 0 (p k) / (1 + A (k + 1)) ^ 2
      ≤ ∑ k ∈ Finset.range n, ((1 + A k)⁻¹ - (1 + A (k + 1))⁻¹) := Finset.sum_le_sum hstep
    _ = (1 + A 0)⁻¹ - (1 + A n)⁻¹ := by
        simpa only [sub_eq_add_neg] using Finset.sum_range_sub' (fun k ↦ (1 + A k)⁻¹) n
    _ ≤ 1 := by
        have : 0 ≤ (1 + A n)⁻¹ := inv_nonneg.mpr (by linarith [hA_nn n])
        simp only [A, Finset.range_zero, Finset.sum_empty, add_zero, inv_one]; linarith

private lemma stronglyMeasurable_max_zero_mul_sq {Ω : Type*} (m : MeasurableSpace Ω)
    {f g : Ω → ℝ} (hf : StronglyMeasurable[m] f) (hg : StronglyMeasurable[m] g) :
    StronglyMeasurable[m] (fun ω ↦ max 0 (f ω) * g ω ^ 2) :=
  ((measurable_const.max hf.measurable).mul (hg.measurable.pow_const 2)).stronglyMeasurable

private lemma integrable_maxProb_div_sq {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {s : ℕ → Set Ω} (k : ℕ) :
    Integrable
      (fun ω ↦ max 0 (condEventProb ℱ μ s k ω) /
        (1 + ∑ j ∈ Finset.range (k + 1), max 0 (condEventProb ℱ μ s j ω)) ^ 2) μ := by
  have heq : (fun ω ↦ max 0 (condEventProb ℱ μ s k ω) /
      (1 + ∑ j ∈ Finset.range (k + 1), max 0 (condEventProb ℱ μ s j ω)) ^ 2) =
    fun ω ↦ max 0 (condEventProb ℱ μ s k ω) * invCumMaxProb ℱ μ s k ω ^ 2 := by
    ext ω; simp only [invCumMaxProb, div_eq_mul_inv, inv_pow]
  have hmeas_Fk : StronglyMeasurable[ℱ k]
      (fun ω ↦ max 0 (condEventProb ℱ μ s k ω) /
        (1 + ∑ j ∈ Finset.range (k + 1), max 0 (condEventProb ℱ μ s j ω)) ^ 2) :=
    heq ▸ stronglyMeasurable_max_zero_mul_sq (ℱ k) stronglyMeasurable_condExp
      (stronglyAdapted_invCumMaxProb ℱ μ s k)
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (hmeas_Fk.mono (ℱ.le k)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (le_max_left 0 _) (sq_nonneg _))]
  exact (Finset.single_le_sum (fun i _ ↦ div_nonneg (le_max_left 0 _) (sq_nonneg _))
    (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
      (sum_maxProb_div_sq_le_one (fun j ↦ condEventProb ℱ μ s j ω) (k + 1))

private lemma condExp_sq_condEventIncrement_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {s : ℕ → Set Ω}
    (hs : ∀ n, MeasurableSet[ℱ n] (s n)) (k : ℕ) :
    μ[fun ω ↦ condEventIncrement ℱ μ s k ω ^ 2 | ℱ k] ≤ᵐ[μ]
      fun ω ↦ max 0 (condEventProb ℱ μ s k ω) := by
  have hind_int : Integrable ((s (k + 1)).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator (ℱ.le (k + 1) _ (hs (k + 1)))
  have hpk_L2 : MemLp (condEventProb ℱ μ s k) 2 μ := by
    refine MemLp.of_bound (stronglyMeasurable_condExp.mono (ℱ.le k)).aestronglyMeasurable 1 ?_
    filter_upwards [condEventProb_nonneg_ae ℱ μ s k,
      condEventProb_le_one_ae (ℱ := ℱ) (μ := μ) hs k] with ω h0 h1
    simp only [Pi.zero_apply, Pi.one_apply] at h0 h1
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, h1⟩
  have hpk_sq_int : Integrable (fun ω ↦ condEventProb ℱ μ s k ω ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hpk_L2.integrable_norm_pow (by norm_num)
  have hprod_int : Integrable (condEventProb ℱ μ s k * (s (k + 1)).indicator (1 : Ω → ℝ)) μ :=
    hpk_L2.integrable_mul (MemLp.indicator (ℱ.le (k + 1) _ (hs (k + 1))).nullMeasurableSet
      (memLp_const (1 : ℝ) : MemLp _ 2 μ))
  have hexpand : (fun ω ↦ condEventIncrement ℱ μ s k ω ^ 2) =
      ((s (k + 1)).indicator (1 : Ω → ℝ) -
        (2 : ℝ) • (condEventProb ℱ μ s k * (s (k + 1)).indicator (1 : Ω → ℝ))) +
        fun ω ↦ condEventProb ℱ μ s k ω ^ 2 := by
    ext ω; simp only [condEventIncrement, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hm : ω ∈ s (k + 1) <;> simp [hm]; ring
  rw [hexpand]
  have hce5 : μ[fun ω ↦ condEventProb ℱ μ s k ω ^ 2 | ℱ k] =
      fun ω ↦ condEventProb ℱ μ s k ω ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le k) (stronglyMeasurable_condExp.pow 2) hpk_sq_int
  filter_upwards [condExp_add (hind_int.sub (hprod_int.smul (2 : ℝ))) hpk_sq_int (ℱ k),
    condExp_sub hind_int (hprod_int.smul (2 : ℝ)) (ℱ k),
    condExp_smul (μ := μ) (2 : ℝ)
      (condEventProb ℱ μ s k * (s (k + 1)).indicator (1 : Ω → ℝ)) (ℱ k),
    condExp_mul_of_stronglyMeasurable_left (m := ℱ k) stronglyMeasurable_condExp
      hprod_int hind_int] with ω e1 e2 e3 e4
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at e1 e2 e3 e4
  rw [hce5] at e1
  have hpk_def : μ[(s (k + 1)).indicator (1 : Ω → ℝ) | ℱ k] ω = condEventProb ℱ μ s k ω := rfl
  have hprod_def : μ[condEventProb ℱ μ s k * (s (k + 1)).indicator (1 : Ω → ℝ) | ℱ k] ω =
      condEventProb ℱ μ s k ω ^ 2 := by
    change μ[μ[(s (k + 1)).indicator (1 : Ω → ℝ) | ℱ k] *
      (s (k + 1)).indicator (1 : Ω → ℝ) | ℱ k] ω = condEventProb ℱ μ s k ω ^ 2
    rw [e4, hpk_def, sq]
  have hval : μ[((s (k + 1)).indicator (1 : Ω → ℝ) -
        (2 : ℝ) • (condEventProb ℱ μ s k * (s (k + 1)).indicator (1 : Ω → ℝ))) +
        (fun ω ↦ condEventProb ℱ μ s k ω ^ 2) | ℱ k] ω =
      condEventProb ℱ μ s k ω - condEventProb ℱ μ s k ω ^ 2 := by
    rw [e1, e2, e3, hpk_def, hprod_def]; dsimp only; ring
  rw [hval]
  exact (sub_le_self _ (sq_nonneg _)).trans (le_max_right 0 _)

private lemma integral_sq_weightedCondMartingale_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {s : ℕ → Set Ω}
    (hs : ∀ n, MeasurableSet[ℱ n] (s n)) (n : ℕ) :
    ∫ ω, weightedCondMartingale ℱ μ s n ω ^ 2 ∂μ ≤ μ.real Set.univ := by
  have hd := isMartingaleDifference_condEventIncrement (μ := μ) hs
  have hsq_eq : ∫ ω, weightedCondMartingale ℱ μ s n ω ^ 2 ∂μ =
      ∑ k ∈ Finset.range n,
        ∫ ω, invCumMaxProb ℱ μ s k ω ^ 2 * condEventIncrement ℱ μ s k ω ^ 2 ∂μ := by
    simpa only [weightedCondMartingale, Real.norm_eq_abs, sq_abs] using
      hd.integral_norm_weightedNoiseSum_sq_eq (stronglyAdapted_invCumMaxProb ℱ μ s)
        (memLp_two_weightedStep (μ := μ) hs) n
  rw [hsq_eq]
  have hterm_le : ∀ k ∈ Finset.range n,
      ∫ ω, invCumMaxProb ℱ μ s k ω ^ 2 * condEventIncrement ℱ μ s k ω ^ 2 ∂μ ≤
        ∫ ω, max 0 (condEventProb ℱ μ s k ω) /
          (1 + ∑ j ∈ Finset.range (k + 1), max 0 (condEventProb ℱ μ s j ω)) ^ 2 ∂μ := by
    intro k _
    have hd_sq_int : Integrable (fun ω ↦ condEventIncrement ℱ μ s k ω ^ 2) μ := by
      have hd_L2 : MemLp (condEventIncrement ℱ μ s k) 2 μ :=
        MemLp.of_bound ((hd.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable
          1 (by filter_upwards [condEventIncrement_abs_le_ae hs k] with ω hω; simpa using hω)
      simpa only [Real.norm_eq_abs, sq_abs] using hd_L2.integrable_norm_pow (by norm_num)
    let v2 : Ω → ℝ := fun ω ↦ invCumMaxProb ℱ μ s k ω ^ 2
    let d2 : Ω → ℝ := fun ω ↦ condEventIncrement ℱ μ s k ω ^ 2
    have hstep_sq_int : Integrable (v2 * d2) μ := by
      have h1 : Integrable
          (fun ω ↦ (invCumMaxProb ℱ μ s k ω • condEventIncrement ℱ μ s k ω) ^ 2) μ := by
        simpa only [Real.norm_eq_abs, sq_abs] using
          (memLp_two_weightedStep (ℱ := ℱ) (μ := μ) hs k).integrable_norm_pow (by norm_num)
      exact h1.congr (ae_of_all _ fun ω ↦ by simp only [Pi.mul_apply, smul_eq_mul, v2, d2]; ring)
    have hv2_meas : StronglyMeasurable[ℱ k] v2 := (stronglyAdapted_invCumMaxProb ℱ μ s k).pow 2
    have hpull := condExp_mul_of_stronglyMeasurable_left hv2_meas hstep_sq_int hd_sq_int
    change ∫ ω, (v2 * d2) ω ∂μ ≤ _
    rw [← integral_condExp (ℱ.le k)]
    change ∫ ω, μ[v2 * d2 | ℱ k] ω ∂μ ≤ _
    rw [integral_congr_ae hpull]
    refine integral_mono_ae (integrable_condExp.congr hpull) (integrable_maxProb_div_sq k) ?_
    filter_upwards [condExp_sq_condEventIncrement_le hs k] with ω hω
    simp only [Pi.mul_apply, v2, invCumMaxProb, inv_pow, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hω (inv_nonneg.mpr (sq_nonneg _))
  refine (Finset.sum_le_sum hterm_le).trans ?_
  rw [← integral_finsetSum _ fun k _ ↦ integrable_maxProb_div_sq k]
  refine (integral_mono (integrable_finsetSum _ fun k _ ↦ integrable_maxProb_div_sq k)
    (integrable_const 1) fun ω ↦
      sum_maxProb_div_sq_le_one (fun j ↦ condEventProb ℱ μ s j ω) n).trans_eq ?_
  simp

private lemma iSup_eLpNorm_one_weightedCondMartingale_lt_top {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ] {s : ℕ → Set Ω}
    (hs : ∀ n, MeasurableSet[ℱ n] (s n)) :
    ⨆ n, eLpNorm (weightedCondMartingale ℱ μ s n) 1 μ < ∞ := by
  refine lt_of_le_of_lt (iSup_le (a := (↑(μ.real Set.univ).toNNReal : ℝ≥0∞)) fun n ↦ ?_)
    ENNReal.coe_lt_top
  have hL2 : MemLp (weightedCondMartingale ℱ μ s n) 2 μ :=
    memLp_weightedNoiseSum (memLp_two_weightedStep (μ := μ) hs) n
  have h_int := hL2.integrable one_le_two
  have h_sq_int : Integrable (fun ω ↦ weightedCondMartingale ℱ μ s n ω ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hL2.integrable_norm_pow (by norm_num)
  have h_amgm : ∫ ω, ‖weightedCondMartingale ℱ μ s n ω‖ ∂μ ≤ μ.real Set.univ := by
    refine (integral_mono h_int.norm ((h_sq_int.add (integrable_const 1)).div_const 2)
      fun ω ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
        linarith [sq_nonneg (|weightedCondMartingale ℱ μ s n ω| - 1),
          sq_abs (weightedCondMartingale ℱ μ s n ω)]).trans ?_
    rw [integral_div]; dsimp only [Pi.add_apply]; rw [integral_add h_sq_int (integrable_const 1)]
    simp only [integral_const, smul_eq_mul, mul_one]
    linarith [integral_sq_weightedCondMartingale_le (ℱ := ℱ) (μ := μ) hs n]
  rw [eLpNorm_one_eq_lintegral_eNorm h_int.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm h_int,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ measureReal_nonneg]
  exact ENNReal.ofReal_le_ofReal h_amgm

private lemma ae_tendsto_process_div_cumCondEventProb_of_tendsto_atTop
    {Ω : Type*} {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsFiniteMeasure μ]
    {s : ℕ → Set Ω} (hs : ∀ n, MeasurableSet[ℱ n] (s n)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ cumCondEventProb ℱ μ s n ω) atTop atTop →
      Tendsto (fun n ↦ BorelCantelli.process s n ω / cumCondEventProb ℱ μ s n ω)
        atTop (𝓝 1) := by
  have hmart : Martingale (weightedCondMartingale ℱ μ s) ℱ μ :=
    (isMartingaleDifference_condEventIncrement (μ := μ) hs).martingale_weightedNoiseSum
      (stronglyAdapted_invCumMaxProb ℱ μ s)
      fun k ↦ (memLp_two_weightedStep (μ := μ) hs k).integrable one_le_two
  have hconv : ∀ᵐ ω ∂μ, ∃ c : ℝ,
      Tendsto (fun n ↦ weightedCondMartingale ℱ μ s n ω) atTop (𝓝 c) :=
    hmart.submartingale.exists_ae_tendsto_of_bdd
      (iSup_eLpNorm_one_weightedCondMartingale_lt_top hs)
  filter_upwards [ae_all_iff.mpr (condEventProb_nonneg_ae ℱ μ s), hconv] with ω hnn ⟨c, hc⟩ hA_top
  let x : ℕ → ℝ := fun k ↦ (s (k + 1)).indicator (1 : Ω → ℝ) ω - condEventProb ℱ μ s k ω
  let b : ℕ → ℝ := fun k ↦ 1 + cumCondEventProb ℱ μ s (k + 1) ω
  have hmax_eq : ∀ j, max 0 (condEventProb ℱ μ s j ω) = condEventProb ℱ μ s j ω :=
    fun j ↦ max_eq_right (hnn j)
  have hb0 : 0 < b 0 := by
    simp only [b, zero_add, cumCondEventProb_apply, Finset.range_one, Finset.sum_singleton]
    linarith [show 0 ≤ condEventProb ℱ μ s 0 ω from hnn 0]
  have hb_mono : Monotone b := monotone_nat_of_le_succ fun k ↦ by
    simp only [b, cumCondEventProb_succ, Pi.add_apply]
    linarith [show 0 ≤ condEventProb ℱ μ s (k + 1) ω from hnn (k + 1)]
  have hb_top : Tendsto b atTop atTop :=
    tendsto_const_nhds.add_atTop (hA_top.comp (tendsto_add_atTop_nat 1))
  have hu : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, x k / b k) atTop (𝓝 c) := hc.congr fun n ↦ by
    simp only [weightedCondMartingale, weightedNoiseSum_def, invCumMaxProb, condEventIncrement,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [x, b, cumCondEventProb_apply, hmax_eq, div_eq_inv_mul]
  have hkron := kronecker_tendsto_inv_mul_sum_range_succ_zero hb0 hb_mono hb_top hu
  have hdiff : Tendsto
      (fun n ↦ (BorelCantelli.process s n ω - cumCondEventProb ℱ μ s n ω) /
        (1 + cumCondEventProb ℱ μ s n ω)) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact hkron.congr fun n ↦ by
      simp only [x, b, Finset.sum_sub_distrib, BorelCantelli.process, Finset.sum_apply,
        cumCondEventProb_apply, div_eq_inv_mul]
  have hfac : Tendsto
      (fun n ↦ (1 + cumCondEventProb ℱ μ s n ω) / cumCondEventProb ℱ μ s n ω) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ (cumCondEventProb ℱ μ s n ω)⁻¹ + 1) atTop (𝓝 1) := by
      simpa using (tendsto_inv_atTop_zero.comp hA_top).add tendsto_const_nhds
    refine h1.congr' ?_
    filter_upwards [hA_top.eventually_gt_atTop 0] with n hn
    field_simp [hn.ne']
  have hprod := (hdiff.mul hfac).add (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_mul, zero_add] at hprod
  refine hprod.congr' ?_
  filter_upwards [hA_top.eventually_gt_atTop 0] with n hn
  have h1An_ne : 1 + cumCondEventProb ℱ μ s n ω ≠ 0 := by linarith
  field_simp [hn.ne', h1An_ne]; ring

/-- **Lévy–Dubins–Freedman Quantitative Conditional Borel–Cantelli Ratio Theorem**: on a finite
measure space, almost everywhere on the divergence locus
`{ω | ¬ Summable (fun n ↦ μ[(A (n + 1)).indicator 1 | ℱ n] ω)}`, the empirical hit count ratio
`(∑ k ∈ Finset.range n, (A (k + 1)).indicator 1 ω) /
(∑ k ∈ Finset.range n, μ[(A (k + 1)).indicator 1 | ℱ k] ω)` converges to `1` as `n → ∞`. -/
theorem conditionalBorelCantelli_levy_ratio
    {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m0} {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet[ℱ n] (A n)) :
    ∀ᵐ ω ∂μ, ¬ Summable (fun n ↦ μ[(A (n + 1)).indicator (1 : Ω → ℝ) | ℱ n] ω) →
      Tendsto (fun n ↦
        (∑ k ∈ Finset.range n, (A (k + 1)).indicator (1 : Ω → ℝ) ω) /
          (∑ k ∈ Finset.range n, μ[(A (k + 1)).indicator (1 : Ω → ℝ) | ℱ k] ω))
        atTop (𝓝 1) := by
  filter_upwards [ae_all_iff.mpr (condEventProb_nonneg_ae ℱ μ A),
    ae_tendsto_process_div_cumCondEventProb_of_tendsto_atTop (ℱ := ℱ) (μ := μ) hA]
    with ω hnn hrat hnsum
  have htop : Tendsto (fun n ↦ cumCondEventProb ℱ μ A n ω) atTop atTop := by
    simpa only [cumCondEventProb_apply] using
      (not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).mp hnsum
  simpa only [condEventProb, cumCondEventProb_apply, BorelCantelli.process,
    Finset.sum_apply] using hrat htop

end LevyConditionalBorelCantelli

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private noncomputable def rademacherCoord (k : ℕ) (ω : ℕ → Bool) : ℝ :=
  if ω k then 1 else -1

private lemma stronglyMeasurable_rademacherCoord (k : ℕ) :
    StronglyMeasurable (rademacherCoord k) :=
  (Measurable.ite (measurableSet_eq_fun (measurable_pi_apply k) measurable_const)
    measurable_const measurable_const).stronglyMeasurable

/-- **Kronecker Martingale SLLN Sharpness Witness**: on the infinite fair coin-toss product space
`Ω = ℕ → Bool`, there exists a probability measure `P`, a filtration `ℱ`, and a square-integrable
martingale `M` (`M 0 = 0`, `M 1 (fun _ ↦ true) ≠ M 1 (fun _ ↦ false)`) whose increment variances
satisfy `Var[ΔM_k; P] = 1` for all `k` (so `∑ Var[ΔM_k; P]` diverges), while for `b k = k + 1`
the weighted series `∑ Var[ΔM_k; P] / b k ^ 2` converges and `(b n)⁻¹ * (M n ω - M 0 ω) → 0`
`P`-almost surely. -/
theorem exists_nontrivial_martingale_kronecker_strongLaw :
    ∃ (P : Measure (ℕ → Bool)) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
      (M : ℕ → (ℕ → Bool) → ℝ) (b : ℕ → ℝ),
      IsProbabilityMeasure P ∧ Martingale M ℱ P ∧ (∀ n, MemLp (M n) 2 P) ∧
        M 1 (fun _ ↦ true) ≠ M 1 (fun _ ↦ false) ∧
        (∀ k, Var[fun ω ↦ M (k + 1) ω - M k ω; P] = 1) ∧
        ¬ Summable (fun k ↦ Var[fun ω ↦ M (k + 1) ω - M k ω; P]) ∧
        0 < b 0 ∧ Monotone b ∧ Tendsto b atTop atTop ∧
        Summable (fun k ↦ Var[fun ω ↦ M (k + 1) ω - M k ω; P] / b k ^ 2) ∧
        ∀ᵐ ω ∂P, Tendsto (fun n ↦ (b n)⁻¹ * (M n ω - M 0 ω)) atTop (𝓝 0) := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let μ₀ : Measure Bool := bernoulliMeasure true false p
  let P : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ ↦ μ₀
  let ξ : ℕ → (ℕ → Bool) → ℝ := rademacherCoord
  have hξ_sm : ∀ k, StronglyMeasurable (ξ k) := stronglyMeasurable_rademacherCoord
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) := Filtration.natural ξ hξ_sm
  let M : ℕ → (ℕ → Bool) → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, ξ (k + 1) ω
  let b : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hindep : iIndepFun ξ P :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi fun _ ↦ μ₀).comp
      (fun _ b ↦ if b then (1 : ℝ) else -1)
      fun _ ↦ Measurable.ite (measurableSet_singleton true) measurable_const measurable_const
  have hξ_memLp : ∀ k, MemLp (ξ k) 2 P := fun k ↦
    MemLp.of_bound (hξ_sm k).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      cases h : ω k <;> simp [ξ, rademacherCoord, h])
  have hξ_int : ∀ k, Integrable (ξ k) P := fun k ↦ (hξ_memLp k).integrable one_le_two
  have hξ_mean : ∀ k, ∫ ω, ξ k ω ∂P = 0 := fun k ↦ by
    have hmap := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ₀) k).map_eq
    have hcomp : ∫ ω, ξ k ω ∂P = ∫ x : Bool, (if x then (1 : ℝ) else -1) ∂μ₀ := by
      rw [← hmap, integral_map (measurable_pi_apply k).aemeasurable
        (Measurable.ite (measurableSet_singleton true) measurable_const
          measurable_const).aestronglyMeasurable]; rfl
    rw [hcomp]; dsimp only [μ₀]; rw [integral_bernoulliMeasure]
    simp only [↓reduceIte, Bool.false_eq_true, smul_eq_mul, p]; norm_num
  have hM_adp : StronglyAdapted ℱ M := fun n ↦
    Finset.stronglyMeasurable_fun_sum (Finset.range n) fun k hk ↦
      (Filtration.stronglyAdapted_natural hξ_sm (k + 1)).mono (ℱ.mono (Finset.mem_range.mp hk))
  have hM_int : ∀ n, Integrable (M n) P :=
    fun n ↦ integrable_finsetSum (Finset.range n) fun k _ ↦ hξ_int (k + 1)
  have hM_mart : Martingale M ℱ P := by
    refine martingale_nat hM_adp hM_int fun n ↦ ?_
    rw [show M (n + 1) = M n + ξ (n + 1) from by ext ω; simp [M, Finset.sum_range_succ]]
    filter_upwards [condExp_add (hM_int n) (hξ_int (n + 1)) (ℱ n),
      (condExp_of_stronglyMeasurable (ℱ.le n) (hM_adp n) (hM_int n)).eventuallyEq,
      ProbabilityTheory.iIndepFun.condExp_natural_ae_eq_of_lt hξ_sm hindep
        (Nat.lt_succ_self n)] with ω hadd h1 h2
    change M n ω = P[M n + ξ (n + 1) | ℱ n] ω
    rw [hadd, Pi.add_apply, h1, h2, hξ_mean (n + 1), add_zero]
  have hM_L2 : ∀ n, MemLp (M n) 2 P :=
    fun n ↦ memLp_finsetSum (Finset.range n) fun k _ ↦ hξ_memLp (k + 1)
  have hne : M 1 (fun _ ↦ true) ≠ M 1 (fun _ ↦ false) := by
    simp [M, ξ, rademacherCoord]; norm_num
  have hvar : ∀ k, Var[fun ω ↦ M (k + 1) ω - M k ω; P] = 1 := fun k ↦ by
    have hdiff : (fun ω ↦ M (k + 1) ω - M k ω) = ξ (k + 1) := by
      ext ω; simp [M, Finset.sum_range_succ]
    rw [hdiff, variance_of_integral_eq_zero (hξ_memLp (k + 1)).aemeasurable (hξ_mean (k + 1))]
    simp [show ∀ ω, ξ (k + 1) ω ^ 2 = 1 from fun ω ↦ by
      cases h : ω (k + 1) <;> simp [ξ, rademacherCoord, h]]
  have hnot_sum : ¬ Summable (fun k ↦ Var[fun ω ↦ M (k + 1) ω - M k ω; P]) := by
    simp_rw [hvar]; intro hsum
    have h0 := hsum.tendsto_atTop_zero; rw [tendsto_const_nhds_iff] at h0; norm_num at h0
  have hb0 : 0 < b 0 := by norm_num [b]
  have hb_mono : Monotone b := fun _ _ hij ↦ by dsimp [b]; exact_mod_cast Nat.add_le_add_right hij 1
  have hb_top : Tendsto b atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hsum_div : Summable (fun k ↦ Var[fun ω ↦ M (k + 1) ω - M k ω; P] / b k ^ 2) := by
    simp_rw [hvar, b]
    exact ((Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective Nat.succ_injective).congr
      fun k ↦ by simp [one_div]
  exact ⟨P, ℱ, M, b, inferInstance, hM_mart, hM_L2, hne, hvar, hnot_sum, hb0, hb_mono,
    hb_top, hsum_div, martingale_kronecker_strongLaw hM_mart hM_L2 hb0 hb_mono hb_top hsum_div⟩

/-- **Conditional Borel–Cantelli Regime-Separation Witness**: on `Bool` under the fair Bernoulli
measure and constant discrete filtration, there exists an adapted event sequence `A` exhibiting
strictly nontrivial pathwise dichotomy: both the indicator divergence set and the conditional
probability divergence set equal `{true}` (measure `1 / 2`), the empirical-to-compensator ratio
equals `1` on `{true}` for `n ≥ 1`, and both sums vanish identically on `{false}`. -/
theorem exists_conditionalBorelCantelli_regime_separation :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (A : ℕ → Set Bool),
      IsProbabilityMeasure μ ∧ (∀ n, MeasurableSet[ℱ n] (A n)) ∧
        {ω | ¬ Summable (fun n ↦ (A (n + 1)).indicator (1 : Bool → ℝ) ω)} = {true} ∧
        {ω | ¬ Summable (fun n ↦ μ[(A (n + 1)).indicator (1 : Bool → ℝ) | ℱ n] ω)} = {true} ∧
        μ.real {ω | ¬ Summable (fun n ↦ μ[(A (n + 1)).indicator (1 : Bool → ℝ) | ℱ n] ω)} =
          1 / 2 ∧
        (∀ n ≥ 1,
          (∑ k ∈ Finset.range n, (A (k + 1)).indicator (1 : Bool → ℝ) true) /
            (∑ k ∈ Finset.range n, μ[(A (k + 1)).indicator (1 : Bool → ℝ) | ℱ k] true) = 1) ∧
        (∀ n,
          (∑ k ∈ Finset.range n, (A (k + 1)).indicator (1 : Bool → ℝ) false) = 0 ∧
            (∑ k ∈ Finset.range n, μ[(A (k + 1)).indicator (1 : Bool → ℝ) | ℱ k] false) = 0) := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let μ : Measure Bool := bernoulliMeasure true false p
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) := Filtration.const ℕ ⊤ le_rfl
  let A : ℕ → Set Bool := fun _ ↦ {true}
  have hmeas : ∀ n, MeasurableSet[ℱ n] (A n) := fun _ ↦ trivial
  have hcond : ∀ k, μ[(A (k + 1)).indicator (1 : Bool → ℝ) | ℱ k] =
      (A (k + 1)).indicator (1 : Bool → ℝ) := fun k ↦
    condExp_of_stronglyMeasurable (ℱ.le k) (stronglyMeasurable_one.indicator (hmeas (k + 1)))
      ((integrable_const (1 : ℝ)).indicator (ℱ.le (k + 1) _ (hmeas (k + 1))))
  have hlocus : {ω | ¬ Summable (fun n ↦ (A (n + 1)).indicator (1 : Bool → ℝ) ω)} = {true} := by
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    cases b with
    | false => simp [A, summable_zero]
    | true =>
      simp only [A, Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, iff_true]
      intro hsum
      have h0 := hsum.tendsto_atTop_zero; rw [tendsto_const_nhds_iff] at h0; norm_num at h0
  have hcond_locus :
      {ω | ¬ Summable (fun n ↦ μ[(A (n + 1)).indicator (1 : Bool → ℝ) | ℱ n] ω)} = {true} := by
    simpa only [hcond] using hlocus
  refine ⟨μ, ℱ, A, inferInstance, hmeas, hlocus, hcond_locus, ?_, fun n hn ↦ ?_, fun n ↦ ?_⟩
  · rw [hcond_locus]; exact bernoulliMeasure_real_apply_of_mem_of_notMem (x := true) (y := false) p
      (s := ({true} : Set Bool)) trivial (Set.mem_singleton true) (by simp)
  · simp_rw [hcond]
    rw [show (∑ k ∈ Finset.range n, (A (k + 1)).indicator (1 : Bool → ℝ) true) = (n : ℝ) by
      simp [A], div_self (Nat.cast_ne_zero.mpr (by omega))]
  · simp_rw [hcond]; simp [A]

end Witnesses

end MeasureTheory

end
