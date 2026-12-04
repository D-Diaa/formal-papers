module

public import PaperLib.Probability.AffineRecurrence.Basic
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.Dynamics.Ergodic.Ergodic

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.Ergodic.SkewShiftMixing
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Probability.Independence.InfinitePi

/-!
# Almost-Sure Causal Convergence of Stationary Ergodic Affine Recurrences

Lipschitz regularity of the lower-truncated logarithm, subexponential Birkhoff and orbital growth
bounds for ergodic transformations, exponential contraction of backward matrix recurrence products
under negative top Lyapunov exponents, and Brandt's almost-sure convergence, fixed-point, and
stationarity theorems for causal affine stochastic recurrence equations driven by ergodic or
i.i.d. sequences.

## Main declarations

- Truncated logarithm regularity (`namespace ProbabilityTheory.AffineRecurrence`):
  `truncLog_eq_log_max`, `abs_truncLog_sub_truncLog_le`.
- Ergodic Birkhoff and orbital growth bounds:
  `ae_birkhoff_subexponential_bound`, `ae_tendsto_iterate_div_nat_zero`,
  `ae_iterate_subexponential_bound`.
- Stationary ergodic contraction and Brandt causal convergence:
  `ae_norm_sreProd_le_exp_of_ergodic_one`, `ae_norm_sreProd_le_exp_of_ergodic`,
  `ae_summable_causalSolution_of_ergodic_one`, `ae_summable_causalSolution_of_ergodic`,
  `ae_causalSolution_eq_mulVec_add_of_ergodic`, `aemeasurable_causalSolution`,
  `identDistrib_triple_causalSolution_of_measurePreserving`,
  `identDistrib_causalSolution_of_measurePreserving`.
- I.I.D. causal convergence specializations:
  `ae_norm_sreProd_le_exp_of_iid`, `ae_summable_causalSolution_of_iid`,
  `ae_causalSolution_eq_mulVec_add_of_iid`, `identDistrib_triple_causalSolution_of_iid`,
  `identDistrib_causalSolution_of_iid`.
-/

public section

open Filter Function MeasureTheory Matrix Set WithLp
open scoped BigOperators ENNReal NNReal Topology Matrix.Norms.L2Operator

namespace ProbabilityTheory

namespace AffineRecurrence

/-! ### 1. Lipschitz Continuity of `truncLog` -/

section TruncLogLipschitz

/-- Representation of `truncLog L x` as `Real.log (max x (Real.exp (-L)))` for all `L, x : ℝ`. -/
lemma truncLog_eq_log_max (L x : ℝ) :
    truncLog L x = Real.log (max x (Real.exp (-L))) := by
  by_cases hx : x ≤ 0
  · rw [truncLog_nonpos hx, max_eq_right (hx.trans (Real.exp_pos (-L)).le), Real.log_exp]
  · have hpos : 0 < x := lt_of_not_ge hx
    rw [truncLog_pos hpos]
    rcases le_total x (Real.exp (-L)) with hle | hle
    · rw [max_eq_right ((Real.log_le_log hpos hle).trans_eq (Real.log_exp (-L))),
        max_eq_right hle, Real.log_exp]
    · rw [max_eq_left ((Real.log_exp (-L)).symm.trans_le
        (Real.log_le_log (Real.exp_pos (-L)) hle)), max_eq_left hle]

private lemma log_sub_log_le_mul_of_le {m x y : ℝ} (hm : 0 < m) (hy : m ≤ y) (hxy : y ≤ x) :
    Real.log x - Real.log y ≤ m⁻¹ * (x - y) := by
  have hy_pos : 0 < y := hm.trans_le hy; have hx_pos : 0 < x := hy_pos.trans_le hxy
  have h1 : Real.log x - Real.log y ≤ x / y - 1 := by
    rw [← Real.log_div hx_pos.ne' hy_pos.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hx_pos hy_pos)
  have h2 : x / y - 1 = (x - y) / y := by field_simp [hy_pos.ne']
  have h3 : (x - y) / y ≤ (x - y) / m := div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hm hy
  linarith [h1, h2, h3, show (x - y) / m = m⁻¹ * (x - y) by ring]

/-- Global Lipschitz bound for the lower-truncated logarithm: for all `L, a, b : ℝ`,
`|truncLog L a - truncLog L b| ≤ Real.exp L * |a - b|`. -/
theorem abs_truncLog_sub_truncLog_le (L a b : ℝ) :
    |truncLog L a - truncLog L b| ≤ Real.exp L * |a - b| := by
  rw [truncLog_eq_log_max, truncLog_eq_log_max]
  set m := Real.exp (-L); set u := max a m; set v := max b m
  have hm : 0 < m := Real.exp_pos (-L)
  have hinv : m⁻¹ = Real.exp L := by dsimp [m]; rw [Real.exp_neg, inv_inv]
  have hlog : |Real.log u - Real.log v| ≤ Real.exp L * |u - v| := by
    rw [← hinv]
    rcases le_total v u with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (hm.trans_le (le_max_right b m)) hle)),
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact log_sub_log_le_mul_of_le hm (le_max_right b m) hle
    · rw [abs_sub_comm (Real.log u), abs_sub_comm u,
        abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (hm.trans_le (le_max_right a m)) hle)),
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact log_sub_log_le_mul_of_le hm (le_max_right a m) hle
  have hmax : |u - v| ≤ |a - b| := by
    dsimp [u, v]
    rcases le_total a m with ha | ha <;> rcases le_total b m with hb | hb
    · simp [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, abs_sub_comm, abs_sub_comm a b,
        abs_of_nonneg (sub_nonneg.mpr hb), abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_right hb, abs_of_nonneg (sub_nonneg.mpr ha),
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_left hb]
  exact hlog.trans (mul_le_mul_of_nonneg_left hmax (Real.exp_pos L).le)

end TruncLogLipschitz

/-! ### 2. Ergodic Birkhoff and Orbital Growth Bounds -/

section ErgodicGrowth

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma exists_affine_bound_of_eventually_lt (g : ℕ → ℝ) {c : ℝ}
    (h_ev : ∀ᶠ n in atTop, g n < c * n) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, g n ≤ C + c * n := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp h_ev
  let N : ℕ := max N₀ 1
  let S : ℝ := (Finset.range N).sup'
    (Finset.nonempty_range_iff.mpr (zero_lt_one.trans_le (le_max_right N₀ 1)).ne')
    (fun k ↦ g k - c * k)
  refine ⟨max 1 S, zero_lt_one.trans_le (le_max_left 1 S), fun n ↦ ?_⟩
  by_cases hn : n < N
  · have hle : g n - c * n ≤ S := Finset.le_sup' (fun k ↦ g k - c * k) (Finset.mem_range.mpr hn)
    linarith [le_max_right (1 : ℝ) S]
  · linarith [hN₀ n ((le_max_left N₀ 1).trans (le_of_not_gt hn)), le_max_left (1 : ℝ) S]

/-- Under an ergodic probability-preserving transformation `T`, any integrable observable `f` with
`∫ f ∂μ < c` satisfies a uniform affine upper bound `birkhoffSum T f n ω ≤ C + c * n` for
`μ`-almost every `ω` and all `n : ℕ`. -/
theorem ae_birkhoff_subexponential_bound {T : Ω → Ω} (hT : Ergodic T μ) {f : Ω → ℝ}
    (hf : Integrable f μ) {c : ℝ} (hc : ∫ ω, f ω ∂μ < c) :
    ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, birkhoffSum T f n ω ≤ C + c * n := by
  filter_upwards [hT.ae_tendsto_birkhoffAverage_integral hf] with ω hlim
  refine exists_affine_bound_of_eventually_lt (fun n ↦ birkhoffSum T f n ω) ?_
  filter_upwards [hlim.eventually (Iio_mem_nhds hc), eventually_ge_atTop 1] with n havg hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  rw [birkhoffAverage, smul_eq_mul] at havg
  calc birkhoffSum T f n ω = (n : ℝ) * ((n : ℝ)⁻¹ * birkhoffSum T f n ω) := by
        rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    _ < (n : ℝ) * c := mul_lt_mul_of_pos_left havg hn_pos
    _ = c * n := mul_comm _ _

/-- For any ergodic transformation `T` on a probability space and integrable `f : Ω → ℝ`,
`f (T^[n] ω) / (n + 1) → 0` as `n → ∞` for `μ`-almost every `ω`. -/
theorem ae_tendsto_iterate_div_nat_zero {T : Ω → Ω} (hT : Ergodic T μ) {f : Ω → ℝ}
    (hf : Integrable f μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ f (T^[n] ω) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  filter_upwards [hT.ae_tendsto_birkhoffAverage_integral hf] with ω hlim
  have hlim1 : Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T f (n + 1) ω) atTop (𝓝 (∫ y, f y ∂μ)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hlim
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have hinv1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_add_atTop_iff_nat 1).mpr tendsto_inv_atTop_nhds_zero_nat
    have hinv : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hinv1
    refine hinv.congr' (Eventually.of_forall fun n ↦ ?_)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1]; ring
  have hdiff : Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T f (n + 1) ω -
      ((n : ℝ) / ((n : ℝ) + 1)) * birkhoffAverage ℝ T f n ω) atTop (𝓝 0) := by
    simpa only [one_mul, sub_self] using hlim1.sub (hratio.mul hlim)
  refine hdiff.congr (fun n ↦ ?_)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hsum : birkhoffSum T f (n + 1) ω - birkhoffSum T f n ω = f (T^[n] ω) := by
    rw [birkhoffSum_succ_apply, add_sub_cancel_left]
  simp only [birkhoffAverage, smul_eq_mul]; rw [← hsum]
  by_cases hn0 : n = 0
  · subst hn0; simp [birkhoffSum_zero_apply]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    push_cast; field_simp [hn1, hn_ne]

/-- Subexponential orbital bound: for any ergodic `T`, integrable `f : Ω → ℝ`, and `ε > 0`,
`μ`-almost everywhere there exists `C > 0` with `f (T^[n] ω) ≤ C + ε * n` for all `n : ℕ`. -/
theorem ae_iterate_subexponential_bound {T : Ω → Ω} (hT : Ergodic T μ) {f : Ω → ℝ}
    (hf : Integrable f μ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, f (T^[n] ω) ≤ C + ε * n := by
  filter_upwards [ae_tendsto_iterate_div_nat_zero hT hf] with ω hlim
  obtain ⟨C, _, hC⟩ := exists_affine_bound_of_eventually_lt (fun n ↦ f (T^[n] ω) - ε) (by
    filter_upwards [hlim.eventually (Iio_mem_nhds hε)] with n hdiv
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hmul : f (T^[n] ω) < ε * ((n : ℝ) + 1) := by
      calc f (T^[n] ω) = ((n : ℝ) + 1) * (f (T^[n] ω) / ((n : ℝ) + 1)) := by field_simp [hn1.ne']
        _ < ((n : ℝ) + 1) * ε := mul_lt_mul_of_pos_left hdiv hn1
        _ = ε * ((n : ℝ) + 1) := mul_comm _ _
    linarith)
  exact ⟨C + ε, by linarith, fun n ↦ by linarith [hC n]⟩

end ErgodicGrowth

/-! ### 3. Exponential Contraction of Backward Products under Ergodic Dynamics -/

section ErgodicContraction

private lemma shift_iterate_eq {Ω α : Type*} {T : Ω → Ω} {X : ℤ → Ω → α}
    (hX : ∀ s ω, X (s - 1) ω = X s (T ω)) (t : ℤ) :
    ∀ j : ℕ, ∀ ω : Ω, X (t - j) ω = X t (T^[j] ω)
  | 0, _ => by simp
  | j + 1, ω => by
    rw [Nat.cast_add, Nat.cast_one, ← sub_sub, hX, shift_iterate_eq hX t j (T ω),
      Function.iterate_succ_apply]

private lemma sreProd_shift_iterate {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Ω → Ω} {M : ℤ → Ω → Matrix ι ι ℝ} (hM_shift : ∀ s ω, M (s - 1) ω = M s (T ω))
    (t : ℤ) (r : ℕ) : ∀ (k : ℕ) (ω : Ω), sreProd (M · ω) (t - r) k = sreProd (M · (T^[r] ω)) t k
  | 0, _ => by simp
  | k + 1, ω => by
    rw [sreProd_succ, sreProd_succ, sreProd_shift_iterate hM_shift t r k ω]
    congr 1; rw [sub_sub, ← Nat.cast_add, shift_iterate_eq hM_shift t (r + k) ω,
      shift_iterate_eq hM_shift t k (T^[r] ω), Nat.add_comm r k, Function.iterate_add_apply]

private lemma integral_lt_zero_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (h : ∫ ω, f ω ∂μ < 0) : Integrable f μ := by
  by_contra hni; rw [integral_undef hni] at h; exact lt_irrefl 0 h

private lemma identDistrib_of_shift {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {X : ℤ → Ω → α}
    (hX_meas : ∀ s, AEMeasurable (X s) μ) (hX_shift : ∀ s ω, X (s - 1) ω = X s (T ω))
    (t₁ t₂ : ℤ) : IdentDistrib (X t₁) (X t₂) μ μ := by
  have hle : ∀ a b : ℤ, a ≤ b → IdentDistrib (X a) (X b) μ μ := fun a b hab ↦ by
    let m : ℕ := (b - a).toNat
    have hm : a = b - m := by omega
    have hcomp : X a = X b ∘ T^[m] := funext fun ω ↦ by
      rw [hm, Function.comp_apply, shift_iterate_eq hX_shift b m ω]
    refine ⟨hX_meas a, hX_meas b, ?_⟩
    have hmp := hT.iterate m
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
      ((hX_meas b).mono_measure (by rw [hmp.map_eq])) hmp.aemeasurable, hmp.map_eq]
  rcases le_total t₁ t₂ with h | h
  · exact hle t₁ t₂ h
  · exact (hle t₂ t₁ h).symm

private lemma aemeasurable_sreProd_at {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] [DecidableEq ι] {M : ℤ → Ω → Matrix ι ι ℝ}
    (hM_meas : ∀ s, AEMeasurable (M s) μ) (t : ℤ) (k : ℕ) :
    AEMeasurable (fun ω ↦ sreProd (M · ω) t k) μ := by
  have hcomp : (fun ω ↦ sreProd (M · ω) t k) =
      tupleMatrixProd ∘ (fun ω (i : Fin k) ↦ M (t - i.1) ω) :=
    funext fun ω ↦ sreProd_eq_tupleMatrixProd (M · ω) t k
  rw [hcomp]
  exact measurable_tupleMatrixProd.comp_aemeasurable
    (AEMeasurable.of_eval fun i ↦ hM_meas (t - i.1))

section ErgodicContractionBody

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype ι] [DecidableEq ι]

/-- Single-step (`k = 1`) exponential contraction of backward matrix products under an ergodic
shift: if `∫ truncLog L ‖M 0 ω‖ ∂μ < c`, then `μ`-almost surely
`‖sreProd (M · ω) t n‖ ≤ C * Real.exp (c * n)` for all `n : ℕ`. -/
theorem ae_norm_sreProd_le_exp_of_ergodic_one {T : Ω → Ω} (hT : Ergodic T μ)
    {M : ℤ → Ω → Matrix ι ι ℝ} (hM_meas : ∀ s, AEMeasurable (M s) μ)
    (hM_shift : ∀ s ω, M (s - 1) ω = M s (T ω)) {L c : ℝ}
    (hLyap : ∫ ω, truncLog L ‖M 0 ω‖ ∂μ < 0) (hc : ∫ ω, truncLog L ‖M 0 ω‖ ∂μ < c) :
    ∀ t : ℤ, ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖sreProd (M · ω) t n‖ ≤ C * Real.exp (c * n) := by
  have hg_meas : Measurable (fun A : Matrix ι ι ℝ ↦ truncLog L ‖A‖) :=
    (measurable_truncLog L).comp measurable_opNorm
  have h0_int : Integrable (fun ω ↦ truncLog L ‖M 0 ω‖) μ := integral_lt_zero_integrable hLyap
  intro t
  have hid := (identDistrib_of_shift hT.toMeasurePreserving hM_meas hM_shift t 0).comp hg_meas
  have ht_int : Integrable (fun ω ↦ truncLog L ‖M t ω‖) μ := hid.integrable_iff.mpr h0_int
  have hct : ∫ ω, truncLog L ‖M t ω‖ ∂μ < c := hid.integral_eq.symm ▸ hc
  filter_upwards [ae_birkhoff_subexponential_bound hT ht_int hct] with ω ⟨C₁, _, hC₁⟩
  refine ⟨Real.exp C₁, Real.exp_pos C₁, fun n ↦ ?_⟩
  calc ‖sreProd (M · ω) t n‖
      ≤ ∏ i ∈ Finset.range n, ‖M (t - i) ω‖ := norm_sreProd_le_prod (M · ω) t n
    _ = ∏ i ∈ Finset.range n, ‖M t (T^[i] ω)‖ :=
        Finset.prod_congr rfl fun i _ ↦ by rw [shift_iterate_eq hM_shift t i ω]
    _ ≤ ∏ i ∈ Finset.range n, Real.exp (truncLog L ‖M t (T^[i] ω)‖) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ le_exp_truncLog (norm_nonneg _) L
    _ = Real.exp (birkhoffSum T (fun x ↦ truncLog L ‖M t x‖) n ω) := by
        rw [← Real.exp_sum]; rfl
    _ ≤ Real.exp (C₁ + c * n) := Real.exp_le_exp.mpr (hC₁ n)
    _ = Real.exp C₁ * Real.exp (c * n) := Real.exp_add C₁ (c * n)

private lemma norm_sreProd_mul_block (M : ℤ → Matrix ι ι ℝ) (t : ℤ) (k : ℕ) :
    ∀ q : ℕ, ‖sreProd M t (k * q)‖ ≤
      ∏ m ∈ Finset.range q, ‖sreProd M (t - (k * m : ℕ)) k‖
  | 0 => by simp [opNorm_one_le]
  | q + 1 => by
    rw [Nat.mul_succ, sreProd_add, Finset.prod_range_succ]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_sreProd_mul_block M t k q) (norm_nonneg _))

private lemma sum_fin_sigma_range_div_eq {k n : ℕ} (hk : 0 < k) (hkn : k ≤ n) (f : ℕ → ℝ) :
    ∑ j : Fin k, ∑ m ∈ Finset.range ((n - j.1) / k), f (j.1 + k * m) =
      ∑ i ∈ Finset.range (n - k + 1), f i := by
  have hsig : (∑ j : Fin k, ∑ m ∈ Finset.range ((n - j.1) / k), f (j.1 + k * m)) =
      ∑ p ∈ Finset.univ.sigma (fun j : Fin k ↦ Finset.range ((n - j.1) / k)),
        f (p.1.1 + k * p.2) := by rw [Finset.sum_sigma']
  rw [hsig]; symm
  refine Finset.sum_bij' (fun i _ ↦ ⟨⟨i % k, Nat.mod_lt i hk⟩, i / k⟩)
    (fun p _ ↦ p.1.1 + k * p.2) (fun i hi ↦ ?_) (fun p hp ↦ ?_)
    (fun i _ ↦ by dsimp only; rw [Nat.mul_comm k, Nat.mod_add_div'])
    (fun ⟨j, m⟩ _ ↦ Sigma.ext
      (Fin.ext (by simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]))
      (heq_of_eq (by rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt j.2, zero_add])))
    (fun i _ ↦ by dsimp only; rw [Nat.mul_comm k, Nat.mod_add_div'])
  · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
    have hdiv : i / k + 1 ≤ (n - i % k) / k := by
      rw [Nat.le_div_iff_mul_le hk, Nat.add_mul, one_mul]
      have := Nat.mod_add_div' i k; omega
    omega
  · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_range] at hp ⊢
    have hmul : (p.2 + 1) * k ≤ n - p.1.1 := (Nat.le_div_iff_mul_le hk).mp (Nat.succ_le_of_lt hp)
    have hle : p.1.1 + k * p.2 + k ≤ n :=
      (by ring : p.1.1 + k * p.2 + k = p.1.1 + (p.2 + 1) * k).trans_le <|
        (Nat.add_le_add_left hmul _).trans_eq
          (Nat.add_sub_cancel' ((Nat.lt_of_lt_of_le p.1.2 hkn).le))
    omega

private lemma ae_birkhoff_tail_subexponential_bound {T : Ω → Ω} (hT : Ergodic T μ) {f : Ω → ℝ}
    (hf : Integrable f μ) (k : ℕ) (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, k ≤ n →
      birkhoffSum T f n ω - birkhoffSum T f (n - k) ω ≤ C + ε * n := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  filter_upwards [ae_iterate_subexponential_bound hT hf (div_pos hε hk_pos)] with ω ⟨C, hC_pos, hC⟩
  refine ⟨k * C, mul_pos hk_pos hC_pos, fun n hkn ↦ ?_⟩
  have hico : birkhoffSum T f n ω - birkhoffSum T f (n - k) ω =
      ∑ i ∈ Finset.Ico (n - k) n, f (T^[i] ω) := by
    simp only [birkhoffSum]
    linarith [Finset.sum_range_add_sum_Ico (fun i ↦ f (T^[i] ω)) (Nat.sub_le n k)]
  rw [hico]
  calc ∑ i ∈ Finset.Ico (n - k) n, f (T^[i] ω)
      ≤ ∑ _i ∈ Finset.Ico (n - k) n, (C + (ε / k) * n) :=
        Finset.sum_le_sum fun i hi ↦ (hC i).trans <| by
          have hi_lt : (i : ℝ) ≤ n := Nat.cast_le.mpr (Finset.mem_Ico.mp hi).2.le; gcongr
    _ = (k : ℝ) * (C + (ε / k) * n) := by
        rw [Finset.sum_const, Nat.card_Ico, show n - (n - k) = k by omega, nsmul_eq_mul]
    _ = k * C + ε * n := by field_simp [hk_pos.ne']

/-- Block-averaged (`k ≥ 1`) exponential contraction of backward matrix products under an ergodic
shift: if `∫ truncLog L ‖sreProd (M · ω) 0 k‖ ∂μ < 0` and `(∫ ...) / k < c`, and `log⁺ ‖M 0 ω‖`
is integrable when `k > 1`, then `μ`-almost surely `‖sreProd (M · ω) t n‖ ≤ C * Real.exp (c * n)`
for all `n : ℕ`. -/
theorem ae_norm_sreProd_le_exp_of_ergodic {T : Ω → Ω} (hT : Ergodic T μ)
    {M : ℤ → Ω → Matrix ι ι ℝ} (hM_meas : ∀ s, AEMeasurable (M s) μ)
    (hM_shift : ∀ s ω, M (s - 1) ω = M s (T ω)) {k : ℕ} (hk : 0 < k) {L : ℝ}
    (hLyap : ∫ ω, truncLog L ‖sreProd (M · ω) 0 k‖ ∂μ < 0)
    (hM_pos : k = 1 ∨ Integrable (fun ω ↦ max (Real.log ‖M 0 ω‖) 0) μ)
    {c : ℝ} (hc : (∫ ω, truncLog L ‖sreProd (M · ω) 0 k‖ ∂μ) / k < c) :
    ∀ t : ℤ, ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖sreProd (M · ω) t n‖ ≤ C * Real.exp (c * n) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hk1_eq | hk1
  · have hkr : k = 1 := hk1_eq.symm; subst hkr
    simp only [sreProd_one, Nat.cast_one, div_one] at hLyap hc
    exact ae_norm_sreProd_le_exp_of_ergodic_one hT hM_meas hM_shift hLyap hc
  · have hM0_int : Integrable (fun ω ↦ max (Real.log ‖M 0 ω‖) 0) μ := hM_pos.resolve_left hk1.ne'
    let ε : ℝ := (c - (∫ ω, truncLog L ‖sreProd (M · ω) 0 k‖ ∂μ) / k) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    let c₁ : ℝ := ∫ ω, truncLog L ‖sreProd (M · ω) 0 k‖ ∂μ + k * ε
    have hc₁ : ∫ ω, truncLog L ‖sreProd (M · ω) 0 k‖ ∂μ < c₁ := by
      dsimp [c₁]; linarith [mul_pos hk_pos hε]
    have hc₁_eq : c₁ / k + ε = c := by dsimp [c₁, ε]; field_simp [hk_pos.ne']; ring
    intro t
    have hid_sre := (identDistrib_of_shift hT.toMeasurePreserving
      (fun s ↦ aemeasurable_sreProd_at hM_meas s k)
      (fun s ω ↦ sreProd_shift_iterate hM_shift s 1 k ω) t 0).comp
      ((measurable_truncLog L).comp measurable_opNorm)
    have hgt_int : Integrable (fun ω ↦ truncLog L ‖sreProd (M · ω) t k‖) μ :=
      hid_sre.integrable_iff.mpr (integral_lt_zero_integrable hLyap)
    have hct : ∫ ω, truncLog L ‖sreProd (M · ω) t k‖ ∂μ < c₁ := hid_sre.integral_eq.symm ▸ hc₁
    have hid_M := (identDistrib_of_shift hT.toMeasurePreserving hM_meas hM_shift t 0).comp
      ((Real.measurable_log.comp measurable_opNorm).max (measurable_const (a := (0 : ℝ))))
    have hMt_int : Integrable (fun ω ↦ max (Real.log ‖M t ω‖) 0) μ :=
      hid_M.integrable_iff.mpr hM0_int
    let g : Ω → ℝ := fun ω ↦ truncLog L ‖sreProd (M · ω) t k‖
    let h_pos : Ω → ℝ := fun ω ↦ max (Real.log ‖M t ω‖) 0
    have hseg_le : ∀ (ω : Ω) (a l : ℕ) (S : Finset ℕ),
        (Finset.range l).image (fun s ↦ a + s) ⊆ S →
        ‖sreProd (M · ω) (t - a) l‖ ≤ Real.exp (∑ i ∈ S, h_pos (T^[i] ω)) := fun ω a l S hsub ↦
      calc ‖sreProd (M · ω) (t - a) l‖
          ≤ ∏ s ∈ Finset.range l, ‖M ((t - a) - s) ω‖ := norm_sreProd_le_prod (M · ω) _ l
        _ = ∏ s ∈ Finset.range l, ‖M t (T^[a + s] ω)‖ := Finset.prod_congr rfl fun s _ ↦ by
            rw [sub_sub, ← Nat.cast_add, shift_iterate_eq hM_shift t (a + s) ω]
        _ ≤ ∏ s ∈ Finset.range l, Real.exp (h_pos (T^[a + s] ω)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun s _ ↦ by
              rcases le_total ‖M t (T^[a + s] ω)‖ 1 with hle | hle
              · exact hle.trans (Real.one_le_exp (le_max_right _ _))
              · exact (Real.exp_log (zero_lt_one.trans_le hle)).symm.trans_le
                  (Real.exp_le_exp.mpr (le_max_left _ _))
        _ = Real.exp (∑ i ∈ (Finset.range l).image (fun s ↦ a + s), h_pos (T^[i] ω)) := by
            rw [← Real.exp_sum, Finset.sum_image (fun x _ y _ hxy ↦ by omega)]
        _ ≤ Real.exp (∑ i ∈ S, h_pos (T^[i] ω)) := Real.exp_le_exp.mpr <|
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ le_max_right _ _
    filter_upwards [ae_birkhoff_subexponential_bound hT hgt_int hct,
      ae_birkhoff_tail_subexponential_bound hT hMt_int k hk hε] with ω ⟨C₁, _, hC₁⟩ ⟨C₂, _, hC₂⟩
    have h_ge_k : ∀ n : ℕ, k ≤ n → ‖sreProd (M · ω) t n‖ ≤
        Real.exp (birkhoffSum T h_pos k ω + C₂ + C₁ / k + |c₁| + c * n) := fun n hkn ↦ by
      have h_per_j : ∀ j : Fin k, ‖sreProd (M · ω) t n‖ ≤ Real.exp (birkhoffSum T h_pos k ω +
          (birkhoffSum T h_pos n ω - birkhoffSum T h_pos (n - k) ω) +
          ∑ m ∈ Finset.range ((n - j.1) / k), g (T^[j.1 + k * m] ω)) := fun j ↦ by
        let q : ℕ := (n - j.1) / k; let r : ℕ := (n - j.1) % k
        have hdm : k * q + r = n - j.1 := Nat.div_add_mod (n - j.1) k
        have hj : j.1 ≤ n := j.2.le.trans hkn
        have hdecomp : n = j.1 + k * q + r := by omega
        have hprod_eq : sreProd (M · ω) t n = sreProd (M · ω) t j.1 *
            sreProd (M · ω) (t - j.1) (k * q) * sreProd (M · ω) (t - (j.1 + k * q : ℕ)) r := by
          conv_lhs => rw [hdecomp, sreProd_add, sreProd_add]
        have h1 : ‖sreProd (M · ω) t j.1‖ ≤ Real.exp (birkhoffSum T h_pos k ω) := by
          simpa [birkhoffSum] using hseg_le ω 0 j.1 (Finset.range k) fun i hi ↦ by
            rw [Finset.mem_image] at hi; rcases hi with ⟨s, hs, rfl⟩
            rw [Finset.mem_range] at hs ⊢; omega
        have h2 : ‖sreProd (M · ω) (t - j.1) (k * q)‖ ≤
            Real.exp (∑ m ∈ Finset.range q, g (T^[j.1 + k * m] ω)) :=
          calc ‖sreProd (M · ω) (t - j.1) (k * q)‖
              ≤ ∏ m ∈ Finset.range q, ‖sreProd (M · ω) ((t - j.1) - (k * m : ℕ)) k‖ :=
                norm_sreProd_mul_block (M · ω) (t - j.1) k q
            _ = ∏ m ∈ Finset.range q, ‖sreProd (M · (T^[j.1 + k * m] ω)) t k‖ :=
                Finset.prod_congr rfl fun m _ ↦ by
                  rw [sub_sub, ← Nat.cast_add, sreProd_shift_iterate hM_shift t (j.1 + k * m) k ω]
            _ ≤ ∏ m ∈ Finset.range q, Real.exp (g (T^[j.1 + k * m] ω)) :=
                Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦
                  le_exp_truncLog (norm_nonneg _) L
            _ = Real.exp (∑ m ∈ Finset.range q, g (T^[j.1 + k * m] ω)) := (Real.exp_sum _ _).symm
        have h3 : ‖sreProd (M · ω) (t - (j.1 + k * q : ℕ)) r‖ ≤
            Real.exp (birkhoffSum T h_pos n ω - birkhoffSum T h_pos (n - k) ω) := by
          have hr_lt : r < k := Nat.mod_lt _ hk
          have hico_eq : ∑ i ∈ Finset.Ico (n - k) n, h_pos (T^[i] ω) =
              birkhoffSum T h_pos n ω - birkhoffSum T h_pos (n - k) ω := by
            simp only [birkhoffSum]
            linarith [Finset.sum_range_add_sum_Ico (fun i ↦ h_pos (T^[i] ω)) (Nat.sub_le n k)]
          rw [← hico_eq]
          exact hseg_le ω (j.1 + k * q) r (Finset.Ico (n - k) n) fun i hi ↦ by
            rw [Finset.mem_image] at hi; rcases hi with ⟨s, hs, rfl⟩
            rw [Finset.mem_range] at hs; rw [Finset.mem_Ico]; omega
        calc ‖sreProd (M · ω) t n‖
            ≤ (‖sreProd (M · ω) t j.1‖ * ‖sreProd (M · ω) (t - j.1) (k * q)‖) *
                ‖sreProd (M · ω) (t - (j.1 + k * q : ℕ)) r‖ := by
              rw [hprod_eq]
              exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
                (norm_nonneg _))
          _ ≤ (Real.exp (birkhoffSum T h_pos k ω) *
                Real.exp (∑ m ∈ Finset.range q, g (T^[j.1 + k * m] ω))) *
                Real.exp (birkhoffSum T h_pos n ω - birkhoffSum T h_pos (n - k) ω) :=
              mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le) h3
                (norm_nonneg _) (by positivity)
          _ = Real.exp _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [q]; ring
      have hpow : ‖sreProd (M · ω) t n‖ ^ k ≤ Real.exp ((k : ℝ) * (birkhoffSum T h_pos k ω +
          (birkhoffSum T h_pos n ω - birkhoffSum T h_pos (n - k) ω)) +
          birkhoffSum T g (n - k + 1) ω) :=
        calc ‖sreProd (M · ω) t n‖ ^ k
            = ∏ _j : Fin k, ‖sreProd (M · ω) t n‖ := by
              simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ ∏ j : Fin k, Real.exp (birkhoffSum T h_pos k ω +
                (birkhoffSum T h_pos n ω - birkhoffSum T h_pos (n - k) ω) +
                ∑ m ∈ Finset.range ((n - j.1) / k), g (T^[j.1 + k * m] ω)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ h_per_j j
          _ = Real.exp _ := by
              rw [← Real.exp_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul,
                sum_fin_sigma_range_div_eq hk hkn (fun i ↦ g (T^[i] ω))]; rfl
      have h_exp_le : (k : ℝ) * (birkhoffSum T h_pos k ω +
          (birkhoffSum T h_pos n ω - birkhoffSum T h_pos (n - k) ω)) +
          birkhoffSum T g (n - k + 1) ω ≤
          (k : ℝ) * (birkhoffSum T h_pos k ω + C₂ + C₁ / k + |c₁| + c * n) := by
        have htail := hC₂ n hkn; have hmain := hC₁ (n - k + 1)
        rw [Nat.cast_add, Nat.cast_sub hkn, Nat.cast_one] at hmain
        have hc1_bound : c₁ * (1 - k) ≤ k * |c₁| := by
          have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
          calc c₁ * (1 - k) ≤ |c₁ * (1 - k)| := le_abs_self _
            _ = |c₁| * |1 - (k : ℝ)| := abs_mul _ _
            _ = |c₁| * (k - 1) := by rw [abs_of_nonpos (show (1 : ℝ) - k ≤ 0 by linarith)]; ring
            _ ≤ |c₁| * k := by gcongr; linarith
            _ = k * |c₁| := mul_comm _ _
        have h_sum_ineq : birkhoffSum T g (n - k + 1) ω ≤ C₁ + c₁ * n + k * |c₁| := by
          linarith [show c₁ * ((n : ℝ) - k + 1) = c₁ * n + c₁ * (1 - k) by ring]
        calc (k : ℝ) * (birkhoffSum T h_pos k ω +
              (birkhoffSum T h_pos n ω - birkhoffSum T h_pos (n - k) ω)) +
              birkhoffSum T g (n - k + 1) ω
            ≤ (k : ℝ) * (birkhoffSum T h_pos k ω + (C₂ + ε * n)) + (C₁ + c₁ * n + k * |c₁|) := by
              gcongr
          _ = (k : ℝ) * (birkhoffSum T h_pos k ω + C₂ + C₁ / k + |c₁| + (c₁ / k + ε) * n) := by
              field_simp [hk_pos.ne']; ring
          _ = (k : ℝ) * (birkhoffSum T h_pos k ω + C₂ + C₁ / k + |c₁| + c * n) := by rw [hc₁_eq]
      exact le_of_pow_le_pow_left₀ hk.ne' (Real.exp_pos _).le <|
        (hpow.trans (Real.exp_le_exp.mpr h_exp_le)).trans_eq (by rw [← Real.exp_nat_mul])
    let C_head : ℝ := (Finset.range k).sup' (Finset.nonempty_range_iff.mpr hk.ne')
      (fun n ↦ ‖sreProd (M · ω) t n‖ * Real.exp (-(c * n)))
    let C₀ : ℝ := Real.exp (birkhoffSum T h_pos k ω + C₂ + C₁ / k + |c₁|)
    refine ⟨max C₀ (max 1 C_head),
      (zero_lt_one.trans_le (le_max_left 1 C_head)).trans_le (le_max_right _ _), fun n ↦ ?_⟩
    by_cases hkn : k ≤ n
    · have hle := h_ge_k n hkn
      rw [show birkhoffSum T h_pos k ω + C₂ + C₁ / k + |c₁| + c * n =
          (birkhoffSum T h_pos k ω + C₂ + C₁ / k + |c₁|) + c * n by ring, Real.exp_add] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · have hle := Finset.le_sup' (fun n ↦ ‖sreProd (M · ω) t n‖ * Real.exp (-(c * n)))
        (Finset.mem_range.mpr (lt_of_not_ge hkn))
      calc ‖sreProd (M · ω) t n‖
          = (‖sreProd (M · ω) t n‖ * Real.exp (-(c * n))) * Real.exp (c * n) := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ max C₀ (max 1 C_head) * Real.exp (c * n) :=
            mul_le_mul_of_nonneg_right
              (hle.trans ((le_max_right 1 C_head).trans (le_max_right _ _))) (Real.exp_pos _).le

end ErgodicContractionBody

end ErgodicContraction

/-! ### 4. Brandt Convergence, Fixed Point Equation, and Stationarity -/

section BrandtErgodic

private lemma norm_toLp_le_sqrt_card_mul_norm {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖toLp 2 v‖ ≤ Real.sqrt (Fintype.card ι) * ‖v‖ := by
  have hsq : ‖toLp 2 v‖ ^ 2 ≤ (Real.sqrt (Fintype.card ι) * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), PiLp.norm_sq_eq_of_L2]
    calc ∑ i : ι, ‖v i‖ ^ 2
        ≤ ∑ _i : ι, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          gcongr; exact norm_le_pi_norm v i
      _ = (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype ι] [DecidableEq ι]

private lemma ae_summable_norm_of_contraction {T : Ω → Ω} (hT : Ergodic T μ)
    {M : ℤ → Ω → Matrix ι ι ℝ} {Q : ℤ → Ω → ι → ℝ} (hQ_meas : ∀ s, AEMeasurable (Q s) μ)
    (hQ_shift : ∀ s ω, Q (s - 1) ω = Q s (T ω))
    (hQ_pos : Integrable (fun ω ↦ max (Real.log ‖Q 0 ω‖) 0) μ)
    {c : ℝ} (hc_neg : c < 0)
    (hM_bound : ∀ t : ℤ, ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ‖sreProd (M · ω) t n‖ ≤ C * Real.exp (c * n))
    (t : ℤ) :
    ∀ᵐ ω ∂μ, Summable (fun n : ℕ ↦ ‖sreProd (M · ω) t n *ᵥ Q (t - n) ω‖) := by
  have hQt_int : Integrable (fun ω ↦ max (Real.log ‖Q t ω‖) 0) μ :=
    ((identDistrib_of_shift hT.toMeasurePreserving hQ_meas hQ_shift t 0).comp
      ((Real.measurable_log.comp measurable_norm).max measurable_const)).integrable_iff.mpr hQ_pos
  have hε : 0 < (-c) / 2 := by linarith
  filter_upwards [hM_bound t, ae_iterate_subexponential_bound hT hQt_int hε] with ω
    ⟨C₁, hC₁_pos, hC₁⟩ ⟨C₂, _, hC₂⟩
  let K : ℝ := C₁ * Real.sqrt (Fintype.card ι) * max 1 (Real.exp C₂)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (Real.exp_pos (c / 2)).le
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left K)
  have hQ_norm : ‖Q (t - n) ω‖ ≤ max 1 (Real.exp C₂) * Real.exp (((-c) / 2) * n) := by
    rw [shift_iterate_eq hQ_shift t n ω]
    rcases le_total ‖Q t (T^[n] ω)‖ 1 with hle | hle
    · exact hle.trans ((le_max_left 1 _).trans <| by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (Real.one_le_exp (mul_nonneg hε.le (Nat.cast_nonneg n)))
          (zero_le_one.trans (le_max_left 1 _)))
    · calc ‖Q t (T^[n] ω)‖ ≤ Real.exp (max (Real.log ‖Q t (T^[n] ω)‖) 0) :=
            (Real.exp_log (zero_lt_one.trans_le hle)).symm.trans_le
              (Real.exp_le_exp.mpr (le_max_left _ _))
        _ ≤ Real.exp (C₂ + ((-c) / 2) * n) := Real.exp_le_exp.mpr (hC₂ n)
        _ ≤ max 1 (Real.exp C₂) * Real.exp (((-c) / 2) * n) := by
            rw [Real.exp_add]
            exact mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.exp_pos _).le
  calc ‖sreProd (M · ω) t n *ᵥ Q (t - n) ω‖
      ≤ ‖sreProd (M · ω) t n‖ * ‖toLp 2 (Q (t - n) ω)‖ := norm_mulVec_le_opNorm_mul_norm_toLp _ _
    _ ≤ (C₁ * Real.exp (c * n)) * (Real.sqrt (Fintype.card ι) * ‖Q (t - n) ω‖) :=
        mul_le_mul (hC₁ n) (norm_toLp_le_sqrt_card_mul_norm _) (norm_nonneg _)
          (mul_nonneg hC₁_pos.le (Real.exp_pos _).le)
    _ ≤ (C₁ * Real.exp (c * n)) *
          (Real.sqrt (Fintype.card ι) * (max 1 (Real.exp C₂) * Real.exp (((-c) / 2) * n))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ_norm (Real.sqrt_nonneg _))
          (mul_nonneg hC₁_pos.le (Real.exp_pos _).le)
    _ = K * (Real.exp (c * n) * Real.exp (((-c) / 2) * n)) := by dsimp [K]; ring
    _ = K * (Real.exp (c / 2)) ^ n := by
        congr 1; rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring

/-- Single-step (`k = 1`) **Brandt convergence theorem** for stationary ergodic affine
recurrences: if `∫ truncLog L ‖M 0 ω‖ ∂μ < 0` and `log⁺ ‖Q 0‖` is integrable, then the causal
affine series converges `μ`-almost surely at every `t : ℤ`. -/
theorem ae_summable_causalSolution_of_ergodic_one {T : Ω → Ω} (hT : Ergodic T μ)
    {M : ℤ → Ω → Matrix ι ι ℝ} {Q : ℤ → Ω → ι → ℝ}
    (hM_meas : ∀ s, AEMeasurable (M s) μ) (hQ_meas : ∀ s, AEMeasurable (Q s) μ)
    (hM_shift : ∀ s ω, M (s - 1) ω = M s (T ω)) (hQ_shift : ∀ s ω, Q (s - 1) ω = Q s (T ω))
    {L : ℝ} (hLyap : ∫ ω, truncLog L ‖M 0 ω‖ ∂μ < 0)
    (hQ_pos : Integrable (fun ω ↦ max (Real.log ‖Q 0 ω‖) 0) μ) :
    ∀ t : ℤ, ∀ᵐ ω ∂μ, Summable (fun n : ℕ ↦ sreProd (M · ω) t n *ᵥ Q (t - n) ω) := by
  let c : ℝ := (∫ ω, truncLog L ‖M 0 ω‖ ∂μ) / 2
  have hc_neg : c < 0 := div_neg_of_neg_of_pos hLyap (by norm_num)
  have hc_lt : ∫ ω, truncLog L ‖M 0 ω‖ ∂μ < c := by dsimp [c]; linarith
  exact fun t ↦ (ae_summable_norm_of_contraction hT hQ_meas hQ_shift hQ_pos hc_neg
    (ae_norm_sreProd_le_exp_of_ergodic_one hT hM_meas hM_shift hLyap hc_lt) t).mono
    fun _ h ↦ h.of_norm

/-- **Brandt (1986) convergence theorem** for stationary ergodic affine recurrences: under a
negative top Lyapunov exponent on `k`-blocks (`k ≥ 1`), integrability of `log⁺ ‖M 0‖` when `k > 1`,
and integrability of `log⁺ ‖Q 0‖`, the causal affine series converges `μ`-almost surely at every
`t : ℤ`. -/
theorem ae_summable_causalSolution_of_ergodic {T : Ω → Ω} (hT : Ergodic T μ)
    {M : ℤ → Ω → Matrix ι ι ℝ} {Q : ℤ → Ω → ι → ℝ}
    (hM_meas : ∀ s, AEMeasurable (M s) μ) (hQ_meas : ∀ s, AEMeasurable (Q s) μ)
    (hM_shift : ∀ s ω, M (s - 1) ω = M s (T ω)) (hQ_shift : ∀ s ω, Q (s - 1) ω = Q s (T ω))
    {k : ℕ} (hk : 0 < k) {L : ℝ}
    (hLyap : ∫ ω, truncLog L ‖sreProd (M · ω) 0 k‖ ∂μ < 0)
    (hM_pos : k = 1 ∨ Integrable (fun ω ↦ max (Real.log ‖M 0 ω‖) 0) μ)
    (hQ_pos : Integrable (fun ω ↦ max (Real.log ‖Q 0 ω‖) 0) μ) :
    ∀ t : ℤ, ∀ᵐ ω ∂μ, Summable (fun n : ℕ ↦ sreProd (M · ω) t n *ᵥ Q (t - n) ω) := by
  have hdiv : (∫ ω, truncLog L ‖sreProd (M · ω) 0 k‖ ∂μ) / k < 0 :=
    div_neg_of_neg_of_pos hLyap (Nat.cast_pos.mpr hk)
  let c : ℝ := ((∫ ω, truncLog L ‖sreProd (M · ω) 0 k‖ ∂μ) / k) / 2
  have hc_neg : c < 0 := div_neg_of_neg_of_pos hdiv (by norm_num)
  have hc_lt : (∫ ω, truncLog L ‖sreProd (M · ω) 0 k‖ ∂μ) / k < c := by dsimp [c]; linarith
  exact fun t ↦ (ae_summable_norm_of_contraction hT hQ_meas hQ_shift hQ_pos hc_neg
    (ae_norm_sreProd_le_exp_of_ergodic hT hM_meas hM_shift hk hLyap hM_pos hc_lt) t).mono
    fun _ h ↦ h.of_norm

/-- Almost-sure affine recurrence fixed-point equation
`causalSolution M Q t ω = M t ω *ᵥ causalSolution M Q (t - 1) ω + Q t ω` for stationary
ergodic affine recurrences. -/
theorem ae_causalSolution_eq_mulVec_add_of_ergodic {T : Ω → Ω} (hT : Ergodic T μ)
    {M : ℤ → Ω → Matrix ι ι ℝ} {Q : ℤ → Ω → ι → ℝ}
    (hM_meas : ∀ s, AEMeasurable (M s) μ) (hQ_meas : ∀ s, AEMeasurable (Q s) μ)
    (hM_shift : ∀ s ω, M (s - 1) ω = M s (T ω)) (hQ_shift : ∀ s ω, Q (s - 1) ω = Q s (T ω))
    {k : ℕ} (hk : 0 < k) {L : ℝ}
    (hLyap : ∫ ω, truncLog L ‖sreProd (M · ω) 0 k‖ ∂μ < 0)
    (hM_pos : k = 1 ∨ Integrable (fun ω ↦ max (Real.log ‖M 0 ω‖) 0) μ)
    (hQ_pos : Integrable (fun ω ↦ max (Real.log ‖Q 0 ω‖) 0) μ) (t : ℤ) :
    ∀ᵐ ω ∂μ, causalSolution M Q t ω = M t ω *ᵥ causalSolution M Q (t - 1) ω + Q t ω := by
  filter_upwards [ae_summable_causalSolution_of_ergodic hT hM_meas hQ_meas hM_shift hQ_shift hk
    hLyap hM_pos hQ_pos (t - 1)] with ω hsum
  exact causalSeries_eq_mulVec_add (M · ω) (Q · ω) t hsum

omit [IsProbabilityMeasure μ] in
/-- Almost-everywhere measurability of `causalSolution M Q t` whenever the causal series is
`μ`-almost everywhere summable. -/
theorem aemeasurable_causalSolution {M : ℤ → Ω → Matrix ι ι ℝ} {Q : ℤ → Ω → ι → ℝ}
    (hM_meas : ∀ s, AEMeasurable (M s) μ) (hQ_meas : ∀ s, AEMeasurable (Q s) μ) {t : ℤ}
    (hsum : ∀ᵐ ω ∂μ, Summable (fun n : ℕ ↦ sreProd (M · ω) t n *ᵥ Q (t - n) ω)) :
    AEMeasurable (causalSolution M Q t) μ := by
  let S : ℕ → Ω → ι → ℝ := fun N ω ↦ ∑ n ∈ Finset.range N, sreProd (M · ω) t n *ᵥ Q (t - n) ω
  have hS_meas : ∀ N : ℕ, AEMeasurable (S N) μ := fun N ↦
    Finset.aemeasurable_fun_sum _ fun n _ ↦ by
      have hmulVec : Measurable (fun p : Matrix ι ι ℝ × (ι → ℝ) ↦ p.1 *ᵥ p.2) :=
        measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
          ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)).mul
            ((measurable_pi_apply j).comp measurable_snd)
      exact hmulVec.comp_aemeasurable
        ((aemeasurable_sreProd_at hM_meas t n).prodMk (hQ_meas (t - n)))
  refine aemeasurable_of_tendsto_metrizable_ae' hS_meas ?_
  filter_upwards [hsum] with ω hω
  exact hω.hasSum.tendsto_sum_nat

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
private lemma causalSolution_shift_iterate {T : Ω → Ω}
    {M : ℤ → Ω → Matrix ι ι ℝ} {Q : ℤ → Ω → ι → ℝ}
    (hM_shift : ∀ s ω, M (s - 1) ω = M s (T ω)) (hQ_shift : ∀ s ω, Q (s - 1) ω = Q s (T ω))
    (t : ℤ) (m : ℕ) (ω : Ω) :
    causalSolution M Q (t - m) ω = causalSolution M Q t (T^[m] ω) := by
  simp only [causalSolution_def, causalSeries_def]
  congr 1; funext n
  rw [sreProd_shift_iterate hM_shift t m n ω, sub_sub, ← Nat.cast_add,
    shift_iterate_eq hQ_shift t (m + n) ω, shift_iterate_eq hQ_shift t n (T^[m] ω),
    Nat.add_comm m n, Function.iterate_add_apply]

omit [IsProbabilityMeasure μ] in
/-- Joint stationarity of `(M t, Q t, causalSolution M Q t)` under any measure-preserving shift
`T` when the causal series converges `μ`-almost everywhere. -/
theorem identDistrib_triple_causalSolution_of_measurePreserving {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) {M : ℤ → Ω → Matrix ι ι ℝ} {Q : ℤ → Ω → ι → ℝ}
    (hM_meas : ∀ s, AEMeasurable (M s) μ) (hQ_meas : ∀ s, AEMeasurable (Q s) μ)
    (hM_shift : ∀ s ω, M (s - 1) ω = M s (T ω)) (hQ_shift : ∀ s ω, Q (s - 1) ω = Q s (T ω))
    (hsum : ∀ t : ℤ, ∀ᵐ ω ∂μ, Summable (fun n : ℕ ↦ sreProd (M · ω) t n *ᵥ Q (t - n) ω))
    (t₁ t₂ : ℤ) :
    IdentDistrib
      (fun ω ↦ (M t₁ ω, Q t₁ ω, causalSolution M Q t₁ ω))
      (fun ω ↦ (M t₂ ω, Q t₂ ω, causalSolution M Q t₂ ω)) μ μ :=
  identDistrib_of_shift hT
    (fun s ↦ (hM_meas s).prodMk ((hQ_meas s).prodMk
      (aemeasurable_causalSolution hM_meas hQ_meas (hsum s))))
    (fun s ω ↦ Prod.ext (hM_shift s ω) (Prod.ext (hQ_shift s ω)
      (by simpa only [Nat.cast_one, Function.iterate_one] using
        causalSolution_shift_iterate hM_shift hQ_shift s 1 ω)))
    t₁ t₂

omit [IsProbabilityMeasure μ] in
/-- Stationarity (identical marginal distributions across all `t : ℤ`) of `causalSolution M Q t`
under a measure-preserving shift `T`. -/
theorem identDistrib_causalSolution_of_measurePreserving {T : Ω → Ω}
    (hT : MeasurePreserving T μ μ) {M : ℤ → Ω → Matrix ι ι ℝ} {Q : ℤ → Ω → ι → ℝ}
    (hM_meas : ∀ s, AEMeasurable (M s) μ) (hQ_meas : ∀ s, AEMeasurable (Q s) μ)
    (hM_shift : ∀ s ω, M (s - 1) ω = M s (T ω)) (hQ_shift : ∀ s ω, Q (s - 1) ω = Q s (T ω))
    (hsum : ∀ t : ℤ, ∀ᵐ ω ∂μ, Summable (fun n : ℕ ↦ sreProd (M · ω) t n *ᵥ Q (t - n) ω))
    (t₁ t₂ : ℤ) :
    IdentDistrib (causalSolution M Q t₁) (causalSolution M Q t₂) μ μ :=
  (identDistrib_triple_causalSolution_of_measurePreserving hT hM_meas hQ_meas hM_shift hQ_shift
    hsum t₁ t₂).comp (measurable_snd.comp measurable_snd)

end BrandtErgodic

/-! ### 5. I.I.D. Causal Convergence Specializations via Canonical Two-Sided Product Space -/

section BrandtIID

private lemma int_nsmul_neg_one_ne_zero (n : ℕ) (hn : n ≠ 0) : n • (-1 : ℤ) ≠ 0 := by
  simpa only [nsmul_eq_mul, mul_neg, mul_one, neg_ne_zero] using Nat.cast_ne_zero.mpr hn

private lemma measurableSet_summable_norm {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {f : ℕ → α → ι → ℝ} (hf : ∀ n, Measurable (f n)) :
    MeasurableSet {x : α | Summable (fun n ↦ ‖f n x‖)} := by
  have heq : {x : α | Summable (fun n ↦ ‖f n x‖)} =
      ⋃ B : ℕ, ⋂ N : ℕ, {x : α | ∑ n ∈ Finset.range N, ‖f n x‖ ≤ (B : ℝ)} := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    refine ⟨fun h ↦ ?_, fun ⟨B, hB⟩ ↦ summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hB⟩
    obtain ⟨B, hB⟩ := exists_nat_ge (∑' n : ℕ, ‖f n x‖)
    exact ⟨B, fun N ↦ (h.sum_le_tsum (Finset.range N) (fun _ _ ↦ norm_nonneg _)).trans hB⟩
  rw [heq]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun N ↦
    (Finset.measurable_sum _ fun n _ ↦ measurable_norm.comp (hf n)) isClosed_Iic.measurableSet

private lemma measurableSet_sreProd_exp_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ℤ} {c : ℝ} :
    MeasurableSet {η : ℤ → Matrix ι ι ℝ | ∃ q : ℕ, ∀ n : ℕ,
      ‖sreProd (fun s ↦ η s) t n‖ ≤ ((q : ℝ) + 1) * Real.exp (c * n)} := by
  have heq : {η : ℤ → Matrix ι ι ℝ | ∃ q : ℕ, ∀ n : ℕ,
        ‖sreProd (fun s ↦ η s) t n‖ ≤ ((q : ℝ) + 1) * Real.exp (c * n)} =
      ⋃ q : ℕ, ⋂ n : ℕ, {η : ℤ → Matrix ι ι ℝ |
        ‖sreProd (fun s ↦ η s) t n‖ ≤ ((q : ℝ) + 1) * Real.exp (c * n)} := by
    ext η; simp
  rw [heq]
  exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun n ↦
    (measurable_opNorm.comp (measurable_sreProd t n)) isClosed_Iic.measurableSet

private lemma ae_of_ae_map_set {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : AEMeasurable f μ) {S : Set β}
    (hS_meas : MeasurableSet S) (hS_ae : ∀ᵐ y ∂(μ.map f), y ∈ S) :
    ∀ᵐ x ∂μ, f x ∈ S := by
  rw [ae_iff] at hS_ae ⊢; change μ (f ⁻¹' Sᶜ) = 0
  rwa [← Measure.map_apply_of_aemeasurable hf hS_meas.compl]

private lemma identDistrib_matrixProd_sreProd_of_iid {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι]
    {M : ℤ → Ω → Matrix ι ι ℝ} (hM_indep : iIndepFun M μ)
    (hM_ident : ∀ s, IdentDistrib (M s) (M 0) μ μ) (k : ℕ) :
    IdentDistrib (fun ω ↦ matrixProd (M · ω) k) (fun ω ↦ sreProd (M · ω) 0 k) μ μ := by
  let idx₁ : Fin k → ℤ := fun i ↦ (i.1 : ℤ) + 1
  let idx₂ : Fin k → ℤ := fun i ↦ -(i.1 : ℤ)
  have h1 : iIndepFun (fun i : Fin k ↦ M (idx₁ i)) μ :=
    hM_indep.precomp fun i j hij ↦ Fin.ext (by dsimp [idx₁] at hij; omega)
  have h2 : iIndepFun (fun i : Fin k ↦ M (idx₂ i)) μ :=
    hM_indep.precomp fun i j hij ↦ Fin.ext (by dsimp [idx₂] at hij; omega)
  have hm1 : ∀ i : Fin k, AEMeasurable (M (idx₁ i)) μ :=
    fun i ↦ (hM_ident (idx₁ i)).aemeasurable_fst
  have hm2 : ∀ i : Fin k, AEMeasurable (M (idx₂ i)) μ :=
    fun i ↦ (hM_ident (idx₂ i)).aemeasurable_fst
  have hmap_eq : μ.map (fun ω (i : Fin k) ↦ M (idx₁ i) ω) =
      μ.map (fun ω (i : Fin k) ↦ M (idx₂ i) ω) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map hm1).mp h1, (iIndepFun_iff_map_fun_eq_pi_map hm2).mp h2]
    congr 1; funext i; rw [(hM_ident (idx₁ i)).map_eq, (hM_ident (idx₂ i)).map_eq]
  have hprod := IdentDistrib.comp ⟨AEMeasurable.of_eval hm1, AEMeasurable.of_eval hm2, hmap_eq⟩
    (measurable_tupleMatrixProd (ι := ι) (k := k))
  convert hprod using 1
  · funext ω; rw [matrixProd_eq_tupleMatrixProd]; rfl
  · funext ω
    have h0 : (fun i : Fin k ↦ M (0 - (i.1 : ℤ)) ω) = fun i : Fin k ↦ M (idx₂ i) ω := by
      funext i; simp [idx₂]
    rw [sreProd_eq_tupleMatrixProd, h0]; rfl

private lemma map_infinitePi_eq {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → E} (hIndep : iIndepFun X μ)
    (hIdent : ∀ s, IdentDistrib (X s) (X 0) μ μ) :
    μ.map (fun ω s ↦ X s ω) = Measure.infinitePi (fun _ : ℤ ↦ μ.map (X 0)) := by
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map₀' fun s ↦ (hIdent s).aemeasurable_fst).mp hIndep]
  congr 1; funext s; exact (hIdent s).map_eq

private lemma integral_sreProd_canonical_lt_zero {Ω E ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι]
    {X : ℤ → Ω → E} (hIndep : iIndepFun X μ) (hIdent : ∀ s, IdentDistrib (X s) (X 0) μ μ)
    (ν : Measure E) (hν : ν = μ.map (X 0))
    {proj : E → Matrix ι ι ℝ} (hproj : Measurable proj) {k : ℕ} {L : ℝ}
    (hL : ∫ ω, truncLog L ‖matrixProd (fun s ↦ proj (X s ω)) k‖ ∂μ < 0) :
    ∫ η, truncLog L ‖sreProd (fun s ↦ proj (η s)) 0 k‖
      ∂(Measure.infinitePi (fun _ : ℤ ↦ ν)) < 0 := by
  let μ₀ := Measure.infinitePi (fun _ : ℤ ↦ ν)
  have hMap : μ.map (fun ω s ↦ X s ω) = μ₀ := by rw [map_infinitePi_eq hIndep hIdent, ← hν]
  have hΦ_meas : AEMeasurable (fun ω s ↦ X s ω) μ :=
    AEMeasurable.of_eval fun s ↦ (hIdent s).aemeasurable_fst
  have hM_indep : iIndepFun (fun s ω ↦ proj (X s ω)) μ :=
    hIndep.comp (fun _ ↦ proj) (fun _ ↦ hproj)
  have hM_ident : ∀ s, IdentDistrib (fun ω ↦ proj (X s ω)) (fun ω ↦ proj (X 0 ω)) μ μ :=
    fun s ↦ (hIdent s).comp hproj
  let gprod : (ℤ → E) → Matrix ι ι ℝ := fun η ↦ sreProd (fun s ↦ proj (η s)) 0 k
  have hgprod_meas : Measurable gprod :=
    (measurable_sreProd 0 k).comp (measurable_pi_iff.mpr fun s ↦ hproj.comp (measurable_pi_apply s))
  have hsre_ident : IdentDistrib
      (fun ω ↦ sreProd (fun s ↦ proj (X s ω)) 0 k) gprod μ μ₀ := by
    refine ⟨aemeasurable_sreProd_at (fun s ↦ (hM_ident s).aemeasurable_fst) 0 k,
      hgprod_meas.aemeasurable, ?_⟩
    change μ.map (gprod ∘ fun ω s ↦ X s ω) = μ₀.map gprod
    rw [← AEMeasurable.map_map_of_aemeasurable (hgprod_meas.aemeasurable.mono_measure
      (by rw [hMap])) hΦ_meas, hMap]
  have hid := (identDistrib_matrixProd_sreProd_of_iid hM_indep hM_ident k).trans hsre_ident
  have hg : Measurable (fun A : Matrix ι ι ℝ ↦ truncLog L ‖A‖) :=
    (measurable_truncLog L).comp measurable_opNorm
  change ∫ η, ((fun A ↦ truncLog L ‖A‖) ∘ gprod) η ∂μ₀ < 0
  rwa [← (hid.comp hg).integral_eq]

private lemma ae_summable_infinitePi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Measure (Matrix ι ι ℝ × (ι → ℝ))) [IsProbabilityMeasure ν]
    {k : ℕ} (hk : 0 < k) {L : ℝ}
    (hLyap : ∫ η : ℤ → Matrix ι ι ℝ × (ι → ℝ),
      truncLog L ‖sreProd (fun s ↦ (η s).1) 0 k‖ ∂(Measure.infinitePi fun _ ↦ ν) < 0)
    (hM_pos : Integrable (fun η : ℤ → Matrix ι ι ℝ × (ι → ℝ) ↦
      max (Real.log ‖(η 0).1‖) 0) (Measure.infinitePi fun _ ↦ ν))
    (hQ_pos : Integrable (fun η : ℤ → Matrix ι ι ℝ × (ι → ℝ) ↦
      max (Real.log ‖(η 0).2‖) 0) (Measure.infinitePi fun _ ↦ ν)) :
    ∀ t : ℤ, ∀ᵐ η ∂(Measure.infinitePi fun _ ↦ ν),
      Summable (fun n : ℕ ↦ ‖sreProd (fun s ↦ (η s).1) t n *ᵥ (η (t - n)).2‖) := by
  let μ₁ := Measure.infinitePi (fun _ : ℤ ↦ ν)
  let M₁ : ℤ → (ℤ → Matrix ι ι ℝ × (ι → ℝ)) → Matrix ι ι ℝ := fun s η ↦ (η s).1
  let Q₁ : ℤ → (ℤ → Matrix ι ι ℝ × (ι → ℝ)) → ι → ℝ := fun s η ↦ (η s).2
  let T₁ : (ℤ → Matrix ι ι ℝ × (ι → ℝ)) → _ := coordShift (· + (-1 : ℤ))
  have hT₁ : Ergodic T₁ μ₁ := ergodic_coordShift_add_infinitePi ν int_nsmul_neg_one_ne_zero
  have hLyap' : ∫ η, truncLog L ‖sreProd (M₁ · η) 0 k‖ ∂μ₁ < 0 := hLyap
  have hdiv : (∫ η, truncLog L ‖sreProd (M₁ · η) 0 k‖ ∂μ₁) / k < 0 :=
    div_neg_of_neg_of_pos hLyap' (Nat.cast_pos.mpr hk)
  let c : ℝ := ((∫ η, truncLog L ‖sreProd (M₁ · η) 0 k‖ ∂μ₁) / k) / 2
  have hc_neg : c < 0 := div_neg_of_neg_of_pos hdiv (by norm_num)
  have hc_lt : (∫ η, truncLog L ‖sreProd (M₁ · η) 0 k‖ ∂μ₁) / k < c := by dsimp [c]; linarith
  have hM₁_bound := ae_norm_sreProd_le_exp_of_ergodic hT₁ (M := M₁)
    (fun s ↦ (measurable_fst.comp (measurable_pi_apply s)).aemeasurable)
    (fun s η ↦ by simp [M₁, T₁, coordShift_apply, sub_eq_add_neg]) hk hLyap' (Or.inr hM_pos) hc_lt
  exact ae_summable_norm_of_contraction hT₁ (M := M₁) (Q := Q₁)
    (fun s ↦ (measurable_snd.comp (measurable_pi_apply s)).aemeasurable)
    (fun s η ↦ by simp [Q₁, T₁, coordShift_apply, sub_eq_add_neg]) hQ_pos hc_neg hM₁_bound

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Fintype ι] [DecidableEq ι]

/-- Exponential contraction of backward products for i.i.d. driving matrix sequences under
`HasNegativeTopLyapunov` and `log⁺ ‖M 0‖ ∈ L¹`. -/
theorem ae_norm_sreProd_le_exp_of_iid {M : ℤ → Ω → Matrix ι ι ℝ}
    (hM_indep : iIndepFun M μ) (hM_ident : ∀ s, IdentDistrib (M s) (M 0) μ μ)
    (hLyap : HasNegativeTopLyapunov M μ)
    (hM_pos : Integrable (fun ω ↦ max (Real.log ‖M 0 ω‖) 0) μ) :
    ∃ c : ℝ, c < 0 ∧ ∀ t : ℤ, ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ‖sreProd (M · ω) t n‖ ≤ C * Real.exp (c * n) := by
  obtain ⟨k, hk, L, _, hL⟩ := hLyap
  let ν := μ.map (M 0)
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hM_ident 0).aemeasurable_fst).mpr inferInstance
  let μ₀ := Measure.infinitePi (fun _ : ℤ ↦ ν)
  have hT₀ : Ergodic (coordShift (· + (-1 : ℤ)) : (ℤ → Matrix ι ι ℝ) → _) μ₀ :=
    ergodic_coordShift_add_infinitePi ν int_nsmul_neg_one_ne_zero
  have hΦ_meas : AEMeasurable (fun ω s ↦ M s ω) μ :=
    AEMeasurable.of_eval fun s ↦ (hM_ident s).aemeasurable_fst
  have hΦ_map : μ.map (fun ω s ↦ M s ω) = μ₀ := map_infinitePi_eq hM_indep hM_ident
  have heval0 : IdentDistrib (M 0) (fun η : ℤ → Matrix ι ι ℝ ↦ η 0) μ μ₀ :=
    ⟨(hM_ident 0).aemeasurable_fst, (measurable_pi_apply 0).aemeasurable,
      ((measurePreserving_eval_infinitePi (fun _ : ℤ ↦ ν) 0).map_eq).symm⟩
  have hM₀_pos : Integrable (fun η : ℤ → Matrix ι ι ℝ ↦ max (Real.log ‖η 0‖) 0) μ₀ :=
    (heval0.comp ((Real.measurable_log.comp measurable_opNorm).max
      measurable_const)).integrable_iff.mp hM_pos
  have hLyap₀ := integral_sreProd_canonical_lt_zero hM_indep hM_ident ν rfl measurable_id hL
  have hdiv : (∫ η : ℤ → Matrix ι ι ℝ, truncLog L ‖sreProd (fun s ↦ η s) 0 k‖ ∂μ₀) / k < 0 :=
    div_neg_of_neg_of_pos hLyap₀ (Nat.cast_pos.mpr hk)
  let c : ℝ := ((∫ η : ℤ → Matrix ι ι ℝ, truncLog L ‖sreProd (fun s ↦ η s) 0 k‖ ∂μ₀) / k) / 2
  have hc_neg : c < 0 := div_neg_of_neg_of_pos hdiv (by norm_num)
  have hc_lt : (∫ η : ℤ → Matrix ι ι ℝ, truncLog L ‖sreProd (fun s ↦ η s) 0 k‖ ∂μ₀) / k < c := by
    dsimp [c]; linarith
  refine ⟨c, hc_neg, fun t ↦ ?_⟩
  have hbound₀ := ae_norm_sreProd_le_exp_of_ergodic hT₀
    (fun s ↦ (measurable_pi_apply s).aemeasurable)
    (fun s η ↦ by simp [coordShift_apply, sub_eq_add_neg]) hk hLyap₀ (Or.inr hM₀_pos) hc_lt t
  have hS_ae : ∀ᵐ η ∂(μ.map (fun ω s ↦ M s ω)),
      η ∈ {η : ℤ → Matrix ι ι ℝ | ∃ q : ℕ, ∀ n : ℕ,
        ‖sreProd (fun s ↦ η s) t n‖ ≤ ((q : ℝ) + 1) * Real.exp (c * n)} := by
    rw [hΦ_map]; filter_upwards [hbound₀] with η ⟨C, _, hC⟩
    obtain ⟨q, hq⟩ := exists_nat_ge C
    exact ⟨q, fun n ↦ (hC n).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)⟩
  filter_upwards [ae_of_ae_map_set hΦ_meas measurableSet_sreProd_exp_bound hS_ae] with ω ⟨q, hq⟩
  exact ⟨(q : ℝ) + 1, by positivity, hq⟩

private lemma ae_summable_canonical_of_iid {M : ℤ → Ω → Matrix ι ι ℝ} {Q : ℤ → Ω → ι → ℝ}
    (hIndep : iIndepFun (fun s ω ↦ (M s ω, Q s ω)) μ)
    (hIdent : ∀ s, IdentDistrib (fun ω ↦ (M s ω, Q s ω)) (fun ω ↦ (M 0 ω, Q 0 ω)) μ μ)
    (hLyap : HasNegativeTopLyapunov M μ)
    (hM_pos : Integrable (fun ω ↦ max (Real.log ‖M 0 ω‖) 0) μ)
    (hQ_pos : Integrable (fun ω ↦ max (Real.log ‖Q 0 ω‖) 0) μ)
    (ν : Measure (Matrix ι ι ℝ × (ι → ℝ))) [IsProbabilityMeasure ν]
    (hν : ν = μ.map (fun ω ↦ (M 0 ω, Q 0 ω))) :
    ∀ t : ℤ, ∀ᵐ η ∂(Measure.infinitePi (fun _ : ℤ ↦ ν)),
      Summable (fun n : ℕ ↦ ‖sreProd (fun s ↦ (η s).1) t n *ᵥ (η (t - n)).2‖) := by
  obtain ⟨k, hk, L, _, hL⟩ := hLyap
  let μ₁ := Measure.infinitePi (fun _ : ℤ ↦ ν)
  have heval0 : IdentDistrib (fun ω ↦ (M 0 ω, Q 0 ω)) (fun η ↦ η 0) μ μ₁ :=
    ⟨(hIdent 0).aemeasurable_fst, (measurable_pi_apply 0).aemeasurable,
      by rw [← hν, ((measurePreserving_eval_infinitePi (fun _ : ℤ ↦ ν) 0).map_eq).symm]⟩
  have hM₁_pos : Integrable (fun η : ℤ → Matrix ι ι ℝ × (ι → ℝ) ↦ max (Real.log ‖(η 0).1‖) 0) μ₁ :=
    (heval0.comp (((Real.measurable_log.comp measurable_opNorm).max measurable_const).comp
      measurable_fst)).integrable_iff.mp hM_pos
  have hQ₁_pos : Integrable (fun η : ℤ → Matrix ι ι ℝ × (ι → ℝ) ↦ max (Real.log ‖(η 0).2‖) 0) μ₁ :=
    (heval0.comp (((Real.measurable_log.comp measurable_norm).max measurable_const).comp
      measurable_snd)).integrable_iff.mp hQ_pos
  have hLyap₁ := integral_sreProd_canonical_lt_zero hIndep hIdent ν hν measurable_fst hL
  exact ae_summable_infinitePi ν hk hLyap₁ hM₁_pos hQ₁_pos

/-- **Brandt (1986) convergence theorem** for i.i.d. affine recurrences under
`HasNegativeTopLyapunov`, `log⁺ ‖M 0‖ ∈ L¹`, and `log⁺ ‖Q 0‖ ∈ L¹`. -/
theorem ae_summable_causalSolution_of_iid {M : ℤ → Ω → Matrix ι ι ℝ} {Q : ℤ → Ω → ι → ℝ}
    (hIndep : iIndepFun (fun s ω ↦ (M s ω, Q s ω)) μ)
    (hIdent : ∀ s, IdentDistrib (fun ω ↦ (M s ω, Q s ω)) (fun ω ↦ (M 0 ω, Q 0 ω)) μ μ)
    (hLyap : HasNegativeTopLyapunov M μ)
    (hM_pos : Integrable (fun ω ↦ max (Real.log ‖M 0 ω‖) 0) μ)
    (hQ_pos : Integrable (fun ω ↦ max (Real.log ‖Q 0 ω‖) 0) μ) :
    ∀ t : ℤ, ∀ᵐ ω ∂μ, Summable (fun n : ℕ ↦ sreProd (M · ω) t n *ᵥ Q (t - n) ω) := by
  let ν := μ.map (fun ω ↦ (M 0 ω, Q 0 ω))
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hIdent 0).aemeasurable_fst).mpr inferInstance
  have hΦ_meas : AEMeasurable (fun ω s ↦ (M s ω, Q s ω)) μ :=
    AEMeasurable.of_eval fun s ↦ (hIdent s).aemeasurable_fst
  have hΦ_map : μ.map (fun ω s ↦ (M s ω, Q s ω)) = Measure.infinitePi fun _ : ℤ ↦ ν :=
    map_infinitePi_eq hIndep hIdent
  have hnorm₁ := ae_summable_canonical_of_iid hIndep hIdent hLyap hM_pos hQ_pos ν rfl
  intro t
  let f : ℕ → (ℤ → Matrix ι ι ℝ × (ι → ℝ)) → ι → ℝ :=
    fun n η ↦ sreProd (fun s ↦ (η s).1) t n *ᵥ (η (t - n)).2
  have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n ↦ by
    have hmulVec : Measurable (fun p : Matrix ι ι ℝ × (ι → ℝ) ↦ p.1 *ᵥ p.2) :=
      measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)).mul
          ((measurable_pi_apply j).comp measurable_snd)
    have h1 : Measurable (fun η : ℤ → Matrix ι ι ℝ × (ι → ℝ) ↦ sreProd (fun s ↦ (η s).1) t n) :=
      (measurable_sreProd t n).comp
        (measurable_pi_iff.mpr fun s ↦ measurable_fst.comp (measurable_pi_apply s))
    exact hmulVec.comp (h1.prodMk (measurable_snd.comp (measurable_pi_apply (t - n))))
  have hS_ae : ∀ᵐ η ∂(μ.map (fun ω s ↦ (M s ω, Q s ω))),
      η ∈ {η | Summable (fun n ↦ ‖f n η‖)} := by rw [hΦ_map]; exact hnorm₁ t
  filter_upwards [ae_of_ae_map_set hΦ_meas (measurableSet_summable_norm hf_meas) hS_ae] with ω hω
  exact hω.of_norm

/-- Almost-sure fixed-point equation
`causalSolution M Q t ω = M t ω *ᵥ causalSolution M Q (t - 1) ω + Q t ω` for i.i.d. affine
recurrences. -/
theorem ae_causalSolution_eq_mulVec_add_of_iid {M : ℤ → Ω → Matrix ι ι ℝ} {Q : ℤ → Ω → ι → ℝ}
    (hIndep : iIndepFun (fun s ω ↦ (M s ω, Q s ω)) μ)
    (hIdent : ∀ s, IdentDistrib (fun ω ↦ (M s ω, Q s ω)) (fun ω ↦ (M 0 ω, Q 0 ω)) μ μ)
    (hLyap : HasNegativeTopLyapunov M μ)
    (hM_pos : Integrable (fun ω ↦ max (Real.log ‖M 0 ω‖) 0) μ)
    (hQ_pos : Integrable (fun ω ↦ max (Real.log ‖Q 0 ω‖) 0) μ) (t : ℤ) :
    ∀ᵐ ω ∂μ, causalSolution M Q t ω = M t ω *ᵥ causalSolution M Q (t - 1) ω + Q t ω := by
  filter_upwards [ae_summable_causalSolution_of_iid hIndep hIdent hLyap hM_pos hQ_pos (t - 1)]
    with ω hsum
  exact causalSeries_eq_mulVec_add (M · ω) (Q · ω) t hsum

/-- Joint stationarity of `(M t, Q t, causalSolution M Q t)` for i.i.d. affine recurrences. -/
theorem identDistrib_triple_causalSolution_of_iid {M : ℤ → Ω → Matrix ι ι ℝ} {Q : ℤ → Ω → ι → ℝ}
    (hIndep : iIndepFun (fun s ω ↦ (M s ω, Q s ω)) μ)
    (hIdent : ∀ s, IdentDistrib (fun ω ↦ (M s ω, Q s ω)) (fun ω ↦ (M 0 ω, Q 0 ω)) μ μ)
    (hLyap : HasNegativeTopLyapunov M μ)
    (hM_pos : Integrable (fun ω ↦ max (Real.log ‖M 0 ω‖) 0) μ)
    (hQ_pos : Integrable (fun ω ↦ max (Real.log ‖Q 0 ω‖) 0) μ) (t₁ t₂ : ℤ) :
    IdentDistrib
      (fun ω ↦ (M t₁ ω, Q t₁ ω, causalSolution M Q t₁ ω))
      (fun ω ↦ (M t₂ ω, Q t₂ ω, causalSolution M Q t₂ ω)) μ μ := by
  let ν := μ.map (fun ω ↦ (M 0 ω, Q 0 ω))
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hIdent 0).aemeasurable_fst).mpr inferInstance
  let μ₁ := Measure.infinitePi (fun _ : ℤ ↦ ν)
  have hT₁ := measurePreserving_coordShift_infinitePi ν (add_left_injective (-1 : ℤ))
  have hΦ_meas : AEMeasurable (fun ω s ↦ (M s ω, Q s ω)) μ :=
    AEMeasurable.of_eval fun s ↦ (hIdent s).aemeasurable_fst
  have hΦ_map : μ.map (fun ω s ↦ (M s ω, Q s ω)) = μ₁ := map_infinitePi_eq hIndep hIdent
  have hsum₁ : ∀ t : ℤ, ∀ᵐ η ∂μ₁,
      Summable (fun n : ℕ ↦ sreProd (fun s ↦ (η s).1) t n *ᵥ (η (t - n)).2) := fun t ↦
    (ae_summable_canonical_of_iid hIndep hIdent hLyap hM_pos hQ_pos ν rfl t).mono
      fun _ h ↦ h.of_norm
  let M₁ : ℤ → (ℤ → Matrix ι ι ℝ × (ι → ℝ)) → Matrix ι ι ℝ := fun s η ↦ (η s).1
  let Q₁ : ℤ → (ℤ → Matrix ι ι ℝ × (ι → ℝ)) → ι → ℝ := fun s η ↦ (η s).2
  have hid₁ := identDistrib_triple_causalSolution_of_measurePreserving hT₁ (M := M₁) (Q := Q₁)
    (fun s ↦ (measurable_fst.comp (measurable_pi_apply s)).aemeasurable)
    (fun s ↦ (measurable_snd.comp (measurable_pi_apply s)).aemeasurable)
    (fun s η ↦ by simp [M₁, coordShift_apply, sub_eq_add_neg])
    (fun s η ↦ by simp [Q₁, coordShift_apply, sub_eq_add_neg]) hsum₁ t₁ t₂
  have hsum := ae_summable_causalSolution_of_iid hIndep hIdent hLyap hM_pos hQ_pos
  have hM_meas : ∀ s, AEMeasurable (M s) μ := fun s ↦ ((hIdent s).aemeasurable_fst).fst
  have hQ_meas : ∀ s, AEMeasurable (Q s) μ := fun s ↦ ((hIdent s).aemeasurable_fst).snd
  have hmeas : ∀ t, AEMeasurable (fun ω ↦ (M t ω, Q t ω, causalSolution M Q t ω)) μ := fun t ↦
    (hM_meas t).prodMk ((hQ_meas t).prodMk (aemeasurable_causalSolution hM_meas hQ_meas (hsum t)))
  have hcomp (t : ℤ) :
      (fun ω ↦ (M t ω, Q t ω, causalSolution M Q t ω)) =
        (fun η ↦ (M₁ t η, Q₁ t η, causalSolution M₁ Q₁ t η)) ∘
          fun ω s ↦ (M s ω, Q s ω) := by
    funext ω
    have hcs : causalSolution M Q t ω =
        causalSolution M₁ Q₁ t (fun s ↦ (M s ω, Q s ω)) := by
      rw [causalSolution_def, causalSolution_def]
    exact Prod.ext rfl (Prod.ext rfl hcs)
  refine ⟨hmeas t₁, hmeas t₂, ?_⟩
  rw [hcomp t₁, hcomp t₂,
    ← AEMeasurable.map_map_of_aemeasurable (hid₁.aemeasurable_fst.mono_measure (by rw [hΦ_map]))
      hΦ_meas,
    ← AEMeasurable.map_map_of_aemeasurable (hid₁.aemeasurable_snd.mono_measure (by rw [hΦ_map]))
      hΦ_meas,
    hΦ_map]
  exact hid₁.map_eq

/-- Stationarity of `causalSolution M Q t` for i.i.d. affine recurrences. -/
theorem identDistrib_causalSolution_of_iid {M : ℤ → Ω → Matrix ι ι ℝ} {Q : ℤ → Ω → ι → ℝ}
    (hIndep : iIndepFun (fun s ω ↦ (M s ω, Q s ω)) μ)
    (hIdent : ∀ s, IdentDistrib (fun ω ↦ (M s ω, Q s ω)) (fun ω ↦ (M 0 ω, Q 0 ω)) μ μ)
    (hLyap : HasNegativeTopLyapunov M μ)
    (hM_pos : Integrable (fun ω ↦ max (Real.log ‖M 0 ω‖) 0) μ)
    (hQ_pos : Integrable (fun ω ↦ max (Real.log ‖Q 0 ω‖) 0) μ) (t₁ t₂ : ℤ) :
    IdentDistrib (causalSolution M Q t₁) (causalSolution M Q t₂) μ μ :=
  (identDistrib_triple_causalSolution_of_iid hIndep hIdent hLyap hM_pos hQ_pos t₁ t₂).comp
    (measurable_snd.comp measurable_snd)

end BrandtIID

end AffineRecurrence

end ProbabilityTheory
