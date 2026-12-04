module

public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.Martingale.Semimartingale.Special
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.BrownianMotion.QuadraticVariation

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.QuadraticVariation.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Martingale.Local.Congruence
import TauCeti.Probability.Martingale.NullAugmentation
import TauCeti.Probability.Process.HittingTime

/-!
# Vanishing Quadratic Variation Obstruction to Special Semimartingales

This module establishes the discrete quadratic-variation $L^2$ second-moment estimate for uniformly
bounded martingales, the vanishing of continuous local martingales with vanishing discrete quadratic
variation, the reduction of additive local-martingale plus continuous bounded-variation
decompositions under vanishing quadratic variation, and the resulting obstruction to special
semimartingale decompositions of non-bounded-variation trajectories:

1. **Martingale discrete quadratic-variation $L^2$ bound**
   (`PaperLib.ProbabilityTheory.Martingale.integral_sq_quadraticSum_le`): for any uniformly bounded
   real martingale `N` (`|N t ω| ≤ R`) on a finite measure space and any monotone grid `g`,
   `∫ ω, (quadraticSum N g ω) ^ 2 ∂P ≤ 6 * R ^ 4 * P.real Set.univ`.
2. **Vanishing of local martingales with vanishing quadratic variation**
   (`PaperLib.ProbabilityTheory.ae_eq_zero_of_locally_martingale_of_tendstoInMeasure_quadraticSum`):
   via null-augmentation, localization, closed hitting-time boundedness, straddling-interval
   continuity, and $L^2$ uniform integrability, any `P`-a.s. continuous local martingale `M` started
   at `0` with `quadraticSum M (grid k) → 0` in `P`-measure vanishes `P`-a.s. simultaneously on
   `[0, T]`.
3. **Semimartingale drift reduction and bounded variation**
   (`PaperLib.ProbabilityTheory.ae_eq_add_of_locally_martingale_of_tendstoInMeasure_quadraticSum`,
   `PaperLib.ProbabilityTheory.ae_boundedVariationOn_of_locally_martingale_add_of_vanishing_qv`):
   any decomposition `X = X₀ + M + A` with `P`-a.s. continuous local martingale `M` (`M 0 =ᵐ[P] 0`)
   and `P`-a.s. continuous bounded-variation drift `A` whose discrete quadratic variation converges
   to `0` in `P`-measure reduces to `X t =ᵐ[P] X₀ + A t` on `[0, T]`, has `P`-a.s. bounded
   variation on every countable subset `D ⊆ [0, T]`, and has `P`-a.s. bounded variation on
   `[0, T]` when `X` is `P`-a.s. continuous on `[0, T]`.
4. **Obstruction to special semimartingales** (in `PaperLib.ProbabilityTheory`:
   `not_isSpecialSemimartingaleDecomp_of_vanishing_quadVar_of_not_bv`,
   `not_isSpecialSemimartingaleDecomp_of_vanishing_quadVar_of_isRightContinuous`,
   `not_isSpecialSemimartingaleDecomp_of_vanishing_quadVar_of_not_bv_countable`):
   refutations of `IsSpecialSemimartingaleDecomp ℱ P T X X₀ M A` under vanishing quadratic
   variation and failure of bounded variation (including the case where `M` is only `P`-a.s.
   right-continuous and `X, A` are `P`-a.s. continuous on `[0, T]`), together with nontrivial
   examples illustrating both vanishing and non-vanishing quadratic variation.

## Main declarations

* `PaperLib.ProbabilityTheory.Martingale.integral_sq_quadraticSum_le`
* `PaperLib.ProbabilityTheory.ae_eq_zero_of_locally_martingale_of_tendstoInMeasure_quadraticSum`
* `PaperLib.ProbabilityTheory.ae_eq_add_of_locally_martingale_of_tendstoInMeasure_quadraticSum`,
  `PaperLib.ProbabilityTheory.ae_boundedVariationOn_of_locally_martingale_add_of_vanishing_qv`
* In `PaperLib.ProbabilityTheory`:
  `not_isSpecialSemimartingaleDecomp_of_vanishing_quadVar_of_not_bv`,
  `not_isSpecialSemimartingaleDecomp_of_vanishing_quadVar_of_isRightContinuous`,
  `not_isSpecialSemimartingaleDecomp_of_vanishing_quadVar_of_not_bv_countable`
* `PaperLib.ProbabilityTheory.exists_nontrivial_isSpecialSemimartingaleDecomp_vanishingQuadVar`
* `PaperLib.ProbabilityTheory.gluedWienerProcess_isSpecialSemimartingaleDecomp_not_vanishingQuadVar`
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### Bounded martingale discrete quadratic-variation $L^2$ estimate -/

section MartingaleQuadSumL2

private lemma sq_le_sq_of_abs_le {x R : ℝ} (hx : |x| ≤ R) : x ^ 2 ≤ R ^ 2 := by
  have h := abs_le.mp hx
  nlinarith

private lemma condExp_martingale_sub {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {N : ℝ≥0 → Ω → ℝ}
    (hN : Martingale N ℱ P) {a b : ℝ≥0} (hab : a ≤ b) :
    P[N b - N a | ℱ a] =ᵐ[P] 0 := by
  filter_upwards [MeasureTheory.condExp_sub (m := ℱ a) (hN.integrable b) (hN.integrable a),
    hN.condExp_ae_eq hab] with ω h1 h2
  simp only [Pi.sub_apply, Pi.zero_apply] at h1 ⊢
  rw [h1, h2, condExp_of_stronglyMeasurable (ℱ.le a) (hN.stronglyMeasurable a) (hN.integrable a),
    sub_self]

private lemma integral_mul_sub_sq_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {N : ℝ≥0 → Ω → ℝ}
    (hN : Martingale N ℱ P) {R : ℝ} (hR : 0 ≤ R) (hN_bd : ∀ t ω, |N t ω| ≤ R)
    {a b : ℝ≥0} (hab : a ≤ b) {w : Ω → ℝ} (hw : StronglyMeasurable[ℱ a] w)
    {C : ℝ} (hC : 0 ≤ C) (hw_bd : ∀ ω, |w ω| ≤ C) :
    ∫ ω, w ω * (N b ω - N a ω) ^ 2 ∂P = ∫ ω, w ω * (N b ω ^ 2 - N a ω ^ 2) ∂P := by
  let h : Ω → ℝ := fun ω ↦ 2 * w ω * N a ω
  let D : Ω → ℝ := N b - N a
  have hN_sm (t : ℝ≥0) : StronglyMeasurable (N t) := (hN.stronglyMeasurable t).mono (ℱ.le t)
  have hw_sm : StronglyMeasurable w := hw.mono (ℱ.le a)
  have hhm : StronglyMeasurable[ℱ a] h := (hw.const_mul 2).mul (hN.stronglyMeasurable a)
  have hhb : ∀ ω, ‖h ω‖ ≤ 2 * C * R := fun ω ↦ by
    simp only [h, Real.norm_eq_abs, abs_mul, abs_of_pos (zero_lt_two' ℝ)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hw_bd ω) zero_le_two) (hN_bd a ω)
      (abs_nonneg _) (by positivity)
  have hD_int : Integrable D P := (hN.integrable b).sub (hN.integrable a)
  have hce0 : P[h * D | ℱ a] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    filter_upwards [condExp_stronglyMeasurable_mul_of_bound (ℱ.le a) hhm hD_int (2 * C * R)
      (.of_forall hhb), condExp_martingale_sub hN hab] with ω h1 h2
    simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢
    rw [h1, h2, mul_zero]
  have hint1 : Integrable (fun ω ↦ w ω * (N b ω ^ 2 - N a ω ^ 2)) P :=
    Integrable.of_bound (hw_sm.mul (((hN_sm b).pow 2).sub ((hN_sm a).pow 2))).aestronglyMeasurable
      (C * R ^ 2) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul (hw_bd ω) ?_ (abs_nonneg _) hC
        exact (abs_sub_le_iff.mpr ⟨by linarith [sq_le_sq_of_abs_le (hN_bd b ω), sq_nonneg (N a ω)],
          by linarith [sq_le_sq_of_abs_le (hN_bd a ω), sq_nonneg (N b ω)]⟩))
  have hint2 : Integrable (fun ω ↦ h ω * D ω) P :=
    Integrable.of_bound ((hhm.mono (ℱ.le a)).mul ((hN_sm b).sub (hN_sm a))).aestronglyMeasurable
      (2 * C * R * (2 * R)) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul (by simpa only [Real.norm_eq_abs] using hhb ω)
          ((abs_sub _ _).trans (by linarith [hN_bd b ω, hN_bd a ω])) (abs_nonneg _) ?_
        positivity)
  have hpoint : ∀ ω, w ω * (N b ω - N a ω) ^ 2 =
      w ω * (N b ω ^ 2 - N a ω ^ 2) - h ω * D ω := fun ω ↦ by
    simp only [h, D, Pi.sub_apply]; ring
  simp_rw [hpoint]
  rw [integral_sub hint1 hint2]
  have hint_zero : ∫ ω, h ω * D ω ∂P = 0 := by
    change ∫ ω, (h * D) ω ∂P = 0
    rw [← integral_condExp (ℱ.le a), integral_congr_ae hce0, integral_const, smul_zero]
  linarith

private lemma sq_sum_range_eq_add_two_sum_Ico (a : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, a j) ^ 2 =
      ∑ j ∈ Finset.range m, a j ^ 2 +
        2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ico (i + 1) m, a i * a j := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_sq, ih, Finset.sum_range_succ,
      Finset.sum_range_succ _ k, Finset.Ico_self, Finset.sum_empty, add_zero]
    have hsplit : ∑ i ∈ Finset.range k, ∑ j ∈ Finset.Ico (i + 1) (k + 1), a i * a j =
        ∑ i ∈ Finset.range k, ∑ j ∈ Finset.Ico (i + 1) k, a i * a j +
          (∑ i ∈ Finset.range k, a i) * a k := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_Ico_succ_top (Finset.mem_range.mp hi) _
    rw [hsplit]; ring

private lemma integral_quadraticSum_eq_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {N : ℝ≥0 → Ω → ℝ}
    (hN : Martingale N ℱ P) {R : ℝ} (hR : 0 ≤ R) (hN_bd : ∀ t ω, |N t ω| ≤ R)
    {m : ℕ} {g : Fin (m + 1) → ℝ≥0} (hg : Monotone g) :
    ∫ ω, quadraticSum N g ω ∂P = ∫ ω, (N (g (Fin.last m)) ω ^ 2 - N (g 0) ω ^ 2) ∂P := by
  have hN_sm (t : ℝ≥0) : StronglyMeasurable (N t) := (hN.stronglyMeasurable t).mono (ℱ.le t)
  have hsq_int (t : ℝ≥0) : Integrable (fun ω ↦ N t ω ^ 2) P :=
    Integrable.of_bound ((hN_sm t).pow 2).aestronglyMeasurable (R ^ 2) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq_of_abs_le (hN_bd t ω))
  have hsub_int (i : Fin m) : Integrable (fun ω ↦ N (g i.succ) ω ^ 2 - N (g i.castSucc) ω ^ 2) P :=
    (hsq_int (g i.succ)).sub (hsq_int (g i.castSucc))
  have hinc_int (i : Fin m) : Integrable (fun ω ↦ (N (g i.succ) ω - N (g i.castSucc) ω) ^ 2) P :=
    Integrable.of_bound (((hN_sm _).sub (hN_sm _)).pow 2).aestronglyMeasurable (4 * R ^ 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have habs : |N (g i.succ) ω - N (g i.castSucc) ω| ≤ 2 * R :=
          (abs_sub _ _).trans (by linarith [hN_bd (g i.succ) ω, hN_bd (g i.castSucc) ω])
        linarith [sq_le_sq_of_abs_le habs])
  have hstep (i : Fin m) :
      ∫ ω, (N (g i.succ) ω - N (g i.castSucc) ω) ^ 2 ∂P =
        ∫ ω, (N (g i.succ) ω ^ 2 - N (g i.castSucc) ω ^ 2) ∂P := by
    simpa only [one_mul] using integral_mul_sub_sq_eq hN hR hN_bd (hg (Fin.castSucc_le_succ i))
      (w := fun _ ↦ (1 : ℝ)) stronglyMeasurable_const zero_le_one (fun _ ↦ by norm_num)
  rw [quadraticSum_def, integral_finsetSum _ fun i _ ↦ hinc_int i]
  simp_rw [hstep]
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hsub_int i]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  exact Fin.sum_univ_succ_sub_castSucc (fun j ↦ N (g j) ω ^ 2)

/-- **Martingale discrete quadratic-variation $L^2$ bound**: for any uniformly bounded real
`ℱ`-martingale `N` (`|N t ω| ≤ R`) on a finite measure space and any monotone grid
`g : Fin (m + 1) → ℝ≥0`, the second moment of `quadraticSum N g` is bounded by
`6 * R ^ 4 * P.real Set.univ`. -/
theorem Martingale.integral_sq_quadraticSum_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {N : ℝ≥0 → Ω → ℝ}
    (hN : Martingale N ℱ P) {R : ℝ} (hR : 0 ≤ R) (hN_bd : ∀ t ω, |N t ω| ≤ R)
    {m : ℕ} {g : Fin (m + 1) → ℝ≥0} (hg : Monotone g) :
    ∫ ω, (quadraticSum N g ω) ^ 2 ∂P ≤ 6 * R ^ 4 * P.real Set.univ := by
  let u : ℕ → ℝ≥0 := fun k ↦ if hk : k ≤ m then g ⟨k, Nat.lt_succ_of_le hk⟩ else g (Fin.last m)
  have hu_mono : Monotone u := by
    intro a b hab
    dsimp only [u]
    split_ifs with ha hb hb
    · exact hg (Fin.mk_le_mk.mpr hab)
    · exact hg (Fin.le_last _)
    · omega
    · exact le_rfl
  let d : ℕ → Ω → ℝ := fun j ω ↦ N (u (j + 1)) ω - N (u j) ω
  have hN_sm (t : ℝ≥0) : StronglyMeasurable (N t) := (hN.stronglyMeasurable t).mono (ℱ.le t)
  have hd_sm (j : ℕ) : StronglyMeasurable (d j) := (hN_sm _).sub (hN_sm _)
  have hdm (j : ℕ) : StronglyMeasurable[ℱ (u (j + 1))] (d j) :=
    (hN.stronglyMeasurable (u (j + 1))).sub
      ((hN.stronglyMeasurable (u j)).mono (ℱ.mono (hu_mono (Nat.le_succ j))))
  have hdb (j : ℕ) (ω : Ω) : d j ω ^ 2 ≤ 4 * R ^ 2 := by
    have habs : |d j ω| ≤ 2 * R :=
      (abs_sub _ _).trans (by linarith [hN_bd (u (j + 1)) ω, hN_bd (u j) ω])
    linarith [sq_le_sq_of_abs_le habs]
  have hd2_int (j : ℕ) : Integrable (fun ω ↦ d j ω ^ 2) P :=
    Integrable.of_bound ((hd_sm j).pow 2).aestronglyMeasurable (4 * R ^ 2) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hdb j ω)
  have hd4_int (j : ℕ) : Integrable (fun ω ↦ d j ω ^ 4) P :=
    Integrable.of_bound ((hd_sm j).pow 4).aestronglyMeasurable (16 * R ^ 4) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h4 : d j ω ^ 4 = (d j ω ^ 2) ^ 2 := by ring
      rw [h4]
      nlinarith [hdb j ω, sq_nonneg (d j ω)])
  have hprod_int (i j : ℕ) : Integrable (fun ω ↦ d i ω ^ 2 * d j ω ^ 2) P :=
    Integrable.of_bound (((hd_sm i).pow 2).mul ((hd_sm j).pow 2)).aestronglyMeasurable
      (16 * R ^ 4) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        nlinarith [hdb i ω, hdb j ω, sq_nonneg (d i ω), sq_nonneg (d j ω)])
  have hN2_int (k : ℕ) : Integrable (fun ω ↦ N (u k) ω ^ 2) P :=
    Integrable.of_bound ((hN_sm _).pow 2).aestronglyMeasurable (R ^ 2) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact sq_le_sq_of_abs_le (hN_bd _ ω))
  have hsum_d2 : ∑ j ∈ Finset.range m, ∫ ω, d j ω ^ 2 ∂P ≤ R ^ 2 * P.real Set.univ := by
    have hstep (j : ℕ) : ∫ ω, d j ω ^ 2 ∂P = ∫ ω, (N (u (j + 1)) ω ^ 2 - N (u j) ω ^ 2) ∂P := by
      simpa only [one_mul] using integral_mul_sub_sq_eq hN hR hN_bd (hu_mono (Nat.le_succ j))
        (w := fun _ ↦ (1 : ℝ)) stronglyMeasurable_const zero_le_one (fun _ ↦ by norm_num)
    simp_rw [hstep]
    have hN2_sub_int (j : ℕ) : Integrable (fun ω ↦ N (u (j + 1)) ω ^ 2 - N (u j) ω ^ 2) P :=
      (hN2_int (j + 1)).sub (hN2_int j)
    rw [← integral_finsetSum (Finset.range m) fun j _ ↦ hN2_sub_int j]
    have htel : ∀ ω, ∑ j ∈ Finset.range m, (N (u (j + 1)) ω ^ 2 - N (u j) ω ^ 2) =
        N (u m) ω ^ 2 - N (u 0) ω ^ 2 :=
      fun ω ↦ Finset.sum_range_sub (fun k ↦ N (u k) ω ^ 2) m
    simp_rw [htel]
    calc ∫ ω, (N (u m) ω ^ 2 - N (u 0) ω ^ 2) ∂P
        ≤ ∫ _, R ^ 2 ∂P := integral_mono ((hN2_int m).sub (hN2_int 0)) (integrable_const _)
            fun ω ↦ by linarith [sq_le_sq_of_abs_le (hN_bd (u m) ω), sq_nonneg (N (u 0) ω)]
      _ = R ^ 2 * P.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
  have hcross : ∀ i ∈ Finset.range m,
      ∑ j ∈ Finset.Ico (i + 1) m, ∫ ω, d i ω ^ 2 * d j ω ^ 2 ∂P ≤
        R ^ 2 * ∫ ω, d i ω ^ 2 ∂P := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hstep : ∀ j ∈ Finset.Ico (i + 1) m,
        ∫ ω, d i ω ^ 2 * d j ω ^ 2 ∂P =
          ∫ ω, d i ω ^ 2 * (N (u (j + 1)) ω ^ 2 - N (u j) ω ^ 2) ∂P := fun j hj ↦
      integral_mul_sub_sq_eq hN hR hN_bd (hu_mono (Nat.le_succ j))
        (((hdm i).pow 2).mono (ℱ.mono (hu_mono (Finset.mem_Ico.mp hj).1)))
        (by positivity : 0 ≤ 4 * R ^ 2)
        (fun ω ↦ by rw [abs_of_nonneg (sq_nonneg _)]; exact hdb i ω)
    rw [Finset.sum_congr rfl hstep]
    have hsub_int (j : ℕ) :
        Integrable (fun ω ↦ d i ω ^ 2 * (N (u (j + 1)) ω ^ 2 - N (u j) ω ^ 2)) P :=
      Integrable.of_bound (((hd_sm i).pow 2).mul
        (((hN_sm _).pow 2).sub ((hN_sm _).pow 2))).aestronglyMeasurable (4 * R ^ 2 * R ^ 2)
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
          refine mul_le_mul (hdb i ω) ?_ (abs_nonneg _) (by positivity)
          exact abs_sub_le_iff.mpr
            ⟨by linarith [sq_le_sq_of_abs_le (hN_bd (u (j + 1)) ω), sq_nonneg (N (u j) ω)],
             by linarith [sq_le_sq_of_abs_le (hN_bd (u j) ω), sq_nonneg (N (u (j + 1)) ω)]⟩)
    rw [← integral_finsetSum _ fun j _ ↦ hsub_int j]
    have htel : (fun ω ↦ ∑ j ∈ Finset.Ico (i + 1) m,
        d i ω ^ 2 * (N (u (j + 1)) ω ^ 2 - N (u j) ω ^ 2)) =
        fun ω ↦ d i ω ^ 2 * (N (u m) ω ^ 2 - N (u (i + 1)) ω ^ 2) := by
      ext ω
      rw [← Finset.mul_sum, Finset.sum_Ico_sub (fun k ↦ N (u k) ω ^ 2) (Nat.succ_le_of_lt hi)]
    rw [htel, ← integral_const_mul]
    refine integral_mono (htel ▸ integrable_finsetSum _ fun j _ ↦ hsub_int j)
      ((hd2_int i).const_mul (R ^ 2)) fun ω ↦ ?_
    dsimp only
    nlinarith [sq_le_sq_of_abs_le (hN_bd (u m) ω), sq_nonneg (d i ω), sq_nonneg (N (u (i + 1)) ω)]
  have hqs_eq : ∀ ω, quadraticSum N g ω = ∑ j ∈ Finset.range m, d j ω ^ 2 := fun ω ↦ by
    rw [quadraticSum_def]
    dsimp only
    have hcongr : ∑ i : Fin m, (N (g i.succ) ω - N (g i.castSucc) ω) ^ 2 =
        ∑ i : Fin m, d (i : ℕ) ω ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hj0 : u (i : ℕ) = g i.castSucc := dite_eq_left i.isLt.le
      have hj1 : u ((i : ℕ) + 1) = g i.succ := dite_eq_left i.isLt
      simp only [d, hj0, hj1]
    rw [hcongr, Fin.sum_univ_eq_sum_range (fun j ↦ d j ω ^ 2)]
  have hexp : ∀ ω, (quadraticSum N g ω) ^ 2 =
      (∑ j ∈ Finset.range m, d j ω ^ 4) +
        2 * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ico (i + 1) m, d i ω ^ 2 * d j ω ^ 2 := fun ω ↦ by
    rw [hqs_eq ω]
    exact (sq_sum_range_eq_add_two_sum_Ico (fun j ↦ d j ω ^ 2) m).trans
      (congrArg (· + _) (Finset.sum_congr rfl fun _ _ ↦ by ring))
  have hint_diag : Integrable (fun ω ↦ ∑ j ∈ Finset.range m, d j ω ^ 4) P :=
    integrable_finsetSum _ fun j _ ↦ hd4_int j
  have hint_off : Integrable (fun ω ↦ ∑ i ∈ Finset.range m,
      ∑ j ∈ Finset.Ico (i + 1) m, d i ω ^ 2 * d j ω ^ 2) P :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hprod_int i j
  simp_rw [hexp]
  rw [integral_add hint_diag (hint_off.const_mul 2), integral_const_mul,
    integral_finsetSum _ fun j _ ↦ hd4_int j,
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hprod_int i j]
  have hdiag_le : ∑ j ∈ Finset.range m, ∫ ω, d j ω ^ 4 ∂P ≤
      4 * R ^ 2 * ∑ j ∈ Finset.range m, ∫ ω, d j ω ^ 2 ∂P := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← integral_const_mul]
    refine integral_mono (hd4_int j) ((hd2_int j).const_mul (4 * R ^ 2)) fun ω ↦ ?_
    dsimp only; rw [show d j ω ^ 4 = d j ω ^ 2 * d j ω ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (hdb j ω) (sq_nonneg _)
  have hoff_le : ∑ i ∈ Finset.range m,
      ∫ ω, ∑ j ∈ Finset.Ico (i + 1) m, d i ω ^ 2 * d j ω ^ 2 ∂P ≤
      R ^ 2 * ∑ i ∈ Finset.range m, ∫ ω, d i ω ^ 2 ∂P := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hprod_int i j]; exact hcross i hi
  nlinarith [sq_nonneg R]

end MartingaleQuadSumL2

/-! ### Vanishing of local martingales under vanishing quadratic variation -/

section VanishingQuadVarMartingale

private lemma clean_nullAugment_local_martingale_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} [SigmaFiniteFiltration P ℱ] {M : ℝ≥0 → Ω → ℝ}
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P)
    (hM0 : M 0 =ᵐ[P] 0) (hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) :
    ∃ M₁ : ℝ≥0 → NullMeasurableSpace Ω P → ℝ,
      StronglyAdapted (ℱ.nullAugment P) M₁ ∧
      (∀ ω, Continuous (fun t ↦ M₁ t ω)) ∧
      Locally (fun Y ↦ Martingale Y (ℱ.nullAugment P) P.completion)
        (ℱ.nullAugment P) M₁ P.completion ∧
      (∀ ω, M₁ 0 ω = 0) ∧
      (∀ᵐ ω ∂P, ∀ t, M₁ t ω = M t ω) := by
  have hM' := hM.martingale_nullAugment
  let τ := hM.localSeq
  let Z (n : ℕ) :=
    stoppedProcess (fun s ↦ {ω | (⊥ : WithTop ℝ≥0) < τ n ω}.indicator (M s)) (τ n)
  let G : Set Ω :=
    {ω | M 0 ω = 0 ∧ Continuous (fun t ↦ M t ω) ∧ Tendsto (fun n ↦ τ n ω) atTop (𝓝 ⊤)}
  let G' : Set (NullMeasurableSpace Ω P) := G
  have hGc_ae : ∀ᵐ ω ∂P, ω ∈ G :=
    hM0.and (hM_cont.and hM.isLocalizingSequence_localSeq.tendsto_top)
  have hG_meas (t : ℝ≥0) : MeasurableSet[ℱ.nullAugment P t] G' :=
    compl_compl G' ▸ (ℱ.measurableSet_nullAugment_of_null P t (mem_ae_iff.mp hGc_ae)).compl
  have hZ_eval (n : ℕ) (t : ℝ≥0) (x : Ω) (hn : (t : WithTop ℝ≥0) < τ n x) : Z n t x = M t x := by
    dsimp only [Z]
    rw [stoppedProcess_eq_of_le hn.le,
      indicator_of_mem (lt_of_le_of_lt bot_le hn : x ∈ {y | (⊥ : WithTop ℝ≥0) < τ n y})]
  let M₁ : ℝ≥0 → NullMeasurableSpace Ω P → ℝ := fun t ω ↦ G'.indicator (fun ω' ↦ M t ω') ω
  have hM₁_lim (t : ℝ≥0) (ω : NullMeasurableSpace Ω P) :
      M₁ t ω = limUnder atTop (fun n ↦ G'.indicator (fun ω' ↦ Z n t ω') ω) := by
    by_cases hω : ω ∈ G'
    · dsimp only [M₁]; rw [indicator_of_mem hω]
      refine ((tendsto_const_nhds (x := M t (ω : Ω))).congr' ?_).limUnder_eq.symm
      filter_upwards [hω.2.2.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))] with n hn
      rw [indicator_of_mem hω]; exact (hZ_eval n t (ω : Ω) hn).symm
    · dsimp only [M₁]; rw [indicator_of_notMem hω]
      simp_rw [indicator_of_notMem hω]; exact tendsto_const_nhds.limUnder_eq.symm
  have hM₁_sa : StronglyAdapted (ℱ.nullAugment P) M₁ := fun t ↦ by
    have hsm_lim : ∀ {m : MeasurableSpace (NullMeasurableSpace Ω P)}
        (g : ℕ → NullMeasurableSpace Ω P → ℝ),
        (∀ n, StronglyMeasurable[m] (g n)) →
        StronglyMeasurable[m] (fun ω ↦ limUnder atTop (fun n ↦ g n ω)) :=
      fun _ hg ↦ StronglyMeasurable.limUnder hg
    rw [funext (hM₁_lim t)]
    exact hsm_lim _ fun n ↦
      (((hM.stoppedProcess_localSeq n).stronglyAdapted t).mono
        (ℱ.le_nullAugment P t)).indicator (hG_meas t)
  have hM₁_cont (ω : NullMeasurableSpace Ω P) : Continuous (fun t ↦ M₁ t ω) := by
    by_cases hω : ω ∈ G'
    · exact hω.2.1.congr fun t ↦ (indicator_of_mem hω _).symm
    · exact continuous_const.congr fun t ↦ (indicator_of_notMem hω _).symm
  have hM₁_prog := (hM₁_sa.isStronglyPredictable_of_continuous hM₁_cont).isStronglyProgressive
  have hindist' : (fun t (ω : NullMeasurableSpace Ω P) ↦ M t ω) ≡ᵐ[P.completion] M₁ := by
    change ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, ∀ t, M t (ω : Ω) = M₁ t ω
    exact hGc_ae.mono fun ω hω t ↦ (indicator_of_mem hω _).symm
  have hM₁_zero (ω : NullMeasurableSpace Ω P) : M₁ 0 ω = 0 := by
    by_cases hω : ω ∈ G'
    · exact (indicator_of_mem hω _).trans hω.1
    · exact indicator_of_notMem hω _
  exact ⟨M₁, hM₁_sa, hM₁_cont, hM₁_prog.locally_martingale_of_indist hM' hindist',
    hM₁_zero, hGc_ae.mono fun ω hω t ↦ indicator_of_mem hω _⟩

private lemma continuous_indicator_stopped {Ω : Type*} {X : ℝ≥0 → Ω → ℝ}
    {τ : Ω → WithTop ℝ≥0} {ω : Ω} (hX : Continuous (fun t ↦ X t ω)) :
    Continuous (fun t ↦ stoppedProcess (fun s ↦ {ω' | (⊥ : WithTop ℝ≥0) < τ ω'}.indicator (X s))
      τ t ω) := by
  have heq (t : ℝ≥0) : stoppedProcess (fun s ↦ {ω' | (⊥ : WithTop ℝ≥0) < τ ω'}.indicator (X s))
      τ t ω = {ω' | (⊥ : WithTop ℝ≥0) < τ ω'}.indicator (stoppedProcess X τ t) ω :=
    congrFun₂ (stoppedProcess_indicator_comm'
      (s := {ω' | (⊥ : WithTop ℝ≥0) < τ ω'}) (u := X) (τ := τ)) t ω
  simp_rw [heq]
  by_cases hp : ω ∈ {ω' | (⊥ : WithTop ℝ≥0) < τ ω'}
  · exact (continuous_stoppedProcess hX τ).congr fun t ↦ (indicator_of_mem hp _).symm
  · exact continuous_const.congr fun t ↦ (indicator_of_notMem hp _).symm

private lemma abs_stoppedProcess_hittingAfter_le {Ω : Type*} {W : ℝ≥0 → Ω → ℝ}
    (hc : ∀ ω, Continuous (fun r ↦ W r ω)) (h0 : ∀ ω, W 0 ω = 0)
    {R : ℝ} (hR : 0 < R) (r : ℝ≥0) (ω : Ω) :
    |stoppedProcess W (hittingAfter (fun u ω' ↦ |W u ω'|) (Set.Ici R) 0) r ω| ≤ R := by
  let τ : Ω → WithTop ℝ≥0 := hittingAfter (fun u ω' ↦ |W u ω'|) (Set.Ici R) 0
  let v : ℝ≥0 := (min (r : WithTop ℝ≥0) (τ ω)).untopA
  have hv_coe : (v : WithTop ℝ≥0) = min (r : WithTop ℝ≥0) (τ ω) := by
    cases hτ : τ ω with
    | top => simp only [v, hτ, le_top, min_eq_left]; rfl
    | coe c => simp only [v, hτ, ← WithTop.coe_min]; rfl
  change |W v ω| ≤ R
  by_contra! hgt
  have hmem : R ∈ Set.Icc (|W 0 ω|) (|W v ω|) := by rw [h0 ω, abs_zero]; exact ⟨hR.le, hgt.le⟩
  obtain ⟨q, hqIcc, hqeq⟩ := intermediate_value_Icc (bot_le : (0 : ℝ≥0) ≤ v) (hc ω).abs.continuousOn
    hmem
  have hqlt : (q : WithTop ℝ≥0) < (v : WithTop ℝ≥0) :=
    WithTop.coe_lt_coe.mpr (lt_of_le_of_ne hqIcc.2 fun hqv ↦ hgt.ne' (hqv ▸ hqeq))
  exact not_lt_of_ge (hv_coe ▸ min_le_right (r : WithTop ℝ≥0) (τ ω))
    ((hittingAfter_le_of_mem hqIcc.1 (by simp [hqeq])).trans_lt hqlt)

private lemma sum_sq_stopped_le_of_continuousOn {f : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hf : ContinuousOn f (Set.Icc 0 T)) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ > 0, ∀ (u : WithTop ℝ≥0) {m : ℕ} (g : Fin (m + 1) → ℝ≥0),
      Monotone g → g 0 = 0 → g (Fin.last m) = T →
      ∀ {δ : ℝ}, (∀ i : Fin m, (g i.succ : ℝ) - g i.castSucc ≤ δ) → δ < γ →
        ∑ i : Fin m,
          (f (min (g i.succ : WithTop ℝ≥0) u).untopA -
            f (min (g i.castSucc : WithTop ℝ≥0) u).untopA) ^ 2 ≤
          ∑ i : Fin m, (f (g i.succ) - f (g i.castSucc)) ^ 2 + ε := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hf
  obtain ⟨γ, hγ, hclose⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  refine ⟨γ, hγ, fun u m g hg hg0 hgT δ hmesh hδ ↦ ?_⟩
  cases u with
  | top =>
    have huntop (t : ℝ≥0) : (min (t : WithTop ℝ≥0) ⊤).untopA = t := by
      simp only [min_top_right]; rfl
    simp_rw [huntop]
    linarith
  | coe c =>
    have huntop (t : ℝ≥0) : (min (t : WithTop ℝ≥0) (c : WithTop ℝ≥0)).untopA = min t c := by
      rw [← WithTop.coe_min]; rfl
    simp_rw [huntop]
    by_cases hTc : T ≤ c
    · have hmin (j : Fin (m + 1)) : min (g j) c = g j :=
        min_eq_left ((hg (Fin.le_last j)).trans (hgT ▸ hTc))
      simp_rw [hmin]
      linarith
    · have hcT : c < T := lt_of_not_ge hTc
      let a (i : Fin m) : ℝ := (f (min (g i.succ) c) - f (min (g i.castSucc) c)) ^ 2
      let b (i : Fin m) : ℝ := (f (g i.succ) - f (g i.castSucc)) ^ 2
      change ∑ i : Fin m, a i ≤ ∑ i : Fin m, b i + ε
      have hnon_straddle (i : Fin m) (hi : ¬ (g i.castSucc < c ∧ c < g i.succ)) : a i ≤ b i := by
        rcases le_or_gt c (g i.castSucc) with hci | hic
        · have hmin1 : min (g i.castSucc) c = c := min_eq_right hci
          have hmin2 : min (g i.succ) c = c :=
            min_eq_right (hci.trans (hg (Fin.castSucc_le_succ i)))
          dsimp only [a, b]
          rw [hmin1, hmin2, sub_self, zero_pow two_ne_zero]
          exact sq_nonneg _
        · have hle : g i.succ ≤ c := by
            by_contra hlt; exact hi ⟨hic, lt_of_not_ge hlt⟩
          have hmin1 : min (g i.castSucc) c = g i.castSucc :=
            min_eq_left ((hg (Fin.castSucc_le_succ i)).trans hle)
          have hmin2 : min (g i.succ) c = g i.succ := min_eq_left hle
          dsimp only [a, b]
          rw [hmin1, hmin2]
      by_cases hex : ∃ i₀ : Fin m, g i₀.castSucc < c ∧ c < g i₀.succ
      · obtain ⟨i₀, hi₀1, hi₀2⟩ := hex
        have huniq (i : Fin m) (hi : i ≠ i₀) : ¬ (g i.castSucc < c ∧ c < g i.succ) := by
          rintro ⟨h1, h2⟩
          rcases lt_or_gt_of_ne hi with hij | hji
          · have hle : g i.succ ≤ g i₀.castSucc := hg (Fin.succ_le_castSucc_iff.mpr hij)
            exact (h2.trans_le hle).not_gt hi₀1
          · have hle : g i₀.succ ≤ g i.castSucc := hg (Fin.succ_le_castSucc_iff.mpr hji)
            exact (hi₀2.trans_le hle).not_gt h1
        have hmem_c : c ∈ Set.Icc 0 T := ⟨zero_le, hcT.le⟩
        have hmem_l : g i₀.castSucc ∈ Set.Icc 0 T :=
          ⟨hg0 ▸ hg (Fin.zero_le _), hgT ▸ hg (Fin.le_last _)⟩
        have hdist : dist c (g i₀.castSucc) < γ := by
          rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hi₀1.le))]
          exact ((sub_le_sub_right (NNReal.coe_lt_coe.mpr hi₀2).le _).trans
            (hmesh i₀)).trans_lt hδ
        have hlt_sq : a i₀ < ε := by
          have hmin1 : min (g i₀.succ) c = c := min_eq_right hi₀2.le
          have hmin2 : min (g i₀.castSucc) c = g i₀.castSucc := min_eq_left hi₀1.le
          have hfd : |f c - f (g i₀.castSucc)| < Real.sqrt ε := by
            simpa only [Real.dist_eq] using hclose c hmem_c (g i₀.castSucc) hmem_l hdist
          calc a i₀ = |f c - f (g i₀.castSucc)| ^ 2 := by
                dsimp only [a]; rw [hmin1, hmin2, sq_abs]
            _ < (Real.sqrt ε) ^ 2 := pow_lt_pow_left₀ hfd (abs_nonneg _) two_ne_zero
            _ = ε := Real.sq_sqrt hε.le
        have hrest : ∑ i ∈ Finset.univ.erase i₀, a i ≤ ∑ i ∈ Finset.univ.erase i₀, b i :=
          Finset.sum_le_sum fun i hi ↦ hnon_straddle i (huniq i (Finset.ne_of_mem_erase hi))
        have hsub_le : ∑ i ∈ Finset.univ.erase i₀, b i ≤ ∑ i : Fin m, b i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ ↦ sq_nonneg _
        rw [← Finset.add_sum_erase Finset.univ a (Finset.mem_univ i₀)]
        linarith
      · push Not at hex
        calc ∑ i : Fin m, a i ≤ ∑ i : Fin m, b i :=
            Finset.sum_le_sum fun i _ ↦ hnon_straddle i fun ⟨h1, h2⟩ ↦ (hex i h1).not_gt h2
          _ ≤ ∑ i : Fin m, b i + ε := le_add_of_nonneg_right hε.le

private lemma integral_sq_terminal_eq_zero_of_ae_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {N : ℝ≥0 → Ω → ℝ}
    (hN : Martingale N ℱ P) {R : ℝ} (hR : 0 ≤ R) (hN_bd : ∀ t ω, |N t ω| ≤ R)
    (hN0 : ∀ ω, N 0 ω = 0) {T : ℝ≥0}
    {nGrid : ℕ → ℕ} {grid : ∀ k : ℕ, Fin (nGrid k + 1) → ℝ≥0}
    (hgrid_mono : ∀ k, Monotone (grid k)) (hgrid_zero : ∀ k, grid k 0 = 0)
    (hgrid_last : ∀ k, grid k (Fin.last (nGrid k)) = T)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ quadraticSum N (grid k) ω) atTop (𝓝 0)) :
    N T =ᵐ[P] 0 := by
  have hN_sm (t : ℝ≥0) : StronglyMeasurable (N t) := (hN.stronglyMeasurable t).mono (ℱ.le t)
  have hNT_sq_int : Integrable (fun ω ↦ N T ω ^ 2) P :=
    Integrable.of_bound ((hN_sm T).pow 2).aestronglyMeasurable (R ^ 2) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact sq_le_sq_of_abs_le (hN_bd T ω))
  have hconst_int (k : ℕ) : ∫ ω, N T ω ^ 2 ∂P = ∫ ω, quadraticSum N (grid k) ω ∂P := by
    rw [integral_quadraticSum_eq_sub hN hR hN_bd (hgrid_mono k), hgrid_last k, hgrid_zero k]
    simp only [hN0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  have hqs_sm (k : ℕ) : StronglyMeasurable (quadraticSum N (grid k)) := by
    rw [quadraticSum_def]
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ((hN_sm _).sub (hN_sm _)).pow 2
  have hqs_lp (k : ℕ) : MemLp (quadraticSum N (grid k)) 2 P :=
    MemLp.of_bound (hqs_sm k).aestronglyMeasurable ((nGrid k : ℝ) * (4 * R ^ 2))
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (quadraticSum_nonneg N (grid k) ω), quadraticSum_def]
        calc ∑ i : Fin (nGrid k), (N (grid k i.succ) ω - N (grid k i.castSucc) ω) ^ 2
            ≤ ∑ _ : Fin (nGrid k), (4 * R ^ 2 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              have habs : |N (grid k i.succ) ω - N (grid k i.castSucc) ω| ≤ 2 * R :=
                (abs_sub _ _).trans
                  (by linarith [hN_bd (grid k i.succ) ω, hN_bd (grid k i.castSucc) ω])
              linarith [sq_le_sq_of_abs_le habs]
          _ = (nGrid k : ℝ) * (4 * R ^ 2) := by simp)
  have hqs_int (k : ℕ) : Integrable (quadraticSum N (grid k)) P :=
    (hqs_lp k).integrable one_le_two
  have hint_sq_le_zero : ∫ ω, N T ω ^ 2 ∂P ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let ε₀ : ℝ := ε / (P.real Set.univ + 1)
    have hε₀ : 0 < ε₀ := div_pos hε (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one)
    let A (k : ℕ) : Set Ω := {ω | ε₀ ≤ quadraticSum N (grid k) ω}
    have hA_meas (k : ℕ) : MeasurableSet (A k) :=
      measurableSet_le measurable_const (hqs_sm k).measurable
    let ind (k : ℕ) : Ω → ℝ := (A k).indicator (fun _ ↦ 1)
    have hind_sm (k : ℕ) : StronglyMeasurable (ind k) :=
      stronglyMeasurable_const.indicator (hA_meas k)
    have hind_lp (k : ℕ) : MemLp (ind k) 2 P :=
      MemLp.of_bound (hind_sm k).aestronglyMeasurable 1 (.of_forall fun ω ↦ by
        by_cases hω : ω ∈ A k
        · simp [ind, hω]
        · simp [ind, hω])
    have hind_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ ind k ω) atTop (𝓝 0) := by
      filter_upwards [hae] with ω hω
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [hω.eventually (gt_mem_nhds hε₀)] with k hk
      exact Set.indicator_of_notMem (not_le_of_gt hk) _
    have hmeas_tendsto : Tendsto (fun k ↦ P.real (A k)) atTop (𝓝 0) := by
      have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun k ↦ (hind_sm k).aestronglyMeasurable) (integrable_const 1)
        (fun k ↦ .of_forall fun ω ↦ by
          by_cases hω : ω ∈ A k
          · simp [ind, hω]
          · simp [ind, hω])
        hind_lim
      simpa only [ind, integral_indicator (hA_meas _), setIntegral_const, smul_eq_mul, mul_one,
        integral_zero] using hdom
    have hcs (k : ℕ) :
        ∫ ω, (A k).indicator (quadraticSum N (grid k)) ω ∂P ≤
          Real.sqrt (P.real (A k)) * Real.sqrt (6 * R ^ 4 * P.real Set.univ) := by
      let u1 : Lp ℝ 2 P := (hind_lp k).toLp (ind k)
      let u2 : Lp ℝ 2 P := (hqs_lp k).toLp (quadraticSum N (grid k))
      have hinner : ∫ ω, (A k).indicator (quadraticSum N (grid k)) ω ∂P = @inner ℝ _ _ u1 u2 := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(hind_lp k).coeFn_toLp, (hqs_lp k).coeFn_toLp] with ω h1 h2
        change (A k).indicator (quadraticSum N (grid k)) ω =
          inner ℝ ((hind_lp k).toLp (ind k) ω) ((hqs_lp k).toLp (quadraticSum N (grid k)) ω)
        rw [h1, h2, Real.inner_apply, mul_comm]
        by_cases hω : ω ∈ A k
        · simp [ind, hω]
        · simp [ind, hω]
      have hnorm1 : ‖u1‖ ^ 2 = P.real (A k) := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq : ∫ ω, inner ℝ (u1 ω) (u1 ω) ∂P = ∫ ω, ind k ω ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [(hind_lp k).coeFn_toLp] with ω h1
          rw [h1, Real.inner_apply]
          by_cases hω : ω ∈ A k <;> simp [ind, hω]
        rw [heq]
        simp [ind, integral_indicator (hA_meas k)]
      have hnorm2 : ‖u2‖ ^ 2 ≤ 6 * R ^ 4 * P.real Set.univ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq : ∫ ω, inner ℝ (u2 ω) (u2 ω) ∂P = ∫ ω, (quadraticSum N (grid k) ω) ^ 2 ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [(hqs_lp k).coeFn_toLp] with ω h2
          rw [h2, Real.inner_apply, sq]
        rw [heq]
        exact Martingale.integral_sq_quadraticSum_le hN hR hN_bd (hgrid_mono k)
      have hle_norm1 : ‖u1‖ ≤ Real.sqrt (P.real (A k)) := by
        rw [← Real.sqrt_sq (norm_nonneg u1), hnorm1]
      have hle_norm2 : ‖u2‖ ≤ Real.sqrt (6 * R ^ 4 * P.real Set.univ) := by
        rw [← Real.sqrt_sq (norm_nonneg u2)]
        exact Real.sqrt_le_sqrt hnorm2
      rw [hinner]
      exact (real_inner_le_norm u1 u2).trans
        (mul_le_mul hle_norm1 hle_norm2 (norm_nonneg _) (Real.sqrt_nonneg _))
    have hbound (k : ℕ) :
        ∫ ω, N T ω ^ 2 ∂P ≤
          ε₀ * P.real Set.univ + Real.sqrt (P.real (A k)) *
            Real.sqrt (6 * R ^ 4 * P.real Set.univ) := by
      rw [hconst_int k]
      have hpt : ∀ ω, quadraticSum N (grid k) ω ≤
          ε₀ + (A k).indicator (quadraticSum N (grid k)) ω := fun ω ↦ by
        by_cases hω : ω ∈ A k
        · rw [Set.indicator_of_mem hω]
          linarith
        · rw [Set.indicator_of_notMem hω, add_zero]
          exact le_of_not_ge hω
      have hint_ind : Integrable ((A k).indicator (quadraticSum N (grid k))) P :=
        (hqs_int k).indicator (hA_meas k)
      calc ∫ ω, quadraticSum N (grid k) ω ∂P
          ≤ ∫ ω, (ε₀ + (A k).indicator (quadraticSum N (grid k)) ω) ∂P :=
            integral_mono (hqs_int k) ((integrable_const ε₀).add hint_ind) hpt
        _ = ε₀ * P.real Set.univ + ∫ ω, (A k).indicator (quadraticSum N (grid k)) ω ∂P := by
            rw [integral_add (integrable_const ε₀) hint_ind, integral_const, smul_eq_mul, mul_comm]
        _ ≤ ε₀ * P.real Set.univ + Real.sqrt (P.real (A k)) *
              Real.sqrt (6 * R ^ 4 * P.real Set.univ) := by linarith [hcs k]
    have hlim_rhs : Tendsto (fun k ↦ ε₀ * P.real Set.univ +
        Real.sqrt (P.real (A k)) * Real.sqrt (6 * R ^ 4 * P.real Set.univ))
        atTop (𝓝 (ε₀ * P.real Set.univ)) := by
      have h1 : Tendsto (fun k ↦ Real.sqrt (P.real (A k))) atTop (𝓝 0) := by
        have hcomp : Tendsto ((fun x ↦ Real.sqrt x) ∘ fun k ↦ P.real (A k)) atTop (𝓝 0) := by
          simpa only [Real.sqrt_zero] using
            Real.continuous_sqrt.continuousAt.tendsto.comp hmeas_tendsto
        exact hcomp
      simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (h1.mul_const _)
    have hle_ep : ∫ ω, N T ω ^ 2 ∂P ≤ ε₀ * P.real Set.univ :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_rhs hbound
    have he0_le : ε₀ * P.real Set.univ ≤ ε := by
      dsimp only [ε₀]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    exact hle_ep.trans he0_le
  have hint_sq_zero : ∫ ω, N T ω ^ 2 ∂P = 0 :=
    le_antisymm hint_sq_le_zero (integral_nonneg fun _ ↦ sq_nonneg _)
  exact ((integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    hNT_sq_int).mp hint_sq_zero).mono fun _ hω ↦ sq_eq_zero_iff.mp hω

private lemma ae_zero_of_clean_nullAugment {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsFiniteMeasure P'] {ℱ' : Filtration ℝ≥0 mΩ'} {M₁ : ℝ≥0 → Ω' → ℝ}
    (hM₁_cont : ∀ ω, Continuous (fun t ↦ M₁ t ω))
    (hM₁_loc : Locally (fun Y ↦ Martingale Y ℱ' P') ℱ' M₁ P')
    (hM₁_zero : ∀ ω, M₁ 0 ω = 0) (T : ℝ≥0)
    {nGrid : ℕ → ℕ} {grid : ∀ k : ℕ, Fin (nGrid k + 1) → ℝ≥0} {δ : ℕ → ℝ}
    (hgrid_mono : ∀ k, Monotone (grid k)) (hgrid_zero : ∀ k, grid k 0 = 0)
    (hgrid_last : ∀ k, grid k (Fin.last (nGrid k)) = T)
    (hmesh : ∀ k (i : Fin (nGrid k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hM₁_qv_ae : ∀ᵐ ω ∂P', Tendsto (fun k ↦ quadraticSum M₁ (grid k) ω) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P', ∀ t ∈ Set.Icc 0 T, M₁ t ω = 0 := by
  have hstop_zero (n k : ℕ) :
      ∀ᵐ ω ∂P', ∀ t ∈ Set.Icc 0 T,
        stoppedProcess
          (stoppedProcess (fun s ↦ {ω' | (⊥ : WithTop ℝ≥0) < hM₁_loc.localSeq n ω'}.indicator
            (M₁ s)) (hM₁_loc.localSeq n))
          (hittingAfter (fun t ω' ↦ |stoppedProcess
            (fun s ↦ {ω'' | (⊥ : WithTop ℝ≥0) < hM₁_loc.localSeq n ω''}.indicator
              (M₁ s)) (hM₁_loc.localSeq n) t ω'|) (Set.Ici ((k + 1 : ℕ) : ℝ)) 0)
          t ω = 0 := by
    let τ : Ω' → WithTop ℝ≥0 := hM₁_loc.localSeq n
    let Z : ℝ≥0 → Ω' → ℝ :=
      stoppedProcess (fun s ↦ {ω' | (⊥ : WithTop ℝ≥0) < τ ω'}.indicator (M₁ s)) τ
    have hZ_mart : Martingale Z ℱ' P' := hM₁_loc.stoppedProcess_localSeq n
    have hZ_cont (ω : Ω') : Continuous (fun t ↦ Z t ω) :=
      continuous_indicator_stopped (hM₁_cont ω)
    have hZ_zero (ω : Ω') : Z 0 ω = 0 := by
      dsimp only [Z]
      rw [stoppedProcess_eq_of_le bot_le]
      exact Set.indicator_apply_eq_zero.mpr fun _ ↦ hM₁_zero ω
    let R : ℝ := (k + 1 : ℕ)
    have hR : 0 < R := by positivity
    let η : Ω' → WithTop ℝ≥0 := hittingAfter (fun t ω' ↦ |Z t ω'|) (Set.Ici R) 0
    have hη : IsStoppingTime ℱ' η :=
      Adapted.isStoppingTime_hittingAfter_of_isClosed
        (fun t ↦ continuous_abs.measurable.comp ((hZ_mart.stronglyAdapted t).measurable))
        (fun ω ↦ (hZ_cont ω).abs) isClosed_Ici 0
    let N : ℝ≥0 → Ω' → ℝ := stoppedProcess Z η
    have hN_mart : Martingale N ℱ' P' := hZ_mart.stoppedProcess_of_continuous hZ_cont hη
    have hN_bd (t : ℝ≥0) (ω : Ω') : |N t ω| ≤ R :=
      abs_stoppedProcess_hittingAfter_le hZ_cont hZ_zero hR t ω
    have hN_zero (ω : Ω') : N 0 ω = 0 := by
      dsimp only [N]
      rw [stoppedProcess_eq_of_le bot_le]
      exact hZ_zero ω
    have hN_ae : ∀ᵐ ω ∂P', Tendsto (fun m ↦ quadraticSum N (grid m) ω) atTop (𝓝 0) := by
      filter_upwards [hM₁_qv_ae] with ω hω
      rw [Metric.tendsto_atTop]
      intro ε hε
      by_cases hτ : (⊥ : WithTop ℝ≥0) < τ ω
      · obtain ⟨γ, hγ, hbound⟩ := sum_sq_stopped_le_of_continuousOn (hM₁_cont ω).continuousOn
          (half_pos hε)
        obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hδ γ hγ
        obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hω (ε / 2) (half_pos hε)
        refine ⟨max K₁ K₂, fun m hm ↦ ?_⟩
        have hδm : δ m < γ := by
          have hk1 := hK₁ m ((le_max_left K₁ K₂).trans hm)
          rw [Real.dist_eq, sub_zero] at hk1
          exact (le_abs_self _).trans_lt hk1
        have hqvm : quadraticSum M₁ (grid m) ω < ε / 2 := by
          have hk2 := hK₂ m ((le_max_right K₁ K₂).trans hm)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (quadraticSum_nonneg M₁ (grid m) ω)] at hk2
          exact hk2
        have hN_eq (t : ℝ≥0) : N t ω = M₁ (min (t : WithTop ℝ≥0) (min (τ ω) (η ω))).untopA ω := by
          dsimp only [N, Z]
          have h2 : stoppedProcess
              (fun s ↦ stoppedProcess (fun s' ↦ {ω' | (⊥ : WithTop ℝ≥0) < τ ω'}.indicator
                (M₁ s')) τ s) η t ω =
              {ω' | (⊥ : WithTop ℝ≥0) < τ ω'}.indicator
                (stoppedProcess (stoppedProcess M₁ τ) η t) ω := by
            have hcomm2 := congrFun₂ (stoppedProcess_indicator_comm'
              (s := {ω' | (⊥ : WithTop ℝ≥0) < τ ω'}) (u := stoppedProcess M₁ τ) (τ := η)) t ω
            simp only [stoppedProcess_indicator_comm'] at hcomm2 ⊢
          rw [h2, Set.indicator_of_mem (hτ : ω ∈ {ω' | (⊥ : WithTop ℝ≥0) < τ ω'}),
            stoppedProcess_stoppedProcess, inf_comm]
          rfl
        have hN_qs : quadraticSum N (grid m) ω =
            ∑ i : Fin (nGrid m),
              (M₁ (min (grid m i.succ : WithTop ℝ≥0) (min (τ ω) (η ω))).untopA ω -
                M₁ (min (grid m i.castSucc : WithTop ℝ≥0) (min (τ ω) (η ω))).untopA ω) ^ 2 := by
          rw [quadraticSum_def]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [hN_eq (grid m i.succ), hN_eq (grid m i.castSucc)]
        have hM₁_qs : quadraticSum M₁ (grid m) ω =
            ∑ i : Fin (nGrid m), (M₁ (grid m i.succ) ω - M₁ (grid m i.castSucc) ω) ^ 2 :=
          congrFun (quadraticSum_def M₁ (grid m)) ω
        have hle := hbound (min (τ ω) (η ω)) (grid m) (hgrid_mono m) (hgrid_zero m)
          (hgrid_last m) (hmesh m) hδm
        rw [← hN_qs, ← hM₁_qs] at hle
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (quadraticSum_nonneg N (grid m) ω)]
        linarith
      · refine ⟨0, fun m _ ↦ ?_⟩
        have hN0_path : ∀ t, N t ω = 0 := fun t ↦ by
          have hZ0 (s : ℝ≥0) : Z s ω = 0 := by
            dsimp only [Z]
            rw [stoppedProcess_indicator_comm']
            exact Set.indicator_of_notMem (hτ : ω ∉ {ω' | (⊥ : WithTop ℝ≥0) < τ ω'}) _
          change Z (min (t : WithTop ℝ≥0) (η ω)).untopA ω = 0
          exact hZ0 _
        have hqs0 : quadraticSum N (grid m) ω = 0 := by
          rw [quadraticSum_def]
          exact Finset.sum_eq_zero fun i _ ↦ by simp [hN0_path]
        simpa [hqs0] using hε
    have hNT_zero : N T =ᵐ[P'] 0 :=
      integral_sq_terminal_eq_zero_of_ae_tendsto hN_mart hR.le hN_bd hN_zero hgrid_mono hgrid_zero
        hgrid_last hN_ae
    have hNt_zero (t : ℝ≥0) : N (min t T) =ᵐ[P'] 0 := by
      have htT : min t T ≤ T := min_le_right t T
      filter_upwards [hN_mart.condExp_ae_eq htT,
        condExp_congr_ae (m := ℱ' (min t T)) hNT_zero] with ω h1 h2
      rw [← h1, h2, condExp_zero]
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ≥0) T)
    have hD_coe : (Subtype.val '' D).Countable := hDc.image Subtype.val
    have hD_ae : ∀ᵐ ω ∂P', ∀ t ∈ Subtype.val '' D, N t ω = 0 :=
      (ae_ball_iff hD_coe).mpr fun t ht ↦ by
        obtain ⟨⟨t', ht'⟩, _, rfl⟩ := ht
        exact (hNt_zero t').mono fun ω hω ↦ by
          simpa only [min_eq_left ht'.2, Pi.zero_apply] using hω
    filter_upwards [hD_ae] with ω hω t ht
    have hN_cont : Continuous (fun s : Set.Icc (0 : ℝ≥0) T ↦ N s.1 ω) :=
      (continuous_stoppedProcess (hZ_cont ω) η).comp continuous_subtype_val
    have hconst_cont : Continuous (fun _ : Set.Icc (0 : ℝ≥0) T ↦ (0 : ℝ)) := continuous_const
    have heq_D : Set.EqOn (fun s : Set.Icc (0 : ℝ≥0) T ↦ N s.1 ω)
        (fun _ ↦ (0 : ℝ)) D := fun s hs ↦ hω s.1 ⟨s, hs, rfl⟩
    exact congr_fun (Continuous.ext_on hDd hN_cont hconst_cont heq_D) ⟨t, ht⟩
  have hall : ∀ᵐ ω ∂P', ∀ n k : ℕ, ∀ t ∈ Set.Icc 0 T,
      stoppedProcess
        (stoppedProcess (fun s ↦ {ω' | (⊥ : WithTop ℝ≥0) < hM₁_loc.localSeq n ω'}.indicator
          (M₁ s)) (hM₁_loc.localSeq n))
        (hittingAfter (fun t ω' ↦ |stoppedProcess
          (fun s ↦ {ω'' | (⊥ : WithTop ℝ≥0) < hM₁_loc.localSeq n ω''}.indicator
            (M₁ s)) (hM₁_loc.localSeq n) t ω'|) (Set.Ici ((k + 1 : ℕ) : ℝ)) 0)
        t ω = 0 :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦ hstop_zero n k
  have htop : ∀ᵐ ω ∂P', Tendsto (fun n ↦ hM₁_loc.localSeq n ω) atTop (𝓝 ⊤) :=
    hM₁_loc.isLocalizingSequence_localSeq.tendsto_top
  filter_upwards [hall, htop] with ω hω hτ_top t ht
  obtain ⟨n, hn⟩ := (hτ_top.eventually (eventually_gt_nhds (WithTop.coe_lt_top T))).exists
  let τ : Ω' → WithTop ℝ≥0 := hM₁_loc.localSeq n
  let Z : ℝ≥0 → Ω' → ℝ :=
    stoppedProcess (fun s ↦ {ω' | (⊥ : WithTop ℝ≥0) < τ ω'}.indicator (M₁ s)) τ
  have hZ_cont : Continuous (fun s ↦ Z s ω) := continuous_indicator_stopped (hM₁_cont ω)
  obtain ⟨B, hB⟩ := (isCompact_Icc.image hZ_cont.abs).bddAbove_image continuousOn_id
  obtain ⟨k, hk⟩ := exists_nat_gt B
  have hη_gt : (T : WithTop ℝ≥0) <
      hittingAfter (fun s ω' ↦ |Z s ω'|) (Set.Ici ((k + 1 : ℕ) : ℝ)) 0 ω := by
    by_contra hle
    push Not at hle
    rw [isClosed_Ici.hittingAfter_le_iff hZ_cont.abs] at hle
    obtain ⟨u, huIcc, huR⟩ := hle
    have hub : |Z u ω| ≤ B := hB ⟨|Z u ω|, ⟨u, huIcc, rfl⟩, rfl⟩
    have hlt : B < ((k + 1 : ℕ) : ℝ) := hk.trans (by exact_mod_cast Nat.lt_succ_self k)
    exact not_lt_of_ge (by simpa only [Set.mem_Ici] using huR) (hub.trans_lt hlt)
  have ht_lt_τ : (t : WithTop ℝ≥0) < τ ω := (WithTop.coe_le_coe.mpr ht.2).trans_lt hn
  have ht_lt_η : (t : WithTop ℝ≥0) <
      hittingAfter (fun s ω' ↦ |Z s ω'|) (Set.Ici ((k + 1 : ℕ) : ℝ)) 0 ω :=
    (WithTop.coe_le_coe.mpr ht.2).trans_lt hη_gt
  have h1 := hω n k t ht
  rw [stoppedProcess_eq_of_le ht_lt_η.le] at h1
  change Z t ω = 0 at h1
  dsimp only [Z] at h1
  rw [stoppedProcess_eq_of_le ht_lt_τ.le, Set.indicator_of_mem
    (lt_of_le_of_lt bot_le ht_lt_τ : ω ∈ {ω' | (⊥ : WithTop ℝ≥0) < τ ω'})] at h1
  exact h1

private lemma ae_eq_zero_of_locally_martingale_of_ae_tendsto_quadraticSum
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P) (hM0 : M 0 =ᵐ[P] 0)
    (hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) (T : ℝ≥0)
    {nGrid : ℕ → ℕ} {grid : ∀ k : ℕ, Fin (nGrid k + 1) → ℝ≥0} {δ : ℕ → ℝ}
    (hgrid_mono : ∀ k, Monotone (grid k)) (hgrid_zero : ∀ k, grid k 0 = 0)
    (hgrid_last : ∀ k, grid k (Fin.last (nGrid k)) = T)
    (hmesh : ∀ k (i : Fin (nGrid k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hM_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ quadraticSum M (grid k) ω) atTop (𝓝 0)) :
    (∀ t ∈ Set.Icc 0 T, M t =ᵐ[P] 0) ∧ (∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, M t ω = 0) := by
  have hfin_comp : @IsFiniteMeasure (NullMeasurableSpace Ω P)
      (eventuallyMeasurableSpace mΩ (ae P)) P.completion :=
    ⟨(P.completion_apply Set.univ).trans_lt (measure_lt_top P Set.univ)⟩
  obtain ⟨M₁, _, hM₁_cont, hM₁_loc, hM₁_zero, hM₁_ae⟩ :=
    clean_nullAugment_local_martingale_zero hM hM0 hM_cont
  have hM₁_qv_ae : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion,
      Tendsto (fun k ↦ quadraticSum M₁ (grid k) ω) atTop (𝓝 0) := by
    change ∀ᵐ ω ∂P,
      Tendsto (fun k ↦ quadraticSum M₁ (grid k) (ω : NullMeasurableSpace Ω P)) atTop (𝓝 0)
    filter_upwards [hM_ae, hM₁_ae] with ω hω h1
    refine hω.congr fun k ↦ ?_
    simp only [quadraticSum_def]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [h1 (grid k i.succ), h1 (grid k i.castSucc)]
  have hae_M₁_P : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, M₁ t ω = 0 :=
    @ae_zero_of_clean_nullAugment (NullMeasurableSpace Ω P) (eventuallyMeasurableSpace mΩ (ae P))
      P.completion hfin_comp (ℱ.nullAugment P) M₁ hM₁_cont hM₁_loc hM₁_zero T nGrid grid δ
      hgrid_mono hgrid_zero hgrid_last hmesh hδ hM₁_qv_ae
  have hae_M : ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, M t ω = 0 := by
    filter_upwards [hae_M₁_P, hM₁_ae] with ω h1 h2 t ht
    exact (h2 t).symm.trans (h1 t ht)
  exact ⟨fun t ht ↦ hae_M.mono fun ω hω ↦ hω t ht, hae_M⟩

/-- **Vanishing of local martingales with vanishing discrete quadratic variation**:
on a finite measure space, if `M` is a local `(ℱ, P)`-martingale with `M 0 =ᵐ[P] 0` and `P`-a.s.
continuous sample paths whose discrete quadratic variation `quadraticSum M (grid k)` converges to
`0` in `P`-measure along a vanishing-mesh family of monotone grids on `[0, T]`, then `M t =ᵐ[P] 0`
for every `t ∈ [0, T]` and `∀ᵐ ω ∂P, ∀ t ∈ [0, T], M t ω = 0`. -/
theorem ae_eq_zero_of_locally_martingale_of_tendstoInMeasure_quadraticSum
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P) (hM0 : M 0 =ᵐ[P] 0)
    (hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) (T : ℝ≥0)
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {N : ι → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0} {δ : ι → ℝ}
    (hgrid_mono : ∀ k, Monotone (grid k)) (hgrid_zero : ∀ k, grid k 0 = 0)
    (hgrid_last : ∀ k, grid k (Fin.last (N k)) = T)
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0))
    (hM_qv : TendstoInMeasure P (fun k ↦ quadraticSum M (grid k)) l 0) :
    (∀ t ∈ Set.Icc 0 T, M t =ᵐ[P] 0) ∧ (∀ᵐ ω ∂P, ∀ t ∈ Set.Icc 0 T, M t ω = 0) := by
  obtain ⟨ms, hms⟩ := exists_seq_tendsto l
  obtain ⟨ns, hns, hae⟩ := (hM_qv.comp hms).exists_seq_tendsto_ae
  exact ae_eq_zero_of_locally_martingale_of_ae_tendsto_quadraticSum hM hM0 hM_cont T
    (fun m ↦ hgrid_mono (ms (ns m))) (fun m ↦ hgrid_zero (ms (ns m)))
    (fun m ↦ hgrid_last (ms (ns m))) (fun m i ↦ hmesh (ms (ns m)) i)
    ((hδ.comp hms).comp hns.tendsto_atTop) hae

end VanishingQuadVarMartingale

/-! ### Semimartingale drift reduction and obstruction to special decompositions -/

section SemimartingaleObstruction

private lemma eVariationOn_const_add {f : ℝ≥0 → ℝ} (c : ℝ) (s : Set ℝ≥0) :
    eVariationOn (fun t ↦ c + f t) s = eVariationOn f s := by
  dsimp only [eVariationOn]
  simp_rw [edist_add_left]

private lemma boundedVariationOn_of_ae_eq_add_bv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {T : ℝ≥0} {X A : ℝ≥0 → Ω → ℝ} {X₀ : Ω → ℝ}
    (hA_bv : ∀ᵐ ω ∂P, BoundedVariationOn (fun t ↦ A t ω) (Set.Icc 0 T))
    (hX_eq : ∀ t ∈ Set.Icc 0 T, X t =ᵐ[P] fun ω ↦ X₀ ω + A t ω)
    {D : Set ℝ≥0} (hD_count : D.Countable) (hD_sub : D ⊆ Set.Icc 0 T) :
    ∀ᵐ ω ∂P, BoundedVariationOn (fun t ↦ X t ω) D := by
  have hD_ae : ∀ᵐ ω ∂P, ∀ t ∈ D, X t ω = X₀ ω + A t ω :=
    (ae_ball_iff hD_count).mpr fun t ht ↦ hX_eq t (hD_sub ht)
  filter_upwards [hA_bv, hD_ae] with ω hbv heq
  rw [BoundedVariationOn, eVariationOn.congr (fun t ht ↦ heq t ht), eVariationOn_const_add]
  exact hbv.mono hD_sub

/-- **Drift reduction under vanishing quadratic variation**: if `X = X₀ + M + A` a.e. at each
`t ∈ [0, T]` with a `P`-a.s. continuous local martingale `M` (`M 0 =ᵐ[P] 0`), a `P`-a.s. continuous
bounded-variation drift `A` on `[0, T]`, and `quadraticSum X (grid k) → 0` in `P`-measure along a
vanishing-mesh family of monotone grids on `[0, T]`, then `X t =ᵐ[P] X₀ + A t` for every
`t ∈ [0, T]` and `X` has `P`-a.s. bounded variation on every countable subset `D ⊆ [0, T]`. -/
theorem ae_eq_add_of_locally_martingale_of_tendstoInMeasure_quadraticSum
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {X M A : ℝ≥0 → Ω → ℝ} {X₀ : Ω → ℝ}
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P) (hM0 : M 0 =ᵐ[P] 0)
    (hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hA_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ A t ω) (Set.Icc 0 T))
    (hA_bv : ∀ᵐ ω ∂P, BoundedVariationOn (fun t ↦ A t ω) (Set.Icc 0 T))
    (hX_eq : ∀ t ∈ Set.Icc 0 T, X t =ᵐ[P] fun ω ↦ X₀ ω + M t ω + A t ω)
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {N : ι → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0} {δ : ι → ℝ}
    (hgrid_mono : ∀ k, Monotone (grid k)) (hgrid_zero : ∀ k, grid k 0 = 0)
    (hgrid_last : ∀ k, grid k (Fin.last (N k)) = T)
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0))
    (hX_qv : TendstoInMeasure P (fun k ↦ quadraticSum X (grid k)) l 0) :
    (∀ t ∈ Set.Icc 0 T, X t =ᵐ[P] fun ω ↦ X₀ ω + A t ω) ∧
      (∀ D : Set ℝ≥0, D.Countable → D ⊆ Set.Icc 0 T →
        ∀ᵐ ω ∂P, BoundedVariationOn (fun t ↦ X t ω) D) := by
  obtain ⟨ms, hms⟩ := exists_seq_tendsto l
  obtain ⟨ns, hns, haeX⟩ := (hX_qv.comp hms).exists_seq_tendsto_ae
  let φ : ℕ → ι := ms ∘ ns
  have hδ_φ : Tendsto (δ ∘ φ) atTop (𝓝 0) := (hδ.comp hms).comp hns.tendsto_atTop
  have hgrid_eq (m : ℕ) :
      quadraticSum X (grid (φ m)) =ᵐ[P] quadraticSum (M + A) (grid (φ m)) := by
    have hpt (j : Fin (N (φ m) + 1)) :
        X (grid (φ m) j) =ᵐ[P] fun ω ↦ X₀ ω + M (grid (φ m) j) ω + A (grid (φ m) j) ω :=
      hX_eq (grid (φ m) j) ⟨hgrid_zero (φ m) ▸ hgrid_mono (φ m) (Fin.zero_le j),
        hgrid_last (φ m) ▸ hgrid_mono (φ m) (Fin.le_last j)⟩
    have hall : ∀ᵐ ω ∂P, ∀ j : Fin (N (φ m) + 1),
        X (grid (φ m) j) ω = X₀ ω + M (grid (φ m) j) ω + A (grid (φ m) j) ω :=
      ae_all_iff.mpr hpt
    filter_upwards [hall] with ω hω
    rw [quadraticSum_def, quadraticSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hω i.succ, hω i.castSucc]
    simp only [Pi.add_apply]
    ring
  have hM_ae : ∀ᵐ ω ∂P, Tendsto (fun m ↦ quadraticSum M (grid (φ m)) ω) atTop (𝓝 0) := by
    filter_upwards [haeX, ae_all_iff.mpr hgrid_eq, hM_cont, hA_cont, hA_bv]
      with ω hXω heqω hMc hAc hAbv
    have hMA_lim : Tendsto (fun m ↦ quadraticSum (M + A) (grid (φ m)) ω) atTop (𝓝 0) :=
      hXω.congr fun m ↦ heqω m
    have hdiff_lim := tendsto_quadraticSum_add_sub_of_continuousOn_boundedVariationOn
      hMc.continuousOn hAc hAbv (fun m ↦ hgrid_mono (φ m)) (fun m ↦ hgrid_zero (φ m))
      (fun m ↦ hgrid_last (φ m)) (fun m i ↦ hmesh (φ m) i) hδ_φ
    have hneg : Tendsto (fun m ↦ -(quadraticSum (M + A) (grid (φ m)) ω -
        quadraticSum M (grid (φ m)) ω - quadraticSum (M + A) (grid (φ m)) ω)) atTop (𝓝 0) := by
      simpa only [sub_self, neg_zero] using (hdiff_lim.sub hMA_lim).neg
    exact hneg.congr fun m ↦ by ring
  have hM_zero : ∀ t ∈ Set.Icc 0 T, M t =ᵐ[P] 0 :=
    (ae_eq_zero_of_locally_martingale_of_ae_tendsto_quadraticSum hM hM0 hM_cont T
      (fun m ↦ hgrid_mono (φ m)) (fun m ↦ hgrid_zero (φ m)) (fun m ↦ hgrid_last (φ m))
      (fun m i ↦ hmesh (φ m) i) hδ_φ hM_ae).1
  have hX_red : ∀ t ∈ Set.Icc 0 T, X t =ᵐ[P] fun ω ↦ X₀ ω + A t ω := fun t ht ↦ by
    filter_upwards [hX_eq t ht, hM_zero t ht] with ω hxt hmt
    simp only [Pi.zero_apply] at hmt
    linarith
  exact ⟨hX_red, fun D hDc hDsub ↦ boundedVariationOn_of_ae_eq_add_bv hA_bv hX_red hDc hDsub⟩

/-- **Full-interval bounded variation under path continuity and vanishing quadratic variation**:
under the hypotheses of `ae_eq_add_of_locally_martingale_of_tendstoInMeasure_quadraticSum`, if `X`
is also `P`-a.s. continuous on `[0, T]`, then `X` has `P`-a.s. bounded variation on `[0, T]`. -/
theorem ae_boundedVariationOn_of_locally_martingale_add_of_vanishing_qv
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {X M A : ℝ≥0 → Ω → ℝ} {X₀ : Ω → ℝ}
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P) (hM0 : M 0 =ᵐ[P] 0)
    (hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hA_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ A t ω) (Set.Icc 0 T))
    (hA_bv : ∀ᵐ ω ∂P, BoundedVariationOn (fun t ↦ A t ω) (Set.Icc 0 T))
    (hX_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T))
    (hX_eq : ∀ t ∈ Set.Icc 0 T, X t =ᵐ[P] fun ω ↦ X₀ ω + M t ω + A t ω)
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {N : ι → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0} {δ : ι → ℝ}
    (hgrid_mono : ∀ k, Monotone (grid k)) (hgrid_zero : ∀ k, grid k 0 = 0)
    (hgrid_last : ∀ k, grid k (Fin.last (N k)) = T)
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0))
    (hX_qv : TendstoInMeasure P (fun k ↦ quadraticSum X (grid k)) l 0) :
    ∀ᵐ ω ∂P, BoundedVariationOn (fun t ↦ X t ω) (Set.Icc 0 T) := by
  have hX_red : ∀ t ∈ Set.Icc 0 T, X t =ᵐ[P] fun ω ↦ X₀ ω + A t ω :=
    (ae_eq_add_of_locally_martingale_of_tendstoInMeasure_quadraticSum hM hM0 hM_cont hA_cont hA_bv
      hX_eq hgrid_mono hgrid_zero hgrid_last hmesh hδ hX_qv).1
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ≥0) T)
  have hD_coe : (Subtype.val '' D).Countable := hDc.image Subtype.val
  have hD_ae : ∀ᵐ ω ∂P, ∀ t ∈ Subtype.val '' D, X t ω = X₀ ω + A t ω :=
    (ae_ball_iff hD_coe).mpr fun t ht ↦ by
      obtain ⟨⟨t', ht'⟩, _, rfl⟩ := ht
      exact hX_red t' ht'
  filter_upwards [hX_cont, hA_cont, hA_bv, hD_ae] with ω hXc hAc hAbv hDω
  have hX_sub : Continuous (fun s : Set.Icc (0 : ℝ≥0) T ↦ X s.1 ω) :=
    hXc.comp_continuous continuous_subtype_val fun s ↦ s.2
  have hA_sub : Continuous (fun s : Set.Icc (0 : ℝ≥0) T ↦ X₀ ω + A s.1 ω) :=
    continuous_const.add (hAc.comp_continuous continuous_subtype_val fun s ↦ s.2)
  have heq_D : Set.EqOn (fun s : Set.Icc (0 : ℝ≥0) T ↦ X s.1 ω)
      (fun s : Set.Icc (0 : ℝ≥0) T ↦ X₀ ω + A s.1 ω) D :=
    fun s hs ↦ hDω s.1 ⟨s, hs, rfl⟩
  have heq_sub := Continuous.ext_on hDd hX_sub hA_sub heq_D
  have hIcc_eq : Set.EqOn (fun t ↦ X t ω) (fun t ↦ X₀ ω + A t ω) (Set.Icc 0 T) :=
    fun t ht ↦ congr_fun heq_sub ⟨t, ht⟩
  rw [BoundedVariationOn, eVariationOn.congr hIcc_eq, eVariationOn_const_add]
  exact hAbv

/-- **Obstruction to special semimartingales under vanishing quadratic variation (continuous)**:
no `P`-a.s. continuous process `X` whose discrete quadratic variation converges to `0` in
`P`-measure on `[0, T]` and which fails to have `P`-a.s. bounded variation on `[0, T]` can admit
a special semimartingale decomposition `IsSpecialSemimartingaleDecomp ℱ P T X X₀ M A` with
`P`-a.s. continuous `M` and `P`-a.s. continuous `A` on `[0, T]`. -/
theorem not_isSpecialSemimartingaleDecomp_of_vanishing_quadVar_of_not_bv
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {X₀ : Ω → ℝ}
    {M A : ℝ≥0 → Ω → ℝ}
    (hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hA_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ A t ω) (Set.Icc 0 T))
    (hX_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T))
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {N : ι → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0} {δ : ι → ℝ}
    (hgrid_mono : ∀ k, Monotone (grid k)) (hgrid_zero : ∀ k, grid k 0 = 0)
    (hgrid_last : ∀ k, grid k (Fin.last (N k)) = T)
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0))
    (hX_qv : TendstoInMeasure P (fun k ↦ quadraticSum X (grid k)) l 0)
    (hnot_bv : ¬ ∀ᵐ ω ∂P, BoundedVariationOn (fun t ↦ X t ω) (Set.Icc 0 T)) :
    ¬ IsSpecialSemimartingaleDecomp ℱ P T X X₀ M A := by
  intro h
  have hA_bv : ∀ᵐ ω ∂P, BoundedVariationOn (fun t ↦ A t ω) (Set.Icc 0 T) :=
    .of_forall fun ω ↦ by
      simpa only [Set.univ_inter] using
        h.locallyBoundedVariationOn_drift ω 0 T (Set.mem_univ _) (Set.mem_univ _)
  exact hnot_bv (ae_boundedVariationOn_of_locally_martingale_add_of_vanishing_qv
    h.locally_martingale h.martingale_zero hM_cont hA_cont hA_bv hX_cont (fun _ ht ↦ h.ae_eq_add ht)
    hgrid_mono hgrid_zero hgrid_last hmesh hδ hX_qv)

/-- **Obstruction to special semimartingales (right-continuous local martingale case)**:
if `X` and `A` are `P`-a.s. continuous on `[0, T]`, `M` is `P`-a.s. right-continuous,
`quadraticSum X (grid k) → 0` in `P`-measure on `[0, T]`, and `X` fails to have `P`-a.s. bounded
variation on `[0, T]`, then `¬ IsSpecialSemimartingaleDecomp ℱ P T X X₀ M A`. -/
theorem not_isSpecialSemimartingaleDecomp_of_vanishing_quadVar_of_isRightContinuous
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {X₀ : Ω → ℝ}
    {M A : ℝ≥0 → Ω → ℝ}
    (hM_rc : ∀ᵐ ω ∂P, IsRightContinuous (fun t ↦ M t ω))
    (hA_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ A t ω) (Set.Icc 0 T))
    (hX_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T))
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {N : ι → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0} {δ : ι → ℝ}
    (hgrid_mono : ∀ k, Monotone (grid k)) (hgrid_zero : ∀ k, grid k 0 = 0)
    (hgrid_last : ∀ k, grid k (Fin.last (N k)) = T)
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0))
    (hX_qv : TendstoInMeasure P (fun k ↦ quadraticSum X (grid k)) l 0)
    (hnot_bv : ¬ ∀ᵐ ω ∂P, BoundedVariationOn (fun t ↦ X t ω) (Set.Icc 0 T)) :
    ¬ IsSpecialSemimartingaleDecomp ℱ P T X X₀ M A := by
  intro h
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ≥0) T)
  let D' : Set ℝ≥0 := (Subtype.val '' D) ∪ {T}
  have hD'_count : D'.Countable := (hDc.image Subtype.val).union (Set.countable_singleton T)
  have hD'_sub : D' ⊆ Set.Icc 0 T := by
    rintro t (⟨⟨t', ht'⟩, _, rfl⟩ | rfl)
    · exact ht'
    · exact ⟨zero_le, le_rfl⟩
  have hD'_ae : ∀ᵐ ω ∂P, ∀ t ∈ D', X t ω = X₀ ω + M t ω + A t ω :=
    (ae_ball_iff hD'_count).mpr fun t ht ↦ h.ae_eq_add (hD'_sub ht)
  let M' : ℝ≥0 → Ω → ℝ := fun t ω ↦ M (min t T) ω
  have hM'_loc : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M' P :=
    locally_martingale_const_min h.locally_martingale T
  have hM'_zero : M' 0 =ᵐ[P] 0 := by
    simpa only [M', min_eq_left (zero_le : (0 : ℝ≥0) ≤ T)] using h.martingale_zero
  have hM'_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M' t ω) := by
    filter_upwards [hM_rc, hX_cont, hA_cont, hD'_ae] with ω hrc hXc hAc hDω
    have hM_eq_Icc : ∀ t ∈ Set.Icc 0 T, M t ω = X t ω - X₀ ω - A t ω := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with ht_eq | htT
      · have hT := hDω T (Or.inr rfl)
        rw [ht_eq]
        linarith
      · have hseq_ex : ∀ n : ℕ, ∃ q ∈ D', t < q ∧ q < t + 1 / ((n + 1 : ℕ) : ℝ≥0) := fun n ↦ by
          let b : ℝ≥0 := min T (t + 1 / ((n + 1 : ℕ) : ℝ≥0))
          have htb : t < b := lt_min htT (lt_add_of_pos_right t (by positivity))
          let U : Set (Set.Icc (0 : ℝ≥0) T) := {s | t < s.1 ∧ s.1 < b}
          have hU_open : IsOpen U :=
            (isOpen_lt continuous_const continuous_subtype_val).inter
              (isOpen_lt continuous_subtype_val continuous_const)
          let mid : ℝ≥0 := (t + b) / 2
          have htb_real : (t : ℝ) < (b : ℝ) := NNReal.coe_lt_coe.mpr htb
          have hmid_le : mid ≤ b := by
            rw [← NNReal.coe_le_coe]
            change ((t : ℝ) + (b : ℝ)) / 2 ≤ (b : ℝ)
            linarith
          have ht_lt_mid : t < mid := by
            rw [← NNReal.coe_lt_coe]
            change (t : ℝ) < ((t : ℝ) + (b : ℝ)) / 2
            linarith
          have hmid_lt_b : mid < b := by
            rw [← NNReal.coe_lt_coe]
            change ((t : ℝ) + (b : ℝ)) / 2 < (b : ℝ)
            linarith
          have hmid_mem : mid ∈ Set.Icc 0 T := ⟨zero_le, hmid_le.trans (min_le_left _ _)⟩
          have hmid_U : ⟨mid, hmid_mem⟩ ∈ U := ⟨ht_lt_mid, hmid_lt_b⟩
          obtain ⟨s, hsU, hsD⟩ := hDd.inter_open_nonempty U hU_open ⟨⟨mid, hmid_mem⟩, hmid_U⟩
          exact ⟨s.1, Or.inl ⟨s, hsD, rfl⟩, hsU.1, hsU.2.trans_le (min_le_right _ _)⟩
        choose q hqD hqt hqbound using hseq_ex
        have hq_tendsto : Tendsto q atTop (𝓝[>] t) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall hqt⟩
          refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
          obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
          refine ⟨K, fun n hn ↦ ?_⟩
          have hq_le : (q n : ℝ) - t < 1 / ((n + 1 : ℕ) : ℝ) := by
            have hqb := NNReal.coe_lt_coe.mpr (hqbound n)
            push_cast [Nat.cast_add, Nat.cast_one] at hqb ⊢
            linarith
          have hK_le : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((K : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
          rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hqt n).le))]
          exact hq_le.trans (hK_le.trans_lt hK)
        have hM_lim : Tendsto (fun n ↦ M (q n) ω) atTop (𝓝 (M t ω)) :=
          (hrc t).tendsto.comp hq_tendsto
        have hX_lim : Tendsto (fun n ↦ X (q n) ω - X₀ ω - A (q n) ω) atTop
            (𝓝 (X t ω - X₀ ω - A t ω)) := by
          have hq_within : Tendsto q atTop (𝓝[Set.Icc 0 T] t) :=
            tendsto_nhdsWithin_iff.mpr ⟨hq_tendsto.mono_right nhdsWithin_le_nhds,
              .of_forall fun n ↦ hD'_sub (hqD n)⟩
          exact (((hXc t ht).tendsto.comp hq_within).sub tendsto_const_nhds).sub
            ((hAc t ht).tendsto.comp hq_within)
        have heq_seq : (fun n ↦ M (q n) ω) = fun n ↦ X (q n) ω - X₀ ω - A (q n) ω :=
          funext fun n ↦ by linarith [hDω (q n) (hqD n)]
        exact tendsto_nhds_unique (heq_seq ▸ hM_lim) hX_lim
    have hM_contOn : ContinuousOn (fun t ↦ M t ω) (Set.Icc 0 T) :=
      ((hXc.sub continuousOn_const).sub hAc).congr fun t ht ↦ hM_eq_Icc t ht
    exact hM_contOn.comp_continuous (continuous_id.min continuous_const)
      fun _ ↦ ⟨zero_le, min_le_right _ _⟩
  have hA_bv : ∀ᵐ ω ∂P, BoundedVariationOn (fun t ↦ A t ω) (Set.Icc 0 T) :=
    .of_forall fun ω ↦ by
      simpa only [Set.univ_inter] using
        h.locallyBoundedVariationOn_drift ω 0 T (Set.mem_univ _) (Set.mem_univ _)
  have hX_eq' : ∀ t ∈ Set.Icc 0 T, X t =ᵐ[P] fun ω ↦ X₀ ω + M' t ω + A t ω := fun t ht ↦ by
    simpa only [M', min_eq_left ht.2] using h.ae_eq_add ht
  exact hnot_bv (ae_boundedVariationOn_of_locally_martingale_add_of_vanishing_qv
    hM'_loc hM'_zero hM'_cont hA_cont hA_bv hX_cont hX_eq'
    hgrid_mono hgrid_zero hgrid_last hmesh hδ hX_qv)

/-- **Countable-restriction obstruction to special semimartingales**: without assuming any path
continuity on `X`, if `M` is `P`-a.s. continuous, `A` is `P`-a.s. continuous on `[0, T]`,
`quadraticSum X (grid k) → 0` in `P`-measure on `[0, T]`, and there exists a countable subset
`D ⊆ [0, T]` on which `X` fails to have `P`-a.s. bounded variation, then
`¬ IsSpecialSemimartingaleDecomp ℱ P T X X₀ M A`. -/
theorem not_isSpecialSemimartingaleDecomp_of_vanishing_quadVar_of_not_bv_countable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {X₀ : Ω → ℝ}
    {M A : ℝ≥0 → Ω → ℝ}
    (hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hA_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ A t ω) (Set.Icc 0 T))
    {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {N : ι → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0} {δ : ι → ℝ}
    (hgrid_mono : ∀ k, Monotone (grid k)) (hgrid_zero : ∀ k, grid k 0 = 0)
    (hgrid_last : ∀ k, grid k (Fin.last (N k)) = T)
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0))
    (hX_qv : TendstoInMeasure P (fun k ↦ quadraticSum X (grid k)) l 0)
    (hnot_bv : ∃ D ⊆ Set.Icc 0 T, D.Countable ∧ ¬ ∀ᵐ ω ∂P, BoundedVariationOn (fun t ↦ X t ω) D) :
    ¬ IsSpecialSemimartingaleDecomp ℱ P T X X₀ M A := by
  intro h
  obtain ⟨D, hDsub, hDc, hD_not⟩ := hnot_bv
  have hA_bv : ∀ᵐ ω ∂P, BoundedVariationOn (fun t ↦ A t ω) (Set.Icc 0 T) :=
    .of_forall fun ω ↦ by
      simpa only [Set.univ_inter] using
        h.locallyBoundedVariationOn_drift ω 0 T (Set.mem_univ _) (Set.mem_univ _)
  exact hD_not ((ae_eq_add_of_locally_martingale_of_tendstoInMeasure_quadraticSum
    h.locally_martingale h.martingale_zero hM_cont hA_cont hA_bv (fun _ ht ↦ h.ae_eq_add ht)
    hgrid_mono hgrid_zero hgrid_last hmesh hδ hX_qv).2 D hDc hDsub)

end SemimartingaleObstruction

/-! ### Domain-authentic `[Nontrivial]` positive and negative witnesses -/

section Witnesses

private lemma dyadicGrid_props (k : ℕ) :
    Monotone (fun i : Fin (k + 2) ↦ (i : ℝ≥0) / ((k + 1 : ℕ) : ℝ≥0)) ∧
      ((0 : Fin (k + 2)) : ℝ≥0) / ((k + 1 : ℕ) : ℝ≥0) = 0 ∧
      ((Fin.last (k + 1) : Fin (k + 2)) : ℝ≥0) / ((k + 1 : ℕ) : ℝ≥0) = 1 ∧
      (∀ i : Fin (k + 1),
        (((i.succ : Fin (k + 2)) : ℝ≥0) / ((k + 1 : ℕ) : ℝ≥0) : ℝ) -
          (((i.castSucc : Fin (k + 2)) : ℝ≥0) / ((k + 1 : ℕ) : ℝ≥0) : ℝ) ≤
          1 / ((k + 1 : ℕ) : ℝ)) := by
  refine ⟨fun i j hij ↦ div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) zero_le, by simp, ?_, ?_⟩
  · rw [Fin.val_last, div_self (by positivity)]
  · intro i
    have hstep : (((i.succ : Fin (k + 2)) : ℝ≥0) / ((k + 1 : ℕ) : ℝ≥0) : ℝ) -
        (((i.castSucc : Fin (k + 2)) : ℝ≥0) / ((k + 1 : ℕ) : ℝ≥0) : ℝ) =
        1 / ((k + 1 : ℕ) : ℝ) := by
      push_cast [Fin.val_succ, Fin.val_castSucc]
      ring
    exact hstep.le

/-- **Positive witness (deterministic linear drift)**: on the nontrivial Gaussian probability space
`(ℝ, gaussianReal 0 1)`, `X t ω = (t : ℝ)` admits `IsSpecialSemimartingaleDecomp` with `X₀ = 0`,
`M = 0`, `A t ω = (t : ℝ)`, has vanishing quadratic variation along uniform partitions of `[0, 1]`,
and has bounded variation on `[0, 1]`. -/
theorem exists_nontrivial_isSpecialSemimartingaleDecomp_vanishingQuadVar :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (X : ℝ≥0 → Ω → ℝ) (X₀ : Ω → ℝ) (M A : ℝ≥0 → Ω → ℝ)
      (N : ℕ → ℕ) (grid : ∀ k, Fin (N k + 1) → ℝ≥0) (δ : ℕ → ℝ),
      Nontrivial Ω ∧ X = (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) ∧ X₀ = 0 ∧ M = 0 ∧
      A = (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) ∧
      IsSpecialSemimartingaleDecomp ℱ P 1 X X₀ M A ∧
      (∀ k, Monotone (grid k)) ∧ (∀ k, grid k 0 = 0) ∧ (∀ k, grid k (Fin.last (N k)) = 1) ∧
      (∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k) ∧
      Tendsto δ atTop (𝓝 0) ∧
      TendstoInMeasure P (fun k ↦ quadraticSum X (grid k)) atTop 0 ∧
      ∀ ω, BoundedVariationOn (fun t ↦ X t ω) (Set.Icc 0 1) := by
  let mℝ : MeasurableSpace ℝ := inferInstance
  let P : @Measure ℝ mℝ := gaussianReal 0 1
  let ℱ : Filtration ℝ≥0 mℝ := ⟨fun _ ↦ mℝ, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  let X : ℝ≥0 → ℝ → ℝ := fun t _ ↦ (t : ℝ)
  let N : ℕ → ℕ := fun k ↦ k + 1
  let grid : ∀ k, Fin (N k + 1) → ℝ≥0 := fun k i ↦ (i : ℝ≥0) / ((k + 1 : ℕ) : ℝ≥0)
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k + 1 : ℕ) : ℝ)
  have hX_bv (ω : ℝ) : BoundedVariationOn (fun t ↦ X t ω) (Set.Icc 0 1) := by
    simpa only [Set.univ_inter] using
      (NNReal.coe_mono.monotoneOn _).locallyBoundedVariationOn 0 1 (Set.mem_univ _) (Set.mem_univ _)
  have hsp : IsSpecialSemimartingaleDecomp ℱ P 1 X 0 0 X :=
    ⟨stronglyMeasurable_zero, Locally.of_prop (martingale_zero ℝ ℱ _), .rfl,
      (NNReal.continuous_coe.measurable.comp ℱ.measurable_fst_predictable).stronglyMeasurable,
      .of_forall fun _ ↦ by simp [X],
      fun _ ↦ (NNReal.coe_mono.monotoneOn _).locallyBoundedVariationOn,
      fun _ _ ↦ .of_forall fun _ ↦ by simp⟩
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hqv : TendstoInMeasure P (fun k ↦ quadraticSum X (grid k)) atTop 0 := by
    refine tendstoInMeasure_of_tendsto_ae (fun k ↦ ?_) (.of_forall fun ω ↦ ?_)
    · rw [quadraticSum_def]
      exact (stronglyMeasurable_const : StronglyMeasurable fun _ : ℝ ↦
        ∑ i : Fin (N k), ((grid k i.succ : ℝ) - grid k i.castSucc) ^ 2).aestronglyMeasurable
    · exact tendsto_quadraticSum_of_continuousOn_boundedVariationOn
        NNReal.continuous_coe.continuousOn (hX_bv ω) (fun k ↦ (dyadicGrid_props k).1)
        (fun k ↦ (dyadicGrid_props k).2.1) (fun k ↦ (dyadicGrid_props k).2.2.1)
        (fun k i ↦ (dyadicGrid_props k).2.2.2 i) hδ
  exact ⟨ℝ, mℝ, P, inferInstance, ℱ, X, 0, 0, X, N, grid, δ, inferInstance, rfl, rfl, rfl, rfl,
    hsp, fun k ↦ (dyadicGrid_props k).1, fun k ↦ (dyadicGrid_props k).2.1,
    fun k ↦ (dyadicGrid_props k).2.2.1, fun k i ↦ (dyadicGrid_props k).2.2.2 i, hδ, hqv, hX_bv⟩

/-- **Negative witness (`gluedWienerProcess`)**: on the nontrivial Wiener space
`(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` with the natural filtration of
`gluedWienerProcess`, `gluedWienerProcess` has a special semimartingale decomposition with
`M = gluedWienerProcess` and `A = 0`, yet its discrete quadratic variation converges in measure to
`1` (not `0`) along uniform partitions of `[0, 1]`, and its paths fail `BoundedVariationOn` on
`[0, 1]` almost surely. -/
theorem gluedWienerProcess_isSpecialSemimartingaleDecomp_not_vanishingQuadVar :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      let hm := fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
      let ℱ := Filtration.natural gluedWienerProcess hm
      IsSpecialSemimartingaleDecomp ℱ stdWienerInfinitePi 1
        gluedWienerProcess 0 gluedWienerProcess 0 ∧
      ∃ (N : ℕ → ℕ) (grid : ∀ k, Fin (N k + 1) → ℝ≥0) (δ : ℕ → ℝ),
        (∀ k, Monotone (grid k)) ∧ (∀ k, grid k 0 = 0) ∧ (∀ k, grid k (Fin.last (N k)) = 1) ∧
        (∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k) ∧
        Tendsto δ atTop (𝓝 0) ∧
        TendstoInMeasure stdWienerInfinitePi
          (fun k ↦ quadraticSum gluedWienerProcess (grid k)) atTop 1 ∧
        ¬ TendstoInMeasure stdWienerInfinitePi
          (fun k ↦ quadraticSum gluedWienerProcess (grid k)) atTop 0 ∧
        ¬ ∀ᵐ ω ∂stdWienerInfinitePi,
          BoundedVariationOn (fun t ↦ gluedWienerProcess t ω) (Set.Icc 0 1) := by
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hm
  have hnt : Nontrivial (ℕ → C(unitInterval, ℝ)) :=
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩
  have hW : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hsp : IsSpecialSemimartingaleDecomp ℱ stdWienerInfinitePi 1
      gluedWienerProcess 0 gluedWienerProcess 0 :=
    ⟨stronglyMeasurable_zero, Locally.of_prop hW.martingale, .of_forall gluedWienerProcess_zero,
      stronglyMeasurable_zero, .rfl, fun _ ↦ by
        intro a b _ _
        change eVariationOn (fun _ : ℝ≥0 ↦ (0 : ℝ)) _ ≠ ⊤
        rw [eVariationOn.constant_on (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl)]
        simp,
      fun _ _ ↦ .of_forall fun _ ↦ by simp⟩
  let N : ℕ → ℕ := fun k ↦ k + 1
  let grid : ∀ k, Fin (N k + 1) → ℝ≥0 := fun k i ↦ (i : ℝ≥0) / ((k + 1 : ℕ) : ℝ≥0)
  let δ : ℕ → ℝ := fun k ↦ 1 / ((k + 1 : ℕ) : ℝ)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hqv1 : TendstoInMeasure stdWienerInfinitePi
      (fun k ↦ quadraticSum gluedWienerProcess (grid k)) atTop 1 := by
    have hraw := isPreBrownianReal_gluedWienerProcess.tendstoInMeasure_quadraticSum
      (fun k ↦ (dyadicGrid_props k).1) (fun k ↦ (dyadicGrid_props k).2.1)
      (fun k ↦ (dyadicGrid_props k).2.2.1) (fun k i ↦ (dyadicGrid_props k).2.2.2 i) hδ
    have hraw' : TendstoInMeasure stdWienerInfinitePi
        (fun k ↦ quadraticSum gluedWienerProcess (grid k)) atTop (fun _ ↦ 1) := by
      simpa only [NNReal.coe_one, NNReal.coe_zero, sub_zero] using hraw
    exact hraw'.congr_right (.of_forall fun _ ↦ rfl)
  have hnot_qv0 : ¬ TendstoInMeasure stdWienerInfinitePi
      (fun k ↦ quadraticSum gluedWienerProcess (grid k)) atTop 0 := by
    intro hqv0
    have hae := tendstoInMeasure_ae_unique hqv1 hqv0
    obtain ⟨_, hω⟩ := hae.exists
    exact one_ne_zero hω
  have hnot_bv : ¬ ∀ᵐ ω ∂stdWienerInfinitePi,
      BoundedVariationOn (fun t ↦ gluedWienerProcess t ω) (Set.Icc 0 1) := by
    intro hbv
    obtain ⟨φ, hφ, hae1⟩ := hqv1.exists_seq_tendsto_ae
    have hae0 : ∀ᵐ ω ∂stdWienerInfinitePi,
        Tendsto (fun m ↦ quadraticSum gluedWienerProcess (grid (φ m)) ω) atTop (𝓝 0) := by
      filter_upwards [hbv] with ω hω
      exact tendsto_quadraticSum_of_continuousOn_boundedVariationOn
        (continuous_gluedWienerProcess ω).continuousOn hω
        (fun m ↦ (dyadicGrid_props (φ m)).1) (fun m ↦ (dyadicGrid_props (φ m)).2.1)
        (fun m ↦ (dyadicGrid_props (φ m)).2.2.1) (fun m i ↦ (dyadicGrid_props (φ m)).2.2.2 i)
        (hδ.comp hφ.tendsto_atTop)
    obtain ⟨ω, h1, h0⟩ := (hae1.and hae0).exists
    exact one_ne_zero (tendsto_nhds_unique h1 h0)
  exact ⟨hnt, hsp, N, grid, δ, fun k ↦ (dyadicGrid_props k).1, fun k ↦ (dyadicGrid_props k).2.1,
    fun k ↦ (dyadicGrid_props k).2.2.1, fun k i ↦ (dyadicGrid_props k).2.2.2 i, hδ, hqv1,
    hnot_qv0, hnot_bv⟩

end Witnesses

end PaperLib.ProbabilityTheory

end
end
