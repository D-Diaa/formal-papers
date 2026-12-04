module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.PhaseSpaceMetric

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.Zorn

/-!
# Fefferman–Phong Phase-Space Covering and Smooth Partition of Unity

This module constructs the slow-variation phase-space covering and smooth partition of unity
adapted to any globally `1`-Lipschitz scale function `ρ : CoordinateSpace (n + n) → ℝ` with
`1 ≤ ρ`:

* **Pointwise negative-power derivative bounds** (`rpowDerivConst`,
  `norm_iteratedFDeriv_rpow_le`, `norm_iteratedFDeriv_mul_rpow_neg_half_le`)
* **Maximal packed covering** (`IsPacked`, `exists_maximal_packing`): countable center set `P`
  with covering `‖w - x‖ < (c / 4) * ρ x`, pairwise disjoint balls `ball x ((c / 16) * ρ x)`,
  uniform overlap bound `≤ 60 ^ (2 * n)`, and uniform off-support integrability sum `C_dec`
* **Smooth partition of unity** (`exists_phaseSpace_partition`): rescaled Schwartz bumps
  `ψ x = schwartzRescaleBump x.1 _ (φ x)` satisfying `∑' x : P, ψ x w * ψ x w = 1`, uniform
  `C^K` bounds on `φ x` depending only on `(n, c, K)`, and uniform off-support decay `C_dec`
-/

public section

noncomputable section

open MeasureTheory Real Finset Metric Set Filter Topology
open scoped ContDiff RealInnerProductSpace InnerProductSpace SchwartzMap ENNReal

namespace TauCeti.Symbol

/-! ### Pointwise higher-derivative bounds for negative powers -/

section RpowDerivBounds

/-- Explicit constant bounding `‖iteratedFDeriv ℝ k (fun z ↦ (f z) ^ α) y‖` in terms of `M ^ k`
when `α ≤ 0`, `1 ≤ f`, and `‖iteratedFDeriv ℝ j f y‖ ≤ M` for `1 ≤ j ≤ k`. -/
def rpowDerivConst : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, α =>
    |α| * ∑ i : Fin (k + 1), (k.choose i.1 : ℝ) * rpowDerivConst i.1 (α - 1)
termination_by k _ => k
decreasing_by exact i.isLt

theorem rpowDerivConst_nonneg (k : ℕ) : ∀ α : ℝ, 0 ≤ rpowDerivConst k α := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro α
    cases k with
    | zero =>
      rw [rpowDerivConst]
      exact zero_le_one
    | succ k =>
      rw [rpowDerivConst]
      refine mul_nonneg (abs_nonneg α) (Finset.sum_nonneg fun i _ ↦ ?_)
      exact mul_nonneg (Nat.cast_nonneg _) (ih i.1 i.isLt (α - 1))

/-- Smoothness of `z ↦ (f z) ^ α` when `f` is smooth and bounded below by `1`. -/
theorem contDiff_rpow_of_one_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hf1 : ∀ z, 1 ≤ f z) (α : ℝ) :
    ContDiff ℝ ∞ (fun z ↦ (f z) ^ α) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have hne : f z ≠ 0 := by linarith [hf1 z]
  exact (Real.contDiffAt_rpow_const_of_ne hne).comp z hf.contDiffAt

/-- Pointwise derivative bound for `z ↦ (f z) ^ α` with `α ≤ 0` and `1 ≤ f`. -/
theorem norm_iteratedFDeriv_rpow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) :
    ∀ (α : ℝ) (_hα : α ≤ 0) (f : E → ℝ) (y : E) (M : ℝ),
      1 ≤ M → ContDiff ℝ ∞ f → (∀ z, 1 ≤ f z) →
      (∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j f y‖ ≤ M) →
      ‖iteratedFDeriv ℝ k (fun z ↦ (f z) ^ α) y‖ ≤ rpowDerivConst k α * M ^ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro α hα f y M hM hf hf1 hderiv
    cases k with
    | zero =>
      rw [rpowDerivConst, pow_zero, mul_one, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      have hpos : 0 ≤ (f y) ^ α := Real.rpow_nonneg (by linarith [hf1 y]) α
      rw [abs_of_nonneg hpos]
      exact (Real.rpow_le_rpow_of_nonpos zero_lt_one (hf1 y) hα).trans_eq (Real.one_rpow α)
    | succ k =>
      have hfderiv : fderiv ℝ (fun z ↦ (f z) ^ α) =
          fun z ↦ (α * (f z) ^ (α - 1)) • fderiv ℝ f z := by
        funext z
        have hne : f z ≠ 0 := by linarith [hf1 z]
        have h1 : HasDerivAt (fun t : ℝ ↦ t ^ α) (α * (f z) ^ (α - 1)) (f z) :=
          Real.hasDerivAt_rpow_const (Or.inl hne)
        have h2 : HasFDerivAt f (fderiv ℝ f z) z :=
          (hf.differentiable (by simp) z).hasFDerivAt
        exact (h1.comp_hasFDerivAt z h2).fderiv
      have hcd1 : ContDiff ℝ ∞ (fun z ↦ α * (f z) ^ (α - 1)) :=
        contDiff_const.mul (contDiff_rpow_of_one_le hf hf1 (α - 1))
      have hcd2 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
      rw [← norm_iteratedFDeriv_fderiv, hfderiv]
      have hsmul := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (N := (∞ : WithTop ℕ∞))
        hcd1 hcd2 y (n := k) (by simp)
      refine hsmul.trans ?_
      rw [rpowDerivConst, mul_assoc, Finset.sum_mul, Finset.mul_sum,
        Fin.sum_univ_eq_sum_range
          (fun i ↦ |α| * ((k.choose i : ℝ) * rpowDerivConst i (α - 1) * M ^ (k + 1)))]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hcd_pow : ContDiff ℝ ∞ (fun z ↦ (f z) ^ (α - 1)) :=
        contDiff_rpow_of_one_le hf hf1 (α - 1)
      have hconst : ‖iteratedFDeriv ℝ i (fun z ↦ α * (f z) ^ (α - 1)) y‖ =
          |α| * ‖iteratedFDeriv ℝ i (fun z ↦ (f z) ^ (α - 1)) y‖ := by
        have heq : (fun z ↦ α * (f z) ^ (α - 1)) = fun z ↦ α • (f z) ^ (α - 1) := by
          funext z; simp [smul_eq_mul]
        rw [heq, iteratedFDeriv_const_smul_apply' (hcd_pow.contDiffAt.of_le (by simp)),
          norm_smul, Real.norm_eq_abs]
      have hbi : ‖iteratedFDeriv ℝ i (fun z ↦ (f z) ^ (α - 1)) y‖ ≤
          rpowDerivConst i (α - 1) * M ^ i :=
        ih i (by omega) (α - 1) (by linarith) f y M hM hf hf1
          (fun j hj1 hji ↦ hderiv j hj1 (by omega))
      have hfi : ‖iteratedFDeriv ℝ (k - i) (fderiv ℝ f) y‖ ≤ M := by
        rw [norm_iteratedFDeriv_fderiv]
        exact hderiv (k - i + 1) (by omega) (by omega)
      have hpow : M ^ i * M ≤ M ^ (k + 1) := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ hM (by omega)
      have hC0 : 0 ≤ rpowDerivConst i (α - 1) := rpowDerivConst_nonneg i (α - 1)
      have hM0 : 0 ≤ M := by linarith
      calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z ↦ α * (f z) ^ (α - 1)) y‖ *
              ‖iteratedFDeriv ℝ (k - i) (fderiv ℝ f) y‖
          = (k.choose i : ℝ) * (|α| * ‖iteratedFDeriv ℝ i (fun z ↦ (f z) ^ (α - 1)) y‖) *
              ‖iteratedFDeriv ℝ (k - i) (fderiv ℝ f) y‖ := by rw [hconst]
        _ ≤ (k.choose i : ℝ) * (|α| * (rpowDerivConst i (α - 1) * M ^ i)) * M := by
            gcongr
        _ = |α| * ((k.choose i : ℝ) * rpowDerivConst i (α - 1) * (M ^ i * M)) := by ring
        _ ≤ |α| * ((k.choose i : ℝ) * rpowDerivConst i (α - 1) * M ^ (k + 1)) := by
            gcongr

/-- Pointwise higher-derivative bound for a product `z ↦ g z * (f z) ^ (-(1 / 2 : ℝ))`. -/
theorem norm_iteratedFDeriv_mul_rpow_neg_half_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g f : E → ℝ} {y : E} {B M : ℝ} (k : ℕ)
    (hB : 0 ≤ B) (hM : 1 ≤ M)
    (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) (hf1 : ∀ z, 1 ≤ f z)
    (hg_bd : ∀ j ≤ k, ‖iteratedFDeriv ℝ j g y‖ ≤ B)
    (hf_bd : ∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j f y‖ ≤ M) :
    ‖iteratedFDeriv ℝ k (fun z ↦ g z * (f z) ^ (-(1 / 2 : ℝ))) y‖ ≤
      (∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * rpowDerivConst (k - i) (-(1 / 2 : ℝ))) * B * M ^ k := by
  have hcd_rpow : ContDiff ℝ ∞ (fun z ↦ (f z) ^ (-(1 / 2 : ℝ))) :=
    contDiff_rpow_of_one_le hf hf1 (-(1 / 2 : ℝ))
  have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := (∞ : WithTop ℕ∞))
    hg hcd_rpow y (n := k) (by simp)
  refine hmul.trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : ‖iteratedFDeriv ℝ i g y‖ ≤ B := hg_bd i hik
  have h2 : ‖iteratedFDeriv ℝ (k - i) (fun z ↦ (f z) ^ (-(1 / 2 : ℝ))) y‖ ≤
      rpowDerivConst (k - i) (-(1 / 2 : ℝ)) * M ^ (k - i) :=
    norm_iteratedFDeriv_rpow_le (k - i) (-(1 / 2 : ℝ)) (by norm_num) f y M hM hf hf1
      (fun j hj1 hjk ↦ hf_bd j hj1 (by omega))
  have hpow : M ^ (k - i) ≤ M ^ k := pow_le_pow_right₀ hM (Nat.sub_le k i)
  have hC0 : 0 ≤ rpowDerivConst (k - i) (-(1 / 2 : ℝ)) :=
    rpowDerivConst_nonneg (k - i) (-(1 / 2 : ℝ))
  calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i g y‖ *
          ‖iteratedFDeriv ℝ (k - i) (fun z ↦ (f z) ^ (-(1 / 2 : ℝ))) y‖
      ≤ (k.choose i : ℝ) * B * (rpowDerivConst (k - i) (-(1 / 2 : ℝ)) * M ^ (k - i)) := by
        gcongr
    _ = (k.choose i : ℝ) * rpowDerivConst (k - i) (-(1 / 2 : ℝ)) * B * M ^ (k - i) := by ring
    _ ≤ (k.choose i : ℝ) * rpowDerivConst (k - i) (-(1 / 2 : ℝ)) * B * M ^ k := by
        gcongr

end RpowDerivBounds

/-! ### Maximal slow-variation phase-space packing -/

section MaximalPacking

/-- A set `P` of phase-space centers is `(ρ, c)`-packed if distinct centers satisfy
`(c / 4) * min (ρ x) (ρ y) ≤ ‖x - y‖`. -/
def IsPacked {n : ℕ} (ρ : CoordinateSpace (n + n) → ℝ) (c : ℝ)
    (P : Set (CoordinateSpace (n + n))) : Prop :=
  ∀ x ∈ P, ∀ y ∈ P, x ≠ y → (c / 4) * min (ρ x) (ρ y) ≤ ‖x - y‖

/-- Slow variation of a `1`-Lipschitz scale function on balls of radius `2 * c * ρ x`
when `0 < c ≤ 1 / 8`. -/
theorem scale_comparable_of_norm_le {n : ℕ} {ρ : CoordinateSpace (n + n) → ℝ} {c : ℝ}
    (hc8 : c ≤ 1 / 8) (hρ_lip : ∀ z w, |ρ z - ρ w| ≤ ‖z - w‖)
    {w x : CoordinateSpace (n + n)} (hρx : 0 ≤ ρ x) (hdist : ‖w - x‖ ≤ 2 * c * ρ x) :
    (4 / 5 : ℝ) * ρ w ≤ ρ x ∧ ρ x ≤ (4 / 3 : ℝ) * ρ w := by
  have hwx : |ρ w - ρ x| ≤ ‖w - x‖ := hρ_lip w x
  have h1 : ρ w - ρ x ≤ 2 * c * ρ x := (le_abs_self _).trans (hwx.trans hdist)
  have h2 : ρ x - ρ w ≤ 2 * c * ρ x := by
    have hneg : -(ρ w - ρ x) ≤ 2 * c * ρ x := (neg_le_abs _).trans (hwx.trans hdist)
    linarith
  constructor
  · have : ρ w ≤ (5 / 4 : ℝ) * ρ x := by nlinarith
    linarith
  · have : (3 / 4 : ℝ) * ρ x ≤ ρ w := by nlinarith
    linarith

/-- Distinct centers of a `(ρ, c)`-packed set have disjoint balls `ball x ((c / 16) * ρ x)`. -/
theorem isPacked_pairwiseDisjoint_balls {n : ℕ} {ρ : CoordinateSpace (n + n) → ℝ} {c : ℝ}
    (hc8 : c ≤ 1 / 8) (hρ_lip : ∀ z w, |ρ z - ρ w| ≤ ‖z - w‖)
    {P : Set (CoordinateSpace (n + n))} (hP : IsPacked ρ c P) :
    P.PairwiseDisjoint (fun x ↦ ball x ((c / 16) * ρ x)) := by
  intro x hx y hy hxy
  rw [Function.onFun, Set.disjoint_left]
  intro z hzx hzy
  rw [Metric.mem_ball, dist_eq_norm] at hzx hzy
  have hpack : (c / 4) * min (ρ x) (ρ y) ≤ ‖x - y‖ := hP x hx y hy hxy
  have htri : ‖x - y‖ ≤ ‖z - x‖ + ‖z - y‖ := by
    have heq : x - y = (z - y) - (z - x) := by abel
    rw [heq]
    calc ‖(z - y) - (z - x)‖ ≤ ‖z - y‖ + ‖z - x‖ := norm_sub_le _ _
      _ = ‖z - x‖ + ‖z - y‖ := add_comm _ _
  have hlt : ‖x - y‖ < (c / 16) * ρ x + (c / 16) * ρ y := htri.trans_lt (add_lt_add hzx hzy)
  rcases le_total (ρ x) (ρ y) with hle | hle
  · have hmin : min (ρ x) (ρ y) = ρ x := min_eq_left hle
    have hlip : ρ y - ρ x ≤ ‖x - y‖ := by
      have h := (le_abs_self (ρ y - ρ x)).trans (hρ_lip y x)
      rwa [norm_sub_rev] at h
    have hc16 : c / 16 ≤ 1 / 2 := by linarith
    have hnn : 0 ≤ ‖x - y‖ := norm_nonneg _
    nlinarith
  · have hmin : min (ρ x) (ρ y) = ρ y := min_eq_right hle
    have hlip : ρ x - ρ y ≤ ‖x - y‖ := (le_abs_self (ρ x - ρ y)).trans (hρ_lip x y)
    have hc16 : c / 16 ≤ 1 / 2 := by linarith
    have hnn : 0 ≤ ‖x - y‖ := norm_nonneg _
    nlinarith

/-- Uniform cardinality bound `≤ 60 ^ (2 * n)` for any finite subset of centers near `w`. -/
private lemma packed_near_finset_card_le {n : ℕ} {ρ : CoordinateSpace (n + n) → ℝ} {c : ℝ}
    (hc0 : 0 < c) (hc8 : c ≤ 1 / 8)
    (hρ1 : ∀ z, 1 ≤ ρ z) (hρ_lip : ∀ z w, |ρ z - ρ w| ≤ ‖z - w‖)
    {P : Set (CoordinateSpace (n + n))} (hP : IsPacked ρ c P)
    (w : CoordinateSpace (n + n)) (F : Finset P)
    (hF : ∀ x ∈ F, ‖w - x.1‖ ≤ 2 * c * ρ x.1) :
    F.card ≤ 60 ^ (2 * n) := by
  have hρw_pos : 0 < ρ w := by linarith [hρ1 w]
  have hr_pos : 0 < (c / 20) * ρ w := by positivity
  have hR_pos : 0 < 3 * c * ρ w := by positivity
  have hdisj_P := isPacked_pairwiseDisjoint_balls hc8 hρ_lip hP
  have hdisj : Set.PairwiseDisjoint (↑F : Set P) (fun x : P ↦ ball x.1 ((c / 20) * ρ w)) := by
    intro x hx y hy hxy
    have hne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    have hbig := hdisj_P x.2 y.2 hne
    have hx_cmp := scale_comparable_of_norm_le hc8 hρ_lip (by linarith [hρ1 x.1]) (hF x hx)
    have hy_cmp := scale_comparable_of_norm_le hc8 hρ_lip (by linarith [hρ1 y.1]) (hF y hy)
    have hsubx : ball x.1 ((c / 20) * ρ w) ⊆ ball x.1 ((c / 16) * ρ x.1) :=
      Metric.ball_subset_ball (by nlinarith)
    have hsuby : ball y.1 ((c / 20) * ρ w) ⊆ ball y.1 ((c / 16) * ρ y.1) :=
      Metric.ball_subset_ball (by nlinarith)
    exact hbig.mono hsubx hsuby
  have hunion : (⋃ x ∈ F, ball x.1 ((c / 20) * ρ w)) ⊆ ball w (3 * c * ρ w) := by
    intro z hz
    simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm] at hz ⊢
    rcases hz with ⟨x, hxF, hzx⟩
    have hwx : ‖w - x.1‖ ≤ 2 * c * ρ x.1 := hF x hxF
    have hcmp := scale_comparable_of_norm_le hc8 hρ_lip (by linarith [hρ1 x.1]) hwx
    have htri : ‖z - w‖ ≤ ‖z - x.1‖ + ‖x.1 - w‖ := by
      have : z - w = (z - x.1) + (x.1 - w) := by abel
      rw [this]
      exact norm_add_le _ _
    rw [norm_sub_rev x.1 w] at htri
    nlinarith
  have hmeas_sum : (∑ x ∈ F, (volume : Measure (CoordinateSpace (n + n)))
        (ball x.1 ((c / 20) * ρ w))) ≤
      (volume : Measure (CoordinateSpace (n + n))) (ball w (3 * c * ρ w)) := by
    rw [← MeasureTheory.measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)]
    exact measure_mono hunion
  have hfin : Module.finrank ℝ (CoordinateSpace (n + n)) = 2 * n := by
    rw [finrank_euclideanSpace_fin]; omega
  have hball_each : ∀ x ∈ F,
      (volume : Measure (CoordinateSpace (n + n))) (ball x.1 ((c / 20) * ρ w)) =
        ENNReal.ofReal (((c / 20) * ρ w) ^ (2 * n)) *
          (volume : Measure (CoordinateSpace (n + n))) (ball (0 : CoordinateSpace (n + n)) 1) := by
    intro x _
    rw [Measure.addHaar_ball_of_pos volume x.1 hr_pos, hfin]
  have hball_big :
      (volume : Measure (CoordinateSpace (n + n))) (ball w (3 * c * ρ w)) =
        ENNReal.ofReal ((3 * c * ρ w) ^ (2 * n)) *
          (volume : Measure (CoordinateSpace (n + n))) (ball (0 : CoordinateSpace (n + n)) 1) := by
    rw [Measure.addHaar_ball_of_pos volume w hR_pos, hfin]
  rw [Finset.sum_congr rfl hball_each, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    hball_big] at hmeas_sum
  have hvol_pos : (volume : Measure (CoordinateSpace (n + n)))
      (ball (0 : CoordinateSpace (n + n)) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
  have hvol_top : (volume : Measure (CoordinateSpace (n + n)))
      (ball (0 : CoordinateSpace (n + n)) 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  have hcancel : (F.card : ℝ≥0∞) * ENNReal.ofReal (((c / 20) * ρ w) ^ (2 * n)) ≤
      ENNReal.ofReal ((3 * c * ρ w) ^ (2 * n)) :=
    (ENNReal.mul_le_mul_iff_left hvol_pos hvol_top).mp hmeas_sum
  have hreal : (F.card : ℝ) * ((c / 20) * ρ w) ^ (2 * n) ≤ (3 * c * ρ w) ^ (2 * n) := by
    have hL : (F.card : ℝ≥0∞) * ENNReal.ofReal (((c / 20) * ρ w) ^ (2 * n)) =
        ENNReal.ofReal ((F.card : ℝ) * ((c / 20) * ρ w) ^ (2 * n)) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [hL] at hcancel
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcancel
  have heq60 : (3 * c * ρ w) ^ (2 * n) = (60 : ℝ) ^ (2 * n) * ((c / 20) * ρ w) ^ (2 * n) := by
    rw [← mul_pow]
    congr 1
    ring
  rw [heq60] at hreal
  have hpow_pos : 0 < ((c / 20) * ρ w) ^ (2 * n) := pow_pos hr_pos _
  have hcard_real : (F.card : ℝ) ≤ (60 : ℝ) ^ (2 * n) :=
    le_of_mul_le_mul_right hreal hpow_pos
  exact_mod_cast hcard_real

/-- Uniform off-support decay constant `C_dec` depending only on `(n, c)` for any `(ρ, c)`-packed
set with `1 ≤ ρ`, `1`-Lipschitz `ρ`, and `0 < c ≤ 1 / 8`. -/
theorem exists_packed_offSupport_const (n : ℕ) {c : ℝ} (hc0 : 0 < c) (hc8 : c ≤ 1 / 8) :
    ∃ C_dec : ℝ, 0 ≤ C_dec ∧
      ∀ (ρ : CoordinateSpace (n + n) → ℝ) (_hρ1 : ∀ z, 1 ≤ ρ z)
        (_hρ_lip : ∀ z w, |ρ z - ρ w| ≤ ‖z - w‖)
        (P : Set (CoordinateSpace (n + n))) (_hP : IsPacked ρ c P)
        (w : CoordinateSpace (n + n)),
        Summable (fun x : P ↦ (1 + ‖w - x.1‖) ^ (-(2 * n + 1 : ℝ))) ∧
        (∑' x : P, (1 + ‖w - x.1‖) ^ (-(2 * n + 1 : ℝ))) ≤ C_dec := by
  let V : ℝ := ((volume : Measure (CoordinateSpace (n + n)))
    (ball (0 : CoordinateSpace (n + n)) (c / 16))).toReal
  have hV_pos : 0 < V := by
    exact ENNReal.toReal_pos
      (Metric.measure_ball_pos volume 0 (by positivity)).ne' measure_ball_lt_top.ne
  let I : ℝ := ∫ z : CoordinateSpace (n + n), (1 + ‖z‖) ^ (-(2 * n + 1 : ℝ))
  have hI_nonneg : 0 ≤ I :=
    MeasureTheory.integral_nonneg fun z ↦ Real.rpow_nonneg (by positivity) _
  let C_dec : ℝ := (2 : ℝ) ^ (2 * n + 1) * I / V
  have hC_dec0 : 0 ≤ C_dec := by positivity
  refine ⟨C_dec, hC_dec0, fun ρ hρ1 hρ_lip P hP w ↦ ?_⟩
  have hfin : (Module.finrank ℝ (CoordinateSpace (n + n)) : ℝ) < (2 * n + 1 : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    push_cast
    linarith
  have hint0 : Integrable (fun z : CoordinateSpace (n + n) ↦ (1 + ‖z‖) ^ (-(2 * n + 1 : ℝ)))
      (volume : Measure (CoordinateSpace (n + n))) :=
    integrable_one_add_norm hfin
  have hint_w : Integrable (fun z : CoordinateSpace (n + n) ↦
      (1 + ‖z - w‖) ^ (-(2 * n + 1 : ℝ))) (volume : Measure (CoordinateSpace (n + n))) :=
    hint0.comp_sub_right w
  have hdisj_P := isPacked_pairwiseDisjoint_balls hc8 hρ_lip hP
  have hdisj_small : P.PairwiseDisjoint (fun x ↦ ball x (c / 16)) := by
    intro x hx y hy hxy
    exact (hdisj_P hx hy hxy).mono
      (Metric.ball_subset_ball (by nlinarith [hρ1 x]))
      (Metric.ball_subset_ball (by nlinarith [hρ1 y]))
  have hf_nn : (0 : P → ℝ) ≤ fun x : P ↦ (1 + ‖w - x.1‖) ^ (-(2 * n + 1 : ℝ)) :=
    fun x ↦ Real.rpow_nonneg (by positivity) _
  have hsum_le : ∀ u : Finset P,
      ∑ x ∈ u, (1 + ‖w - x.1‖) ^ (-(2 * n + 1 : ℝ)) ≤ C_dec := by
    intro u
    have hdisj_u :
        Set.Pairwise (↑u : Set P) (Function.onFun Disjoint (fun x : P ↦ ball x.1 (c / 16))) := by
      intro x _ y _ hxy
      exact hdisj_small x.2 y.2 (fun h ↦ hxy (Subtype.ext h))
    have hterm : ∀ x : P,
        V * (1 + ‖w - x.1‖) ^ (-(2 * n + 1 : ℝ)) ≤
          (2 : ℝ) ^ (2 * n + 1) *
            ∫ z in ball x.1 (c / 16), (1 + ‖z - w‖) ^ (-(2 * n + 1 : ℝ)) := by
      intro x
      have hvol_eq : ((volume : Measure (CoordinateSpace (n + n)))
          (ball x.1 (c / 16))).toReal = V := by
        simp only [V, Measure.addHaar_ball_center]
      have hconst_int : ∫ _ in ball x.1 (c / 16), (1 + ‖w - x.1‖) ^ (-(2 * n + 1 : ℝ)) =
          V * (1 + ‖w - x.1‖) ^ (-(2 * n + 1 : ℝ)) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real, hvol_eq]
      rw [← hconst_int, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_mono_on
        (integrableOn_const (hs := measure_ball_lt_top.ne))
        (hint_w.integrableOn.const_mul _) measurableSet_ball fun z hz ↦ ?_
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have htri : ‖z - w‖ ≤ ‖z - x.1‖ + ‖w - x.1‖ := by
        have : z - w = (z - x.1) - (w - x.1) := by abel
        rw [this]
        exact norm_sub_le _ _
      have hbound : 1 + ‖z - w‖ ≤ 2 * (1 + ‖w - x.1‖) := by
        have hnn := norm_nonneg (w - x.1)
        linarith
      have hpow_le : (2 * (1 + ‖w - x.1‖)) ^ (-(2 * n + 1 : ℝ)) ≤
          (1 + ‖z - w‖) ^ (-(2 * n + 1 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hbound (by linarith)
      have hmul_rpow : (2 * (1 + ‖w - x.1‖)) ^ (-(2 * n + 1 : ℝ)) =
          (2 : ℝ) ^ (-(2 * n + 1 : ℝ)) * (1 + ‖w - x.1‖) ^ (-(2 * n + 1 : ℝ)) :=
        Real.mul_rpow (by positivity) (by positivity)
      rw [hmul_rpow] at hpow_le
      have h2eq : (2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ (-(2 * n + 1 : ℝ)) = 1 := by
        rw [← Real.rpow_natCast (2 : ℝ) (2 * n + 1), ← Real.rpow_add zero_lt_two]
        push_cast
        simp
      calc (1 + ‖w - x.1‖) ^ (-(2 * n + 1 : ℝ))
          = (2 : ℝ) ^ (2 * n + 1) *
              ((2 : ℝ) ^ (-(2 * n + 1 : ℝ)) * (1 + ‖w - x.1‖) ^ (-(2 * n + 1 : ℝ))) := by
            rw [← mul_assoc, h2eq, one_mul]
        _ ≤ (2 : ℝ) ^ (2 * n + 1) * (1 + ‖z - w‖) ^ (-(2 * n + 1 : ℝ)) := by gcongr
    have hVsum : V * ∑ x ∈ u, (1 + ‖w - x.1‖) ^ (-(2 * n + 1 : ℝ)) ≤
        (2 : ℝ) ^ (2 * n + 1) * I := by
      rw [Finset.mul_sum]
      calc ∑ x ∈ u, V * (1 + ‖w - x.1‖) ^ (-(2 * n + 1 : ℝ))
          ≤ ∑ x ∈ u, (2 : ℝ) ^ (2 * n + 1) *
              ∫ z in ball x.1 (c / 16), (1 + ‖z - w‖) ^ (-(2 * n + 1 : ℝ)) :=
            Finset.sum_le_sum fun x _ ↦ hterm x
        _ = (2 : ℝ) ^ (2 * n + 1) *
              ∑ x ∈ u, ∫ z in ball x.1 (c / 16), (1 + ‖z - w‖) ^ (-(2 * n + 1 : ℝ)) := by
            rw [← Finset.mul_sum]
        _ = (2 : ℝ) ^ (2 * n + 1) *
              ∫ z in ⋃ x ∈ u, ball x.1 (c / 16), (1 + ‖z - w‖) ^ (-(2 * n + 1 : ℝ)) := by
            rw [← MeasureTheory.integral_biUnion_finset u (fun _ _ ↦ measurableSet_ball)
              hdisj_u (fun _ _ ↦ hint_w.integrableOn)]
        _ ≤ (2 : ℝ) ^ (2 * n + 1) *
              ∫ z, (1 + ‖z - w‖) ^ (-(2 * n + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (MeasureTheory.setIntegral_le_integral hint_w
                (Filter.Eventually.of_forall fun z ↦ Real.rpow_nonneg (by positivity) _))
              (by positivity)
        _ = (2 : ℝ) ^ (2 * n + 1) * I := by
            rw [MeasureTheory.integral_sub_right_eq_self
              (fun z : CoordinateSpace (n + n) ↦ (1 + ‖z‖) ^ (-(2 * n + 1 : ℝ))) w]
    rw [le_div_iff₀ hV_pos, mul_comm]
    exact hVsum
  exact ⟨summable_of_sum_le hf_nn hsum_le, Real.tsum_le_of_sum_le hf_nn hsum_le⟩

/-- Existence of a maximal `(ρ, c)`-packed center set with covering, countability, and exact
local overlap finiteness (`≤ 60 ^ (2 * n)`). -/
theorem exists_maximal_packing {n : ℕ} (ρ : CoordinateSpace (n + n) → ℝ) {c : ℝ}
    (hc0 : 0 < c) (hc8 : c ≤ 1 / 8)
    (hρ1 : ∀ z, 1 ≤ ρ z) (hρ_lip : ∀ z w, |ρ z - ρ w| ≤ ‖z - w‖) :
    ∃ P : Set (CoordinateSpace (n + n)),
      IsPacked ρ c P ∧
      P.Countable ∧
      (∀ w, ∃ x ∈ P, ‖w - x‖ < (c / 4) * ρ x) ∧
      (∀ w, ∃ F : Finset P, F.card ≤ 60 ^ (2 * n) ∧
        ∀ x : P, x ∈ F ↔ ‖w - x.1‖ ≤ 2 * c * ρ x.1) := by
  let S : Set (Set (CoordinateSpace (n + n))) := {Q | IsPacked ρ c Q}
  have hzorn : ∃ P, Maximal (· ∈ S) P := by
    refine zorn_subset S fun C hCS hchain ↦ ⟨⋃₀ C, ?_, fun Q hQ ↦ Set.subset_sUnion_of_mem hQ⟩
    intro x hx y hy hxy
    rcases Set.mem_sUnion.mp hx with ⟨Q₁, hQ₁C, hxQ₁⟩
    rcases Set.mem_sUnion.mp hy with ⟨Q₂, hQ₂C, hyQ₂⟩
    rcases hchain.total hQ₁C hQ₂C with hsub | hsub
    · exact hCS hQ₂C x (hsub hxQ₁) y hyQ₂ hxy
    · exact hCS hQ₁C x hxQ₁ y (hsub hyQ₂) hxy
  rcases hzorn with ⟨P, hPmax⟩
  have hP : IsPacked ρ c P := hPmax.prop
  have hcount : P.Countable :=
    (isPacked_pairwiseDisjoint_balls hc8 hρ_lip hP).countable_of_isOpen
      (fun _ _ ↦ Metric.isOpen_ball)
      (fun x _ ↦ ⟨x, Metric.mem_ball_self (by have := hρ1 x; positivity)⟩)
  have hcov : ∀ w, ∃ x ∈ P, ‖w - x‖ < (c / 4) * ρ x := by
    intro w
    by_contra hnone
    push Not at hnone
    have hpack_ins : IsPacked ρ c (insert w P) := by
      intro x hx y hy hxy
      rcases Set.mem_insert_iff.mp hx with rfl | hxP <;>
        rcases Set.mem_insert_iff.mp hy with rfl | hyP
      · exact absurd rfl hxy
      · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans (hnone y hyP)
      · rw [norm_sub_rev, min_comm]
        exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans (hnone x hxP)
      · exact hP x hxP y hyP hxy
    have hwP : w ∈ P := hPmax.eq_of_subset hpack_ins (Set.subset_insert w P) ▸ Set.mem_insert w P
    have hself := hnone w hwP
    rw [sub_self, norm_zero] at hself
    have hpos : 0 < (c / 4) * ρ w := by have := hρ1 w; positivity
    linarith
  have hoverlap : ∀ w, ∃ F : Finset P, F.card ≤ 60 ^ (2 * n) ∧
      ∀ x : P, x ∈ F ↔ ‖w - x.1‖ ≤ 2 * c * ρ x.1 := by
    intro w
    let T : Set P := {x : P | ‖w - x.1‖ ≤ 2 * c * ρ x.1}
    have hT_fin : T.Finite := by
      by_contra hinf
      rw [Set.not_finite] at hinf
      rcases hinf.exists_subset_card_eq (60 ^ (2 * n) + 1) with ⟨F, hFT, hFcard⟩
      have hbd := packed_near_finset_card_le hc0 hc8 hρ1 hρ_lip hP w F (fun x hx ↦ hFT hx)
      omega
    refine ⟨hT_fin.toFinset, ?_, fun x ↦ by simp [T]⟩
    exact packed_near_finset_card_le hc0 hc8 hρ1 hρ_lip hP w hT_fin.toFinset
      (fun x hx ↦ (hT_fin.mem_toFinset.mp hx))
  exact ⟨P, hP, hcount, hcov, hoverlap⟩

end MaximalPacking

/-! ### Smooth phase-space partition of unity -/

section SmoothPartition

/-- Uniform global derivative bound for a smooth compactly supported real function on `E`. -/
private lemma exists_global_iteratedFDeriv_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (hsupp : HasCompactSupport g) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : E, ‖iteratedFDeriv ℝ k g x‖ ≤ B := by
  rcases (hg.continuous_iteratedFDeriv (by simp)).bounded_above_of_compact_support
      (hsupp.iteratedFDeriv k) with ⟨B, hB⟩
  exact ⟨max 0 B, le_max_left _ _, fun x ↦ (hB x).trans (le_max_right _ _)⟩

/-- Higher-derivative norm under affine rescaling `u ↦ g (v₀ + r • u)`. -/
private lemma norm_iteratedFDeriv_comp_affine_scale {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (v₀ : E) (r : ℝ) (j : ℕ) (y : E) :
    ‖iteratedFDeriv ℝ j (fun u ↦ g (v₀ + r • u)) y‖ =
      |r| ^ j * ‖iteratedFDeriv ℝ j g (v₀ + r • y)‖ := by
  let g₁ : E → ℝ := fun t ↦ g (v₀ + t)
  have hg₁ : ContDiff ℝ ∞ g₁ := hg.comp (contDiff_const.add contDiff_id)
  have heq : (fun u ↦ g (v₀ + r • u)) = fun u ↦ g₁ (r • u) := rfl
  rw [heq, iteratedFDeriv_comp_const_smul r (hg₁.of_le (by simp)), norm_smul,
    Real.norm_eq_abs, abs_pow]
  have hadd : iteratedFDeriv ℝ j g₁ (r • y) = iteratedFDeriv ℝ j g (v₀ + r • y) := by
    have hfun : g₁ = fun t ↦ g (t + v₀) := by funext t; simp [g₁, add_comm]
    rw [hfun, iteratedFDeriv_comp_add_right, add_comm]
  rw [hadd]

/-- Local finiteness of the scaled bump family `{θ x}` around any point `w`. -/
private lemma scaledBump_eq_zero_of_notMem {n : ℕ} {c : ℝ} (hc0 : 0 < c) (hc8 : c ≤ 1 / 8)
    {ρ : CoordinateSpace (n + n) → ℝ} (hρ1 : ∀ z, 1 ≤ ρ z)
    (hρ_lip : ∀ z w, |ρ z - ρ w| ≤ ‖z - w‖)
    {P : Set (CoordinateSpace (n + n))}
    (b₀ : ContDiffBump (0 : CoordinateSpace (n + n))) (hbOut : b₀.rOut = 3 * c / 4)
    {w z : CoordinateSpace (n + n)} {F : Finset P}
    (hF : ∀ x : P, x ∈ F ↔ ‖w - x.1‖ ≤ 2 * c * ρ x.1)
    (hz : z ∈ ball w ((c / 4) * ρ w)) {x : P} (hxF : x ∉ F) :
    b₀ ((ρ x.1)⁻¹ • (z - x.1)) = 0 := by
  rw [Metric.mem_ball, dist_eq_norm] at hz
  by_contra hne
  have hρx_pos : 0 < ρ x.1 := by linarith [hρ1 x.1]
  have hmem : (ρ x.1)⁻¹ • (z - x.1) ∈ Function.support b₀ := Function.mem_support.mpr hne
  rw [b₀.support_eq, Metric.mem_ball, dist_zero_right, hbOut, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hρx_pos), inv_mul_eq_div, div_lt_iff₀ hρx_pos] at hmem
  have htri : ‖w - x.1‖ ≤ ‖z - w‖ + ‖z - x.1‖ := by
    have : w - x.1 = (z - x.1) - (z - w) := by abel
    rw [this]
    calc ‖(z - x.1) - (z - w)‖ ≤ ‖z - x.1‖ + ‖z - w‖ := norm_sub_le _ _
      _ = ‖z - w‖ + ‖z - x.1‖ := add_comm _ _
  have hlip : ρ w - ρ x.1 ≤ ‖w - x.1‖ := (le_abs_self _).trans (hρ_lip w x.1)
  have hρw_pos : 0 < ρ w := by linarith [hρ1 w]
  have hρw_le : ρ w ≤ 2 * ρ x.1 := by nlinarith
  have hcw : (c / 4) * ρ w ≤ (c / 4) * (2 * ρ x.1) :=
    mul_le_mul_of_nonneg_left hρw_le (by positivity)
  have hcρ : 0 < c * ρ x.1 := mul_pos hc0 hρx_pos
  have hwx_le : ‖w - x.1‖ ≤ 2 * c * ρ x.1 := by linarith
  exact hxF ((hF x).mpr hwx_le)

/-- Uniform pointwise `C^k` bound for the normalized rescaled bump `φ_real x₀`. -/
private lemma normalizedBump_deriv_bound {n : ℕ} {c : ℝ} (hc0 : 0 < c) (hc8 : c ≤ 1 / 8)
    {ρ : CoordinateSpace (n + n) → ℝ} (hρ1 : ∀ z, 1 ≤ ρ z)
    (hρ_lip : ∀ z w, |ρ z - ρ w| ≤ ‖z - w‖)
    {P : Set (CoordinateSpace (n + n))}
    (hoverlap : ∀ w, ∃ F : Finset P, F.card ≤ 60 ^ (2 * n) ∧
      ∀ x : P, x ∈ F ↔ ‖w - x.1‖ ≤ 2 * c * ρ x.1)
    (b₀ : ContDiffBump (0 : CoordinateSpace (n + n))) (hbOut : b₀.rOut = 3 * c / 4)
    {S : CoordinateSpace (n + n) → ℝ}
    (hS_cd : ContDiff ℝ ∞ S) (hS_one : ∀ w, 1 ≤ S w)
    (hS_eq_ball : ∀ (w : CoordinateSpace (n + n)) (F : Finset P),
      (∀ x : P, x ∈ F ↔ ‖w - x.1‖ ≤ 2 * c * ρ x.1) →
      ∀ z ∈ ball w ((c / 4) * ρ w), S z = ∑ x ∈ F, (b₀ ((ρ x.1)⁻¹ • (z - x.1))) ^ 2)
    {B0 : ℝ} (hB0_one : 1 ≤ B0) (K : ℕ)
    (hB1 : ∀ j ≤ K, ∀ y, ‖iteratedFDeriv ℝ j b₀ y‖ ≤ B0)
    (hB2 : ∀ j ≤ K, ∀ y, ‖iteratedFDeriv ℝ j (fun u ↦ (b₀ u) ^ 2) y‖ ≤ B0)
    (x₀ : P) {k : ℕ} (hk : k ≤ K) (y : CoordinateSpace (n + n)) :
    let MK := (60 : ℝ) ^ (2 * n) * (2 : ℝ) ^ K * B0
    let CK := ∑ m ∈ Finset.range (K + 1),
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * rpowDerivConst (m - i) (-(1 / 2 : ℝ))
    ‖iteratedFDeriv ℝ k (fun u ↦ b₀ u * (S (x₀.1 + ρ x₀.1 • u)) ^ (-(1 / 2 : ℝ))) y‖ ≤
      CK * B0 * MK ^ K := by
  intro MK CK
  have hMK_one : 1 ≤ MK :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)))
      hB0_one
  have hCK_nn : 0 ≤ CK := Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (Nat.cast_nonneg _) (rpowDerivConst_nonneg _ _)
  have hB0_nn : 0 ≤ B0 := by linarith
  have hMK_nn : 0 ≤ MK := by linarith
  have hzero_out : ∀ u : CoordinateSpace (n + n), 3 * c / 4 ≤ ‖u‖ →
      b₀ u * (S (x₀.1 + ρ x₀.1 • u)) ^ (-(1 / 2 : ℝ)) = 0 := by
    intro u hu
    have hnot : u ∉ Function.support b₀ := by
      rw [b₀.support_eq, Metric.mem_ball, dist_zero_right, hbOut]
      linarith
    rw [Function.notMem_support.mp hnot, zero_mul]
  by_cases hy_out : 3 * c / 4 < ‖y‖
  · have hev0 : (fun u ↦ b₀ u * (S (x₀.1 + ρ x₀.1 • u)) ^ (-(1 / 2 : ℝ))) =ᶠ[𝓝 y]
        (fun _ ↦ (0 : ℝ)) := by
      refine Filter.eventually_of_mem
        ((Metric.isClosed_closedBall (x := (0 : CoordinateSpace (n + n)))
          (ε := 3 * c / 4)).isOpen_compl.mem_nhds ?_)
        fun u hu ↦ ?_
      · simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
        exact hy_out
      · simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hu
        exact hzero_out u hu.le
    rw [(hev0.iteratedFDeriv ℝ k).eq_of_nhds]
    simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    positivity
  · push Not at hy_out
    let w : CoordinateSpace (n + n) := x₀.1 + ρ x₀.1 • y
    obtain ⟨F, hFcard, hF⟩ := hoverlap w
    let A : CoordinateSpace (n + n) → CoordinateSpace (n + n) := fun u ↦ x₀.1 + ρ x₀.1 • u
    have hA_cd : ContDiff ℝ ∞ A := contDiff_const.add (contDiff_id.const_smul (ρ x₀.1))
    have hSA_ev : (fun u ↦ S (A u)) =ᶠ[𝓝 y]
        fun u ↦ ∑ x ∈ F, (b₀ ((ρ x.1)⁻¹ • (A u - x.1))) ^ 2 := by
      have hmem : A y ∈ ball w ((c / 4) * ρ w) :=
        Metric.mem_ball_self (by have := hρ1 w; positivity)
      have hnhds : A ⁻¹' ball w ((c / 4) * ρ w) ∈ 𝓝 y :=
        (Metric.isOpen_ball.preimage hA_cd.continuous).mem_nhds hmem
      exact Filter.eventually_of_mem hnhds fun u hu ↦ hS_eq_ball w F hF (A u) hu
    have hwx₀ : ‖w - x₀.1‖ ≤ 2 * c * ρ x₀.1 := by
      have hρ0 : 0 < ρ x₀.1 := by linarith [hρ1 x₀.1]
      have hsub : w - x₀.1 = ρ x₀.1 • y := by simp [w]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
      nlinarith
    have hcmp₀ := scale_comparable_of_norm_le hc8 hρ_lip (by linarith [hρ1 x₀.1]) hwx₀
    have hb₀_sq_cd : ContDiff ℝ ∞ (fun u : CoordinateSpace (n + n) ↦ (b₀ u) ^ 2) :=
      b₀.contDiff.pow 2
    have hSA_bd : ∀ j, 1 ≤ j → j ≤ k →
        ‖iteratedFDeriv ℝ j (fun u ↦ S (A u)) y‖ ≤ MK := by
      intro j _ hjk
      rw [(hSA_ev.iteratedFDeriv ℝ j).eq_of_nhds]
      have hcd_each : ∀ x ∈ F,
          ContDiffAt ℝ j (fun u ↦ (b₀ ((ρ x.1)⁻¹ • (A u - x.1))) ^ 2) y := fun x _ ↦
        ((hb₀_sq_cd.comp ((hA_cd.sub contDiff_const).const_smul (ρ x.1)⁻¹)).contDiffAt.of_le
          (by simp))
      have hfun : (fun u ↦ ∑ x ∈ F, (b₀ ((ρ x.1)⁻¹ • (A u - x.1))) ^ 2) =
          ∑ x ∈ F, (fun u ↦ (b₀ ((ρ x.1)⁻¹ • (A u - x.1))) ^ 2) := by
        funext u; simp
      rw [hfun, iteratedFDeriv_sum_apply hcd_each]
      have hterm_bd : ∀ x ∈ F,
          ‖iteratedFDeriv ℝ j (fun u ↦ (b₀ ((ρ x.1)⁻¹ • (A u - x.1))) ^ 2) y‖ ≤
            (2 : ℝ) ^ K * B0 := by
        intro x hxF
        have hwx : ‖w - x.1‖ ≤ 2 * c * ρ x.1 := (hF x).mp hxF
        have hcmp := scale_comparable_of_norm_le hc8 hρ_lip (by linarith [hρ1 x.1]) hwx
        have hρx_pos : 0 < ρ x.1 := by linarith [hρ1 x.1]
        have hρ0_pos : 0 < ρ x₀.1 := by linarith [hρ1 x₀.1]
        have hratio_pos : 0 < ρ x₀.1 / ρ x.1 := div_pos hρ0_pos hρx_pos
        have hratio_le : ρ x₀.1 / ρ x.1 ≤ 2 := by
          rw [div_le_iff₀ hρx_pos]
          linarith [hcmp₀.2, hcmp.1]
        have hrewrite : (fun u ↦ (b₀ ((ρ x.1)⁻¹ • (A u - x.1))) ^ 2) =
            fun u ↦ (b₀ ((ρ x.1)⁻¹ • (x₀.1 - x.1) + (ρ x₀.1 / ρ x.1) • u)) ^ 2 := by
          funext u
          simp only [A]
          congr 2
          rw [show x₀.1 + ρ x₀.1 • u - x.1 = (x₀.1 - x.1) + ρ x₀.1 • u by abel,
            smul_add, smul_smul, div_eq_inv_mul]
        rw [hrewrite, norm_iteratedFDeriv_comp_affine_scale hb₀_sq_cd, abs_of_pos hratio_pos]
        have hpow : (ρ x₀.1 / ρ x.1) ^ j ≤ (2 : ℝ) ^ K :=
          (pow_le_pow_left₀ hratio_pos.le hratio_le j).trans
            (pow_le_pow_right₀ one_le_two (by omega))
        have hb_le := hB2 j (by omega) ((ρ x.1)⁻¹ • (x₀.1 - x.1) + (ρ x₀.1 / ρ x.1) • y)
        exact mul_le_mul hpow hb_le (norm_nonneg _) (by positivity)
      calc ‖∑ x ∈ F, iteratedFDeriv ℝ j (fun u ↦ (b₀ ((ρ x.1)⁻¹ • (A u - x.1))) ^ 2) y‖
          ≤ ∑ x ∈ F, ‖iteratedFDeriv ℝ j (fun u ↦ (b₀ ((ρ x.1)⁻¹ • (A u - x.1))) ^ 2) y‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _x ∈ F, (2 : ℝ) ^ K * B0 := Finset.sum_le_sum hterm_bd
        _ = (F.card : ℝ) * ((2 : ℝ) ^ K * B0) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((60 : ℝ) ^ (2 * n)) * ((2 : ℝ) ^ K * B0) := by
            have hcard_r : (F.card : ℝ) ≤ (60 : ℝ) ^ (2 * n) := by exact_mod_cast hFcard
            gcongr
        _ = MK := by simp only [MK]; ring
    have hmul_bd := norm_iteratedFDeriv_mul_rpow_neg_half_le k hB0_nn hMK_one b₀.contDiff
      (hS_cd.comp hA_cd) (fun u ↦ hS_one _) (fun j hjk ↦ hB1 j (by omega) y) hSA_bd
    refine hmul_bd.trans ?_
    have hsum_le : (∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * rpowDerivConst (k - i) (-(1 / 2 : ℝ))) ≤ CK :=
      Finset.single_le_sum
        (f := fun m ↦ ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * rpowDerivConst (m - i) (-(1 / 2 : ℝ)))
        (fun m _ ↦ Finset.sum_nonneg fun i _ ↦
          mul_nonneg (Nat.cast_nonneg _) (rpowDerivConst_nonneg _ _))
        (Finset.mem_range.mpr (by omega))
    have hpow_le : MK ^ k ≤ MK ^ K := pow_le_pow_right₀ hMK_one hk
    exact mul_le_mul (mul_le_mul_of_nonneg_right hsum_le hB0_nn)
      hpow_le (pow_nonneg hMK_nn k) (mul_nonneg hCK_nn hB0_nn)

/-- Main phase-space partition of unity theorem: given `n` and `0 < c ≤ 1 / 8`, there exist
universal constants `C_dec` and `B : ℕ → ℝ` (independent of `ρ`) such that every `1`-Lipschitz
scale function `ρ ≥ 1` admits a countable center set `P` and rescaled Schwartz bumps
`ψ x = schwartzRescaleBump x.1 _ (φ x)` forming a real nonnegative quadratic partition of unity
`∑' x : P, ψ x w * ψ x w = 1` with uniform `C^K` bounds, bounded overlap `≤ 60 ^ (2 * n)`, and
uniform off-support decay `≤ C_dec`. -/
theorem exists_phaseSpace_partition (n : ℕ) {c : ℝ} (hc0 : 0 < c) (hc8 : c ≤ 1 / 8) :
    ∃ C_dec : ℝ, ∃ B : ℕ → ℝ, 0 ≤ C_dec ∧ (∀ K, 0 ≤ B K) ∧
      ∀ (ρ : CoordinateSpace (n + n) → ℝ) (hρ1 : ∀ z, 1 ≤ ρ z)
        (_hρ_lip : ∀ z w, |ρ z - ρ w| ≤ ‖z - w‖),
        ∃ P : Set (CoordinateSpace (n + n)), ∃ φ : P → 𝓢(CoordinateSpace (n + n), ℂ),
          P.Countable ∧
          (∀ x y, (φ x y).im = 0 ∧ 0 ≤ (φ x y).re) ∧
          (∀ x y, c < ‖y‖ → φ x y = 0) ∧
          (∀ K x k, k ≤ K → ∀ y, ‖iteratedFDeriv ℝ k (φ x) y‖ ≤ B K) ∧
          (∀ w, ∃ F : Finset P, F.card ≤ 60 ^ (2 * n) ∧
            (∀ x : P, x ∈ F ↔ ‖w - x.1‖ ≤ 2 * c * ρ x.1) ∧
            (∑ x ∈ F,
              schwartzRescaleBump x.1 (by linarith [hρ1 x.1] : 0 < ρ x.1) (φ x) w *
              schwartzRescaleBump x.1 (by linarith [hρ1 x.1] : 0 < ρ x.1) (φ x) w) = 1) ∧
          (∀ w, (∑' x : P,
              schwartzRescaleBump x.1 (by linarith [hρ1 x.1] : 0 < ρ x.1) (φ x) w *
              schwartzRescaleBump x.1 (by linarith [hρ1 x.1] : 0 < ρ x.1) (φ x) w) = 1) ∧
          (∀ w, (∑' x : P,
              ((schwartzRescaleBump x.1 (by linarith [hρ1 x.1] : 0 < ρ x.1) (φ x) w).re) ^ 2) = 1) ∧
          (∀ w, Summable (fun x : P ↦ (1 + ‖w - x.1‖) ^ (-(2 * n + 1 : ℝ))) ∧
            (∑' x : P, (1 + ‖w - x.1‖) ^ (-(2 * n + 1 : ℝ))) ≤ C_dec) := by
  obtain ⟨C_dec, hC_dec0, hC_dec⟩ := exists_packed_offSupport_const n hc0 hc8
  let b₀ : ContDiffBump (0 : CoordinateSpace (n + n)) :=
    ⟨c / 4, 3 * c / 4, by positivity, by linarith⟩
  have hb₀_sq_cd : ContDiff ℝ ∞ (fun y : CoordinateSpace (n + n) ↦ (b₀ y) ^ 2) :=
    b₀.contDiff.pow 2
  have hb₀_sq_cs : HasCompactSupport (fun y : CoordinateSpace (n + n) ↦ (b₀ y) ^ 2) :=
    b₀.hasCompactSupport.comp_left (zero_pow two_ne_zero)
  choose B1 hB1_nn hB1 using fun j ↦
    exists_global_iteratedFDeriv_bound b₀.contDiff b₀.hasCompactSupport j
  choose B2 hB2_nn hB2 using fun j ↦
    exists_global_iteratedFDeriv_bound hb₀_sq_cd hb₀_sq_cs j
  let B0 : ℕ → ℝ := fun K ↦ 1 + ∑ j ∈ Finset.range (K + 1), (B1 j + B2 j)
  have hB0_one : ∀ K, 1 ≤ B0 K := fun K ↦ by
    have hs : 0 ≤ ∑ j ∈ Finset.range (K + 1), (B1 j + B2 j) :=
      Finset.sum_nonneg fun j _ ↦ add_nonneg (hB1_nn j) (hB2_nn j)
    linarith
  have hB1_le : ∀ K j, j ≤ K → ∀ y, ‖iteratedFDeriv ℝ j b₀ y‖ ≤ B0 K := fun K j hj y ↦ by
    have hmem : j ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have hle : B1 j + B2 j ≤ ∑ i ∈ Finset.range (K + 1), (B1 i + B2 i) :=
      Finset.single_le_sum (f := fun i ↦ B1 i + B2 i)
        (fun i _ ↦ add_nonneg (hB1_nn i) (hB2_nn i)) hmem
    linarith [hB1 j y, hB2_nn j]
  have hB2_le : ∀ K j, j ≤ K → ∀ y, ‖iteratedFDeriv ℝ j (fun u ↦ (b₀ u) ^ 2) y‖ ≤ B0 K :=
    fun K j hj y ↦ by
      have hmem : j ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
      have hle : B1 j + B2 j ≤ ∑ i ∈ Finset.range (K + 1), (B1 i + B2 i) :=
        Finset.single_le_sum (f := fun i ↦ B1 i + B2 i)
          (fun i _ ↦ add_nonneg (hB1_nn i) (hB2_nn i)) hmem
      linarith [hB2 j y, hB1_nn j]
  let MK : ℕ → ℝ := fun K ↦ (60 : ℝ) ^ (2 * n) * (2 : ℝ) ^ K * B0 K
  let CK : ℕ → ℝ := fun K ↦
    ∑ m ∈ Finset.range (K + 1),
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * rpowDerivConst (m - i) (-(1 / 2 : ℝ))
  let B : ℕ → ℝ := fun K ↦ CK K * B0 K * (MK K) ^ K
  have hB_nn : ∀ K, 0 ≤ B K := fun K ↦ by
    have h1 : 0 ≤ CK K := Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (Nat.cast_nonneg _) (rpowDerivConst_nonneg _ _)
    have h2 : 0 ≤ B0 K := by linarith [hB0_one K]
    have h3 : 0 ≤ MK K := by positivity
    positivity
  refine ⟨C_dec, B, hC_dec0, hB_nn, fun ρ hρ1 hρ_lip ↦ ?_⟩
  obtain ⟨P, hP, hcount, hcov, hoverlap⟩ := exists_maximal_packing ρ hc0 hc8 hρ1 hρ_lip
  let θ : P → CoordinateSpace (n + n) → ℝ := fun x z ↦ b₀ ((ρ x.1)⁻¹ • (z - x.1))
  let S : CoordinateSpace (n + n) → ℝ := fun z ↦ ∑' x : P, (θ x z) ^ 2
  have hθ_cd : ∀ x : P, ContDiff ℝ ∞ (θ x) := fun x ↦
    b₀.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul (ρ x.1)⁻¹)
  have hS_eq_ball : ∀ (w : CoordinateSpace (n + n)) (F : Finset P),
      (∀ x : P, x ∈ F ↔ ‖w - x.1‖ ≤ 2 * c * ρ x.1) →
      ∀ z ∈ ball w ((c / 4) * ρ w), S z = ∑ x ∈ F, (θ x z) ^ 2 := fun w F hF z hz ↦
    tsum_eq_sum fun x hxF ↦ by
      dsimp only [θ]
      rw [scaledBump_eq_zero_of_notMem hc0 hc8 hρ1 hρ_lip b₀ rfl hF hz hxF, zero_pow two_ne_zero]
  have hS_cd : ContDiff ℝ ∞ S := by
    rw [contDiff_iff_contDiffAt]
    intro w
    obtain ⟨F, _, hF⟩ := hoverlap w
    have hcdF : ContDiff ℝ ∞ (fun z ↦ ∑ x ∈ F, (θ x z) ^ 2) :=
      ContDiff.sum fun x _ ↦ (hθ_cd x).pow 2
    exact hcdF.contDiffAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem
        (Metric.ball_mem_nhds w (by have := hρ1 w; positivity))
        (hS_eq_ball w F hF))
  have hS_one : ∀ w, 1 ≤ S w := by
    intro w
    obtain ⟨F, _, hF⟩ := hoverlap w
    obtain ⟨x₀, hx₀P, hwx₀⟩ := hcov w
    rw [hS_eq_ball w F hF w (Metric.mem_ball_self (by have := hρ1 w; positivity))]
    let x : P := ⟨x₀, hx₀P⟩
    have hxF : x ∈ F := (hF x).mpr (by nlinarith [hρ1 x₀])
    have hθ_one : θ x w = 1 := by
      have hρpos : 0 < ρ x₀ := by linarith [hρ1 x₀]
      apply b₀.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hρpos)]
      change (ρ x₀)⁻¹ * ‖w - x₀‖ ≤ c / 4
      rw [inv_mul_eq_div, div_le_iff₀ hρpos]
      exact hwx₀.le
    calc (1 : ℝ) = (θ x w) ^ 2 := by rw [hθ_one, one_pow]
      _ ≤ ∑ y ∈ F, (θ y w) ^ 2 :=
        Finset.single_le_sum (f := fun y : P ↦ (θ y w) ^ 2) (fun y _ ↦ sq_nonneg _) hxF
  let φ_real : P → CoordinateSpace (n + n) → ℝ :=
    fun x y ↦ b₀ y * (S (x.1 + ρ x.1 • y)) ^ (-(1 / 2 : ℝ))
  have hφr_cd : ∀ x : P, ContDiff ℝ ∞ (φ_real x) := fun x ↦
    b₀.contDiff.mul (contDiff_rpow_of_one_le
      (hS_cd.comp (contDiff_const.add (contDiff_id.const_smul (ρ x.1))))
      (fun y ↦ hS_one _) (-(1 / 2 : ℝ)))
  have hφr_zero : ∀ (x : P) (y : CoordinateSpace (n + n)), 3 * c / 4 ≤ ‖y‖ → φ_real x y = 0 :=
    fun x y hy ↦ by
      have hnot : y ∉ Function.support b₀ := by
        rw [b₀.support_eq, Metric.mem_ball, dist_zero_right]
        change ¬‖y‖ < 3 * c / 4
        linarith
      simp [φ_real, Function.notMem_support.mp hnot]
  have hφr_cs : ∀ x : P, HasCompactSupport (φ_real x) := fun x ↦
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : CoordinateSpace (n + n)) (3 * c / 4)) fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt
      push Not at hgt
      exact hy (hφr_zero x y hgt.le)
  let φ : P → 𝓢(CoordinateSpace (n + n), ℂ) := fun x ↦
    compactSupportToSchwartz (fun y ↦ (φ_real x y : ℂ))
      (Complex.ofRealCLM.contDiff.comp (hφr_cd x))
      ((hφr_cs x).comp_left Complex.ofReal_zero)
  have hφ_apply : ∀ (x : P) (y : CoordinateSpace (n + n)), φ x y = (φ_real x y : ℂ) := fun x y ↦ by
    change compactSupportToSchwartz (fun u ↦ (φ_real x u : ℂ)) _ _ y = (φ_real x y : ℂ)
    exact compactSupportToSchwartz_apply _ _ _ y
  have hψ_eval : ∀ (x : P) (w : CoordinateSpace (n + n)),
      schwartzRescaleBump x.1 (by linarith [hρ1 x.1] : 0 < ρ x.1) (φ x) w =
        (((θ x w) * (S w) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := fun x w ↦ by
    have hρpos : 0 < ρ x.1 := by linarith [hρ1 x.1]
    have hback : x.1 + ρ x.1 • ((ρ x.1)⁻¹ • (w - x.1)) = w := by
      rw [smul_smul, mul_inv_cancel₀ hρpos.ne', one_smul, add_sub_cancel]
    rw [schwartzRescaleBump_apply, hφ_apply]
    dsimp only [φ_real, θ]
    rw [hback]
  have hψ_sq : ∀ (x : P) (w : CoordinateSpace (n + n)),
      schwartzRescaleBump x.1 (by linarith [hρ1 x.1] : 0 < ρ x.1) (φ x) w *
      schwartzRescaleBump x.1 (by linarith [hρ1 x.1] : 0 < ρ x.1) (φ x) w =
        (((θ x w) ^ 2 * (S w)⁻¹ : ℝ) : ℂ) := fun x w ↦ by
    have hSpos : 0 < S w := by linarith [hS_one w]
    rw [hψ_eval x w, ← Complex.ofReal_mul]
    congr 1
    have hpow : (S w) ^ (-(1 / 2 : ℝ)) * (S w) ^ (-(1 / 2 : ℝ)) = (S w)⁻¹ := by
      rw [← Real.rpow_add hSpos]
      norm_num [Real.rpow_neg_one]
    calc θ x w * (S w) ^ (-(1 / 2 : ℝ)) * (θ x w * (S w) ^ (-(1 / 2 : ℝ)))
        = (θ x w) ^ 2 * ((S w) ^ (-(1 / 2 : ℝ)) * (S w) ^ (-(1 / 2 : ℝ))) := by ring
      _ = (θ x w) ^ 2 * (S w)⁻¹ := by rw [hpow]
  refine ⟨P, φ, hcount, ?_, ?_, ?_, ?_, ?_, ?_, fun w ↦ hC_dec ρ hρ1 hρ_lip P hP w⟩
  · intro x y
    rw [hφ_apply, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, mul_nonneg b₀.nonneg ?_⟩
    exact Real.rpow_nonneg (by linarith [hS_one (x.1 + ρ x.1 • y)]) _
  · intro x y hy
    rw [hφ_apply, hφr_zero x y (by linarith), Complex.ofReal_zero]
  · intro K x₀ k hk y
    have hfun : (⇑(φ x₀) : CoordinateSpace (n + n) → ℂ) = Complex.ofRealLI ∘ φ_real x₀ := by
      funext u
      exact hφ_apply x₀ u
    rw [hfun, Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hφr_cd x₀).contDiffAt (by simp)]
    exact normalizedBump_deriv_bound hc0 hc8 hρ1 hρ_lip hoverlap b₀ rfl hS_cd hS_one
      hS_eq_ball (hB0_one K) K (hB1_le K) (hB2_le K) x₀ hk y
  · intro w
    obtain ⟨F, hFcard, hF⟩ := hoverlap w
    refine ⟨F, hFcard, hF, ?_⟩
    have hSpos : 0 < S w := by linarith [hS_one w]
    have hSsum : S w = ∑ x ∈ F, (θ x w) ^ 2 :=
      hS_eq_ball w F hF w (Metric.mem_ball_self (by have := hρ1 w; positivity))
    simp_rw [hψ_sq _ w]
    rw [← Complex.ofReal_sum, ← Finset.sum_mul, ← hSsum, mul_inv_cancel₀ hSpos.ne',
      Complex.ofReal_one]
  · intro w
    obtain ⟨F, _, hF⟩ := hoverlap w
    have hSpos : 0 < S w := by linarith [hS_one w]
    have hmem_self : w ∈ ball w ((c / 4) * ρ w) :=
      Metric.mem_ball_self (by have := hρ1 w; positivity)
    have hSsum : S w = ∑ x ∈ F, (θ x w) ^ 2 := hS_eq_ball w F hF w hmem_self
    rw [tsum_eq_sum (s := F)]
    · simp_rw [hψ_sq _ w]
      rw [← Complex.ofReal_sum, ← Finset.sum_mul, ← hSsum, mul_inv_cancel₀ hSpos.ne',
        Complex.ofReal_one]
    · intro x hxF
      rw [hψ_sq x w]
      dsimp only [θ]
      rw [scaledBump_eq_zero_of_notMem hc0 hc8 hρ1 hρ_lip b₀ rfl hF hmem_self hxF,
        zero_pow two_ne_zero, zero_mul, Complex.ofReal_zero]
  · intro w
    obtain ⟨F, _, hF⟩ := hoverlap w
    have hSpos : 0 < S w := by linarith [hS_one w]
    have hmem_self : w ∈ ball w ((c / 4) * ρ w) :=
      Metric.mem_ball_self (by have := hρ1 w; positivity)
    have hSsum : S w = ∑ x ∈ F, (θ x w) ^ 2 := hS_eq_ball w F hF w hmem_self
    have hre_sq : ∀ x : P,
        ((schwartzRescaleBump x.1 (by linarith [hρ1 x.1] : 0 < ρ x.1) (φ x) w).re) ^ 2 =
          (θ x w) ^ 2 * (S w)⁻¹ := fun x ↦ by
      have h := congr_arg Complex.re (hψ_sq x w)
      rw [hψ_eval x w, Complex.ofReal_re] at h ⊢
      simpa [sq, Complex.ofReal_mul] using h
    rw [tsum_eq_sum (s := F)]
    · simp_rw [hre_sq]
      rw [← Finset.sum_mul, ← hSsum, mul_inv_cancel₀ hSpos.ne']
    · intro x hxF
      rw [hre_sq x]
      dsimp only [θ]
      rw [scaledBump_eq_zero_of_notMem hc0 hc8 hρ1 hρ_lip b₀ rfl hF hmem_self hxF,
        zero_pow two_ne_zero, zero_mul]

end SmoothPartition

end TauCeti.Symbol

end
