module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.Vector
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Moser Iteration Core, Subcritical Sobolev Embedding, and Affine Rescaling for the $p$-Laplacian

This module provides reusable analytic foundations for Moser iteration and Harnack inequalities
for weak solutions of $p$-Laplace equations on Euclidean balls:

## Main results

1. `PaperLib.NonlinearPotentialPDE.exists_subcritical_sobolev_ball`: a strict integrability gain
   $\chi > 1$ and Sobolev constant $S > 0$ on $W^{1,p}_0(B_r(0))$ for every $N \ge 1$, $p > 1$,
   and $r > 0$.
2. `PaperLib.NonlinearPotentialPDE.moser_geom_product_bound`: closed-form geometric-product bound
   for Moser-type multiplicative recurrences.
3. `PaperLib.NonlinearPotentialPDE.le_of_tendsto_setIntegral_rpow_le`: $L^q \to L^\infty$ passage
   for continuous nonnegative functions on Euclidean balls.
4. `PaperLib.NonlinearPotentialPDE.giaquinta_mult_iter_bound`: Giaquinta multiplicative
   radius-iteration lemma eliminating singular $(R - r)^{-\alpha}$ factors.
5. `PaperLib.NonlinearPotentialPDE.pLaplace_affine_rescale`: affine change-of-variables rescaling
   of weak $p$-Laplace solutions from $B_R(x_0)$ to the unit ball $B_1(0)$.
6. `PaperLib.NonlinearPotentialPDE.harnack_chain_ball_half`: convex Harnack chain lemma
   propagating local comparability across $B_{1/2}(0)$.

## References

- J. Serrin, *Local behavior of solutions of quasi-linear equations*, Acta Math. **111** (1964),
  247–302.
- M. Giaquinta, *Multiple Integrals in the Calculus of Variations and Nonlinear Elliptic Systems*,
  Annals of Mathematics Studies **105**, Princeton Univ. Press, 1983.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open MeasureTheory Metric Set Filter Topology TauCeti TauCeti.PDE
open scoped ENNReal NNReal InnerProductSpace Distributions Gradient Pointwise

namespace PaperLib.NonlinearPotentialPDE

/-! ### 1. Subcritical Sobolev Embedding on Balls -/

/-- On any Euclidean ball `B_r(0) ⊂ ℝ^N` (`N ≥ 1`, `r > 0`) and any `p > 1`, there exist a strict
integrability-gain exponent `χ > 1` and a constant `S > 0` such that every `η ∈ W^{1,p}_0(B_r(0))`
satisfies `|η|^{pχ} ∈ L^1(B_r(0))` and
`(∫_{B_r(0)} |η|^{pχ})^{1/χ} ≤ S ∫_{B_r(0)} ‖∇η‖^p`. -/
theorem exists_subcritical_sobolev_ball {N : ℕ} [NeZero N] {p : ℝ} (hp : 1 < p)
    {r : ℝ} (hr : 0 < r) :
    ∃ χ S : ℝ, 1 < χ ∧ 0 < S ∧
      ∀ [Fact (1 ≤ ENNReal.ofReal p)]
        (η : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) r, isOpen_ball⟩ (ENNReal.ofReal p)),
        η ∈ w1p0Submodule volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) r, isOpen_ball⟩
          (ENNReal.ofReal p) →
        IntegrableOn (fun x ↦ |W1p.value η x| ^ (p * χ))
          (ball (0 : EuclideanSpace ℝ (Fin N)) r) volume ∧
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) r, |W1p.value η x| ^ (p * χ)) ^ (1 / χ) ≤
          S * ∫ x in ball (0 : EuclideanSpace ℝ (Fin N)) r, ‖W1p.gradient η x‖ ^ p := by
  let E := EuclideanSpace ℝ (Fin N)
  have hfin_pos : 0 < Module.finrank ℝ E := by
    simpa [E, finrank_euclideanSpace_fin] using Nat.pos_of_ne_zero (NeZero.ne N)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hfin_pos
  let Ω : TopologicalSpace.Opens E := ⟨ball (0 : E) r, isOpen_ball⟩
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn : 1 ≤ n := by
    change 1 ≤ (Module.finrank ℝ E : ℝ)
    exact_mod_cast Nat.succ_le_of_lt hfin_pos
  have hp0 : 0 < p := by linarith
  set δ : ℝ := p⁻¹ / (2 * n)
  have hδ0 : 0 < δ := by positivity
  have hδn : δ < n⁻¹ := by
    rw [div_lt_iff₀ (by positivity), inv_mul_eq_div, lt_div_iff₀ (by positivity)]
    have hp1 : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp.le
    nlinarith
  have hδp : δ < p⁻¹ := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [inv_pos.2 hp0]
  set q : ℝ≥0 := Real.toNNReal (p⁻¹ - δ)⁻¹
  have hq_val : (q : ℝ) = (p⁻¹ - δ)⁻¹ := Real.coe_toNNReal _ (inv_nonneg.2 (by linarith))
  have hp_lt_q : p < (q : ℝ) := by
    rw [hq_val]
    conv_lhs => rw [← inv_inv p]
    exact inv_strictAnti₀ (by linarith) (by linarith)
  have hq0 : 0 < (q : ℝ) := by linarith
  set χ : ℝ := (q : ℝ) / p
  have hχ1 : 1 < χ := (one_lt_div hp0).2 hp_lt_q
  have hpχ : p * χ = (q : ℝ) := mul_div_cancel₀ (q : ℝ) hp0.ne'
  set A : ℝ≥0∞ :=
    ENNReal.ofReal (n⁻¹ * volume.real (ball (0 : E) 1) ^ (-δ) *
      ((1 - δ) / (n⁻¹ - δ)) ^ (1 - δ) * r ^ (1 - (Module.finrank ℝ E : ℝ) * δ))
  have hA_ne_top : A ≠ ∞ := ENNReal.ofReal_ne_top
  set S : ℝ := max (A.toReal ^ p) 1
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨χ, S, hχ1, hS_pos, fun η hη ↦ ?_⟩
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hpq : ENNReal.ofReal p ≤ (q : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hp_lt_q.le
  have hδ_eq : (ENNReal.ofReal p).toReal⁻¹ - (q : ℝ)⁻¹ = δ := by
    rw [hp_toReal, hq_val, inv_inv]
    ring
  have hsob : eLpNorm (W1p.value η : E → ℝ) (q : ℝ≥0∞) (volume.restrict (Ω : Set E)) ≤
      A * ‖W1p.gradient η‖ₑ :=
    W1p.eLpNorm_value_le_mul_rpow_mul_enorm_gradient_of_eq_ball
      hp_ne_top hr rfl hpq hδ_eq hδn hη
  have hq_ne_zero : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast hq0.ne'
  have hq_ne_top : (q : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hval_aesm : AEStronglyMeasurable (W1p.value η : E → ℝ) (volume.restrict (Ω : Set E)) :=
    Lp.aestronglyMeasurable (W1p.value η)
  have hgrad_aesm : AEStronglyMeasurable (W1p.gradient η : E → E) (volume.restrict (Ω : Set E)) :=
    Lp.aestronglyMeasurable (W1p.gradient η)
  have hgrad_lt_top : ‖W1p.gradient η‖ₑ < ∞ := eNorm_lt_top
  have hval_lt_top :
      eLpNorm (W1p.value η : E → ℝ) (q : ℝ≥0∞) (volume.restrict (Ω : Set E)) < ∞ :=
    lt_of_le_of_lt hsob (ENNReal.mul_lt_top hA_ne_top.lt_top hgrad_lt_top)
  have hval_memLp : MemLp (W1p.value η : E → ℝ) (q : ℝ≥0∞) (volume.restrict (Ω : Set E)) :=
    hval_lt_top
  have hgrad_memLp :
      MemLp (W1p.gradient η : E → E) (ENNReal.ofReal p) (volume.restrict (Ω : Set E)) :=
    Lp.memLp (W1p.gradient η)
  have hval_int : IntegrableOn (fun x ↦ |W1p.value η x| ^ (p * χ)) (ball (0 : E) r) volume := by
    have h1 := hval_memLp.integrable_norm_rpow hq_ne_zero hq_ne_top
    simpa [IntegrableOn, Ω, hpχ, Real.norm_eq_abs, ENNReal.coe_toReal] using h1
  have hgrad_int : IntegrableOn (fun x ↦ ‖W1p.gradient η x‖ ^ p) (ball (0 : E) r) volume := by
    have h1 := hgrad_memLp.integrable_norm_rpow hp_ne_zero hp_ne_top
    simpa [IntegrableOn, Ω, hp_toReal] using h1
  refine ⟨hval_int, ?_⟩
  have hval_eLp :
      eLpNorm (W1p.value η : E → ℝ) (q : ℝ≥0∞) (volume.restrict (Ω : Set E)) =
        (∫⁻ x in (Ω : Set E), ‖W1p.value η x‖ₑ ^ (q : ℝ)) ^ (1 / (q : ℝ)) := by
    simpa [ENNReal.coe_toReal] using
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne_zero hq_ne_top hval_aesm
  have hgrad_eLp :
      ‖W1p.gradient η‖ₑ =
        (∫⁻ x in (Ω : Set E), ‖W1p.gradient η x‖ₑ ^ p) ^ (1 / p) := by
    rw [Lp.eNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne_zero hp_ne_top hgrad_aesm,
      hp_toReal]
  have hpow :
      (eLpNorm (W1p.value η : E → ℝ) (q : ℝ≥0∞) (volume.restrict (Ω : Set E))) ^ p ≤
        (A * ‖W1p.gradient η‖ₑ) ^ p :=
    ENNReal.rpow_le_rpow hsob hp0.le
  rw [hval_eLp, hgrad_eLp, ← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    ← ENNReal.rpow_mul] at hpow
  have hexp1 : 1 / (q : ℝ) * p = 1 / χ := by
    rw [← hpχ]
    field_simp [hp0.ne', (show (0 : ℝ) < χ by linarith).ne']
  have hexp2 : 1 / p * p = 1 := one_div_mul_cancel hp0.ne'
  rw [hexp1, hexp2, ENNReal.rpow_one] at hpow
  have hlhs_eq :
      ∫⁻ x in (Ω : Set E), ‖W1p.value η x‖ₑ ^ (q : ℝ) =
        ENNReal.ofReal (∫ x in ball (0 : E) r, |W1p.value η x| ^ (p * χ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hval_int
      (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    refine lintegral_congr fun x ↦ ?_
    rw [hpχ, ← Real.norm_eq_abs, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
  have hrhs_eq :
      ∫⁻ x in (Ω : Set E), ‖W1p.gradient η x‖ₑ ^ p =
        ENNReal.ofReal (∫ x in ball (0 : E) r, ‖W1p.gradient η x‖ ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hgrad_int
      (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  rw [hlhs_eq, hrhs_eq] at hpow
  have hI1_nn : 0 ≤ ∫ x in ball (0 : E) r, |W1p.value η x| ^ (p * χ) :=
    setIntegral_nonneg measurableSet_ball fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hI2_nn : 0 ≤ ∫ x in ball (0 : E) r, ‖W1p.gradient η x‖ ^ p :=
    setIntegral_nonneg measurableSet_ball fun x _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le hA_ne_top) ENNReal.ofReal_ne_top)
    hpow
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hI1_nn, ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hI2_nn] at htoReal
  exact htoReal.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hI2_nn)

/-! ### 2. Geometric-Product Bound for Moser Iteration -/

/-- Elementary weighted geometric-sum identity
`(1 - r) ∑_{k < n} k r^k + n r^n = ∑_{k < n} r^{k+1}`. -/
private theorem one_sub_mul_sum_mul_pow (r : ℝ) (n : ℕ) :
    (1 - r) * ∑ k ∈ Finset.range n, (k : ℝ) * r ^ k + (n : ℝ) * r ^ n =
      ∑ k ∈ Finset.range n, r ^ (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]
    push_cast
    linear_combination ih

/-- Elementary weighted geometric-sum identity
`(1 - θ) ∑_{k < n} (k + 1) θ^k + n θ^n = ∑_{k < n} θ^k`. -/
private theorem one_sub_mul_sum_succ_mul_pow (θ : ℝ) (n : ℕ) :
    (1 - θ) * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * θ ^ k + (n : ℝ) * θ ^ n =
      ∑ k ∈ Finset.range n, θ ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]
    push_cast
    linear_combination ih

/-- Finite-step geometric-product bound for Moser-type multiplicative recurrences:
if `a_{n+1} ≤ (B D^n)^{1 / (q₀ χ^n)} a_n` with `B, D ≥ 1`, `q₀ > 0`, `χ > 1`, and `a_n ≥ 0`,
then for every `n`,
`a_n ≤ B^{1 / (q₀ (1 - χ⁻¹))} D^{1 / (q₀ χ (1 - χ⁻¹)^2)} a_0`. -/
theorem moser_geom_product_bound {a : ℕ → ℝ} {B D q₀ χ : ℝ}
    (hB : 1 ≤ B) (hD : 1 ≤ D) (hq₀ : 0 < q₀) (hχ : 1 < χ)
    (ha0 : ∀ n, 0 ≤ a n)
    (hrec : ∀ n, a (n + 1) ≤ (B * D ^ n) ^ (1 / (q₀ * χ ^ n)) * a n) (n : ℕ) :
    a n ≤ B ^ (1 / (q₀ * (1 - χ⁻¹))) * D ^ (1 / (q₀ * χ * (1 - χ⁻¹) ^ 2)) * a 0 := by
  have hB0 : 0 < B := by linarith
  have hD0 : 0 < D := by linarith
  have hχ0 : 0 < χ := by linarith
  have hinv_nn : 0 ≤ χ⁻¹ := inv_nonneg.2 hχ0.le
  have hinv_lt : χ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hχ
  have h1m : 0 < 1 - χ⁻¹ := sub_pos.2 hinv_lt
  have hstep_ind : ∀ m : ℕ,
      a m ≤ B ^ (∑ k ∈ Finset.range m, 1 / (q₀ * χ ^ k)) *
        D ^ (∑ k ∈ Finset.range m, (k : ℝ) / (q₀ * χ ^ k)) * a 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hfactor_nn : 0 ≤ (B * D ^ m) ^ (1 / (q₀ * χ ^ m)) :=
        Real.rpow_nonneg (mul_nonneg hB0.le (pow_nonneg hD0.le m)) _
      have h1 := (hrec m).trans (mul_le_mul_of_nonneg_left ih hfactor_nn)
      have hsplit : (B * D ^ m) ^ (1 / (q₀ * χ ^ m)) =
          B ^ (1 / (q₀ * χ ^ m)) * D ^ ((m : ℝ) / (q₀ * χ ^ m)) := by
        rw [Real.mul_rpow hB0.le (pow_nonneg hD0.le m), ← Real.rpow_natCast D m,
          ← Real.rpow_mul hD0.le, mul_one_div]
      rw [hsplit] at h1
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Real.rpow_add hB0, Real.rpow_add hD0]
      linarith
  have hsum1 : ∑ k ∈ Finset.range n, 1 / (q₀ * χ ^ k) ≤ 1 / (q₀ * (1 - χ⁻¹)) := by
    have hrew : ∑ k ∈ Finset.range n, 1 / (q₀ * χ ^ k) =
        q₀⁻¹ * ∑ k ∈ Finset.range n, (χ⁻¹) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inv_pow, one_div, mul_inv]
    rw [hrew, one_div, mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hq₀.le)
    rw [geom_sum_eq hinv_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
    have hpow_nn : 0 ≤ (χ⁻¹) ^ n := pow_nonneg hinv_nn n
    nlinarith [inv_pos.2 h1m]
  have hsum2 : ∑ k ∈ Finset.range n, (k : ℝ) / (q₀ * χ ^ k) ≤
      1 / (q₀ * χ * (1 - χ⁻¹) ^ 2) := by
    have hrew : ∑ k ∈ Finset.range n, (k : ℝ) / (q₀ * χ ^ k) =
        q₀⁻¹ * ∑ k ∈ Finset.range n, (k : ℝ) * (χ⁻¹) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inv_pow, div_eq_mul_inv, mul_inv]
      ring
    rw [hrew]
    have hgeom : ∑ k ∈ Finset.range n, (χ⁻¹) ^ k ≤ (1 - χ⁻¹)⁻¹ := by
      rw [geom_sum_eq hinv_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
      have hpow_nn : 0 ≤ (χ⁻¹) ^ n := pow_nonneg hinv_nn n
      nlinarith [inv_pos.2 h1m]
    have hwt : (1 - χ⁻¹) * ∑ k ∈ Finset.range n, (k : ℝ) * (χ⁻¹) ^ k ≤ χ⁻¹ / (1 - χ⁻¹) := by
      have hid := one_sub_mul_sum_mul_pow χ⁻¹ n
      have hnn : 0 ≤ (n : ℝ) * (χ⁻¹) ^ n := mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hinv_nn n)
      have hshift : ∑ k ∈ Finset.range n, (χ⁻¹) ^ (k + 1) =
          χ⁻¹ * ∑ k ∈ Finset.range n, (χ⁻¹) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_succ']
      calc (1 - χ⁻¹) * ∑ k ∈ Finset.range n, (k : ℝ) * (χ⁻¹) ^ k
          ≤ ∑ k ∈ Finset.range n, (χ⁻¹) ^ (k + 1) := by linarith
        _ = χ⁻¹ * ∑ k ∈ Finset.range n, (χ⁻¹) ^ k := hshift
        _ ≤ χ⁻¹ * (1 - χ⁻¹)⁻¹ := mul_le_mul_of_nonneg_left hgeom hinv_nn
        _ = χ⁻¹ / (1 - χ⁻¹) := by rw [div_eq_mul_inv]
    have hwt' : ∑ k ∈ Finset.range n, (k : ℝ) * (χ⁻¹) ^ k ≤ χ⁻¹ / (1 - χ⁻¹) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos h1m)]
      have := (le_div_iff₀ h1m).1 hwt
      nlinarith
    have hrhs : q₀⁻¹ * (χ⁻¹ / (1 - χ⁻¹) ^ 2) = 1 / (q₀ * χ * (1 - χ⁻¹) ^ 2) := by
      field_simp [hq₀.ne', hχ0.ne', h1m.ne']
    rw [← hrhs]
    exact mul_le_mul_of_nonneg_left hwt' (inv_nonneg.2 hq₀.le)
  have hBpow : B ^ (∑ k ∈ Finset.range n, 1 / (q₀ * χ ^ k)) ≤ B ^ (1 / (q₀ * (1 - χ⁻¹))) :=
    Real.rpow_le_rpow_of_exponent_le hB hsum1
  have hDpow : D ^ (∑ k ∈ Finset.range n, (k : ℝ) / (q₀ * χ ^ k)) ≤
      D ^ (1 / (q₀ * χ * (1 - χ⁻¹) ^ 2)) :=
    Real.rpow_le_rpow_of_exponent_le hD hsum2
  exact (hstep_ind n).trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul hBpow hDpow (Real.rpow_nonneg hD0.le _) (Real.rpow_nonneg hB0.le _)) (ha0 0)

/-! ### 3. $L^q \to L^\infty$ Passage on Balls -/

/-- If `v` is continuous and nonnegative on `ball x₀ r` (`r > 0`), `q n → +∞` with `q n > 0`,
`v^{q n}` is integrable on `ball x₀ r`, and `(∫_{ball x₀ r} v^{q n})^{1 / q n} ≤ L` for all `n`,
then `v x ≤ L` for every `x ∈ ball x₀ r`. -/
theorem le_of_tendsto_setIntegral_rpow_le {N : ℕ} {x₀ : EuclideanSpace ℝ (Fin N)} {r L : ℝ}
    (_hr : 0 < r) {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_cont : ContinuousOn v (ball x₀ r)) (hv_nn : ∀ x ∈ ball x₀ r, 0 ≤ v x)
    {q : ℕ → ℝ} (hq_pos : ∀ n, 0 < q n) (hq_top : Filter.Tendsto q Filter.atTop Filter.atTop)
    (hint : ∀ n, IntegrableOn (fun y ↦ v y ^ q n) (ball x₀ r) volume)
    (hbound : ∀ n, (∫ x in ball x₀ r, v x ^ q n) ^ (1 / q n) ≤ L) :
    ∀ x ∈ ball x₀ r, v x ≤ L := by
  intro x hx
  by_contra hlt
  push Not at hlt
  have hL_nn : 0 ≤ L := by
    have h0 := hbound 0
    have hI_nn : 0 ≤ ∫ y in ball x₀ r, v y ^ q 0 :=
      setIntegral_nonneg measurableSet_ball fun y hy ↦ Real.rpow_nonneg (hv_nn y hy) _
    exact le_trans (Real.rpow_nonneg hI_nn _) h0
  let m : ℝ := (L + v x) / 2
  have hLm : L < m := by simp only [m]; linarith
  have hmv : m < v x := by simp only [m]; linarith
  have hm0 : 0 < m := by linarith
  have hcont_at : ContinuousAt v x := hv_cont.continuousAt (isOpen_ball.mem_nhds hx)
  have hopen_pre : {y | m < v y} ∈ 𝓝 x :=
    hcont_at.preimage_mem_nhds (isOpen_Ioi.mem_nhds hmv)
  have hnhds : ball x₀ r ∩ {y | m < v y} ∈ 𝓝 x :=
    Filter.inter_mem (isOpen_ball.mem_nhds hx) hopen_pre
  rcases Metric.mem_nhds_iff.1 hnhds with ⟨ε, hε, hsub⟩
  have hball_sub : ball x ε ⊆ ball x₀ r := fun y hy ↦ (hsub hy).1
  have hmv_on : ∀ y ∈ ball x ε, m ≤ v y := fun y hy ↦ (hsub hy).2.le
  have hvol_pos : 0 < volume.real (ball x ε) :=
    ENNReal.toReal_pos (measure_ball_pos volume x hε).ne' measure_ball_lt_top.ne
  have hlower : ∀ n, m * volume.real (ball x ε) ^ (1 / q n) ≤ L := by
    intro n
    have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) ↦ m ^ q n)
        (ball x ε) volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    have hI1 : ∫ _ in ball x ε, m ^ q n ∂volume ≤ ∫ y in ball x ε, v y ^ q n ∂volume :=
      setIntegral_mono_on hconst_int ((hint n).mono_set hball_sub) measurableSet_ball
        fun y hy ↦ Real.rpow_le_rpow hm0.le (hmv_on y hy) (hq_pos n).le
    have hI2 : ∫ y in ball x ε, v y ^ q n ∂volume ≤ ∫ y in ball x₀ r, v y ^ q n ∂volume :=
      setIntegral_mono_set (hint n)
        (ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦ Real.rpow_nonneg (hv_nn y hy) _)
        (Filter.Eventually.of_forall hball_sub)
    have hI : m ^ q n * volume.real (ball x ε) ≤ ∫ y in ball x₀ r, v y ^ q n := by
      have hc : ∫ _ in ball x ε, m ^ q n ∂volume = volume.real (ball x ε) * m ^ q n := by
        simp [smul_eq_mul]
      linarith
    have hpow := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hm0.le _) hvol_pos.le) hI
      (div_nonneg zero_le_one (hq_pos n).le)
    rw [Real.mul_rpow (Real.rpow_nonneg hm0.le _) hvol_pos.le,
      ← Real.rpow_mul hm0.le, mul_one_div_cancel (hq_pos n).ne', Real.rpow_one] at hpow
    exact hpow.trans (hbound n)
  have hinv_tendsto : Tendsto (fun n ↦ 1 / q n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hq_top
  have hvol_tendsto : Tendsto (fun n ↦ volume.real (ball x ε) ^ (1 / q n)) atTop (𝓝 1) := by
    have h := (Real.continuousAt_const_rpow hvol_pos.ne').tendsto.comp hinv_tendsto
    simpa only [Function.comp_def, Real.rpow_zero] using h
  have hm_le : m ≤ L := by
    have hlim : Tendsto (fun n ↦ m * volume.real (ball x ε) ^ (1 / q n)) atTop (𝓝 (m * 1)) :=
      tendsto_const_nhds.mul hvol_tendsto
    simpa using le_of_tendsto hlim (Filter.Eventually.of_forall hlower)
  linarith

/-! ### 4. Giaquinta Multiplicative Radius-Iteration Lemma -/

/-- Multiplicative Giaquinta iteration lemma: if `1 ≤ f r ≤ M_f` on `[r₀, R₁]` (`r₀ < R₁`) and
`f r ≤ M (R - r)^{-α} f(R)^θ I^{1-θ}` for all `r₀ ≤ r < R ≤ R₁` with `0 < θ < 1`, `α, M, I > 0`,
then `f r₀ ≤ (M (R₁ - r₀)^{-α})^{1/(1-θ)} 2^{α/(1-θ)^2} I`. -/
theorem giaquinta_mult_iter_bound {f : ℝ → ℝ} {r₀ R₁ M_f θ α M I : ℝ}
    (hr₀R₁ : r₀ < R₁) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hα : 0 < α) (hM : 0 < M) (hI : 0 < I)
    (hf_bdd : ∀ r, r₀ ≤ r → r ≤ R₁ → 1 ≤ f r ∧ f r ≤ M_f)
    (hstep : ∀ r R, r₀ ≤ r → r < R → R ≤ R₁ →
      f r ≤ M * (R - r) ^ (-α) * f R ^ θ * I ^ (1 - θ)) :
    f r₀ ≤ (M * (R₁ - r₀) ^ (-α)) ^ (1 / (1 - θ)) * (2 : ℝ) ^ (α / (1 - θ) ^ 2) * I := by
  have hdiff : 0 < R₁ - r₀ := sub_pos.2 hr₀R₁
  have h1mθ : 0 < 1 - θ := sub_pos.2 hθ1
  set A : ℝ := M * (R₁ - r₀) ^ (-α)
  have hA : 0 < A := mul_pos hM (Real.rpow_pos_of_pos hdiff _)
  have hMf : 1 ≤ M_f := (hf_bdd r₀ le_rfl hr₀R₁.le).1.trans (hf_bdd r₀ le_rfl hr₀R₁.le).2
  have hMf0 : 0 < M_f := by linarith
  let ρ : ℕ → ℝ := fun k ↦ R₁ - (R₁ - r₀) * (2 : ℝ)⁻¹ ^ k
  have hρ0 : ρ 0 = r₀ := by simp [ρ]
  have hρ_lo : ∀ k, r₀ ≤ ρ k := by
    intro k
    have hpow : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    simp only [ρ]
    nlinarith
  have hρ_hi : ∀ k, ρ k ≤ R₁ := by
    intro k
    have hpow : 0 ≤ (2 : ℝ)⁻¹ ^ k := by positivity
    simp only [ρ]
    nlinarith
  have hρ_diff : ∀ k, ρ (k + 1) - ρ k = (R₁ - r₀) * (2 : ℝ)⁻¹ ^ (k + 1) := by
    intro k
    simp only [ρ, pow_succ]
    ring
  have hρ_lt : ∀ k, ρ k < ρ (k + 1) := by
    intro k
    linarith [hρ_diff k, show 0 < (R₁ - r₀) * (2 : ℝ)⁻¹ ^ (k + 1) by positivity]
  have hind : ∀ n : ℕ,
      f r₀ ≤ A ^ (∑ k ∈ Finset.range n, θ ^ k) *
        (2 : ℝ) ^ (α * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * θ ^ k) *
        I ^ ((1 - θ) * ∑ k ∈ Finset.range n, θ ^ k) *
        f (ρ n) ^ (θ ^ n) := by
    intro n
    induction n with
    | zero => simp [hρ0]
    | succ n ih =>
      have hfn_nn : 0 ≤ f (ρ n) := by linarith [(hf_bdd (ρ n) (hρ_lo n) (hρ_hi n)).1]
      have hfn1_nn : 0 ≤ f (ρ (n + 1)) := by
        linarith [(hf_bdd (ρ (n + 1)) (hρ_lo (n + 1)) (hρ_hi (n + 1))).1]
      have hstep_n := hstep (ρ n) (ρ (n + 1)) (hρ_lo n) (hρ_lt n) (hρ_hi (n + 1))
      have hdiff_pow : (ρ (n + 1) - ρ n) ^ (-α) =
          (R₁ - r₀) ^ (-α) * (2 : ℝ) ^ (α * ((n : ℝ) + 1)) := by
        rw [hρ_diff n, Real.mul_rpow hdiff.le (by positivity), inv_pow,
          Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
          ← Real.rpow_natCast (2 : ℝ) (n + 1), ← Real.rpow_mul (by norm_num)]
        congr 2
        push_cast
        ring
      rw [hdiff_pow] at hstep_n
      have hstep_n' : f (ρ n) ≤
          A * (2 : ℝ) ^ (α * ((n : ℝ) + 1)) * I ^ (1 - θ) * f (ρ (n + 1)) ^ θ := by
        have : M * ((R₁ - r₀) ^ (-α) * (2 : ℝ) ^ (α * ((n : ℝ) + 1))) * f (ρ (n + 1)) ^ θ *
            I ^ (1 - θ) =
            A * (2 : ℝ) ^ (α * ((n : ℝ) + 1)) * I ^ (1 - θ) * f (ρ (n + 1)) ^ θ := by
          simp only [A]; ring
        linarith
      have hpow_n := Real.rpow_le_rpow hfn_nn hstep_n' (pow_nonneg hθ0.le n)
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hfn1_nn _),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hI.le _),
        Real.mul_rpow hA.le (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul hI.le,
        ← Real.rpow_mul hfn1_nn] at hpow_n
      have hpref_nn : 0 ≤ A ^ (∑ k ∈ Finset.range n, θ ^ k) *
          (2 : ℝ) ^ (α * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * θ ^ k) *
          I ^ ((1 - θ) * ∑ k ∈ Finset.range n, θ ^ k) := by positivity
      have hcomb := ih.trans (mul_le_mul_of_nonneg_left hpow_n hpref_nn)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add,
        Real.rpow_add hA, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add hI]
      have hθsucc : θ * θ ^ n = θ ^ (n + 1) := by rw [pow_succ']
      rw [hθsucc] at hcomb
      have h2exp : α * ((n : ℝ) + 1) * θ ^ n = α * (((n : ℝ) + 1) * θ ^ n) := by ring
      rw [h2exp] at hcomb
      linarith
  have hbound_n : ∀ n : ℕ,
      f r₀ ≤ A ^ (∑ k ∈ Finset.range n, θ ^ k) *
        (2 : ℝ) ^ (α / (1 - θ) ^ 2) *
        I ^ ((1 - θ) * ∑ k ∈ Finset.range n, θ ^ k) *
        M_f ^ (θ ^ n) := by
    intro n
    have hgeom : ∑ k ∈ Finset.range n, θ ^ k ≤ 1 / (1 - θ) := by
      rw [geom_sum_eq hθ1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
      exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hθ0.le n)) h1mθ.le
    have hwt : ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * θ ^ k ≤ 1 / (1 - θ) ^ 2 := by
      have hid := one_sub_mul_sum_succ_mul_pow θ n
      have hnn : 0 ≤ (n : ℝ) * θ ^ n := mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hθ0.le n)
      have h1 : (1 - θ) * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * θ ^ k ≤ 1 / (1 - θ) := by
        linarith
      rw [le_div_iff₀ (sq_pos_of_pos h1mθ)]
      have h2 := (le_div_iff₀ h1mθ).1 h1
      nlinarith
    have h2le : (2 : ℝ) ^ (α * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * θ ^ k) ≤
        (2 : ℝ) ^ (α / (1 - θ) ^ 2) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      calc α * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * θ ^ k
          ≤ α * (1 / (1 - θ) ^ 2) := mul_le_mul_of_nonneg_left hwt hα.le
        _ = α / (1 - θ) ^ 2 := by rw [mul_one_div]
    have hf_le : f (ρ n) ^ (θ ^ n) ≤ M_f ^ (θ ^ n) :=
      Real.rpow_le_rpow (by linarith [(hf_bdd (ρ n) (hρ_lo n) (hρ_hi n)).1])
        (hf_bdd (ρ n) (hρ_lo n) (hρ_hi n)).2 (pow_nonneg hθ0.le n)
    have h1 := hind n
    have hI_nn : 0 ≤ I ^ ((1 - θ) * ∑ k ∈ Finset.range n, θ ^ k) := Real.rpow_nonneg hI.le _
    have hA_nn : 0 ≤ A ^ (∑ k ∈ Finset.range n, θ ^ k) := Real.rpow_nonneg hA.le _
    have h2_nn : 0 ≤ (2 : ℝ) ^ (α / (1 - θ) ^ 2) := Real.rpow_nonneg (by norm_num) _
    have hf_nn : 0 ≤ f (ρ n) ^ (θ ^ n) :=
      Real.rpow_nonneg (by linarith [(hf_bdd (ρ n) (hρ_lo n) (hρ_hi n)).1]) _
    calc f r₀
        ≤ A ^ (∑ k ∈ Finset.range n, θ ^ k) *
          (2 : ℝ) ^ (α * ∑ k ∈ Finset.range n, ((k : ℝ) + 1) * θ ^ k) *
          I ^ ((1 - θ) * ∑ k ∈ Finset.range n, θ ^ k) *
          f (ρ n) ^ (θ ^ n) := h1
      _ ≤ A ^ (∑ k ∈ Finset.range n, θ ^ k) *
          (2 : ℝ) ^ (α / (1 - θ) ^ 2) *
          I ^ ((1 - θ) * ∑ k ∈ Finset.range n, θ ^ k) *
          f (ρ n) ^ (θ ^ n) := by
          gcongr
      _ ≤ A ^ (∑ k ∈ Finset.range n, θ ^ k) *
          (2 : ℝ) ^ (α / (1 - θ) ^ 2) *
          I ^ ((1 - θ) * ∑ k ∈ Finset.range n, θ ^ k) *
          M_f ^ (θ ^ n) := by
          gcongr
  have hθ_tendsto : Tendsto (fun n : ℕ ↦ θ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1
  have hsum_tendsto : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, θ ^ k) atTop (𝓝 (1 / (1 -
    θ))) := by
    have h := hasSum_geometric_of_lt_one hθ0.le hθ1
    simpa [one_div] using h.tendsto_sum_nat
  have hA_tendsto : Tendsto (fun n : ℕ ↦ A ^ (∑ k ∈ Finset.range n, θ ^ k)) atTop
      (𝓝 (A ^ (1 / (1 - θ)))) :=
    (Real.continuousAt_const_rpow hA.ne').tendsto.comp hsum_tendsto
  have hI_exp_tendsto :
      Tendsto (fun n : ℕ ↦ (1 - θ) * ∑ k ∈ Finset.range n, θ ^ k) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := 1 - θ)).mul hsum_tendsto
    simpa [mul_inv_cancel₀ h1mθ.ne'] using h
  have hI_tendsto : Tendsto (fun n : ℕ ↦ I ^ ((1 -
    θ) * ∑ k ∈ Finset.range n, θ ^ k)) atTop (𝓝 I) := by
    have h := (Real.continuousAt_const_rpow hI.ne').tendsto.comp hI_exp_tendsto
    simpa only [Function.comp_def, Real.rpow_one] using h
  have hMf_tendsto : Tendsto (fun n : ℕ ↦ M_f ^ (θ ^ n)) atTop (𝓝 1) := by
    have h := (Real.continuousAt_const_rpow hMf0.ne').tendsto.comp hθ_tendsto
    simpa only [Function.comp_def, Real.rpow_zero] using h
  have hrhs_tendsto :
      Tendsto (fun n : ℕ ↦ A ^ (∑ k ∈ Finset.range n, θ ^ k) *
        (2 : ℝ) ^ (α / (1 - θ) ^ 2) *
        I ^ ((1 - θ) * ∑ k ∈ Finset.range n, θ ^ k) *
        M_f ^ (θ ^ n)) atTop
      (𝓝 (A ^ (1 / (1 - θ)) * (2 : ℝ) ^ (α / (1 - θ) ^ 2) * I * 1)) :=
    ((hA_tendsto.mul tendsto_const_nhds).mul hI_tendsto).mul hMf_tendsto
  simpa [A, mul_one] using ge_of_tendsto hrhs_tendsto (Filter.Eventually.of_forall hbound_n)

/-! ### 5. Affine Rescaling for Weak $p$-Laplace Solutions -/

/-- Rescaling a weak $p$-Laplace solution from `B_R(x₀)` to the unit ball `B_1(0)` via
`z ↦ x₀ + R • z`: the rescaled Sobolev function `ũ(z) = u(x₀ + R • z)` solves the weak
$p$-Laplace equation with right-hand side `z ↦ R^p f(x₀ + R • z)`. -/
theorem pLaplace_affine_rescale {N : ℕ} {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {x₀ : EuclideanSpace ℝ (Fin N)} {R M_f : ℝ}
    (hR : 0 < R) (_hMf : 0 ≤ M_f) {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (ball x₀ R)))
    (hf_bdd : ∀ᵐ x ∂volume.restrict (ball x₀ R), |f x| ≤ M_f)
    {u : W1p volume ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)}
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_cont : ContinuousOn v (ball x₀ R))
    (huv : W1p.value u =ᵐ[volume.restrict (ball x₀ R)] v)
    (hpde : ∀ φ : 𝓓(⟨ball x₀ R, isOpen_ball⟩, ℝ),
      ∫ x in ball x₀ R,
        ⟪pLaplaceVec p (W1p.gradient u x), ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ =
      ∫ x in ball x₀ R, f x * φ x) :
    ∃ u' : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin N)) 1, isOpen_ball⟩ (ENNReal.ofReal p),
      ContinuousOn (fun z ↦ v (x₀ + R • z)) (ball 0 1) ∧
      W1p.value u' =ᵐ[volume.restrict (ball 0 1)] (fun z ↦ v (x₀ + R • z)) ∧
      AEStronglyMeasurable (fun z ↦ R ^ p * f (x₀ + R • z)) (volume.restrict (ball 0 1)) ∧
      (∀ᵐ z ∂volume.restrict (ball 0 1), |R ^ p * f (x₀ + R • z)| ≤ R ^ p * M_f) ∧
      (∀ ψ : 𝓓(⟨ball (0 : EuclideanSpace ℝ (Fin N)) 1, isOpen_ball⟩, ℝ),
        ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
          ⟪pLaplaceVec p (W1p.gradient u' z),
            ∇ (ψ : EuclideanSpace ℝ (Fin N) → ℝ) z⟫_ℝ =
        ∫ z in ball (0 : EuclideanSpace ℝ (Fin N)) 1,
          (R ^ p * f (x₀ + R • z)) * ψ z) := by
  let E := EuclideanSpace ℝ (Fin N)
  let U : TopologicalSpace.Opens E := ⟨ball (0 : E) 1, isOpen_ball⟩
  let V : TopologicalSpace.Opens E := ⟨ball x₀ R, isOpen_ball⟩
  let Φ : E → E := fun z ↦ x₀ + R • z
  let Ψ : E → E := fun x ↦ R⁻¹ • (x - x₀)
  have hΦ_has : ∀ z : E, HasFDerivAt Φ (R • ContinuousLinearMap.id ℝ E) z := fun z ↦ by
    simpa [Φ] using ((R • ContinuousLinearMap.id ℝ E).hasFDerivAt (x := z)).const_add x₀
  have hΦ_fderiv : ∀ z : E, fderiv ℝ Φ z = R • ContinuousLinearMap.id ℝ E :=
    fun z ↦ (hΦ_has z).fderiv
  have hΦ_diff : DifferentiableOn ℝ Φ (U : Set E) := fun z _ ↦
    (hΦ_has z).differentiableAt.differentiableWithinAt
  have hΦ_inj : InjOn Φ (U : Set E) := by
    intro z₁ _ z₂ _ h
    have h' : R • z₁ = R • z₂ := add_left_cancel h
    exact smul_right_injective E hR.ne' h'
  have hΦ_maps : MapsTo Φ (U : Set E) (V : Set E) := by
    intro z hz
    simp only [U, V, TopologicalSpace.Opens.coe_mk, mem_ball, dist_zero_right] at hz ⊢
    rw [dist_eq_norm]
    simpa [Φ, norm_smul, Real.norm_of_nonneg hR.le] using mul_lt_mul_of_pos_left hz hR
  have hΦ_norm : ∀ z ∈ (U : Set E), ‖fderiv ℝ Φ z‖ ≤ R := by
    intro z _
    rw [hΦ_fderiv z, norm_smul, Real.norm_of_nonneg hR.le]
    exact mul_le_of_le_one_right hR.le ContinuousLinearMap.norm_id_le
  have hdet_eq : ∀ z : E, (fderiv ℝ Φ z).det = R ^ N := by
    intro z
    rw [hΦ_fderiv z]
    change LinearMap.det (R • LinearMap.id) = R ^ N
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  have hc : 0 < R ^ N := pow_pos hR N
  have hΦ_det : ∀ z ∈ (U : Set E), R ^ N ≤ |(fderiv ℝ Φ z).det| := by
    intro z _
    rw [hdet_eq z, abs_of_pos hc]
  let u' : W1p volume U (ENNReal.ofReal p) :=
    W1p.compL Φ ENNReal.ofReal_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_norm hc hΦ_det u
  have hΦ_cont : Continuous Φ := continuous_const.add (continuous_id.const_smul R)
  have hΨ_cont : Continuous Ψ := (continuous_id.sub continuous_const).const_smul R⁻¹
  have hΦΨ : ∀ x, Φ (Ψ x) = x := fun x ↦ by
    simp [Φ, Ψ, smul_smul, mul_inv_cancel₀ hR.ne']
  have hΨΦ : ∀ z, Ψ (Φ z) = z := fun z ↦ by
    simp [Φ, Ψ, smul_smul, inv_mul_cancel₀ hR.ne']
  have hmap_ac : Measure.map Φ (volume.restrict (ball (0 : E) 1)) ≪ volume.restrict (ball x₀ R) :=
    Measure.absolutelyContinuous_of_le_smul <|
      MeasureTheory.map_restrict_le_smul_restrict_of_differentiableOn volume isOpen_ball
        hΦ_diff hΦ_inj hΦ_maps hc hΦ_det
  have hv_comp_cont : ContinuousOn (fun z ↦ v (x₀ + R • z)) (ball (0 : E) 1) :=
    hv_cont.comp hΦ_cont.continuousOn hΦ_maps
  have hu'_val : W1p.value u' =ᵐ[volume.restrict (ball (0 : E) 1)] (fun z ↦ v (x₀ + R • z)) :=
    (W1p.value_compL_ae Φ ENNReal.ofReal_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_norm hc hΦ_det u).trans
      (ae_of_ae_map hΦ_cont.aemeasurable (hmap_ac huv))
  have hf_comp_meas : AEStronglyMeasurable (fun z ↦ R ^ p * f (x₀ + R • z))
      (volume.restrict (ball (0 : E) 1)) :=
    ((hf_meas.mono_ac hmap_ac).comp_aemeasurable hΦ_cont.aemeasurable).const_mul (R ^ p)
  have hf_comp_bdd : ∀ᵐ z ∂volume.restrict (ball (0 : E) 1),
      |R ^ p * f (x₀ + R • z)| ≤ R ^ p * M_f := by
    filter_upwards [ae_of_ae_map hΦ_cont.aemeasurable (hmap_ac hf_bdd)] with z hz
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hR p)]
    exact mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg hR.le p)
  have hu'_grad : W1p.gradient u' =ᵐ[volume.restrict (ball (0 : E) 1)]
      fun z ↦ R • W1p.gradient u (Φ z) := by
    filter_upwards [W1p.gradient_compL_ae Φ ENNReal.ofReal_ne_top hΦ_diff hΦ_inj hΦ_maps
      hΦ_norm hc hΦ_det u] with z hz
    rw [hz, hΦ_fderiv z, map_smul, ContinuousLinearMap.adjoint_id]
    simp
  refine ⟨u', hv_comp_cont, hu'_val, hf_comp_meas, hf_comp_bdd, fun ψ ↦ ?_⟩
  let φ_fun : E → ℝ := fun x ↦ ψ (Ψ x)
  have hΨ_smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ :=
    (contDiff_id.sub contDiff_const).const_smul R⁻¹
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ_fun := ψ.contDiff.comp hΨ_smooth
  let hΦ_homeo : Homeomorph E E :=
    { toFun := Φ, invFun := Ψ, left_inv := hΨΦ, right_inv := hΦΨ,
      continuous_toFun := hΦ_cont, continuous_invFun := hΨ_cont }
  have hφ_tsupp : tsupport φ_fun = Φ '' tsupport (ψ : E → ℝ) := by
    have hsupp : Function.support φ_fun = hΦ_homeo.symm ⁻¹' Function.support (ψ : E → ℝ) := rfl
    rw [tsupport, hsupp, ← hΦ_homeo.symm.preimage_closure, hΦ_homeo.preimage_symm]
    rfl
  have hφ_cpt : HasCompactSupport φ_fun := by
    rw [HasCompactSupport, hφ_tsupp]
    exact ψ.hasCompactSupport.image hΦ_cont
  have hφ_sub : tsupport φ_fun ⊆ (V : Set E) := by
    rw [hφ_tsupp]
    rintro _ ⟨z, hz, rfl⟩
    exact hΦ_maps (ψ.tsupport_subset hz)
  let φ : 𝓓(V, ℝ) := ⟨φ_fun, hφ_smooth, hφ_cpt, hφ_sub⟩
  have hφ_grad : ∀ z : E, ∇ (φ : E → ℝ) (Φ z) = R⁻¹ • ∇ (ψ : E → ℝ) z := by
    intro z
    have hψ_diff : DifferentiableAt ℝ (ψ : E → ℝ) z :=
      (ψ.contDiff.differentiable (by simp)).differentiableAt
    have hΨ_has : HasFDerivAt Ψ (R⁻¹ • ContinuousLinearMap.id ℝ E) (Φ z) := by
      have hΨ_eq : Ψ = fun x ↦ (R⁻¹ • ContinuousLinearMap.id ℝ E) x - R⁻¹ • x₀ :=
        funext fun x ↦ by simp [Ψ, smul_sub]
      rw [hΨ_eq]
      exact ((R⁻¹ • ContinuousLinearMap.id ℝ E).hasFDerivAt (x := Φ z)).sub_const (R⁻¹ • x₀)
    have hψ_at : HasFDerivAt (ψ : E → ℝ) (fderiv ℝ (ψ : E → ℝ) z) (Ψ (Φ z)) := by
      rw [hΨΦ z]
      exact hψ_diff.hasFDerivAt
    have hφ_has : HasFDerivAt (φ : E → ℝ)
        ((fderiv ℝ (ψ : E → ℝ) z).comp (R⁻¹ • ContinuousLinearMap.id ℝ E)) (Φ z) :=
      hψ_at.comp (Φ z) hΨ_has
    have hgrad_eq : ∇ (φ : E → ℝ) (Φ z) =
        (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (φ : E → ℝ) (Φ z)) := rfl
    rw [hgrad_eq, hφ_has.fderiv]
    have hcomp_eq : (fderiv ℝ (ψ : E → ℝ) z).comp (R⁻¹ • ContinuousLinearMap.id ℝ E) =
        R⁻¹ • fderiv ℝ (ψ : E → ℝ) z := by ext w; simp
    rw [hcomp_eq, map_smul]
    rfl
  have hcov : ∀ g : E → ℝ,
      ∫ z in ball (0 : E) 1, g (Φ z) ∂volume =
        (R ^ N)⁻¹ * ∫ x in ball x₀ R, g x ∂volume := by
    intro g
    have h1 := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure E))
      (fun y ↦ g (x₀ + y)) (ball (0 : E) 1) hR
    simp only [E, finrank_euclideanSpace_fin, smul_eq_mul] at h1
    have hsmul_ball : R • ball (0 : E) 1 = ball (0 : E) R := by
      ext y
      simp only [mem_smul_set, mem_ball, dist_zero_right]
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [norm_smul, Real.norm_of_nonneg hR.le]
        simpa using mul_lt_mul_of_pos_left hz hR
      · intro hy
        refine ⟨R⁻¹ • y, ?_, smul_inv_smul₀ hR.ne' y⟩
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
        exact (inv_mul_lt_iff₀ hR).2 (by simpa using hy)
    rw [hsmul_ball] at h1
    have h2 : ∫ y in ball (0 : E) R, g (x₀ + y) ∂volume = ∫ x in ball x₀ R, g x ∂volume := by
      have htrans := integral_add_left_eq_self (μ := (volume : Measure E))
        (fun x ↦ Set.indicator (ball x₀ R) g x) x₀
      have hind_eq : (fun y ↦ Set.indicator (ball x₀ R) g (x₀ + y)) =
          Set.indicator (ball (0 : E) R) (fun y ↦ g (x₀ + y)) := by
        ext y
        simp only [Set.indicator, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero]
      rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
        ← hind_eq]
      exact htrans
    rw [h2] at h1
    exact h1
  have hlhs_ae :
      ∫ z in ball (0 : E) 1,
        ⟪pLaplaceVec p (W1p.gradient u' z), ∇ (ψ : E → ℝ) z⟫_ℝ =
      R ^ p * ∫ z in ball (0 : E) 1,
        ⟪pLaplaceVec p (W1p.gradient u (Φ z)), ∇ (φ : E → ℝ) (Φ z)⟫_ℝ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hu'_grad] with z hz
    rw [hz, pLaplaceVec_smul_of_nonneg hp hR.le, hφ_grad z,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hpow : R ^ (p - 1) = R ^ p * R⁻¹ := by
      rw [Real.rpow_sub hR, Real.rpow_one, div_eq_mul_inv]
    rw [hpow]
    ring
  have hrhs_eq :
      ∫ z in ball (0 : E) 1, (R ^ p * f (x₀ + R • z)) * ψ z =
        R ^ p * ∫ z in ball (0 : E) 1, f (Φ z) * φ (Φ z) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
    simp [φ, φ_fun, Φ, hΨΦ, mul_assoc]
  rw [hlhs_ae, hrhs_eq,
    hcov (fun x ↦ ⟪pLaplaceVec p (W1p.gradient u x), ∇ (φ : E → ℝ) x⟫_ℝ),
    hcov (fun x ↦ f x * φ x), hpde φ]

/-! ### 6. Convex Harnack Chain Lemma on $B_{1/2}(0)$ -/

/-- Convex Harnack chain on `B_{1/2}(0)`: if `v` satisfies a local Harnack comparability
`v a ≤ C₀ * v b` on every ball `B_{r₀/2}(z)` centered at `z ∈ B_{1/2}(0)` (with `0 < r₀ ≤ 1/4`
and `1 ≤ C₀`), then `v x ≤ C₀ ^ (⌈4 / r₀⌉₊ + 1) * v y` for all `x, y ∈ B_{1/2}(0)`. -/
theorem harnack_chain_ball_half {N : ℕ} {v : EuclideanSpace ℝ (Fin N) → ℝ}
    {r₀ C₀ : ℝ} (hr₀ : 0 < r₀) (hr₀_le : r₀ ≤ 1 / 4) (hC₀ : 1 ≤ C₀)
    (hloc : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2),
      ∀ a ∈ ball z (r₀ / 2), ∀ b ∈ ball z (r₀ / 2), v a ≤ C₀ * v b) :
    ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2),
    ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2),
      v x ≤ C₀ ^ (Nat.ceil (4 / r₀) + 1) * v y := by
  intro x hx y hy
  set K : ℕ := Nat.ceil (4 / r₀) + 1
  have hK_pos : 0 < (K : ℝ) := by positivity
  have hK_gt : 4 / r₀ < (K : ℝ) := by
    have hle : 4 / r₀ ≤ (Nat.ceil (4 / r₀) : ℝ) := Nat.le_ceil (4 / r₀)
    push_cast [K]
    linarith
  let z : ℕ → EuclideanSpace ℝ (Fin N) :=
    fun j ↦ (1 - (j : ℝ) / K) • x + ((j : ℝ) / K) • y
  have hz_mem : ∀ j ≤ K, z j ∈ ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2) := by
    intro j hj
    have hj_le : (j : ℝ) / K ≤ 1 := (div_le_one hK_pos).2 (by exact_mod_cast hj)
    have hj_nn : 0 ≤ (j : ℝ) / K := div_nonneg (Nat.cast_nonneg j) hK_pos.le
    exact (convex_ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2)) hx hy (sub_nonneg.2 hj_le) hj_nn
      (by ring)
  have hstep_dist : ∀ j : ℕ, dist (z (j + 1)) (z j) < r₀ / 2 := by
    intro j
    have hsub : z (j + 1) - z j = ((1 : ℝ) / K) • (y - x) := by
      simp only [z]
      push_cast
      module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hxy : ‖y - x‖ < 1 := by
      rw [← dist_eq_norm]
      have hx' : dist x 0 < 1 / 2 := mem_ball.1 hx
      have hy' : dist y 0 < 1 / 2 := mem_ball.1 hy
      calc dist y x ≤ dist y 0 + dist 0 x := dist_triangle y 0 x
        _ = dist y 0 + dist x 0 := by rw [dist_comm 0 x]
        _ < 1 / 2 + 1 / 2 := add_lt_add hy' hx'
        _ = 1 := by norm_num
    have hK_inv : 1 / (K : ℝ) < r₀ / 2 := by
      rw [div_lt_div_iff₀ hK_pos zero_lt_two]
      have := (div_lt_iff₀ hr₀).1 hK_gt
      linarith
    calc (1 / (K : ℝ)) * ‖y - x‖ ≤ (1 / (K : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hxy.le (by positivity)
      _ = 1 / (K : ℝ) := mul_one _
      _ < r₀ / 2 := hK_inv
  have hchain : ∀ m ≤ K, v x ≤ C₀ ^ m * v (z m) := by
    intro m hm
    induction m with
    | zero => simp [z]
    | succ m ih =>
      have hmK : m ≤ K := Nat.le_of_succ_le hm
      have h1 := ih hmK
      have hstep_m : v (z m) ≤ C₀ * v (z (m + 1)) :=
        hloc (z m) (hz_mem m hmK) (z m) (mem_ball_self (by positivity))
          (z (m + 1)) (hstep_dist m)
      calc v x ≤ C₀ ^ m * v (z m) := h1
        _ ≤ C₀ ^ m * (C₀ * v (z (m + 1))) :=
            mul_le_mul_of_nonneg_left hstep_m (pow_nonneg (by linarith) m)
        _ = C₀ ^ (m + 1) * v (z (m + 1)) := by rw [pow_succ]; ring
  have hfinal := hchain K le_rfl
  have hzK : z K = y := by simp [z]
  simpa [hzK, K] using hfinal

end PaperLib.NonlinearPotentialPDE
