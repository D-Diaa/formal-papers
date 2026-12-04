/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.HardyCompositionBounds
public import PaperLib.Analysis.Complex.DiskSpace.HardyDuality
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Normed.Module.Dual.Spectrum

/-!
# The Classical Cesàro Operator on Disc Hardy Spaces $H^p(\mathbb{D})$ ($1 < p < \infty$)

Constructs the classical **Cesàro operator** `Complex.DiskHardySpace.cesaroOp p hp` on
`Complex.DiskHardySpace p` ($1 < p < \infty$) together with the parabolic Cesàro composition
semigroup `φ_t(w) = e^{-t} w + (1 - e^{-t})` and its Laplace-subordinated averaging operator
`Complex.DiskHardySpace.cesaroSubordinatedOp q hq` on the dual Hardy space $H^q(\mathbb{D})$
($1/p + 1/q = 1$), and establishes their Taylor-coefficient formulas, integral representations,
exact complex-linear Cauchy transpose intertwining, and exact Siskakis spectrum
`Metric.closedBall ((p / 2 : ℝ) : ℂ) (p / 2)` completely in Lean with standard axioms:

1. **Affine Cesàro semigroup & Laplace-subordinated operator on $H^q(\mathbb{D})$**:
   `cesaroFlow`, `cesaroSemigroup`, `norm_cesaroSemigroup_le` (exponential growth bound
   `≤ 2 ^ (1 / q) * exp (t / q)` via `HardyCompositionBounds.norm_compOp_le`),
   `cesaroSubordinatedOp`
   ($\mathcal{H}_{\nu_1} g = \int_0^\infty e^{-t} C_{\varphi_t} g\,\mathrm{d}t$),
   `norm_cesaroSubordinatedOp_le`, `cesaroSubordinatedOp_monomial`
   ($\mathcal{H}_{\nu_1}(w^n) = \frac{1}{n+1}\sum_{k=0}^n w^k$),
   `integrableOn_cesaroRay` ($u \mapsto g((1-u)z + u) \in L^1((0, 1))$), and
   `cesaroSubordinatedOp_apply_eq_rayIntegral`
   ($\mathcal{H}_{\nu_1} g(z) = \int_0^1 g((1-u)z + u)\,\mathrm{d}u$).
2. **Classical Cesàro operator on $H^p(\mathbb{D})$ & integral formulas**:
   `cesaroOp` (transported via `cauchyDualEquiv` and reflexivity `inclusionInDoubleDual` from
   `cesaroSubordinatedOp` on $H^q(\mathbb{D})$), `taylorCoeffCLM_cesaroOp`
   ($a_n(\mathcal{C} f) = \frac{1}{n+1} \sum_{k=0}^n a_k(f)$), `taylorCoeffCLM_cesaroOp_monomial`,
   `cesaroOp_apply_of_mem` ($(\mathcal{C} f)(z) = \int_0^1 \frac{f(tz)}{1 - tz}\,\mathrm{d}t$),
   `cesaroOp_apply_eq_wedgeIntegral`
   ($(\mathcal{C} f)(z) = z^{-1} \int_0^z \frac{f(s)}{1-s}\,\mathrm{d}s$ for
   $z \in \mathbb{D} \setminus \{0\}$), `cesaroOp_monomial_zero_apply`
   ($(\mathcal{C} 1)(z) = -\log(1 - z) / z$), and exact Cauchy transpose intertwining
   `cauchyPairing_cesaroOp` / `precomp_cesaroOp_cauchyDualEquiv`.
3. **Siskakis spectrum of the Cesàro operator ($1 < p < \infty$)**:
   `cesaroGeneralizedResolvent_powerSubOne` and `cesaroSubordinatedOp_powerSubOne` (exact
   point-spectrum eigenfunctions $(1 - w)^{-\mu} \in H^q(\mathbb{D})$ with eigenvalue
   $(1 - \mu)^{-1}$ for $\mathrm{Re}\,\mu < 1/q$),
   `cesaroSubordinatedOp_comp_generalizedResolvent` (first-resolvent identity),
   `spectrum_cesaroSubordinatedOp`, and `spectrum_cesaroOp`
   ($\sigma(\mathcal{C}; H^p(\mathbb{D})) = \overline{B(p/2, p/2)}$).

## Main declarations

* `Complex.DiskHardySpace.cesaroFlow`, `Complex.DiskHardySpace.cesaroSemigroup`,
  `Complex.DiskHardySpace.norm_cesaroSemigroup_le`.
* `Complex.DiskHardySpace.cesaroSubordinatedOp`,
  `Complex.DiskHardySpace.cesaroSubordinatedOp_monomial`,
  `Complex.DiskHardySpace.integrableOn_cesaroRay`,
  `Complex.DiskHardySpace.cesaroSubordinatedOp_apply_eq_rayIntegral`.
* `Complex.DiskHardySpace.cesaroOp`,
  `Complex.DiskHardySpace.taylorCoeffCLM_cesaroOp`,
  `Complex.DiskHardySpace.cesaroOp_apply_of_mem`,
  `Complex.DiskHardySpace.cesaroOp_apply_eq_wedgeIntegral`,
  `Complex.DiskHardySpace.cauchyPairing_cesaroOp`,
  `Complex.DiskHardySpace.precomp_cesaroOp_cauchyDualEquiv`.
* `Complex.DiskHardySpace.cesaroSubordinatedOp_powerSubOne`,
  `Complex.DiskHardySpace.spectrum_cesaroSubordinatedOp`,
  `Complex.DiskHardySpace.spectrum_cesaroOp`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex.DiskHardySpace

/-! ### Section 1: Affine Cesàro Semigroup and Subordinated Operator on $H^q(\mathbb{D})$ -/

section CesaroSemigroupAndSubordinatedOp

/-- The parabolic affine self-map flow `φ_t(w) = e^{-t} w + (1 - e^{-t})` on the open unit disc
with boundary Denjoy–Wolff fixed point `1` (`t ≥ 0`). -/
def cesaroFlow (t : ℝ) (w : ℂ) : ℂ :=
  (Real.exp (-t) : ℂ) * w + ((1 - Real.exp (-t) : ℝ) : ℂ)

/-- Definitional formula for `cesaroFlow`. -/
theorem cesaroFlow_def (t : ℝ) (w : ℂ) :
    cesaroFlow t w = (Real.exp (-t) : ℂ) * w + ((1 - Real.exp (-t) : ℝ) : ℂ) := by
  rfl

@[simp, grind =]
theorem cesaroFlow_zero (w : ℂ) : cesaroFlow 0 w = w := by
  simp [cesaroFlow]

theorem cesaroFlow_one_sub (t : ℝ) (w : ℂ) :
    1 - cesaroFlow t w = (Real.exp (-t) : ℂ) * (1 - w) := by
  simp only [cesaroFlow]; push_cast; ring

theorem cesaroFlow_add (s t : ℝ) (w : ℂ) :
    cesaroFlow s (cesaroFlow t w) = cesaroFlow (s + t) w := by
  simp only [cesaroFlow]
  have hexp : Real.exp (-(s + t)) = Real.exp (-s) * Real.exp (-t) := by
    rw [neg_add, Real.exp_add]
  rw [hexp]; push_cast; ring

theorem differentiable_cesaroFlow (t : ℝ) : Differentiable ℂ (cesaroFlow t) :=
  fun _ ↦ (differentiableAt_id.const_mul _).add (differentiableAt_const _)

theorem differentiableOn_cesaroFlow (t : ℝ) :
    DifferentiableOn ℂ (cesaroFlow t) (ball (0 : ℂ) 1) :=
  (differentiable_cesaroFlow t).differentiableOn

theorem mapsTo_cesaroFlow {t : ℝ} (ht : 0 ≤ t) :
    MapsTo (cesaroFlow t) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦ by
  rw [mem_ball_zero_iff] at hw ⊢
  have he_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have he_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc ‖cesaroFlow t w‖
      ≤ ‖(Real.exp (-t) : ℂ) * w‖ + ‖((1 - Real.exp (-t) : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = Real.exp (-t) * ‖w‖ + (1 - Real.exp (-t)) := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg he_pos.le, Real.norm_of_nonneg (by linarith)]
    _ < Real.exp (-t) * 1 + (1 - Real.exp (-t)) := by nlinarith
    _ = 1 := by ring

/-- The bounded composition-operator semigroup `C_{φ_t}` on `DiskHardySpace q` ($1 \le q < \infty$)
for `t ≥ 0` (set to the identity `1` for `t < 0`). -/
def cesaroSemigroup (q : ℝ) [Fact (1 ≤ q)] (t : ℝ) :
    DiskHardySpace q →L[ℂ] DiskHardySpace q :=
  if ht : 0 ≤ t then compOp q (differentiableOn_cesaroFlow t) (mapsTo_cesaroFlow ht) else 1

theorem cesaroSemigroup_of_nonneg {q : ℝ} [Fact (1 ≤ q)] {t : ℝ} (ht : 0 ≤ t) :
    cesaroSemigroup q t = compOp q (differentiableOn_cesaroFlow t) (mapsTo_cesaroFlow ht) :=
  dite_eq_left ht

@[simp]
theorem cesaroSemigroup_zero (q : ℝ) [Fact (1 ≤ q)] :
    cesaroSemigroup q 0 = 1 := by
  rw [cesaroSemigroup_of_nonneg le_rfl]
  ext g z hz
  simp [compOp_apply_of_mem _ _ _ g hz]

@[simp, grind =]
theorem cesaroSemigroup_apply_of_mem {q : ℝ} [Fact (1 ≤ q)] {t : ℝ} (ht : 0 ≤ t)
    (g : DiskHardySpace q) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    cesaroSemigroup q t g z = g (cesaroFlow t z) := by
  rw [cesaroSemigroup_of_nonneg ht, compOp_apply_of_mem _ _ _ g hz]

theorem cesaroSemigroup_add {q : ℝ} [Fact (1 ≤ q)] {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (cesaroSemigroup q s).comp (cesaroSemigroup q t) = cesaroSemigroup q (s + t) := by
  ext g z hz
  rw [ContinuousLinearMap.comp_apply, cesaroSemigroup_apply_of_mem hs _ hz,
    cesaroSemigroup_apply_of_mem ht g (mapsTo_cesaroFlow hs hz),
    cesaroSemigroup_apply_of_mem (add_nonneg hs ht) g hz,
    cesaroFlow_add, add_comm s t]

/-- Exponential operator-norm bound on `cesaroSemigroup q t` for `t ≥ 0`:
`‖cesaroSemigroup q t‖ ≤ (2 : ℝ) ^ (1 / q) * Real.exp (t / q)`. -/
theorem norm_cesaroSemigroup_le {q : ℝ} [Fact (1 ≤ q)] {t : ℝ} (ht : 0 ≤ t) :
    ‖cesaroSemigroup q t‖ ≤ (2 : ℝ) ^ (1 / q) * Real.exp (t / q) := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one Fact.out
  rw [cesaroSemigroup_of_nonneg ht]
  have h0 : ‖cesaroFlow t 0‖ = 1 - Real.exp (-t) := by
    have he_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [cesaroFlow_def, mul_zero, zero_add, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr he_le)]
  refine (norm_compOp_le q (differentiableOn_cesaroFlow t) (mapsTo_cesaroFlow ht)).trans ?_
  rw [h0]
  have he_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hfrac : (1 + (1 - Real.exp (-t))) / (1 - (1 - Real.exp (-t))) ≤ 2 * Real.exp t := by
    rw [show 1 - (1 - Real.exp (-t)) = Real.exp (-t) by ring, div_le_iff₀ he_pos]
    have hprod : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [he_pos]
  calc ((1 + (1 - Real.exp (-t))) / (1 - (1 - Real.exp (-t)))) ^ (1 / q)
      ≤ (2 * Real.exp t) ^ (1 / q) :=
        Real.rpow_le_rpow (div_nonneg
          (by linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]) (by linarith))
          hfrac (by positivity)
    _ = (2 : ℝ) ^ (1 / q) * Real.exp (t / q) := by
        rw [Real.mul_rpow zero_le_two (Real.exp_pos t).le, ← Real.exp_mul,
          show t * (1 / q) = t / q by ring]

private lemma continuous_sum_range {α M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (f : ℕ → α → M)
    (hf : ∀ k, Continuous (f k)) (m : ℕ) :
    Continuous (fun x ↦ ∑ k ∈ Finset.range m, f k x) := by
  induction m with
  | zero => simpa using continuous_const
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (hf m)

/-- Strong continuity of `t ↦ cesaroSemigroup q t g` on `Ici (0 : ℝ)` for every
`g : DiskHardySpace q` ($1 \le q < \infty$). -/
theorem continuousOn_cesaroSemigroup_apply {q : ℝ} [Fact (1 ≤ q)] (g : DiskHardySpace q) :
    ContinuousOn (fun t : ℝ ↦ cesaroSemigroup q t g) (Ici (0 : ℝ)) := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one Fact.out
  have hcont_mon : ∀ n : ℕ, ContinuousOn (fun t : ℝ ↦ cesaroSemigroup q t (monomial q n))
      (Ici (0 : ℝ)) := fun n ↦ by
    rw [Metric.continuousOn_iff]
    intro t₀ ht₀ ε hε
    let diffFn : ℝ → ℝ := fun t ↦
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) *
        |Real.exp (-t) ^ k * (1 - Real.exp (-t)) ^ (n - k) -
          Real.exp (-t₀) ^ k * (1 - Real.exp (-t₀)) ^ (n - k)|
    have hdiff_cont : Continuous diffFn :=
      continuous_sum_range _ (fun k ↦ continuous_const.mul
        ((((Real.continuous_exp.comp continuous_neg).pow k).mul
          ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).pow (n - k))).sub
          continuous_const).abs) (n + 1)
    have hdiff0 : diffFn t₀ = 0 := by simp [diffFn]
    obtain ⟨δ, hδ, hδ_bd⟩ := Metric.continuousAt_iff.mp hdiff_cont.continuousAt ε hε
    refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
    have hexp_binom : ∀ (s : ℝ), 0 ≤ s → cesaroSemigroup q s (monomial q n) =
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℂ) * (Real.exp (-s) : ℂ) ^ k *
            ((1 - Real.exp (-s) : ℝ) : ℂ) ^ (n - k)) • monomial q k := fun s hs ↦ by
      ext z hz
      have hsum_eval : (∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℂ) * (Real.exp (-s) : ℂ) ^ k *
            ((1 - Real.exp (-s) : ℝ) : ℂ) ^ (n - k)) • monomial q k) z =
          ∑ k ∈ Finset.range (n + 1),
            ((n.choose k : ℂ) * (Real.exp (-s) : ℂ) ^ k *
              ((1 - Real.exp (-s) : ℝ) : ℂ) ^ (n - k)) * z ^ k := by
        have eval_sum := map_sum (evalCLM q z hz)
          (fun k ↦ ((n.choose k : ℂ) * (Real.exp (-s) : ℂ) ^ k *
            ((1 - Real.exp (-s) : ℝ) : ℂ) ^ (n - k)) • monomial q k) (Finset.range (n + 1))
        simpa only [evalCLM_apply, ContinuousLinearMap.map_smul, monomial_apply_of_mem _ hz,
          smul_eq_mul] using eval_sum
      rw [cesaroSemigroup_apply_of_mem hs _ hz, monomial_apply_of_mem n (mapsTo_cesaroFlow hs hz),
        hsum_eval, cesaroFlow_def, add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_pow]; ring
    rw [dist_eq_norm, hexp_binom t ht, hexp_binom t₀ ht₀, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans_lt ?_
    have hterm_le : ∀ k ∈ Finset.range (n + 1),
        ‖((n.choose k : ℂ) * (Real.exp (-t) : ℂ) ^ k *
              ((1 - Real.exp (-t) : ℝ) : ℂ) ^ (n - k)) • monomial q k -
          ((n.choose k : ℂ) * (Real.exp (-t₀) : ℂ) ^ k *
            ((1 - Real.exp (-t₀) : ℝ) : ℂ) ^ (n - k)) • monomial q k‖ ≤
          (n.choose k : ℝ) * |Real.exp (-t) ^ k * (1 - Real.exp (-t)) ^ (n - k) -
            Real.exp (-t₀) ^ k * (1 - Real.exp (-t₀)) ^ (n - k)| := fun k _ ↦ by
      rw [← sub_smul, norm_smul, norm_monomial, mul_one,
        show (n.choose k : ℂ) * (Real.exp (-t) : ℂ) ^ k *
            ((1 - Real.exp (-t) : ℝ) : ℂ) ^ (n - k) -
          (n.choose k : ℂ) * (Real.exp (-t₀) : ℂ) ^ k *
            ((1 - Real.exp (-t₀) : ℝ) : ℂ) ^ (n - k) =
          (((n.choose k : ℝ) * (Real.exp (-t) ^ k * (1 - Real.exp (-t)) ^ (n - k) -
            Real.exp (-t₀) ^ k * (1 - Real.exp (-t₀)) ^ (n - k)) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    refine (Finset.sum_le_sum hterm_le).trans_lt ?_
    have hbd := hδ_bd hdist
    rw [hdiff0, Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))] at hbd
    exact hbd
  have hcont_span : ∀ p_poly ∈ Submodule.span ℂ (Set.range (monomial q)),
      ContinuousOn (fun t : ℝ ↦ cesaroSemigroup q t p_poly) (Ici (0 : ℝ)) :=
    fun p_poly hp_poly ↦ Submodule.span_induction
      (p := fun x _ ↦ ContinuousOn (fun t : ℝ ↦ cesaroSemigroup q t x) (Ici (0 : ℝ)))
      (by rintro _ ⟨n, rfl⟩; exact hcont_mon n)
      (by simpa only [map_zero] using continuousOn_const)
      (fun x y _ _ hx hy ↦ (hx.add hy).congr fun t _ ↦ map_add _ x y)
      (fun c x _ hx ↦ (hx.const_smul c).congr fun t _ ↦ ContinuousLinearMap.map_smul _ c x)
      hp_poly
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  set M : ℝ := (2 : ℝ) ^ (1 / q) * Real.exp ((t₀ + 1) / q)
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hM1_ne : M + 1 ≠ 0 := by positivity
  obtain ⟨p_poly, hp_span, hp_dist⟩ :=
    Metric.mem_closure_iff.mp (dense_span_monomial q g) (ε / (3 * (M + 1))) (by positivity)
  rw [dist_eq_norm] at hp_dist
  obtain ⟨δ₀, hδ₀, hδ₀_poly⟩ :=
    Metric.continuousOn_iff.mp (hcont_span p_poly hp_span) t₀ ht₀ (ε / 3) (by positivity)
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun t ht hdist ↦ ?_⟩
  have ht_le : t ≤ t₀ + 1 := by
    have h1 : |t - t₀| < 1 := (Real.dist_eq t t₀ ▸ hdist).trans_le (min_le_right _ _)
    linarith [(abs_lt.mp h1).2]
  have hnorm_t : ‖cesaroSemigroup q t‖ ≤ M :=
    (norm_cesaroSemigroup_le ht).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ht_le hq0.le)) (by positivity))
  have hnorm_t₀ : ‖cesaroSemigroup q t₀‖ ≤ M :=
    (norm_cesaroSemigroup_le ht₀).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hq0.le)) (by positivity))
  have h1 : ‖cesaroSemigroup q t (g - p_poly)‖ < ε / 3 := by
    calc ‖cesaroSemigroup q t (g - p_poly)‖
        ≤ ‖cesaroSemigroup q t‖ * ‖g - p_poly‖ := (cesaroSemigroup q t).le_opNorm _
      _ ≤ M * ‖g - p_poly‖ := mul_le_mul_of_nonneg_right hnorm_t (norm_nonneg _)
      _ < (M + 1) * (ε / (3 * (M + 1))) := by nlinarith [norm_nonneg (g - p_poly)]
      _ = ε / 3 := by field_simp [hM1_ne]
  have h2 : ‖cesaroSemigroup q t₀ (g - p_poly)‖ < ε / 3 := by
    calc ‖cesaroSemigroup q t₀ (g - p_poly)‖
        ≤ ‖cesaroSemigroup q t₀‖ * ‖g - p_poly‖ := (cesaroSemigroup q t₀).le_opNorm _
      _ ≤ M * ‖g - p_poly‖ := mul_le_mul_of_nonneg_right hnorm_t₀ (norm_nonneg _)
      _ < (M + 1) * (ε / (3 * (M + 1))) := by nlinarith [norm_nonneg (g - p_poly)]
      _ = ε / 3 := by field_simp [hM1_ne]
  have h3 : ‖cesaroSemigroup q t p_poly - cesaroSemigroup q t₀ p_poly‖ < ε / 3 := by
    rw [← dist_eq_norm]
    exact hδ₀_poly t ht (hdist.trans_le (min_le_left _ _))
  rw [dist_eq_norm, show cesaroSemigroup q t g - cesaroSemigroup q t₀ g =
      cesaroSemigroup q t (g - p_poly) +
        (cesaroSemigroup q t p_poly - cesaroSemigroup q t₀ p_poly) -
        cesaroSemigroup q t₀ (g - p_poly) by
    rw [map_sub, map_sub]; abel]
  calc ‖cesaroSemigroup q t (g - p_poly) +
          (cesaroSemigroup q t p_poly - cesaroSemigroup q t₀ p_poly) -
          cesaroSemigroup q t₀ (g - p_poly)‖
      ≤ ‖cesaroSemigroup q t (g - p_poly) +
          (cesaroSemigroup q t p_poly - cesaroSemigroup q t₀ p_poly)‖ +
          ‖cesaroSemigroup q t₀ (g - p_poly)‖ := norm_sub_le _ _
    _ ≤ ‖cesaroSemigroup q t (g - p_poly)‖ +
          ‖cesaroSemigroup q t p_poly - cesaroSemigroup q t₀ p_poly‖ +
          ‖cesaroSemigroup q t₀ (g - p_poly)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Bochner integrability of the Laplace-weighted orbit `t ↦ exp (-α * t) • cesaroSemigroup q t g`
on `Ici (0 : ℝ)` whenever `1 / q < α.re`. -/
theorem integrableOn_exp_smul_cesaroSemigroup {q : ℝ} [Fact (1 ≤ q)] {α : ℂ}
    (hα : 1 / q < α.re) (g : DiskHardySpace q) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-α * t) • cesaroSemigroup q t g) (Ici (0 : ℝ)) := by
  have hexp_cont : Continuous (fun t : ℝ ↦ Complex.exp (-α * (t : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hcont : ContinuousOn (fun t : ℝ ↦ Complex.exp (-α * t) • cesaroSemigroup q t g)
      (Ici (0 : ℝ)) :=
    hexp_cont.continuousOn.smul (continuousOn_cesaroSemigroup_apply g)
  set c : ℝ := α.re - 1 / q
  have hc : 0 < c := sub_pos.mpr hα
  have hmaj : IntegrableOn
      (fun t : ℝ ↦ ((2 : ℝ) ^ (1 / q) * ‖g‖) * Real.exp (-c * t)) (Ici (0 : ℝ)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi (by linarith : -c < 0) 0).const_mul _
  refine hmaj.mono' (hcont.aestronglyMeasurable measurableSet_Ici) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  rw [norm_smul, Complex.norm_exp]
  have hre : (-α * (t : ℂ)).re = -α.re * t := by simp
  rw [hre]
  calc Real.exp (-α.re * t) * ‖cesaroSemigroup q t g‖
      ≤ Real.exp (-α.re * t) * (‖cesaroSemigroup q t‖ * ‖g‖) :=
        mul_le_mul_of_nonneg_left ((cesaroSemigroup q t).le_opNorm g) (Real.exp_pos _).le
    _ ≤ Real.exp (-α.re * t) * (((2 : ℝ) ^ (1 / q) * Real.exp (t / q)) * ‖g‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (norm_cesaroSemigroup_le ht) (norm_nonneg g))
          (Real.exp_pos _).le
    _ = ((2 : ℝ) ^ (1 / q) * ‖g‖) * Real.exp (-c * t) := by
        have hexp : Real.exp (-α.re * t) * Real.exp (t / q) = Real.exp (-c * t) := by
          rw [← Real.exp_add]; congr 1; dsimp [c]; ring
        calc Real.exp (-α.re * t) * ((2 : ℝ) ^ (1 / q) * Real.exp (t / q) * ‖g‖)
            = ((2 : ℝ) ^ (1 / q) * ‖g‖) * (Real.exp (-α.re * t) * Real.exp (t / q)) := by ring
          _ = ((2 : ℝ) ^ (1 / q) * ‖g‖) * Real.exp (-c * t) := by rw [hexp]

/-- The generalized Laplace-subordinated resolvent operator
`R_α g = ∫ t in Ici 0, exp (-α * t) • cesaroSemigroup q t g` on `DiskHardySpace q` for
`1 / q < α.re`. -/
def cesaroGeneralizedResolvent (q : ℝ) [Fact (1 ≤ q)] (α : ℂ) (hα : 1 / q < α.re) :
    DiskHardySpace q →L[ℂ] DiskHardySpace q :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ t in Ici (0 : ℝ), Complex.exp (-α * t) • cesaroSemigroup q t g
      map_add' := fun g₁ g₂ ↦ by
        simp_rw [map_add, smul_add]
        exact integral_add (integrableOn_exp_smul_cesaroSemigroup hα g₁)
          (integrableOn_exp_smul_cesaroSemigroup hα g₂)
      map_smul' := fun c g ↦ by
        simp only [RingHom.id_apply]
        have heq : (fun t : ℝ ↦ Complex.exp (-α * t) • cesaroSemigroup q t (c • g)) =
            fun t : ℝ ↦ c • (Complex.exp (-α * t) • cesaroSemigroup q t g) := by
          ext t; rw [ContinuousLinearMap.map_smul, smul_comm]
        rw [heq, integral_smul] }
    ((2 : ℝ) ^ (1 / q) / (α.re - 1 / q))
    (fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      set c : ℝ := α.re - 1 / q
      have hc : 0 < c := sub_pos.mpr hα
      have hint_maj : IntegrableOn
          (fun t : ℝ ↦ ((2 : ℝ) ^ (1 / q) * ‖g‖) * Real.exp (-c * t)) (Ici (0 : ℝ)) := by
        rw [integrableOn_Ici_iff_integrableOn_Ioi]
        exact (integrableOn_exp_mul_Ioi (by linarith : -c < 0) 0).const_mul _
      calc ‖∫ t in Ici (0 : ℝ), Complex.exp (-α * t) • cesaroSemigroup q t g‖
          ≤ ∫ t in Ici (0 : ℝ), ‖Complex.exp (-α * t) • cesaroSemigroup q t g‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ici (0 : ℝ), ((2 : ℝ) ^ (1 / q) * ‖g‖) * Real.exp (-c * t) := by
            refine setIntegral_mono_on (integrableOn_exp_smul_cesaroSemigroup hα g).norm
              hint_maj measurableSet_Ici fun t ht ↦ ?_
            rw [norm_smul, Complex.norm_exp, show (-α * (t : ℂ)).re = -α.re * t by simp]
            calc Real.exp (-α.re * t) * ‖cesaroSemigroup q t g‖
                ≤ Real.exp (-α.re * t) * (((2 : ℝ) ^ (1 / q) * Real.exp (t / q)) * ‖g‖) :=
                  mul_le_mul_of_nonneg_left
                    (((cesaroSemigroup q t).le_opNorm g).trans
                      (mul_le_mul_of_nonneg_right (norm_cesaroSemigroup_le ht) (norm_nonneg g)))
                    (Real.exp_pos _).le
              _ = ((2 : ℝ) ^ (1 / q) * ‖g‖) * (Real.exp (-α.re * t) * Real.exp (t / q)) := by ring
              _ = ((2 : ℝ) ^ (1 / q) * ‖g‖) * Real.exp (-c * t) := by
                  rw [← Real.exp_add]; congr 2; dsimp [c]; ring
        _ = ((2 : ℝ) ^ (1 / q) / c) * ‖g‖ := by
            rw [integral_Ici_eq_integral_Ioi, integral_const_mul,
              integral_exp_mul_Ioi (by linarith : -c < 0) 0]
            simp only [mul_zero, Real.exp_zero]
            field_simp [hc.ne'])

theorem cesaroGeneralizedResolvent_def (q : ℝ) [Fact (1 ≤ q)] (α : ℂ) (hα : 1 / q < α.re)
    (g : DiskHardySpace q) :
    cesaroGeneralizedResolvent q α hα g =
      ∫ t in Ici (0 : ℝ), Complex.exp (-α * t) • cesaroSemigroup q t g := by
  rfl

/-- Pointwise evaluation of `cesaroGeneralizedResolvent q α hα g` inside `ball 0 1`. -/
theorem cesaroGeneralizedResolvent_apply_of_mem {q : ℝ} [Fact (1 ≤ q)] (α : ℂ)
    (hα : 1 / q < α.re) (g : DiskHardySpace q) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    cesaroGeneralizedResolvent q α hα g z =
      ∫ t in Ici (0 : ℝ), Complex.exp (-α * t) * g (cesaroFlow t z) := by
  have hcomm := (evalCLM q z hz).integral_comp_comm
    (integrableOn_exp_smul_cesaroSemigroup hα g)
  rw [cesaroGeneralizedResolvent_def, ← evalCLM_apply q z hz, ← hcomm]
  refine setIntegral_congr_fun measurableSet_Ici fun t ht ↦ ?_
  rw [ContinuousLinearMap.map_smul, evalCLM_apply, cesaroSemigroup_apply_of_mem ht g hz,
    smul_eq_mul]

/-- **Laplace-subordinated Cesàro operator** $\mathcal{H}_{\nu_1}$ on `DiskHardySpace q`
($1 < q < \infty$), defined as `cesaroGeneralizedResolvent q 1`:
$$
  (\mathcal{H}_{\nu_1} g)(z) =
  \int_0^\infty e^{-t} g\bigl(e^{-t} z + (1 - e^{-t})\bigr)\,\mathrm{d}t.
$$ -/
def cesaroSubordinatedOp (q : ℝ) [Fact (1 ≤ q)] (hq : 1 < q) :
    DiskHardySpace q →L[ℂ] DiskHardySpace q :=
  cesaroGeneralizedResolvent q 1 (by
    rw [Complex.one_re, div_lt_one (lt_of_lt_of_le zero_lt_one hq.le)]
    exact hq)

theorem cesaroSubordinatedOp_def (q : ℝ) [Fact (1 ≤ q)] (hq : 1 < q) (g : DiskHardySpace q) :
    cesaroSubordinatedOp q hq g =
      ∫ t in Ici (0 : ℝ), Complex.exp (-t) • cesaroSemigroup q t g := by
  simp [cesaroSubordinatedOp, cesaroGeneralizedResolvent_def]

@[grind =]
theorem cesaroSubordinatedOp_apply_of_mem {q : ℝ} [Fact (1 ≤ q)] (hq : 1 < q)
    (g : DiskHardySpace q) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    cesaroSubordinatedOp q hq g z =
      ∫ t in Ici (0 : ℝ), Complex.exp (-t) * g (cesaroFlow t z) := by
  simpa [cesaroSubordinatedOp] using cesaroGeneralizedResolvent_apply_of_mem 1
    (by rw [Complex.one_re, div_lt_one (lt_of_lt_of_le zero_lt_one hq.le)]; exact hq) g hz

/-- Operator-norm bound `‖cesaroSubordinatedOp q hq‖ ≤ (2 : ℝ) ^ (1 / q) / (1 - 1 / q)`. -/
theorem norm_cesaroSubordinatedOp_le {q : ℝ} [Fact (1 ≤ q)] (hq : 1 < q) :
    ‖cesaroSubordinatedOp q hq‖ ≤ (2 : ℝ) ^ (1 / q) / (1 - 1 / q) := by
  have h1 : 1 / q < (1 : ℂ).re := by
    rw [Complex.one_re, div_lt_one (lt_of_lt_of_le zero_lt_one hq.le)]; exact hq
  dsimp only [cesaroSubordinatedOp, cesaroGeneralizedResolvent]
  exact (LinearMap.mkContinuous_norm_le _ (by
    rw [Complex.one_re]; exact div_nonneg (by positivity) (sub_pos.mpr h1).le) _).trans_eq
    (by simp)

/-- Ray-segment integrability for `DiskHardySpace q` ($1 < q < \infty$): for every `g ∈ H^q(𝔻)` and
`z ∈ ball 0 1`, the radial-chord function `u ↦ g ((1 - u) * z + u)` is Lebesgue integrable on
`Ioo (0 : ℝ) 1`. -/
theorem integrableOn_cesaroRay {q : ℝ} [Fact (1 ≤ q)] (hq : 1 < q) (g : DiskHardySpace q)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    IntegrableOn (fun u : ℝ ↦ g (((1 - u : ℝ) : ℂ) * z + (u : ℂ))) (Ioo (0 : ℝ) 1) := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq.le
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hmem : ∀ u ∈ Ioo (0 : ℝ) 1, ((1 - u : ℝ) : ℂ) * z + (u : ℂ) ∈ ball (0 : ℂ) 1 :=
    fun u ⟨hu0, hu1⟩ ↦ by
      rw [mem_ball_zero_iff]
      calc ‖((1 - u : ℝ) : ℂ) * z + (u : ℂ)‖
          ≤ ‖((1 - u : ℝ) : ℂ) * z‖ + ‖(u : ℂ)‖ := norm_add_le _ _
        _ = (1 - u) * ‖z‖ + u := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hu0.le]
        _ < (1 - u) * 1 + u := by nlinarith
        _ = 1 := by ring
  have hcont : ContinuousOn (fun u : ℝ ↦ g (((1 - u : ℝ) : ℂ) * z + (u : ℂ))) (Ioo (0 : ℝ) 1) :=
    g.continuousOn.comp
      ((((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
        continuous_const).add Complex.continuous_ofReal).continuousOn) hmem
  set C₀ : ℝ := (2 / (1 - ‖z‖)) ^ (1 / q) * ‖g‖
  have hmaj : IntegrableOn (fun u : ℝ ↦ C₀ * (1 - u) ^ (-(1 / q))) (Ioo (0 : ℝ) 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
    have hint_rpow : IntervalIntegrable (fun v : ℝ ↦ v ^ (-(1 / q))) volume 1 0 :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by
        rw [neg_lt_iff_pos_add', add_comm]
        have hlt : 1 / q < 1 := (div_lt_one hq0).mpr hq
        linarith)).symm
    have hsub := hint_rpow.comp_sub_left 1
    simpa [sub_zero, sub_self] using hsub.const_mul C₀
  refine hmaj.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u ⟨hu0, hu1⟩
  have hw := hmem u ⟨hu0, hu1⟩
  have hbd := norm_apply_le_two_div g hw
  have h1w : (1 - u) * (1 - ‖z‖) ≤ 1 - ‖((1 - u : ℝ) : ℂ) * z + (u : ℂ)‖ := by
    have htri : ‖((1 - u : ℝ) : ℂ) * z + (u : ℂ)‖ ≤ (1 - u) * ‖z‖ + u := by
      calc ‖((1 - u : ℝ) : ℂ) * z + (u : ℂ)‖
          ≤ ‖((1 - u : ℝ) : ℂ) * z‖ + ‖(u : ℂ)‖ := norm_add_le _ _
        _ = (1 - u) * ‖z‖ + u := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hu0.le]
    linarith
  have h1u_pos : 0 < 1 - u := by linarith
  have h1z_pos : 0 < 1 - ‖z‖ := by linarith
  have hpos_prod : 0 < (1 - u) * (1 - ‖z‖) := mul_pos h1u_pos h1z_pos
  have h2z_nn : 0 ≤ 2 / (1 - ‖z‖) := div_nonneg zero_le_two h1z_pos.le
  have h1u_inv_nn : 0 ≤ (1 - u)⁻¹ := inv_nonneg.mpr h1u_pos.le
  calc ‖g (((1 - u : ℝ) : ℂ) * z + (u : ℂ))‖
      ≤ (2 / (1 - ‖((1 - u : ℝ) : ℂ) * z + (u : ℂ)‖)) ^ (1 / q) * ‖g‖ := hbd
    _ ≤ (2 / ((1 - u) * (1 - ‖z‖))) ^ (1 / q) * ‖g‖ :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (div_nonneg zero_le_two (by linarith))
            (div_le_div_of_nonneg_left zero_le_two hpos_prod h1w) (by positivity))
          (norm_nonneg g)
    _ = C₀ * (1 - u) ^ (-(1 / q)) := by
        dsimp [C₀]
        rw [show 2 / ((1 - u) * (1 - ‖z‖)) = (2 / (1 - ‖z‖)) * (1 - u)⁻¹ by field_simp,
          Real.mul_rpow h2z_nn h1u_inv_nn,
          Real.inv_rpow h1u_pos.le, Real.rpow_neg h1u_pos.le]
        ring

/-- **Chordal integral representation of `cesaroSubordinatedOp`**: for every `g ∈ H^q(𝔻)`
($1 < q < \infty$) and `z ∈ ball 0 1`,
$$
  (\mathcal{H}_{\nu_1} g)(z) = \int_0^1 g\bigl((1 - u) z + u\bigr)\,\mathrm{d}u.
$$ -/
theorem cesaroSubordinatedOp_apply_eq_rayIntegral {q : ℝ} [Fact (1 ≤ q)] (hq : 1 < q)
    (g : DiskHardySpace q) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    cesaroSubordinatedOp q hq g z =
      ∫ u in Ioo (0 : ℝ) 1, g (((1 - u : ℝ) : ℂ) * z + (u : ℂ)) := by
  rw [cesaroSubordinatedOp_apply_of_mem hq g hz, integral_Ici_eq_integral_Ioi]
  let φ : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t)
  have hφ_im : φ '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext u; simp only [mem_image, mem_Ioi, mem_Ioo, φ]
    refine ⟨?_, fun ⟨hu0, hu1⟩ ↦ ⟨-Real.log (1 - u), ?_, ?_⟩⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)),
        by linarith [Real.exp_pos (-t)]⟩
    · exact neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
    · rw [neg_neg, Real.exp_log (by linarith)]; ring
  have hderiv_φ : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (Real.exp (-t)) (Ioi (0 : ℝ)) t :=
    fun t _ ↦ by
      have h := (((hasDerivAt_id t).neg.exp).const_sub 1).hasDerivWithinAt (s := Ioi (0 : ℝ))
      simpa [φ] using h
  rw [← hφ_im, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv_φ
    (fun s _ t _ hst ↦ by
      dsimp [φ] at hst
      have hexp : Real.exp (-s) = Real.exp (-t) := by linarith
      linarith [Real.exp_injective hexp])]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  dsimp only [φ]
  have h1 : |Real.exp (-t)| = Real.exp (-t) := abs_of_pos (Real.exp_pos (-t))
  have h2 : Complex.exp (-(t : ℂ)) = (Real.exp (-t) : ℂ) := by
    rw [← Complex.ofReal_neg, Complex.ofReal_exp]
  rw [h1, h2, Complex.real_smul]
  congr 1; simp only [cesaroFlow_def]
  congr 1; push_cast; ring

/-- Exact action of `cesaroSubordinatedOp` on monomials:
`cesaroSubordinatedOp q hq (monomial q n) =
((n + 1 : ℂ)⁻¹) • ∑ k ∈ range (n + 1), monomial q k`. -/
theorem cesaroSubordinatedOp_monomial {q : ℝ} [Fact (1 ≤ q)] (hq : 1 < q) (n : ℕ) :
    cesaroSubordinatedOp q hq (monomial q n) =
      (((n : ℂ) + 1)⁻¹) • ∑ k ∈ Finset.range (n + 1), monomial q k := by
  ext z hz
  have hrhs : ((((n : ℂ) + 1)⁻¹) • ∑ k ∈ Finset.range (n + 1), monomial q k) z =
      ((n : ℂ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), z ^ k := by
    have h := (evalCLM q z hz).map_smul (((n : ℂ) + 1)⁻¹)
      (∑ k ∈ Finset.range (n + 1), monomial q k)
    have hsum := map_sum (evalCLM q z hz) (monomial q) (Finset.range (n + 1))
    simp only [evalCLM_apply, monomial_apply_of_mem _ hz, smul_eq_mul] at h hsum
    rw [h, hsum]
  rw [cesaroSubordinatedOp_apply_eq_rayIntegral hq (monomial q n) hz, hrhs]
  have hcongr : EqOn (fun u : ℝ ↦ monomial q n (((1 - u : ℝ) : ℂ) * z + (u : ℂ)))
      (fun u : ℝ ↦ (((1 - u : ℝ) : ℂ) * z + (u : ℂ)) ^ n) (Ioo (0 : ℝ) 1) :=
    fun u ⟨hu0, hu1⟩ ↦ monomial_apply_of_mem n (by
      rw [mem_ball_zero_iff]
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      calc ‖((1 - u : ℝ) : ℂ) * z + (u : ℂ)‖
          ≤ ‖((1 - u : ℝ) : ℂ) * z‖ + ‖(u : ℂ)‖ := norm_add_le _ _
        _ = (1 - u) * ‖z‖ + u := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hu0.le]
        _ < (1 - u) * 1 + u := by nlinarith
        _ = 1 := by ring)
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
    ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hz1 : z = 1
  · subst hz1
    have hsimp : (fun u : ℝ ↦ (((1 - u : ℝ) : ℂ) * 1 + (u : ℂ)) ^ n) = fun _ ↦ (1 : ℂ) := by
      ext u; push_cast; ring
    rw [hsimp, intervalIntegral.integral_const]
    simp only [sub_zero, Complex.real_smul, Complex.ofReal_one, mul_one, one_pow,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    push_cast; exact (inv_mul_cancel₀ hne).symm
  · have hne : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
    have hne_n : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    let F : ℝ → ℂ := fun u ↦
      ((((1 - u : ℝ) : ℂ) * z + (u : ℂ)) ^ (n + 1)) / (((n : ℂ) + 1) * (1 - z))
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F ((((1 - u : ℝ) : ℂ) * z + (u : ℂ)) ^ n) u := fun u _ ↦ by
      have hlin : HasDerivAt (fun v : ℝ ↦ ((1 - v : ℝ) : ℂ) * z + (v : ℂ)) (1 - z) u := by
        have h1 : HasDerivAt (fun v : ℝ ↦ (v : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
        have h2 : HasDerivAt (fun v : ℝ ↦ ((1 - v : ℝ) : ℂ)) (-1) u := by
          have hsub := ((hasDerivAt_id u).const_sub 1)
          have hcomp := HasDerivAt.scomp (𝕜 := ℝ) (𝕜' := ℝ) u Complex.ofRealCLM.hasDerivAt hsub
          simpa [Function.comp_def] using hcomp
        have h3 := (h2.mul_const z).add h1
        exact h3.congr_deriv (by ring)
      have hpow := (hlin.pow (n + 1)).div_const (((n : ℂ) + 1) * (1 - z))
      refine hpow.congr_deriv ?_
      simp only [Nat.add_sub_cancel]; push_cast; field_simp [hne, hne_n]
    have hcont_pow : Continuous (fun u : ℝ ↦ (((1 - u : ℝ) : ℂ) * z + (u : ℂ)) ^ n) :=
      (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
        continuous_const).add Complex.continuous_ofReal).pow n
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_pow.continuousOn.intervalIntegrable)]
    dsimp [F]
    have hgeom : (1 - z) * ∑ k ∈ Finset.range (n + 1), z ^ k = 1 - z ^ (n + 1) := by
      have h := geom_sum_mul z (n + 1)
      linear_combination -h
    have hdiv : (1 - z ^ (n + 1)) / (1 - z) = ∑ k ∈ Finset.range (n + 1), z ^ k := by
      rw [div_eq_iff hne, mul_comm]; exact hgeom.symm
    push_cast
    rw [show ((1 - (1 : ℂ)) * z + 1) ^ (n + 1) = (1 : ℂ) by ring,
      show ((1 - (0 : ℂ)) * z + 0) ^ (n + 1) = z ^ (n + 1) by ring,
      ← sub_div, mul_comm ((n : ℂ) + 1) (1 - z), ← div_div, hdiv, div_eq_inv_mul]

/-- Pairing `cesaroSubordinatedOp q hq (monomial q n)` against `f : DiskHardySpace p` recovers
the `n`-th Cesàro average of the Taylor coefficients of `f`. -/
theorem cauchyPairing_cesaroSubordinatedOp_monomial_left {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (n : ℕ) (f : DiskHardySpace p) :
    cauchyPairing p q hpq (cesaroSubordinatedOp q hpq.symm.lt (monomial q n)) f =
      ((n : ℂ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), taylorCoeffCLM p k f := by
  rw [cesaroSubordinatedOp_monomial hpq.symm.lt n, ContinuousLinearMap.map_smul, map_sum,
    _root_.smul_apply, sum_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ cauchyPairing_monomial_left hpq k f

end CesaroSemigroupAndSubordinatedOp

/-! ### Section 2: The Classical Cesàro Operator on $H^p(\mathbb{D})$ ($1 < p < \infty$) -/

section ClassicalCesaroOp

private lemma fact_one_le_conjExponent {p : ℝ} (hp : 1 < p) :
    Fact (1 ≤ Real.conjExponent p) :=
  ⟨(Real.HolderConjugate.conjExponent hp).symm.lt.le⟩

/-- Canonical bidual isomorphism
`DiskHardySpace p ≃ₗᵢ[ℂ] StrongDual ℂ (StrongDual ℂ (DiskHardySpace p))` for `1 < p < ∞`. -/
def bidualEquiv (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) :
    DiskHardySpace p ≃ₗᵢ[ℂ] StrongDual ℂ (StrongDual ℂ (DiskHardySpace p)) :=
  LinearIsometryEquiv.ofSurjective
    (NormedSpace.inclusionInDoubleDualLi ℂ (E := DiskHardySpace p))
    (surjective_inclusionInDoubleDual hp)

@[simp]
theorem bidualEquiv_apply (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (f : DiskHardySpace p) (Λ : StrongDual ℂ (DiskHardySpace p)) :
    bidualEquiv p hp f Λ = Λ f := by
  rfl

/-- The classical **Cesàro operator** $\mathcal{C}$ on `DiskHardySpace p` ($1 < p < \infty$),
whose Taylor coefficients are the arithmetic means
$a_n(\mathcal{C} f) = \frac{1}{n + 1} \sum_{k=0}^n a_k(f)$ ($n \ge 0$). -/
def cesaroOp (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) :
    DiskHardySpace p →L[ℂ] DiskHardySpace p :=
  let q := Real.conjExponent p
  let hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  let _ : Fact (1 ≤ q) := fact_one_le_conjExponent hp
  let T_dual : StrongDual ℂ (DiskHardySpace p) →L[ℂ] StrongDual ℂ (DiskHardySpace p) :=
    ((cauchyDualEquiv p q hpq).toContinuousLinearMap).comp
      ((cesaroSubordinatedOp q hpq.symm.lt).comp
        (cauchyDualEquiv p q hpq).symm.toContinuousLinearMap)
  ((bidualEquiv p hp).symm.toLinearIsometry.toContinuousLinearMap).comp
    ((ContinuousLinearMap.precomp ℂ T_dual).comp
      (bidualEquiv p hp).toLinearIsometry.toContinuousLinearMap)

/-- **Exact Cauchy transpose intertwining**: for any Hölder conjugate exponents
`p.HolderConjugate q` ($1 < p, q < \infty$), `cauchyPairing` intertwines `cesaroOp p` and
`cesaroSubordinatedOp q`:
$$
  \langle \mathcal{C} f, g \rangle_{\mathrm{Cauchy}}
  = \langle f, \mathcal{H}_{\nu_1} g \rangle_{\mathrm{Cauchy}}.
$$ -/
theorem cauchyPairing_cesaroOp {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) (g : DiskHardySpace q) (f : DiskHardySpace p) :
    cauchyPairing p q hpq g (cesaroOp p hpq.lt f) =
      cauchyPairing p q hpq (cesaroSubordinatedOp q hpq.symm.lt g) f := by
  have hp : 1 < p := hpq.lt
  have hq_eq : q = Real.conjExponent p := hpq.conjExponent_eq.symm
  subst hq_eq
  have hinst : ‹Fact (1 ≤ Real.conjExponent p)› = fact_one_le_conjExponent hp :=
    Subsingleton.elim _ _
  subst hinst
  have hhpq : hpq = Real.HolderConjugate.conjExponent hp := Subsingleton.elim _ _
  subst hhpq
  let _ : Fact (1 ≤ Real.conjExponent p) := fact_one_le_conjExponent hp
  let hpq₀ : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp
  let T_dual : StrongDual ℂ (DiskHardySpace p) →L[ℂ] StrongDual ℂ (DiskHardySpace p) :=
    ((cauchyDualEquiv p (Real.conjExponent p) hpq₀).toContinuousLinearMap).comp
      ((cesaroSubordinatedOp (Real.conjExponent p) hpq₀.symm.lt).comp
        (cauchyDualEquiv p (Real.conjExponent p) hpq₀).symm.toContinuousLinearMap)
  have hbidual : bidualEquiv p hp (cesaroOp p hp f)
      (cauchyDualEquiv p (Real.conjExponent p) hpq₀ g) =
      (bidualEquiv p hp f) (T_dual (cauchyDualEquiv p (Real.conjExponent p) hpq₀ g)) := by
    have h1 := (bidualEquiv p hp).apply_symm_apply
      ((ContinuousLinearMap.precomp ℂ T_dual) (bidualEquiv p hp f))
    exact congrArg (fun Φ ↦ Φ (cauchyDualEquiv p (Real.conjExponent p) hpq₀ g)) h1
  rw [bidualEquiv_apply, bidualEquiv_apply] at hbidual
  dsimp only [T_dual, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe] at hbidual
  rw [(cauchyDualEquiv p (Real.conjExponent p) hpq₀).symm_apply_apply g] at hbidual
  simpa only [cauchyDualEquiv_apply] using hbidual

/-- Operator-level transpose identity: the Banach transpose `precomp ℂ (cesaroOp p hpq.lt)` is
conjugate via `cauchyDualEquiv p q hpq` to `cesaroSubordinatedOp q hpq.symm.lt`. -/
theorem precomp_cesaroOp_cauchyDualEquiv {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) :
    (ContinuousLinearMap.precomp ℂ (cesaroOp p hpq.lt) :
        StrongDual ℂ (DiskHardySpace p) →L[ℂ] StrongDual ℂ (DiskHardySpace p)).comp
      (cauchyDualEquiv p q hpq).toContinuousLinearMap =
      (cauchyDualEquiv p q hpq).toContinuousLinearMap.comp
        (cesaroSubordinatedOp q hpq.symm.lt) := by
  ext g f
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearEquiv.coe_coe, cauchyDualEquiv_apply]
  exact cauchyPairing_cesaroOp hpq g f

/-- Conjugation of `cesaroSubordinatedOp` into `StrongDual ℂ (DiskHardySpace p)` equals the Banach
transpose of `cesaroOp`. -/
theorem precomp_cesaroOp_eq_conj {p q : ℝ} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) :
    (ContinuousLinearMap.precomp ℂ (cesaroOp p hpq.lt) :
        StrongDual ℂ (DiskHardySpace p) →L[ℂ] StrongDual ℂ (DiskHardySpace p)) =
      (cauchyDualEquiv p q hpq).conjContinuousAlgEquiv (cesaroSubordinatedOp q hpq.symm.lt) := by
  ext Λ f
  have h := congrArg
    (fun L : DiskHardySpace q →L[ℂ] StrongDual ℂ (DiskHardySpace p) ↦
      L ((cauchyDualEquiv p q hpq).symm Λ) f)
    (precomp_cesaroOp_cauchyDualEquiv hpq)
  simpa [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply] using h

/-- **Taylor-coefficient formula for the Cesàro operator**: for every `f ∈ H^p(𝔻)`
($1 < p < \infty$) and `n : ℕ`,
$$
  a_n(\mathcal{C} f) = \frac{1}{n + 1} \sum_{k=0}^n a_k(f).
$$ -/
@[simp, grind =]
theorem taylorCoeffCLM_cesaroOp {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) (n : ℕ)
    (f : DiskHardySpace p) :
    taylorCoeffCLM p n (cesaroOp p hp f) =
      ((n : ℂ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), taylorCoeffCLM p k f := by
  let q := Real.conjExponent p
  let hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  let _ : Fact (1 ≤ q) := fact_one_le_conjExponent hp
  rw [← cauchyPairing_monomial_left hpq n (cesaroOp p hp f),
    cauchyPairing_cesaroOp hpq (monomial q n) f,
    cauchyPairing_cesaroSubordinatedOp_monomial_left hpq n f]

/-- Taylor coefficients of `cesaroOp p hp (monomial p m)`:
$a_n(\mathcal{C}(z^m)) = (n + 1)^{-1}$ for $n \ge m$ and $0$ for $n < m$. -/
theorem taylorCoeffCLM_cesaroOp_monomial {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) (m n : ℕ) :
    taylorCoeffCLM p n (cesaroOp p hp (monomial p m)) =
      if m ≤ n then ((n : ℂ) + 1)⁻¹ else 0 := by
  rw [taylorCoeffCLM_cesaroOp]
  by_cases hmn : m ≤ n
  · rw [ite_eq_left hmn, Finset.sum_eq_single m
      (fun k _ hkm ↦ by simp [taylorCoeffCLM_monomial, hkm])
      (fun hm ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)) hm)]
    simp [taylorCoeffCLM_monomial]
  · rw [ite_eq_right hmn, Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_range] at hk
      simp [taylorCoeffCLM_monomial, show k ≠ m by omega]]
    simp

/-- **Radial-segment integral representation of `cesaroOp`**: for every `f ∈ H^p(𝔻)`
($1 < p < \infty$) and `z ∈ ball 0 1`,
$$
  (\mathcal{C} f)(z) = \int_0^1 \frac{f(t z)}{1 - t z}\,\mathrm{d}t.
$$ -/
theorem cesaroOp_apply_of_mem {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) (f : DiskHardySpace p)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    cesaroOp p hp f z =
      ∫ t in (0 : ℝ)..1, f ((t : ℂ) * z) / (1 - (t : ℂ) * z) := by
  let L₁ : DiskHardySpace p →L[ℂ] ℂ := (evalCLM p z hz).comp (cesaroOp p hp)
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set M_z : ℝ := (2 / (1 - ‖z‖)) ^ (1 / p) / (1 - ‖z‖)
  have hmem_ray : ∀ t ∈ Set.uIcc (0 : ℝ) 1, (t : ℂ) * z ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz1
  have hcont_int : ∀ g : DiskHardySpace p,
      ContinuousOn (fun t : ℝ ↦ g ((t : ℂ) * z) / (1 - (t : ℂ) * z)) (Set.uIcc (0 : ℝ) 1) :=
    fun g ↦ (g.continuousOn.comp
      ((Complex.continuous_ofReal.mul continuous_const).continuousOn) hmem_ray).div
      (continuousOn_const.sub
        ((Complex.continuous_ofReal.mul continuous_const).continuousOn))
      fun t ht ↦ sub_ne_zero.mpr (ne_of_apply_ne norm (by
        rw [norm_one]; exact (mem_ball_zero_iff.mp (hmem_ray t ht)).ne'))
  let L₂ : DiskHardySpace p →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ t in (0 : ℝ)..1, g ((t : ℂ) * z) / (1 - (t : ℂ) * z)
      map_add' := fun g₁ g₂ ↦ by
        have hcongr : EqOn
            (fun t : ℝ ↦ (g₁ + g₂) ((t : ℂ) * z) / (1 - (t : ℂ) * z))
            (fun t : ℝ ↦ g₁ ((t : ℂ) * z) / (1 - (t : ℂ) * z) +
              g₂ ((t : ℂ) * z) / (1 - (t : ℂ) * z)) (Set.uIcc (0 : ℝ) 1) := fun t ht ↦ by
          dsimp only
          have hadd := (evalCLM p ((t : ℂ) * z) (hmem_ray t ht)).map_add g₁ g₂
          simp only [evalCLM_apply] at hadd
          rw [hadd, add_div]
        rw [intervalIntegral.integral_congr hcongr,
          intervalIntegral.integral_add (hcont_int g₁).intervalIntegrable
            (hcont_int g₂).intervalIntegrable]
      map_smul' := fun c g ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hcongr : EqOn
            (fun t : ℝ ↦ (c • g) ((t : ℂ) * z) / (1 - (t : ℂ) * z))
            (fun t : ℝ ↦ c * (g ((t : ℂ) * z) / (1 - (t : ℂ) * z)))
            (Set.uIcc (0 : ℝ) 1) := fun t ht ↦ by
          dsimp only
          have hsm := (evalCLM p ((t : ℂ) * z) (hmem_ray t ht)).map_smul c g
          simp only [evalCLM_apply, smul_eq_mul] at hsm
          rw [hsm, mul_div_assoc]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul] }
    M_z
    (fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp.le
      have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M_z * ‖g‖) fun t ht ↦ ?_
        ).trans_eq (by simp)
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht_cc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have htz := hmem_ray t (by rwa [Set.uIcc_of_le zero_le_one])
      have htz_le : ‖(t : ℂ) * z‖ ≤ ‖z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_cc.1]
        exact mul_le_of_le_one_left (norm_nonneg z) ht_cc.2
      have h1tz : 1 - ‖z‖ ≤ ‖1 - (t : ℂ) * z‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * z)
        rw [norm_one] at htri; linarith
      have h1tz_pos : 0 < 1 - ‖(t : ℂ) * z‖ := by linarith
      have hnum_nn : 0 ≤ (2 / (1 - ‖(t : ℂ) * z‖)) ^ (1 / p) * ‖g‖ :=
        mul_nonneg (Real.rpow_nonneg (div_nonneg zero_le_two h1tz_pos.le) _) (norm_nonneg g)
      rw [norm_div]
      calc ‖g ((t : ℂ) * z)‖ / ‖1 - (t : ℂ) * z‖
          ≤ ((2 / (1 - ‖(t : ℂ) * z‖)) ^ (1 / p) * ‖g‖) / (1 - ‖z‖) :=
            div_le_div₀ hnum_nn (norm_apply_le_two_div g htz) h1z_pos h1tz
        _ ≤ ((2 / (1 - ‖z‖)) ^ (1 / p) * ‖g‖) / (1 - ‖z‖) := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg g))
              h1z_pos.le
            exact Real.rpow_le_rpow (div_nonneg zero_le_two h1tz_pos.le)
              (div_le_div_of_nonneg_left zero_le_two h1z_pos (by linarith)) (by positivity)
        _ = M_z * ‖g‖ := by dsimp [M_z]; ring)
  have hL_eq : L₁ = L₂ := eq_of_eq_on_monomial' fun m ↦ by
    change cesaroOp p hp (monomial p m) z =
      ∫ t in (0 : ℝ)..1, monomial p m ((t : ℂ) * z) / (1 - (t : ℂ) * z)
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
        HasSum (fun k : ℕ ↦ z ^ (m + k) * (t : ℂ) ^ (m + k))
          (monomial p m ((t : ℂ) * z) / (1 - (t : ℂ) * z)) := fun t ht ↦ by
      have htz : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := hmem_ray t (by rwa [Set.uIcc_of_le zero_le_one])
      rw [monomial_apply_of_mem m htz, div_eq_mul_inv]
      refine ((hasSum_geometric_of_norm_lt_one (mem_ball_zero_iff.mp htz)).mul_left
        (((t : ℂ) * z) ^ m)).congr_fun fun k ↦ ?_
      rw [← pow_add, mul_pow, mul_comm]
    have hint_k : ∀ k : ℕ, ∫ t in (0 : ℝ)..1, z ^ (m + k) * (t : ℂ) ^ (m + k) =
        z ^ (m + k) * ((m + k : ℕ) + (1 : ℂ))⁻¹ := fun k ↦ by
      set N := m + k
      have hne_N : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ z ^ N * ((s : ℂ) ^ (N + 1) / ((N : ℂ) + 1)))
            (z ^ N * (t : ℂ) ^ N) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        have h2 := ((h1.pow (N + 1)).div_const ((N : ℂ) + 1)).const_mul (z ^ N)
        refine h2.congr_deriv ?_
        simp only [Nat.add_sub_cancel, mul_one]; push_cast; field_simp [hne_N]
      have hcont_N : Continuous (fun t : ℝ ↦ z ^ N * (t : ℂ) ^ N) :=
        continuous_const.mul (Complex.continuous_ofReal.pow N)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        hcont_N.continuousOn.intervalIntegrable]
      simp [div_eq_mul_inv]
    have hlhs : HasSum (fun k : ℕ ↦ ((m + k : ℕ) + (1 : ℂ))⁻¹ * z ^ (m + k))
        (cesaroOp p hp (monomial p m) z) := by
      have hfull := hasSum_taylorCoeffCLM_mul_pow (cesaroOp p hp (monomial p m)) hz
      rw [← hasSum_nat_add_iff' m] at hfull
      have hinit : ∑ i ∈ Finset.range m,
          taylorCoeffCLM p i (cesaroOp p hp (monomial p m)) * z ^ i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [Finset.mem_range] at hi
          rw [taylorCoeffCLM_cesaroOp_monomial, ite_eq_right (by omega), zero_mul]
      rw [hinit, sub_zero] at hfull
      refine hfull.congr_fun fun k ↦ ?_
      rw [add_comm k m, taylorCoeffCLM_cesaroOp_monomial, ite_eq_left (Nat.le_add_right m k)]
    rw [intervalIntegral.integral_of_le zero_le_one]
    have htsum_eq : EqOn
        (fun t : ℝ ↦ monomial p m ((t : ℂ) * z) / (1 - (t : ℂ) * z))
        (fun t : ℝ ↦ ∑' k : ℕ, z ^ (m + k) * (t : ℂ) ^ (m + k)) (Ioc (0 : ℝ) 1) :=
      fun t ⟨ht0, ht1⟩ ↦ (hpt t ⟨ht0.le, ht1⟩).tsum_eq.symm
    rw [setIntegral_congr_fun measurableSet_Ioc htsum_eq]
    have hsum_enorm : ∑' k : ℕ,
        ∫⁻ t in Ioc (0 : ℝ) 1, ‖z ^ (m + k) * (t : ℂ) ^ (m + k)‖ₑ ≠ ∞ := by
      have hle : ∀ k : ℕ,
          (∫⁻ t in Ioc (0 : ℝ) 1, ‖z ^ (m + k) * (t : ℂ) ^ (m + k)‖ₑ) ≤
            ENNReal.ofReal (‖z‖ ^ (m + k)) := fun k ↦ by
        have hbd : ∀ t ∈ Ioc (0 : ℝ) 1,
            ‖z ^ (m + k) * (t : ℂ) ^ (m + k)‖ₑ ≤ ENNReal.ofReal (‖z‖ ^ (m + k)) :=
          fun t ⟨ht0, ht1⟩ ↦ by
            rw [← ofReal_norm]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
            exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg z) _) (pow_le_one₀ ht0.le ht1)
        calc (∫⁻ t in Ioc (0 : ℝ) 1, ‖z ^ (m + k) * (t : ℂ) ^ (m + k)‖ₑ)
            ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal (‖z‖ ^ (m + k)) :=
              setLIntegral_mono' measurableSet_Ioc hbd
          _ = ENNReal.ofReal (‖z‖ ^ (m + k)) := by simp [Real.volume_Ioc]
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
      have hgeom_m : Summable (fun k : ℕ ↦ ‖z‖ ^ (m + k)) := by
        simpa [add_comm] using
          (summable_nat_add_iff m).mpr (summable_geometric_of_lt_one (norm_nonneg z) hz1)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg (norm_nonneg z) _) hgeom_m]
      exact ENNReal.ofReal_ne_top
    have haesm_fn : ∀ k : ℕ, AEStronglyMeasurable
        (fun t : ℝ ↦ z ^ (m + k) * (t : ℂ) ^ (m + k)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
      fun k ↦ (Continuous.aestronglyMeasurable
        (continuous_const.mul (Complex.continuous_ofReal.pow (m + k))))
    rw [integral_tsum haesm_fn hsum_enorm]
    have hint_eq : ∀ k : ℕ,
        (∫ t in Ioc (0 : ℝ) 1, z ^ (m + k) * (t : ℂ) ^ (m + k)) =
          ((m + k : ℕ) + (1 : ℂ))⁻¹ * z ^ (m + k) := fun k ↦ by
      rw [← intervalIntegral.integral_of_le zero_le_one, hint_k k, mul_comm]
    simp_rw [hint_eq]
    exact hlhs.tsum_eq.symm
  exact congrArg (fun L : DiskHardySpace p →L[ℂ] ℂ ↦ L f) hL_eq

/-- **Path-independent complex primitive formula for `cesaroOp`**: for every `f ∈ H^p(𝔻)`
($1 < p < \infty$) and `z ∈ ball 0 1` with `z ≠ 0`,
$$
  (\mathcal{C} f)(z)
  = \frac{1}{z} \int_0^z \frac{f(s)}{1 - s}\,\mathrm{d}s
  = z⁻¹ * \mathrm{wedgeIntegral}\ 0\ z\ \Bigl(s \mapsto \frac{f(s)}{1 - s}\Bigr).
$$ -/
theorem cesaroOp_apply_eq_wedgeIntegral {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    (f : DiskHardySpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    cesaroOp p hp f z = z⁻¹ * Complex.wedgeIntegral 0 z (fun s ↦ f s / (1 - s)) := by
  let g_int : ℂ → ℂ := fun s ↦ f s / (1 - s)
  have hg_diff : DifferentiableOn ℂ g_int (ball (0 : ℂ) 1) :=
    f.differentiableOn.div ((differentiableOn_const 1).sub differentiableOn_id)
      fun s hs ↦ sub_ne_zero.mpr (ne_of_apply_ne norm (by
        rw [norm_one]; exact (mem_ball_zero_iff.mp hs).ne'))
  let W : ℂ → ℂ := fun w ↦ Complex.wedgeIntegral 0 w g_int
  have hW_deriv : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt W (g_int w) w :=
    fun w hw ↦ hg_diff.isConservativeOn.hasDerivAt_wedgeIntegral hg_diff.continuousOn hw
  have hW0 : W 0 = 0 := by simp [W, Complex.wedgeIntegral]
  have hmem_ray : ∀ t ∈ Set.uIcc (0 : ℝ) 1, (t : ℂ) * z ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)
  have hray_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ W ((s : ℂ) * z)) (z * g_int ((t : ℂ) * z)) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const z
    have hcomp := HasDerivAt.scomp (𝕜 := ℝ) (𝕜' := ℂ) (F := ℂ) t
      (hW_deriv ((t : ℂ) * z) (hmem_ray t ht)) hlin
    exact hcomp.congr_deriv (by simp [smul_eq_mul])
  have hint_cont : ContinuousOn (fun t : ℝ ↦ z * g_int ((t : ℂ) * z)) (Set.uIcc (0 : ℝ) 1) :=
    continuousOn_const.mul (hg_diff.continuousOn.comp
      ((Complex.continuous_ofReal.mul continuous_const).continuousOn) hmem_ray)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hray_deriv
    hint_cont.intervalIntegrable
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, hW0, sub_zero] at hftc
  rw [cesaroOp_apply_of_mem hp f hz]
  have hmul : z * ∫ t in (0 : ℝ)..1, f ((t : ℂ) * z) / (1 - (t : ℂ) * z) =
      Complex.wedgeIntegral 0 z g_int := by
    change z * ∫ t in (0 : ℝ)..1, g_int ((t : ℂ) * z) = W z
    rw [← intervalIntegral.integral_const_mul, hftc]
  rw [← hmul, inv_mul_cancel_left₀ hz0]

/-- Concrete action on the constant function `monomial p 0`:
`cesaroOp p hp (monomial p 0) z = -Complex.log (1 - z) / z` for `z ∈ ball 0 1 \ {0}`. -/
theorem cesaroOp_monomial_zero_apply {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    cesaroOp p hp (monomial p 0) z = -Complex.log (1 - z) / z := by
  let L : ℂ → ℂ := fun w ↦ -Complex.log (1 - w)
  have hmem_ray : ∀ t ∈ Set.uIcc (0 : ℝ) 1, (t : ℂ) * z ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ L ((s : ℂ) * z)) (z * (1 - (t : ℂ) * z)⁻¹) t := fun t ht ↦ by
    have htz := hmem_ray t ht
    have hslit : 1 - (t : ℂ) * z ∈ Complex.slitPlane := Or.inl <| by
      have hre := Complex.re_le_norm ((t : ℂ) * z)
      have hn : ‖(t : ℂ) * z‖ < 1 := mem_ball_zero_iff.mp htz
      simp only [Complex.sub_re, Complex.one_re]; linarith
    have hlog : HasDerivAt L ((1 - (t : ℂ) * z)⁻¹) ((t : ℂ) * z) := by
      have h1 := (hasDerivAt_id ((t : ℂ) * z)).const_sub 1
      have h2 := (Complex.hasDerivAt_log hslit).comp ((t : ℂ) * z) h1
      have h3 : HasDerivAt (fun w : ℂ ↦ -Complex.log (1 - w))
          (-((1 - (t : ℂ) * z)⁻¹ * (-1))) ((t : ℂ) * z) := h2.neg
      exact h3.congr_deriv (by ring)
    have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const z
    have hcomp := HasDerivAt.scomp (𝕜 := ℝ) (𝕜' := ℂ) (F := ℂ) t hlog hlin
    exact hcomp.congr_deriv (by simp [smul_eq_mul])
  have hcont : ContinuousOn (fun t : ℝ ↦ z * (1 - (t : ℂ) * z)⁻¹) (Set.uIcc (0 : ℝ) 1) :=
    continuousOn_const.mul
      ((continuousOn_const.sub ((Complex.continuous_ofReal.mul continuous_const).continuousOn)).inv₀
        fun t ht ↦ sub_ne_zero.mpr (ne_of_apply_ne norm (by
          rw [norm_one]; exact (mem_ball_zero_iff.mp (hmem_ray t ht)).ne')))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  simp only [L, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, sub_zero,
    Complex.log_one, neg_zero] at hftc
  rw [cesaroOp_apply_of_mem hp (monomial p 0) hz]
  have hcongr : ∫ t in (0 : ℝ)..1, monomial p 0 ((t : ℂ) * z) / (1 - (t : ℂ) * z) =
      ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) * z)⁻¹ :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [monomial_apply_of_mem 0 (hmem_ray t ht), pow_zero, one_div]
  rw [hcongr]
  have hmul : z * ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) * z)⁻¹ = -Complex.log (1 - z) := by
    rw [← intervalIntegral.integral_const_mul, hftc]
  rw [← hmul, mul_div_cancel_left₀ _ hz0]

end ClassicalCesaroOp

/-! ### Section 3: Exact Siskakis Spectrum of the Cesàro Operator on $H^p(\mathbb{D})$ -/

section CesaroSpectrum

private lemma one_sub_mem_slitPlane {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    1 - w ∈ Complex.slitPlane := Or.inl <| by
  have hre := Complex.re_le_norm w
  have hn : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  simp only [Complex.sub_re, Complex.one_re]; linarith

/-- Exact semigroup eigenfunction identity on `powerSubOne`: for `μ.re < 1 / q` and `t ≥ 0`,
`cesaroSemigroup q t (powerSubOne q μ hμ) = Complex.exp (μ * t) • powerSubOne q μ hμ`. -/
theorem cesaroSemigroup_powerSubOne {q : ℝ} [Fact (1 ≤ q)] {μ : ℂ} (hμ : μ.re < 1 / q)
    {t : ℝ} (ht : 0 ≤ t) :
    cesaroSemigroup q t (powerSubOne q μ hμ) = Complex.exp (μ * t) • powerSubOne q μ hμ := by
  ext w hw
  have hsmul : (Complex.exp (μ * t) • powerSubOne q μ hμ) w =
      Complex.exp (μ * t) * powerSubOne q μ hμ w := by
    have h := (evalCLM q w hw).map_smul (Complex.exp (μ * t)) (powerSubOne q μ hμ)
    simp only [evalCLM_apply, smul_eq_mul] at h
    exact h
  rw [cesaroSemigroup_apply_of_mem ht _ hw, hsmul,
    powerSubOne_apply_of_mem μ hμ (mapsTo_cesaroFlow ht hw),
    powerSubOne_apply_of_mem μ hμ hw, cesaroFlow_one_sub]
  have h1w : 1 - w ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane hw)
  have he_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hprod_ne : (Real.exp (-t) : ℂ) * (1 - w) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr he_pos.ne') h1w
  rw [Complex.cpow_def_of_ne_zero hprod_ne, Complex.cpow_def_of_ne_zero h1w,
    Complex.log_ofReal_mul he_pos h1w, Real.log_exp, add_mul, Complex.exp_add]
  congr 1; congr 1; push_cast; ring

/-- Exact eigenfunction identity for `cesaroGeneralizedResolvent`: whenever `μ.re < 1 / q < α.re`,
`cesaroGeneralizedResolvent q α hα (powerSubOne q μ hμ) = (α - μ)⁻¹ • powerSubOne q μ hμ`. -/
theorem cesaroGeneralizedResolvent_powerSubOne {q : ℝ} [Fact (1 ≤ q)] {α : ℂ}
    (hα : 1 / q < α.re) {μ : ℂ} (hμ : μ.re < 1 / q) :
    cesaroGeneralizedResolvent q α hα (powerSubOne q μ hμ) =
      (α - μ)⁻¹ • powerSubOne q μ hμ := by
  have hre_pos : 0 < (α - μ).re := by simp only [Complex.sub_re]; linarith
  have hαμ_ne : α - μ ≠ 0 := fun h ↦ by
    rw [h, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
  ext z hz
  have hrhs : ((α - μ)⁻¹ • powerSubOne q μ hμ) z = (α - μ)⁻¹ * powerSubOne q μ hμ z := by
    have h := (evalCLM q z hz).map_smul (α - μ)⁻¹ (powerSubOne q μ hμ)
    simp only [evalCLM_apply, smul_eq_mul] at h; exact h
  rw [cesaroGeneralizedResolvent_apply_of_mem α hα _ hz, hrhs, integral_Ici_eq_integral_Ioi]
  have hcongr : EqOn
      (fun t : ℝ ↦ Complex.exp (-α * (t : ℂ)) * powerSubOne q μ hμ (cesaroFlow t z))
      (fun t : ℝ ↦ Complex.exp (-(α - μ) * (t : ℂ)) * powerSubOne q μ hμ z)
      (Ioi (0 : ℝ)) := fun t ht ↦ by
    dsimp only
    have hpt := congrArg (fun g : DiskHardySpace q ↦ g z)
      (cesaroSemigroup_powerSubOne hμ (le_of_lt ht))
    have hsmul : (Complex.exp (μ * t) • powerSubOne q μ hμ) z =
        Complex.exp (μ * t) * powerSubOne q μ hμ z := by
      have h := (evalCLM q z hz).map_smul (Complex.exp (μ * t)) (powerSubOne q μ hμ)
      simp only [evalCLM_apply, smul_eq_mul] at h; exact h
    rw [cesaroSemigroup_apply_of_mem (le_of_lt ht) _ hz, hsmul] at hpt
    rw [hpt, ← mul_assoc, ← Complex.exp_add]
    congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_const]
  congr 1
  let F : ℝ → ℂ := fun t ↦ -(α - μ)⁻¹ * Complex.exp (-(α - μ) * t)
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt F (Complex.exp (-(α - μ) * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(α - μ) * (s : ℂ)) (-(α - μ)) t := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul (-(α - μ))
    have h2 := (h1.cexp).const_mul (-(α - μ)⁻¹)
    refine h2.congr_deriv ?_
    field_simp [hαμ_ne]
  have hint : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(α - μ) * t)) (Ioi (0 : ℝ)) := by
    have hmaj : IntegrableOn (fun t : ℝ ↦ Real.exp (-(α - μ).re * t)) (Ioi (0 : ℝ)) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hre_pos) 0
    refine hmaj.mono'
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Complex.norm_exp]; simp
  have htend : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun t : ℝ ↦ ‖F t‖) =
        fun t : ℝ ↦ ‖(α - μ)⁻¹‖ * Real.exp (-(α - μ).re * t) := by
      ext t; dsimp [F]; rw [norm_mul, norm_neg, Complex.norm_exp]; simp
    rw [hnorm]
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hre_pos))).const_mul ‖(α - μ)⁻¹‖
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa [F] using hftc

/-- **Point-spectrum eigenfunction identity for `cesaroSubordinatedOp`**: for every `1 < q < ∞`
and `μ : ℂ` with `μ.re < 1 / q`, `powerSubOne q μ hμ` is a nonzero eigenfunction of
`cesaroSubordinatedOp q hq` with eigenvalue `(1 - μ)⁻¹`:
$$
  \mathcal{H}_{\nu_1}\bigl((1 - w)^{-\mu}\bigr) = \frac{1}{1 - \mu} (1 - w)^{-\mu}.
$$ -/
theorem cesaroSubordinatedOp_powerSubOne {q : ℝ} [Fact (1 ≤ q)] (hq : 1 < q)
    {μ : ℂ} (hμ : μ.re < 1 / q) :
    cesaroSubordinatedOp q hq (powerSubOne q μ hμ) =
      (1 - μ)⁻¹ • powerSubOne q μ hμ :=
  cesaroGeneralizedResolvent_powerSubOne
    (by rw [Complex.one_re, div_lt_one (lt_of_lt_of_le zero_lt_one hq.le)]; exact hq) hμ

/-- Nonzero witness: `powerSubOne q μ hμ ≠ 0` since `powerSubOne q μ hμ 0 = 1`. -/
theorem powerSubOne_ne_zero {q : ℝ} [Fact (1 ≤ q)] {μ : ℂ} (hμ : μ.re < 1 / q) :
    powerSubOne q μ hμ ≠ 0 := by
  intro h
  have h0 : powerSubOne q μ hμ 0 = 0 := by rw [h]; rfl
  rw [powerSubOne_apply_of_mem μ hμ (mem_ball_self zero_lt_one), sub_zero, Complex.one_cpow] at h0
  exact one_ne_zero h0

private lemma monomial_eq_sum_powerSubOne (q : ℝ) [Fact (1 ≤ q)] (n : ℕ) :
    monomial q n = ∑ j ∈ Finset.range (n + 1),
      ((-1 : ℂ) ^ j * (n.choose j : ℂ)) •
        powerSubOne q (-(j : ℂ))
          (by simp only [Complex.neg_re, Complex.natCast_re]
              exact lt_of_le_of_lt (neg_nonpos.mpr (Nat.cast_nonneg j))
                (div_pos zero_lt_one (lt_of_lt_of_le zero_lt_one Fact.out))) := by
  ext w hw
  have hrhs := map_sum (evalCLM q w hw)
    (fun j ↦ ((-1 : ℂ) ^ j * (n.choose j : ℂ)) •
      powerSubOne q (-(j : ℂ))
        (by simp only [Complex.neg_re, Complex.natCast_re]
            exact lt_of_le_of_lt (neg_nonpos.mpr (Nat.cast_nonneg j))
              (div_pos zero_lt_one (lt_of_lt_of_le zero_lt_one Fact.out))))
    (Finset.range (n + 1))
  simp only [evalCLM_apply, ContinuousLinearMap.map_smul, powerSubOne_apply_of_mem _ _ hw,
    neg_neg, Complex.cpow_natCast, smul_eq_mul] at hrhs
  rw [monomial_apply_of_mem n hw, hrhs, show w = -(1 - w) + 1 by ring, add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_pow, mul_one, neg_eq_neg_one_mul (1 - w), mul_pow]; ring

/-- **First-resolvent identity for `cesaroGeneralizedResolvent`**: for every `1 < q < ∞` and
`α : ℂ` with `1 / q < α.re`,
$$
  (\alpha - 1)\, \mathcal{H}_{\nu_1} R_\alpha = \mathcal{H}_{\nu_1} - R_\alpha
  = (\alpha - 1)\, R_\alpha \mathcal{H}_{\nu_1}.
$$ -/
theorem cesaroSubordinatedOp_comp_generalizedResolvent {q : ℝ} [Fact (1 ≤ q)] (hq : 1 < q)
    {α : ℂ} (hα : 1 / q < α.re) :
    (α - 1) • ((cesaroSubordinatedOp q hq).comp (cesaroGeneralizedResolvent q α hα)) =
      cesaroSubordinatedOp q hq - cesaroGeneralizedResolvent q α hα ∧
    (α - 1) • ((cesaroGeneralizedResolvent q α hα).comp (cesaroSubordinatedOp q hq)) =
      cesaroSubordinatedOp q hq - cesaroGeneralizedResolvent q α hα := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq.le
  have h_on_pow : ∀ j : ℕ,
      let hμ : (-(j : ℂ)).re < 1 / q := by
        simp only [Complex.neg_re, Complex.natCast_re]
        exact lt_of_le_of_lt (neg_nonpos.mpr (Nat.cast_nonneg j)) (div_pos zero_lt_one hq0)
      ((α - 1) • ((cesaroSubordinatedOp q hq).comp (cesaroGeneralizedResolvent q α hα)))
          (powerSubOne q (-(j : ℂ)) hμ) =
        (cesaroSubordinatedOp q hq - cesaroGeneralizedResolvent q α hα)
          (powerSubOne q (-(j : ℂ)) hμ) ∧
      ((α - 1) • ((cesaroGeneralizedResolvent q α hα).comp (cesaroSubordinatedOp q hq)))
          (powerSubOne q (-(j : ℂ)) hμ) =
        (cesaroSubordinatedOp q hq - cesaroGeneralizedResolvent q α hα)
          (powerSubOne q (-(j : ℂ)) hμ) := fun j ↦ by
    intro hμ
    have h1j : 1 - -(j : ℂ) ≠ 0 := by
      intro h; have hre := congrArg Complex.re h; simp at hre; linarith
    have hαj : α - -(j : ℂ) ≠ 0 := by
      intro h; have hre := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re, Complex.zero_re] at hre
      have : 0 < α.re + (j : ℝ) := by
        linarith [div_pos zero_lt_one hq0, Nat.cast_nonneg (α := ℝ) j]
      linarith
    have hscalar : (α - 1) * ((1 - -(j : ℂ))⁻¹ * (α - -(j : ℂ))⁻¹) =
        (1 - -(j : ℂ))⁻¹ - (α - -(j : ℂ))⁻¹ ∧
      (α - 1) * ((α - -(j : ℂ))⁻¹ * (1 - -(j : ℂ))⁻¹) =
        (1 - -(j : ℂ))⁻¹ - (α - -(j : ℂ))⁻¹ := by
      constructor <;> { field_simp [h1j, hαj]; ring }
    simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply,
      _root_.sub_apply, cesaroGeneralizedResolvent_powerSubOne hα hμ,
      cesaroSubordinatedOp_powerSubOne hq hμ, ContinuousLinearMap.map_smul, smul_smul,
      ← sub_smul, hscalar.1, hscalar.2, and_self]
  constructor <;> {
    refine eq_of_eq_on_monomial' fun n ↦ ?_
    rw [monomial_eq_sum_powerSubOne q n, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul]
    congr 1
    first | exact (h_on_pow j).1 | exact (h_on_pow j).2
  }

/-- Geometric equivalence characterizing the Siskakis spectral disc
`Metric.closedBall ((p / 2 : ℝ) : ℂ) (p / 2)`: for `0 < p`,
`λ ∈ ball (p / 2) (p / 2) ↔ λ ≠ 0 ∧ 1 / p < (λ⁻¹).re`, and
`λ ∉ closedBall (p / 2) (p / 2) ↔ λ ≠ 0 ∧ (λ⁻¹).re < 1 / p`. -/
private lemma norm_sub_half_lt_iff_one_div_lt_inv_re {p : ℝ} (hp0 : 0 < p) {lam : ℂ} :
    (lam ∈ ball ((p / 2 : ℝ) : ℂ) (p / 2) ↔ lam ≠ 0 ∧ 1 / p < (lam⁻¹).re) ∧
    (lam ∉ closedBall ((p / 2 : ℝ) : ℂ) (p / 2) ↔ lam ≠ 0 ∧ (lam⁻¹).re < 1 / p) := by
  have hsq_ident : ‖lam - ((p / 2 : ℝ) : ℂ)‖ ^ 2 - (p / 2) ^ 2 =
      Complex.normSq lam - p * lam.re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    ring
  constructor
  · rw [mem_ball, dist_eq_norm]
    constructor
    · intro hlt
      have hsq : ‖lam - ((p / 2 : ℝ) : ℂ)‖ ^ 2 < (p / 2) ^ 2 := by
        nlinarith [norm_nonneg (lam - ((p / 2 : ℝ) : ℂ)), hp0]
      have hns_lt : Complex.normSq lam < p * lam.re := by linarith [hsq_ident]
      have hlam0 : lam ≠ 0 := by
        intro h0; subst h0; simp at hns_lt
      have hns_pos : 0 < Complex.normSq lam := Complex.normSq_pos.mpr hlam0
      refine ⟨hlam0, ?_⟩
      rw [Complex.inv_re, div_lt_div_iff₀ hp0 hns_pos]
      linarith
    · rintro ⟨hlam0, hinv⟩
      have hns_pos : 0 < Complex.normSq lam := Complex.normSq_pos.mpr hlam0
      rw [Complex.inv_re, div_lt_div_iff₀ hp0 hns_pos] at hinv
      have hsq : ‖lam - ((p / 2 : ℝ) : ℂ)‖ ^ 2 < (p / 2) ^ 2 := by linarith [hsq_ident]
      nlinarith [norm_nonneg (lam - ((p / 2 : ℝ) : ℂ)), hp0]
  · rw [mem_closedBall, dist_eq_norm, not_le]
    constructor
    · intro hgt
      have hsq : (p / 2) ^ 2 < ‖lam - ((p / 2 : ℝ) : ℂ)‖ ^ 2 := by
        nlinarith [norm_nonneg (lam - ((p / 2 : ℝ) : ℂ)), hp0]
      have hns_gt : p * lam.re < Complex.normSq lam := by linarith [hsq_ident]
      have hlam0 : lam ≠ 0 := by
        intro h0; subst h0
        simp [abs_of_pos hp0] at hgt
      have hns_pos : 0 < Complex.normSq lam := Complex.normSq_pos.mpr hlam0
      refine ⟨hlam0, ?_⟩
      rw [Complex.inv_re, div_lt_div_iff₀ hns_pos hp0]
      linarith
    · rintro ⟨hlam0, hinv⟩
      have hns_pos : 0 < Complex.normSq lam := Complex.normSq_pos.mpr hlam0
      rw [Complex.inv_re, div_lt_div_iff₀ hns_pos hp0] at hinv
      have hsq : (p / 2) ^ 2 < ‖lam - ((p / 2 : ℝ) : ℂ)‖ ^ 2 := by linarith [hsq_ident]
      nlinarith [norm_nonneg (lam - ((p / 2 : ℝ) : ℂ)), hp0]

/-- **Exact spectrum of `cesaroSubordinatedOp` on $H^q(\mathbb{D})$**: for Hölder conjugate
exponents `p.HolderConjugate q` ($1 < p, q < \infty$),
$$
  \sigma\bigl(\mathcal{H}_{\nu_1}; H^q(\mathbb{D})\bigr)
  = \overline{B(p / 2, p / 2)}.
$$ -/
theorem spectrum_cesaroSubordinatedOp {p q : ℝ} [Fact (1 ≤ q)]
    (hpq : p.HolderConjugate q) :
    spectrum ℂ (cesaroSubordinatedOp q hpq.symm.lt) =
      closedBall ((p / 2 : ℝ) : ℂ) (p / 2) := by
  have hp0 : 0 < p := hpq.pos
  have h1p_add_1q : 1 / p + 1 / q = 1 := hpq.one_div_add_one_div.trans (by norm_num)
  have hball_sub : ball ((p / 2 : ℝ) : ℂ) (p / 2) ⊆
      spectrum ℂ (cesaroSubordinatedOp q hpq.symm.lt) := fun lam hlam ↦ by
    obtain ⟨hlam0, hinv⟩ := (norm_sub_half_lt_iff_one_div_lt_inv_re hp0).1.mp hlam
    set μ : ℂ := 1 - lam⁻¹
    have hμ_re : μ.re < 1 / q := by
      simp only [μ, Complex.sub_re, Complex.one_re]; linarith
    have heig := cesaroSubordinatedOp_powerSubOne hpq.symm.lt hμ_re
    have hlam_eq : (1 - μ)⁻¹ = lam := by simp [μ]
    rw [hlam_eq] at heig
    rw [spectrum.mem_iff]
    rintro ⟨u, hu⟩
    have hkill : (algebraMap ℂ (DiskHardySpace q →L[ℂ] DiskHardySpace q) lam -
        cesaroSubordinatedOp q hpq.symm.lt) (powerSubOne q μ hμ_re) = 0 := by
      rw [_root_.sub_apply, Algebra.algebraMap_eq_smul_one,
        _root_.smul_apply, one_apply_eq_self, heig, sub_self]
    have hzero : powerSubOne q μ hμ_re = 0 := by
      have h1 := congrArg (fun L : DiskHardySpace q →L[ℂ] DiskHardySpace q ↦
        (↑u⁻¹ : DiskHardySpace q →L[ℂ] DiskHardySpace q) (L (powerSubOne q μ hμ_re))) hu
      rw [hkill, map_zero, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
        Units.inv_mul, one_apply_eq_self] at h1
      exact h1
    exact powerSubOne_ne_zero hμ_re hzero
  have hclosed_sub : closedBall ((p / 2 : ℝ) : ℂ) (p / 2) ⊆
      spectrum ℂ (cesaroSubordinatedOp q hpq.symm.lt) := by
    rw [← closure_ball ((p / 2 : ℝ) : ℂ) (by positivity : p / 2 ≠ 0)]
    exact (spectrum.isClosed _).closure_subset_iff.mpr hball_sub
  refine Subset.antisymm (fun lam hlam ↦ ?_) hclosed_sub
  by_contra hnot_mem
  obtain ⟨hlam0, hinv⟩ := (norm_sub_half_lt_iff_one_div_lt_inv_re hp0).2.mp hnot_mem
  set α : ℂ := 1 - lam⁻¹
  have hα_re : 1 / q < α.re := by
    simp only [α, Complex.sub_re, Complex.one_re]; linarith
  let H := cesaroSubordinatedOp q hpq.symm.lt
  let R := cesaroGeneralizedResolvent q α hα_re
  obtain ⟨hHR, hRH⟩ := cesaroSubordinatedOp_comp_generalizedResolvent hpq.symm.lt hα_re
  have hα_sub : α - 1 = -lam⁻¹ := by dsimp [α]; ring
  rw [hα_sub] at hHR hRH
  let invOp : DiskHardySpace q →L[ℂ] DiskHardySpace q :=
    lam⁻¹ • 1 + (lam⁻¹ ^ 2) • R
  have hHR_eq : H.comp R = lam • (R - H) := by
    have h1 := congrArg (fun L : DiskHardySpace q →L[ℂ] DiskHardySpace q ↦ (-lam) • L) hHR
    rw [smul_smul, show (-lam) * (-lam⁻¹) = 1 by field_simp [hlam0], one_smul,
      neg_smul, ← smul_neg, neg_sub] at h1
    exact h1
  have hRH_eq : R.comp H = lam • (R - H) := by
    have h1 := congrArg (fun L : DiskHardySpace q →L[ℂ] DiskHardySpace q ↦ (-lam) • L) hRH
    rw [smul_smul, show (-lam) * (-lam⁻¹) = 1 by field_simp [hlam0], one_smul,
      neg_smul, ← smul_neg, neg_sub] at h1
    exact h1
  have hmul_right :
      (algebraMap ℂ (DiskHardySpace q →L[ℂ] DiskHardySpace q) lam - H) * invOp = 1 := by
    refine ContinuousLinearMap.ext fun g ↦ ?_
    rw [Algebra.algebraMap_eq_smul_one]
    have hHRg := congrArg (fun L : DiskHardySpace q →L[ℂ] DiskHardySpace q ↦ L g) hHR_eq
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      _root_.sub_apply, _root_.add_apply, _root_.smul_apply, one_apply_eq_self,
      map_add, ContinuousLinearMap.map_smul, invOp] at hHRg ⊢
    rw [hHRg]
    simp only [smul_sub, smul_smul,
      show lam * lam⁻¹ = 1 by field_simp [hlam0],
      show lam * lam⁻¹ ^ 2 = lam⁻¹ by field_simp [hlam0],
      show lam⁻¹ ^ 2 * lam = lam⁻¹ by field_simp [hlam0], one_smul]
    abel
  have hmul_left :
      invOp * (algebraMap ℂ (DiskHardySpace q →L[ℂ] DiskHardySpace q) lam - H) = 1 := by
    refine ContinuousLinearMap.ext fun g ↦ ?_
    rw [Algebra.algebraMap_eq_smul_one]
    have hRHg := congrArg (fun L : DiskHardySpace q →L[ℂ] DiskHardySpace q ↦ L g) hRH_eq
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      _root_.sub_apply, _root_.add_apply, _root_.smul_apply, one_apply_eq_self,
      map_sub, ContinuousLinearMap.map_smul, invOp] at hRHg ⊢
    rw [hRHg]
    simp only [smul_sub, smul_smul,
      show lam⁻¹ * lam = 1 by field_simp [hlam0],
      show lam⁻¹ ^ 2 * lam = lam⁻¹ by field_simp [hlam0], one_smul]
    abel
  have hunit : IsUnit (algebraMap ℂ (DiskHardySpace q →L[ℂ] DiskHardySpace q) lam - H) :=
    ⟨⟨algebraMap ℂ _ lam - H, invOp, hmul_right, hmul_left⟩, rfl⟩
  exact hlam hunit

/-- **Siskakis's Theorem on the Spectrum of the Cesàro Operator**: for every `1 < p < ∞`,
the spectrum of `cesaroOp p hp` on `DiskHardySpace p` is the closed disc of center `p / 2` and
radius `p / 2`:
$$
  \sigma\bigl(\mathcal{C}; H^p(\mathbb{D})\bigr)
  = \overline{B(p / 2, p / 2)}
  = \left\{\lambda \in \mathbb{C} : \left|\lambda - \frac{p}{2}\right| \le \frac{p}{2}\right\}.
$$ -/
theorem spectrum_cesaroOp (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) :
    spectrum ℂ (cesaroOp p hp) = closedBall ((p / 2 : ℝ) : ℂ) (p / 2) := by
  let q := Real.conjExponent p
  let hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  let _ : Fact (1 ≤ q) := fact_one_le_conjExponent hp
  have halg := AlgEquiv.spectrum_eq
    ((cauchyDualEquiv p q hpq).conjContinuousAlgEquiv.toAlgEquiv)
    (cesaroSubordinatedOp q hpq.symm.lt)
  change spectrum ℂ ((cauchyDualEquiv p q hpq).conjContinuousAlgEquiv
      (cesaroSubordinatedOp q hpq.symm.lt)) =
    spectrum ℂ (cesaroSubordinatedOp q hpq.symm.lt) at halg
  rw [← ContinuousLinearMap.spectrum_precomp (cesaroOp p hp),
    precomp_cesaroOp_eq_conj hpq, halg, spectrum_cesaroSubordinatedOp hpq]

/-- **Sharp spectral radius and lower operator-norm bound for `cesaroOp`**: for every `1 < p < ∞`,
`p` belongs to `spectrum ℂ (cesaroOp p hp)` and consequently `p ≤ ‖cesaroOp p hp‖`. -/
theorem le_norm_cesaroOp (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p) :
    p ≤ ‖cesaroOp p hp‖ := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp.le
  have hmem : (p : ℂ) ∈ spectrum ℂ (cesaroOp p hp) := by
    rw [spectrum_cesaroOp p hp, mem_closedBall, dist_eq_norm,
      show (p : ℂ) - ((p / 2 : ℝ) : ℂ) = ((p / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hbd := spectrum.subset_closedBall_norm (cesaroOp p hp) hmem
  rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hp0.le] at hbd
  exact hbd

end CesaroSpectrum

end Complex.DiskHardySpace

end
