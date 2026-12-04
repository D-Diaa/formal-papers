module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# One-Sided Beta Convolutions and Moving-Average Power Kernels: Basic Theory

This module develops the one-dimensional and spatial-variable foundations for moving-average power
kernels of fractional Brownian motion and Hermite processes on $\mathbb{R}^q$:

1. **Truncated positive-part real power `Real.rpowPosPart`**:
   $(x)_+^\alpha := \mathbf{1}_{x>0}\,x^\alpha$,
   with definitional unfolding, `@[simp]` evaluation lemmas, positivity and scaling identities,
   and measurability.
2. **One-sided Beta convolution on $\mathbb{R}$**: integrability and exact evaluation of
   $\int_{\mathbb{R}} (u - x)_+^a (v - x)_+^b\,\mathrm{d}x$ for $u < v$ and in the symmetric case
   $u \ne v$ with $-1 < a < -1/2$, together with the sharp diagonal non-integrability witness at
   $u = v$.
3. **Diagonal nullity and multivariate moving-average kernels**: Lebesgue nullity of the
   non-injective diagonal in $\mathrm{Fin}\, q \to \mathbb{R}$, definition and symmetries of
   `Real.movingAvgPowerKernel`, sharp local/interval integrability on the injective locus and
   non-integrability witnesses at colliding coordinates, and joint measurability.

## Main declarations

* `Real.rpowPosPart`, `Real.rpowPosPart_def`, `Real.rpowPosPart_of_pos`,
  `Real.rpowPosPart_of_nonpos`, `Real.rpowPosPart_zero`, `Real.rpowPosPart_nonneg`,
  `Real.rpowPosPart_pos_iff`, `Real.rpowPosPart_mul_of_pos_left`,
  `Real.rpowPosPart_mul_rpowPosPart`, `Real.rpowPosPart_le_abs_rpow`, `Real.measurable_rpowPosPart`.
* `Real.integrable_rpowPosPart_sub_mul_sub_of_lt`, `Real.integral_rpowPosPart_sub_mul_sub_of_lt`,
  `Real.integrable_rpowPosPart_sub_mul_sub`, `Real.integral_rpowPosPart_sub_mul_sub`,
  `Real.not_integrable_rpowPosPart_sub_mul_sub_self`.
* `MeasureTheory.volume_not_injective_eq_zero`.
* `Real.movingAvgPowerKernel`, `Real.movingAvgPowerKernel_def`, `Real.movingAvgPowerKernel_zero`,
  `Real.movingAvgPowerKernel_zero_order`, `Real.movingAvgPowerKernel_nonneg_of_nonneg`,
  `Real.movingAvgPowerKernel_perm`, `Real.movingAvgPowerKernel_scale`,
  `Real.movingAvgPowerKernel_neg`, `Real.movingAvgPowerKernel_add`,
  `Real.movingAvgPowerKernel_shift`.
* `Real.locallyIntegrable_prod_rpowPosPart_sub`, `Real.intervalIntegrable_prod_rpowPosPart_sub`,
  `Real.not_intervalIntegrable_prod_rpowPosPart_sub_of_max_le`,
  `Real.not_intervalIntegrable_prod_rpowPosPart_sub_of_not_injective`,
  `Real.not_intervalIntegrable_prod_rpowPosPart_sub_zero`.
* `Real.stronglyMeasurable_movingAvgPowerKernel`, `Real.measurable_movingAvgPowerKernel`,
  `Real.stronglyMeasurable_movingAvgPowerKernel_uncurry`,
  `Real.measurable_movingAvgPowerKernel_uncurry`.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Interval

namespace Real

/-! ### Truncated positive-part real power -/

/-- Positive-part real power `x₊^α`, defined as `x ^ α` for `0 < x` and `0` for `x ≤ 0`. -/
@[expose] public def rpowPosPart (x α : ℝ) : ℝ :=
  if 0 < x then x ^ α else 0

/-- Definitional unfolding of `Real.rpowPosPart`. -/
public lemma rpowPosPart_def (x α : ℝ) :
    rpowPosPart x α = if 0 < x then x ^ α else 0 := rfl

/-- Evaluation of `Real.rpowPosPart` on a positive argument. -/
@[simp]
public theorem rpowPosPart_of_pos {x : ℝ} (hx : 0 < x) (α : ℝ) :
    rpowPosPart x α = x ^ α := by
  rw [rpowPosPart_def]; simp [hx]

/-- Evaluation of `Real.rpowPosPart` on a nonpositive argument. -/
@[simp]
public theorem rpowPosPart_of_nonpos {x : ℝ} (hx : x ≤ 0) (α : ℝ) :
    rpowPosPart x α = 0 := by
  rw [rpowPosPart_def]; simp [hx]

/-- Evaluation of `Real.rpowPosPart` at zero. -/
public theorem rpowPosPart_zero (α : ℝ) : rpowPosPart 0 α = 0 := by
  rw [rpowPosPart_def]; simp

/-- `Real.rpowPosPart x α` is always nonnegative. -/
public theorem rpowPosPart_nonneg (x α : ℝ) : 0 ≤ rpowPosPart x α := by
  by_cases hx : 0 < x
  · rw [rpowPosPart_of_pos hx]
    exact rpow_nonneg hx.le α
  · rw [rpowPosPart_of_nonpos (le_of_not_gt hx)]

/-- `Real.rpowPosPart x α` is strictly positive if and only if `0 < x`. -/
@[simp]
public theorem rpowPosPart_pos_iff {x α : ℝ} : 0 < rpowPosPart x α ↔ 0 < x := by
  by_cases hx : 0 < x
  · simp [rpow_pos_of_pos hx, hx]
  · simp [le_of_not_gt hx, hx]

/-- Positive homogeneity of `Real.rpowPosPart` under left multiplication by `c > 0`. -/
public theorem rpowPosPart_mul_of_pos_left {c : ℝ} (hc : 0 < c) (x α : ℝ) :
    rpowPosPart (c * x) α = c ^ α * rpowPosPart x α := by
  by_cases hx : 0 < x
  · rw [rpowPosPart_of_pos (mul_pos hc hx), rpowPosPart_of_pos hx, mul_rpow hc.le hx.le]
  · have hx' : x ≤ 0 := le_of_not_gt hx
    rw [rpowPosPart_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc.le hx'),
      rpowPosPart_of_nonpos hx', mul_zero]

/-- Product of `Real.rpowPosPart` factors with the same base adds the exponents. -/
public theorem rpowPosPart_mul_rpowPosPart (x a b : ℝ) :
    rpowPosPart x a * rpowPosPart x b = rpowPosPart x (a + b) := by
  by_cases hx : 0 < x
  · rw [rpowPosPart_of_pos hx, rpowPosPart_of_pos hx, rpowPosPart_of_pos hx, rpow_add hx]
  · have hx' : x ≤ 0 := le_of_not_gt hx
    rw [rpowPosPart_of_nonpos hx', zero_mul, rpowPosPart_of_nonpos hx']

/-- Upper bound `Real.rpowPosPart x α ≤ |x| ^ α`. -/
public theorem rpowPosPart_le_abs_rpow (x α : ℝ) : rpowPosPart x α ≤ |x| ^ α := by
  by_cases hx : 0 < x
  · rw [rpowPosPart_of_pos hx, abs_of_pos hx]
  · rw [rpowPosPart_of_nonpos (le_of_not_gt hx)]
    exact rpow_nonneg (abs_nonneg x) α

/-- Measurability of `x ↦ Real.rpowPosPart x α` for any fixed exponent `α : ℝ`. -/
@[fun_prop]
public theorem measurable_rpowPosPart (α : ℝ) : Measurable (fun x : ℝ ↦ rpowPosPart x α) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (measurable_id.pow_const α) measurable_const

/-! ### One-sided Beta convolution on `ℝ` -/

private lemma rpowPosPart_sub_mul_sub_comp (a b u v : ℝ) (huv : u < v) (y : ℝ) :
    rpowPosPart (u - (u - (v - u) * y)) a * rpowPosPart (v - (u - (v - u) * y)) b =
      (Ioi (0 : ℝ)).indicator
        (fun z ↦ (v - u) ^ (a + b) *
          (z ^ ((a + 1) - 1) * (1 + z) ^ (-((a + 1) + (-1 - a - b)))))
        y := by
  set d := v - u
  have hd : 0 < d := sub_pos.mpr huv
  by_cases hy : 0 < y
  · have hy_mem : y ∈ Ioi (0 : ℝ) := hy
    rw [indicator_of_mem hy_mem]
    have h1 : u - (u - d * y) = d * y := by ring
    have h2 : v - (u - d * y) = d * (1 + y) := by dsimp [d]; ring
    have h1pos : 0 < d * y := mul_pos hd hy
    have h2pos : 0 < d * (1 + y) := mul_pos hd (by linarith)
    rw [h1, h2, rpowPosPart_of_pos h1pos, rpowPosPart_of_pos h2pos,
      mul_rpow hd.le hy.le, mul_rpow hd.le (by linarith : 0 ≤ 1 + y), rpow_add hd]
    have ha_exp : (a + 1) - 1 = a := by ring
    have hb_exp : -((a + 1) + (-1 - a - b)) = b := by ring
    rw [ha_exp, hb_exp]
    ring
  · have hy' : y ≤ 0 := le_of_not_gt hy
    rw [indicator_of_notMem hy]
    have h1 : u - (u - d * y) = d * y := by ring
    rw [h1, rpowPosPart_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hd.le hy'), zero_mul]

/-- The one-sided Beta convolution integrand `x ↦ (u - x)_+^a * (v - x)_+^b` is integrable on `ℝ`
whenever `u < v`, `-1 < a`, and `a + b < -1`. -/
public theorem integrable_rpowPosPart_sub_mul_sub_of_lt {a b u v : ℝ} (ha : -1 < a)
    (hab : a + b < -1) (huv : u < v) :
    Integrable (fun x : ℝ ↦ rpowPosPart (u - x) a * rpowPosPart (v - x) b) := by
  set d := v - u
  have hd : 0 < d := sub_pos.mpr huv
  have hbeta : IntegrableOn
      (fun z : ℝ ↦ z ^ ((a + 1) - 1) * (1 + z) ^ (-((a + 1) + (-1 - a - b)))) (Ioi 0) :=
    TauCeti.integrableOn_rpow_mul_one_add_rpow (by linarith) (by linarith)
  have hind : Integrable
      ((Ioi (0 : ℝ)).indicator
        (fun z ↦ d ^ (a + b) *
          (z ^ ((a + 1) - 1) * (1 + z) ^ (-((a + 1) + (-1 - a - b)))))) :=
    (integrable_indicator_iff measurableSet_Ioi).2 (hbeta.const_mul (d ^ (a + b)))
  have hcomp : Integrable (fun y : ℝ ↦
      rpowPosPart (u - (u - d * y)) a * rpowPosPart (v - (u - d * y)) b) := by
    refine hind.congr (Eventually.of_forall fun y ↦ ?_)
    exact (rpowPosPart_sub_mul_sub_comp a b u v huv y).symm
  have hmul : Integrable (fun z : ℝ ↦
      rpowPosPart (u - (u - z)) a * rpowPosPart (v - (u - z)) b) :=
    (integrable_comp_mul_left_iff
      (fun z : ℝ ↦ rpowPosPart (u - (u - z)) a * rpowPosPart (v - (u - z)) b) hd.ne').1 hcomp
  exact ((volume.measurePreserving_sub_left u).integrable_comp_emb
    (MeasurableEquiv.subLeft u).measurableEmbedding).1 hmul

/-- **One-sided Beta convolution on `ℝ` for `u < v`**:
`∫ x, (u - x)_+^a * (v - x)_+^b = (v - u) ^ (a + b + 1) * Β(a + 1, -1 - a - b)`. -/
public theorem integral_rpowPosPart_sub_mul_sub_of_lt {a b u v : ℝ} (ha : -1 < a)
    (hab : a + b < -1) (huv : u < v) :
    ∫ x : ℝ, rpowPosPart (u - x) a * rpowPosPart (v - x) b =
      (v - u) ^ (a + b + 1) * ProbabilityTheory.beta (a + 1) (-1 - a - b) := by
  set d := v - u
  have hd : 0 < d := sub_pos.mpr huv
  have hsub : ∫ x : ℝ, rpowPosPart (u - x) a * rpowPosPart (v - x) b =
      ∫ z : ℝ, rpowPosPart (u - (u - z)) a * rpowPosPart (v - (u - z)) b :=
    (integral_sub_left_eq_self
      (fun x : ℝ ↦ rpowPosPart (u - x) a * rpowPosPart (v - x) b) volume u).symm
  have hscale : ∫ y : ℝ, rpowPosPart (u - (u - d * y)) a * rpowPosPart (v - (u - d * y)) b =
      |d⁻¹| • ∫ z : ℝ, rpowPosPart (u - (u - z)) a * rpowPosPart (v - (u - z)) b :=
    Measure.integral_comp_mul_left
      (fun z : ℝ ↦ rpowPosPart (u - (u - z)) a * rpowPosPart (v - (u - z)) b) d
  rw [smul_eq_mul, abs_inv, abs_of_pos hd] at hscale
  have hmul_eq : ∫ z : ℝ, rpowPosPart (u - (u - z)) a * rpowPosPart (v - (u - z)) b =
      d * ∫ y : ℝ, rpowPosPart (u - (u - d * y)) a * rpowPosPart (v - (u - d * y)) b := by
    rw [hscale, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
  rw [hsub, hmul_eq]
  have hcongr : ∫ y : ℝ, rpowPosPart (u - (u - d * y)) a * rpowPosPart (v - (u - d * y)) b =
      ∫ y in Ioi (0 : ℝ),
        d ^ (a + b) * (y ^ ((a + 1) - 1) * (1 + y) ^ (-((a + 1) + (-1 - a - b)))) := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    exact rpowPosPart_sub_mul_sub_comp a b u v huv y
  rw [hcongr, integral_const_mul,
    TauCeti.integral_rpow_mul_one_add_rpow (by linarith) (by linarith), ← mul_assoc]
  congr 1
  calc d * d ^ (a + b) = d ^ (1 : ℝ) * d ^ (a + b) := by rw [rpow_one]
    _ = d ^ (1 + (a + b)) := (rpow_add hd _ _).symm
    _ = d ^ (a + b + 1) := by ring_nf

/-- Symmetric one-sided Beta convolution integrand `x ↦ (u - x)_+^a * (v - x)_+^a` is integrable
on `ℝ` whenever `-1 < a`, `a < -1 / 2`, and `u ≠ v`. -/
public theorem integrable_rpowPosPart_sub_mul_sub {a u v : ℝ} (ha : -1 < a) (ha2 : a < -1 / 2)
    (huv : u ≠ v) :
    Integrable (fun x : ℝ ↦ rpowPosPart (u - x) a * rpowPosPart (v - x) a) := by
  have haa : a + a < -1 := by linarith
  rcases huv.lt_or_gt with hlt | hgt
  · exact integrable_rpowPosPart_sub_mul_sub_of_lt ha haa hlt
  · simpa only [mul_comm] using
      integrable_rpowPosPart_sub_mul_sub_of_lt (a := a) (b := a) ha haa hgt

/-- **Symmetric one-sided Beta convolution on `ℝ`**: for `-1 < a < -1 / 2` and `u ≠ v`,
`∫ x, (u - x)_+^a * (v - x)_+^a = Β(-1 - 2a, a + 1) * |u - v| ^ (2a + 1)`. -/
public theorem integral_rpowPosPart_sub_mul_sub {a u v : ℝ} (ha : -1 < a) (ha2 : a < -1 / 2)
    (huv : u ≠ v) :
    ∫ x : ℝ, rpowPosPart (u - x) a * rpowPosPart (v - x) a =
      ProbabilityTheory.beta (-1 - 2 * a) (a + 1) * |u - v| ^ (2 * a + 1) := by
  have haa : a + a < -1 := by linarith
  have hbeta : ProbabilityTheory.beta (a + 1) (-1 - a - a) =
      ProbabilityTheory.beta (-1 - 2 * a) (a + 1) := by
    rw [ProbabilityTheory.beta_comm]
    ring_nf
  rcases huv.lt_or_gt with hlt | hgt
  · have h := integral_rpowPosPart_sub_mul_sub_of_lt ha haa hlt
    rw [h, hbeta, show a + a + 1 = 2 * a + 1 by ring, abs_of_neg (sub_neg.mpr hlt), neg_sub,
      mul_comm]
  · have h := integral_rpowPosPart_sub_mul_sub_of_lt (a := a) (b := a) ha haa hgt
    simp_rw [mul_comm (rpowPosPart (u - _) a)]
    rw [h, hbeta, show a + a + 1 = 2 * a + 1 by ring, abs_of_pos (sub_pos.mpr hgt), mul_comm]

/-- Sharpness at the diagonal `u = v`: when `a + b < -1`, the coinciding product
`x ↦ (u - x)_+^a * (u - x)_+^b` is not integrable on `ℝ` (it diverges at `u`). -/
public theorem not_integrable_rpowPosPart_sub_mul_sub_self {a b : ℝ} (hab : a + b < -1) (u : ℝ) :
    ¬ Integrable (fun x : ℝ ↦ rpowPosPart (u - x) a * rpowPosPart (u - x) b) := by
  intro hint
  have hsub : Integrable (fun y : ℝ ↦ rpowPosPart y a * rpowPosPart y b) :=
    ((volume.measurePreserving_sub_left u).integrable_comp_emb
      (MeasurableEquiv.subLeft u).measurableEmbedding).1 hint
  have hIoo : IntegrableOn (fun y : ℝ ↦ y ^ (a + b)) (Ioo 0 1) := by
    refine hsub.integrableOn.congr_fun (fun y hy ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [rpowPosPart_of_pos hy.1, rpowPosPart_of_pos hy.1, ← rpow_add hy.1]
  have hlt := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).1 hIoo
  linarith

end Real

/-! ### Diagonal nullity in `Fin q → ℝ` -/

namespace MeasureTheory

/-- The set of non-injective tuples in `Fin q → ℝ` has Lebesgue measure zero. -/
public theorem volume_not_injective_eq_zero (q : ℕ) :
    (volume : Measure (Fin q → ℝ)) {ξ : Fin q → ℝ | ¬ Function.Injective ξ} = 0 := by
  let H : Fin q → Fin q → Submodule ℝ (Fin q → ℝ) := fun i j ↦
    { carrier := {ξ : Fin q → ℝ | ξ i = ξ j}
      add_mem' := fun {ξ η} hξ hη ↦ by
        simp only [Set.mem_ofPred_eq, Pi.add_apply] at hξ hη ⊢
        rw [hξ, hη]
      zero_mem' := rfl
      smul_mem' := fun c {ξ} hξ ↦ by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hξ ⊢
        rw [hξ] }
  have hH_null : ∀ i j : Fin q, i ≠ j → (volume : Measure (Fin q → ℝ)) (H i j) = 0 := by
    intro i j hij
    refine Measure.addHaar_submodule volume (H i j) fun htop ↦ ?_
    have hmem : Pi.single i (1 : ℝ) ∈ H i j := htop ▸ Submodule.mem_top
    simp only [H, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq, Pi.single_apply, ite_true, hij.symm, ite_false] at hmem
    exact one_ne_zero hmem
  have hsub : {ξ : Fin q → ℝ | ¬ Function.Injective ξ} ⊆
      ⋃ p : {p : Fin q × Fin q // p.1 ≠ p.2}, (H p.1.1 p.1.2 : Set (Fin q → ℝ)) := by
    intro ξ hξ
    simp only [Function.Injective, not_forall] at hξ
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hξ
    exact mem_iUnion.2 ⟨⟨(i, j), hij_ne⟩, hij_eq⟩
  exact measure_mono_null hsub <| measure_iUnion_null fun p ↦ hH_null p.1.1 p.1.2 p.2

end MeasureTheory

/-! ### Multivariate moving-average power kernel -/

namespace Real

/-- Multivariate moving-average power kernel
`K_{q,a}(t, ξ) := ∫ s in 0..t, ∏ j : Fin q, (s - ξ j)_+^a`. -/
@[expose] public def movingAvgPowerKernel (q : ℕ) (a t : ℝ) (ξ : Fin q → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, ∏ j : Fin q, rpowPosPart (s - ξ j) a

/-- Definitional unfolding of `Real.movingAvgPowerKernel`. -/
public lemma movingAvgPowerKernel_def (q : ℕ) (a t : ℝ) (ξ : Fin q → ℝ) :
    movingAvgPowerKernel q a t ξ =
      ∫ s in (0 : ℝ)..t, ∏ j : Fin q, rpowPosPart (s - ξ j) a := rfl

/-- At `t = 0`, `Real.movingAvgPowerKernel` vanishes identically. -/
@[simp]
public theorem movingAvgPowerKernel_zero (q : ℕ) (a : ℝ) (ξ : Fin q → ℝ) :
    movingAvgPowerKernel q a 0 ξ = 0 := by
  simp [movingAvgPowerKernel_def]

/-- At order `q = 0`, `Real.movingAvgPowerKernel 0 a t ξ = t`. -/
@[simp]
public theorem movingAvgPowerKernel_zero_order (a t : ℝ) (ξ : Fin 0 → ℝ) :
    movingAvgPowerKernel 0 a t ξ = t := by
  simp [movingAvgPowerKernel_def]

/-- Nonnegativity of `Real.movingAvgPowerKernel` for `0 ≤ t`. -/
public theorem movingAvgPowerKernel_nonneg_of_nonneg (q : ℕ) (a : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (ξ : Fin q → ℝ) : 0 ≤ movingAvgPowerKernel q a t ξ := by
  rw [movingAvgPowerKernel_def]
  exact intervalIntegral.integral_nonneg ht fun s _ ↦
    Finset.prod_nonneg fun j _ ↦ rpowPosPart_nonneg _ _

/-- Permutation invariance of `Real.movingAvgPowerKernel` in its spatial variables `ξ`. -/
public theorem movingAvgPowerKernel_perm (q : ℕ) (a t : ℝ) (ξ : Fin q → ℝ)
    (σ : Equiv.Perm (Fin q)) :
    movingAvgPowerKernel q a t (ξ ∘ σ) = movingAvgPowerKernel q a t ξ := by
  simp only [movingAvgPowerKernel_def]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  exact Fintype.prod_equiv σ _ _ fun j ↦ rfl

/-- Positive time-space scaling identity for `Real.movingAvgPowerKernel`, valid for all `t ∈ ℝ`
(including `t < 0`):
`K_{q,a}(c * t, c • ξ) = c ^ (q * a + 1) * K_{q,a}(t, ξ)`. -/
public theorem movingAvgPowerKernel_scale {c : ℝ} (hc : 0 < c) (q : ℕ) (a t : ℝ) (ξ : Fin q → ℝ) :
    movingAvgPowerKernel q a (c * t) (fun j ↦ c * ξ j) =
      c ^ ((q : ℝ) * a + 1) * movingAvgPowerKernel q a t ξ := by
  rw [movingAvgPowerKernel_def, movingAvgPowerKernel_def]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun s : ℝ ↦ ∏ j : Fin q, rpowPosPart (s - c * ξ j) a) hc.ne' (a := 0) (b := t)
  rw [mul_zero] at hcomp
  have hmul : ∫ s in (0 : ℝ)..(c * t), ∏ j : Fin q, rpowPosPart (s - c * ξ j) a =
      c * ∫ u in (0 : ℝ)..t, ∏ j : Fin q, rpowPosPart (c * u - c * ξ j) a := by
    rw [hcomp, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [hmul]
  have hprod : ∀ u : ℝ, ∏ j : Fin q, rpowPosPart (c * u - c * ξ j) a =
      c ^ ((q : ℝ) * a) * ∏ j : Fin q, rpowPosPart (u - ξ j) a := by
    intro u
    calc ∏ j : Fin q, rpowPosPart (c * u - c * ξ j) a
        = ∏ j : Fin q, rpowPosPart (c * (u - ξ j)) a := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [mul_sub]
      _ = ∏ j : Fin q, (c ^ a * rpowPosPart (u - ξ j) a) := by
          refine Finset.prod_congr rfl fun j _ ↦ rpowPosPart_mul_of_pos_left hc _ _
      _ = (c ^ a) ^ q * ∏ j : Fin q, rpowPosPart (u - ξ j) a := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = c ^ ((q : ℝ) * a) * ∏ j : Fin q, rpowPosPart (u - ξ j) a := by
          rw [← rpow_natCast (c ^ a) q, ← rpow_mul hc.le, mul_comm a (q : ℝ)]
  simp_rw [hprod, intervalIntegral.integral_const_mul, ← mul_assoc]
  congr 1
  calc c * c ^ ((q : ℝ) * a) = c ^ (1 : ℝ) * c ^ ((q : ℝ) * a) := by rw [rpow_one]
    _ = c ^ (1 + (q : ℝ) * a) := (rpow_add hc _ _).symm
    _ = c ^ ((q : ℝ) * a + 1) := by ring_nf

/-- Time-reversal identity for `Real.movingAvgPowerKernel`:
`K_{q,a}(-t, ξ) = - K_{q,a}(t, fun j ↦ ξ j + t)`. -/
public theorem movingAvgPowerKernel_neg (q : ℕ) (a t : ℝ) (ξ : Fin q → ℝ) :
    movingAvgPowerKernel q a (-t) ξ = - movingAvgPowerKernel q a t (fun j ↦ ξ j + t) := by
  rw [movingAvgPowerKernel_def, movingAvgPowerKernel_def, intervalIntegral.integral_symm]
  congr 1
  have h := intervalIntegral.integral_comp_sub_right
    (fun s : ℝ ↦ ∏ j : Fin q, rpowPosPart (s - ξ j) a) t (a := 0) (b := t)
  rw [zero_sub, sub_self] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  ring_nf

/-- Interval splitting identity for `Real.movingAvgPowerKernel`:
`K_{q,a}(t₁ + t₂, ξ) = K_{q,a}(t₁, ξ) + K_{q,a}(t₂, fun j ↦ ξ j - t₁)` when the integrand is
interval integrable on `[0, t₁]` and `[t₁, t₁ + t₂]`. -/
public theorem movingAvgPowerKernel_add {q : ℕ} {a t₁ t₂ : ℝ} {ξ : Fin q → ℝ}
    (h₁ : IntervalIntegrable (fun s : ℝ ↦ ∏ j : Fin q, rpowPosPart (s - ξ j) a) volume 0 t₁)
    (h₂ : IntervalIntegrable (fun s : ℝ ↦ ∏ j : Fin q, rpowPosPart (s - ξ j) a)
      volume t₁ (t₁ + t₂)) :
    movingAvgPowerKernel q a (t₁ + t₂) ξ =
      movingAvgPowerKernel q a t₁ ξ + movingAvgPowerKernel q a t₂ (fun j ↦ ξ j - t₁) := by
  rw [movingAvgPowerKernel_def, movingAvgPowerKernel_def, movingAvgPowerKernel_def,
    ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  congr 1
  have hcomp := intervalIntegral.integral_comp_add_right
    (fun s : ℝ ↦ ∏ j : Fin q, rpowPosPart (s - ξ j) a) t₁ (a := 0) (b := t₂)
  rw [zero_add, add_comm t₂ t₁] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  ring_nf

/-- Increment-shift identity for `Real.movingAvgPowerKernel`:
`K_{q,a}(t + h, ξ) - K_{q,a}(h, ξ) = K_{q,a}(t, fun j ↦ ξ j - h)` when the integrand is interval
integrable on `[0, h]` and `[h, t + h]`. -/
public theorem movingAvgPowerKernel_shift {q : ℕ} {a t h : ℝ} {ξ : Fin q → ℝ}
    (h₁ : IntervalIntegrable (fun s : ℝ ↦ ∏ j : Fin q, rpowPosPart (s - ξ j) a) volume 0 h)
    (h₂ : IntervalIntegrable (fun s : ℝ ↦ ∏ j : Fin q, rpowPosPart (s - ξ j) a)
      volume h (t + h)) :
    movingAvgPowerKernel q a (t + h) ξ - movingAvgPowerKernel q a h ξ =
      movingAvgPowerKernel q a t (fun j ↦ ξ j - h) := by
  rw [add_comm t h] at h₂ ⊢
  rw [movingAvgPowerKernel_add h₁ h₂, add_sub_cancel_left]

/-! ### Sharp interval integrability of the product kernel -/

private lemma integrableOn_rpowPosPart_sub_ball {a c x r : ℝ} (ha : -1 < a) :
    IntegrableOn (fun s : ℝ ↦ rpowPosPart (s - c) a) (Metric.ball x r) := by
  rcases le_or_gt r 0 with hr | hr
  · rw [Metric.ball_eq_empty.mpr hr]
    exact integrableOn_empty
  · have hsub : Metric.ball x r ⊆ Iic c ∪ Ioc c (max c (x + r)) := by
      intro s hs
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
      rcases le_or_gt s c with hsc | hcs
      · exact Or.inl hsc
      · exact Or.inr ⟨hcs, le_max_of_le_right (by linarith [hs.2])⟩
    refine IntegrableOn.mono_set ?_ hsub
    refine IntegrableOn.union ?_ ?_
    · refine integrableOn_zero.congr_fun (fun s hs ↦ ?_) measurableSet_Iic
      exact (rpowPosPart_of_nonpos (sub_nonpos.mpr hs) a).symm
    · have hIoo : IntegrableOn (fun s : ℝ ↦ (s - c) ^ a) (Ioo c (max c (x + r))) := by
        rcases le_or_gt (max c (x + r)) c with hm | hm
        · rw [Ioo_eq_empty_of_le hm]
          exact integrableOn_empty
        · have h0 : IntegrableOn (fun y : ℝ ↦ y ^ a) (Ioo 0 (max c (x + r) - c)) :=
            (intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.mpr hm)).2 ha
          have h1 : IntervalIntegrable (fun y : ℝ ↦ y ^ a) volume 0 (max c (x + r) - c) :=
            (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_pos.mpr hm).le).2 h0
          have h2 := h1.comp_sub_right c
          rw [zero_add, sub_add_cancel] at h2
          exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hm.le).1 h2
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo] at hIoo
      refine hIoo.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
      exact (rpowPosPart_of_pos (sub_pos.mpr hs.1) a).symm

private lemma continuousAt_rpowPosPart_sub_of_ne {a c x : ℝ} (hcx : c ≠ x) :
    ContinuousAt (fun s : ℝ ↦ rpowPosPart (s - c) a) x := by
  rcases hcx.lt_or_gt with hlt | hgt
  · have hev : (fun s : ℝ ↦ rpowPosPart (s - c) a) =ᶠ[𝓝 x] fun s : ℝ ↦ (s - c) ^ a := by
      filter_upwards [eventually_gt_nhds hlt] with s hs
      exact rpowPosPart_of_pos (sub_pos.mpr hs) a
    refine ContinuousAt.congr ?_ hev.symm
    exact (continuousAt_id.sub continuousAt_const).rpow continuousAt_const
      (Or.inl (sub_ne_zero.mpr hcx.symm))
  · have hev : (fun s : ℝ ↦ rpowPosPart (s - c) a) =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds hgt] with s hs
      exact rpowPosPart_of_nonpos (sub_nonpos.mpr hs.le) a
    exact continuousAt_const.congr hev.symm

/-- For `-1 < a` and injective `ξ : Fin q → ℝ`, the product `s ↦ ∏ j, (s - ξ j)_+^a` is locally
integrable on `ℝ`. -/
public theorem locallyIntegrable_prod_rpowPosPart_sub {q : ℕ} {a : ℝ} (ha : -1 < a)
    {ξ : Fin q → ℝ} (hξ : Function.Injective ξ) :
    LocallyIntegrable (fun s : ℝ ↦ ∏ j : Fin q, rpowPosPart (s - ξ j) a) := by
  intro x
  have hrad : ∀ j : Fin q, ξ j ≠ x →
      ∃ r > 0, ∃ M : ℝ, ∀ s ∈ Metric.ball x r, rpowPosPart (s - ξ j) a ≤ M := by
    intro j hj
    have hcont := continuousAt_rpowPosPart_sub_of_ne (a := a) hj
    obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.1 hcont 1 zero_lt_one
    refine ⟨r, hr, rpowPosPart (x - ξ j) a + 1, fun s hs ↦ ?_⟩
    have hdist := hball hs
    rw [Real.dist_eq, abs_lt] at hdist
    linarith [hdist.2]
  choose r_of hr_pos M_of hM_bound using fun (p : {j : Fin q // ξ j ≠ x}) ↦ hrad p.1 p.2
  set S_ne : Finset {j : Fin q // ξ j ≠ x} := Finset.univ
  let r : ℝ := if h : S_ne.Nonempty then S_ne.inf' h (fun p ↦ r_of p) else 1
  have hr : 0 < r := by
    dsimp [r]
    split_ifs with h
    · rw [Finset.lt_inf'_iff]
      intro p _
      exact hr_pos p
    · exact zero_lt_one
  have hr_le : ∀ j : Fin q, (h : ξ j ≠ x) → r ≤ r_of ⟨j, h⟩ := by
    intro j hj
    have hne : S_ne.Nonempty := ⟨⟨j, hj⟩, Finset.mem_univ _⟩
    dsimp [r]
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    exact Finset.inf'_le (fun p ↦ r_of p) (Finset.mem_univ ⟨j, hj⟩)
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ ∏ j : Fin q, rpowPosPart (s - ξ j) a)
      (volume.restrict (Metric.ball x r)) :=
    (Finset.measurable_prod Finset.univ fun j _ ↦
      (measurable_rpowPosPart a).comp (measurable_id.sub measurable_const)).aestronglyMeasurable
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, ?_⟩
  by_cases hx : ∃ j₀ : Fin q, ξ j₀ = x
  · obtain ⟨j₀, rfl⟩ := hx
    let M' : Fin q → ℝ := fun j ↦
      if h : j = j₀ then 1 else max (M_of ⟨j, fun heq ↦ h (hξ heq)⟩) 0
    set C : ℝ := ∏ j : Fin q, M' j
    have hdom : IntegrableOn (fun s : ℝ ↦ C * rpowPosPart (s - ξ j₀) a) (Metric.ball (ξ j₀) r) :=
      (integrableOn_rpowPosPart_sub_ball ha).const_mul C
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ rpowPosPart_nonneg _ _)]
    have hprod_le : ∀ j ∈ Finset.univ.erase j₀, rpowPosPart (s - ξ j) a ≤ M' j := by
      intro j hj
      have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
      have hξne : ξ j ≠ ξ j₀ := fun heq ↦ hne (hξ heq)
      have hs' : s ∈ Metric.ball (ξ j₀) (r_of ⟨j, hξne⟩) :=
        Metric.ball_subset_ball (hr_le j hξne) hs
      have hb := hM_bound ⟨j, hξne⟩ s hs'
      dsimp [M']
      rw [dite_eq_right_of_eq_false (eq_false hne)]
      exact hb.trans (le_max_left _ _)
    have hC_eq : C = ∏ j ∈ Finset.univ.erase j₀, M' j := by
      dsimp [C]
      rw [← Finset.mul_prod_erase Finset.univ M' (Finset.mem_univ j₀)]
      have hM'0 : M' j₀ = 1 := by simp [M']
      rw [hM'0, one_mul]
    calc ∏ j : Fin q, rpowPosPart (s - ξ j) a
        = rpowPosPart (s - ξ j₀) a *
            ∏ j ∈ Finset.univ.erase j₀, rpowPosPart (s - ξ j) a :=
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)).symm
      _ ≤ rpowPosPart (s - ξ j₀) a * ∏ j ∈ Finset.univ.erase j₀, M' j := by
          refine mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (fun j _ ↦ rpowPosPart_nonneg _ _) hprod_le)
            (rpowPosPart_nonneg _ _)
      _ = C * rpowPosPart (s - ξ j₀) a := by rw [← hC_eq, mul_comm]
  · let M'' : Fin q → ℝ := fun j ↦ max (M_of ⟨j, fun heq ↦ hx ⟨j, heq⟩⟩) 0
    set C : ℝ := ∏ j : Fin q, M'' j
    have hdom : IntegrableOn (fun _ : ℝ ↦ C) (Metric.ball x r) :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ rpowPosPart_nonneg _ _)]
    refine Finset.prod_le_prod₀ (fun j _ ↦ rpowPosPart_nonneg _ _) fun j _ ↦ ?_
    have hξne : ξ j ≠ x := fun heq ↦ hx ⟨j, heq⟩
    have hs' : s ∈ Metric.ball x (r_of ⟨j, hξne⟩) := Metric.ball_subset_ball (hr_le j hξne) hs
    exact (hM_bound ⟨j, hξne⟩ s hs').trans (le_max_left _ _)

/-- For `-1 < a` and injective `ξ : Fin q → ℝ`, `s ↦ ∏ j, (s - ξ j)_+^a` is interval
integrable on every interval `[u, v]`. -/
public theorem intervalIntegrable_prod_rpowPosPart_sub {q : ℕ} {a : ℝ} (ha : -1 < a)
    {ξ : Fin q → ℝ} (hξ : Function.Injective ξ) (u v : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ ∏ j : Fin q, rpowPosPart (s - ξ j) a) volume u v :=
  ((locallyIntegrable_prod_rpowPosPart_sub ha hξ).integrableOn_isCompact
    isCompact_uIcc).intervalIntegrable

/-- General non-integrability witness when a maximum coordinate `c` of `ξ` is attained at least
twice, `a ≤ -1 / 2`, and `u ≤ c < v`. -/
public theorem not_intervalIntegrable_prod_rpowPosPart_sub_of_max_le {q : ℕ} {a c u v : ℝ}
    {ξ : Fin q → ℝ} {j₁ j₂ : Fin q} (hjne : j₁ ≠ j₂) (hξ_max : ∀ j : Fin q, ξ j ≤ c)
    (hξ1 : ξ j₁ = c) (hξ2 : ξ j₂ = c) (ha : a ≤ -1 / 2) (huc : u ≤ c) (hcv : c < v) :
    ¬ IntervalIntegrable (fun s : ℝ ↦ ∏ j : Fin q, rpowPosPart (s - ξ j) a) volume u v := by
  intro hint
  set δ : ℝ := min (v - c) 1
  have hδ : 0 < δ := lt_min (sub_pos.mpr hcv) zero_lt_one
  have hcδ : c + δ ≤ v := by linarith [min_le_left (v - c) 1]
  have hIoo_sub : Ioo c (c + δ) ⊆ Ioc u v := fun s hs ↦
    ⟨lt_of_le_of_lt huc hs.1, hs.2.le.trans hcδ⟩
  have hInt : IntegrableOn (fun s : ℝ ↦ ∏ j : Fin q, rpowPosPart (s - ξ j) a) (Ioo c (c + δ)) :=
    hint.1.mono_set hIoo_sub
  set m : ℝ := Finset.univ.inf' ⟨j₁, Finset.mem_univ j₁⟩ ξ
  have hm_le : m ≤ c := by simpa [← hξ1] using Finset.inf'_le ξ (Finset.mem_univ j₁)
  set M : ℝ := c + 1 - m
  have hMpos : 0 < M := by linarith
  have ha_neg : a < 0 := by linarith
  set S_rest : Finset (Fin q) := (Finset.univ.erase j₁).erase j₂
  set K : ℝ := (M ^ a) ^ S_rest.card
  have hKpos : 0 < K := pow_pos (rpow_pos_of_pos hMpos a) _
  have hIoo_inv : IntegrableOn (fun s : ℝ ↦ (s - c) ^ (-1 : ℝ)) (Ioo c (c + δ)) := by
    refine (hInt.const_mul K⁻¹).mono' ?_ ?_
    · exact ((measurable_id.sub_const c).pow_const (-1)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hsc : 0 < s - c := sub_pos.mpr hs.1
    have hsc1 : s - c < 1 := by linarith [hs.2, min_le_right (v - c) 1]
    have hprod_split :
        ∏ j : Fin q, rpowPosPart (s - ξ j) a =
          rpowPosPart (s - c) a * rpowPosPart (s - c) a *
            ∏ j ∈ S_rest, rpowPosPart (s - ξ j) a := by
      have hj2_mem : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.2 ⟨hjne.symm, Finset.mem_univ j₂⟩
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁),
        ← Finset.mul_prod_erase (Finset.univ.erase j₁) _ hj2_mem, hξ1, hξ2]
      ring
    have hj_lb : ∀ j ∈ S_rest, M ^ a ≤ rpowPosPart (s - ξ j) a := by
      intro j _
      have hsj : 0 < s - ξ j := lt_of_lt_of_le hsc (sub_le_sub_left (hξ_max j) s)
      have hsj_le : s - ξ j ≤ M := by
        have hm_j : m ≤ ξ j := Finset.inf'_le ξ (Finset.mem_univ j)
        linarith [hs.2, min_le_right (v - c) 1]
      rw [rpowPosPart_of_pos hsj]
      exact rpow_le_rpow_of_nonpos hsj hsj_le ha_neg.le
    have hrest_lb : K ≤ ∏ j ∈ S_rest, rpowPosPart (s - ξ j) a := by
      simpa [K, Finset.prod_const] using
        Finset.prod_le_prod₀ (fun j _ ↦ (rpow_pos_of_pos hMpos a).le) hj_lb
    have h2a_lb : (s - c) ^ (-1 : ℝ) ≤ rpowPosPart (s - c) a * rpowPosPart (s - c) a := by
      rw [rpowPosPart_of_pos hsc, ← rpow_add hsc, show a + a = 2 * a by ring]
      exact rpow_le_rpow_of_exponent_ge hsc hsc1.le (by linarith)
    have hlow : K * (s - c) ^ (-1 : ℝ) ≤ ∏ j : Fin q, rpowPosPart (s - ξ j) a := by
      rw [hprod_split, mul_comm K]
      exact mul_le_mul h2a_lb hrest_lb hKpos.le
        (mul_nonneg (rpowPosPart_nonneg _ _) (rpowPosPart_nonneg _ _))
    have hnorm_sc : ‖(s - c) ^ (-1 : ℝ)‖ = (s - c) ^ (-1 : ℝ) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hsc.le _)]
    rw [hnorm_sc, le_inv_mul_iff₀ hKpos]
    linarith
  have hInt0 : IntervalIntegrable (fun s : ℝ ↦ (s - c) ^ (-1 : ℝ)) volume (0 + c) (δ + c) := by
    rw [zero_add, add_comm δ c]
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).2 hIoo_inv
  have hInt_y : IntervalIntegrable (fun y : ℝ ↦ y ^ (-1 : ℝ)) volume 0 δ :=
    (IntervalIntegrable.comp_sub_right_iff (f := fun y : ℝ ↦ y ^ (-1 : ℝ)) (a := 0) (b := δ)
      (c := c) (by simp)).1 hInt0
  have hIoo_y := (intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.le).1 hInt_y
  have hlt := (intervalIntegral.integrableOn_Ioo_rpow_iff hδ).1 hIoo_y
  linarith

/-- For `q = 2`, failure of injectivity makes `s ↦ ∏ j, (s - ξ j)_+^a` non-integrable across `ξ 0`
whenever `a ≤ -1 / 2`. -/
public theorem not_intervalIntegrable_prod_rpowPosPart_sub_of_not_injective {a u v : ℝ}
    {ξ : Fin 2 → ℝ} (hξ : ¬ Function.Injective ξ) (ha : a ≤ -1 / 2) (hu : u ≤ ξ 0)
    (hv : ξ 0 < v) :
    ¬ IntervalIntegrable (fun s : ℝ ↦ ∏ j : Fin 2, rpowPosPart (s - ξ j) a) volume u v := by
  have h01 : ξ 0 = ξ 1 := by
    simp only [Function.Injective, not_forall] at hξ
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hξ
    fin_cases i <;> fin_cases j <;> simp_all
  refine not_intervalIntegrable_prod_rpowPosPart_sub_of_max_le (j₁ := 0) (j₂ := 1)
    (by decide) (fun j ↦ ?_) rfl h01.symm ha hu hv
  fin_cases j <;> simp [h01]

/-- Concrete diagonal non-integrability witness at `ξ = 0` for `2 ≤ q` and `a ≤ -1 / 2`. -/
public theorem not_intervalIntegrable_prod_rpowPosPart_sub_zero {q : ℕ} (hq : 2 ≤ q) {a u v : ℝ}
    (ha : a ≤ -1 / 2) (hu : u ≤ 0) (hv : 0 < v) :
    ¬ IntervalIntegrable (fun s : ℝ ↦ ∏ _j : Fin q, rpowPosPart (s - 0) a) volume u v :=
  not_intervalIntegrable_prod_rpowPosPart_sub_of_max_le (j₁ := ⟨0, by omega⟩)
    (j₂ := ⟨1, by omega⟩) (by simp [Fin.ext_iff]) (fun _ ↦ le_rfl) rfl rfl ha hu hv

/-! ### Measurability of `Real.movingAvgPowerKernel` -/

/-- Strong measurability of `ξ ↦ Real.movingAvgPowerKernel q a t ξ`. -/
public theorem stronglyMeasurable_movingAvgPowerKernel (q : ℕ) (a t : ℝ) :
    StronglyMeasurable (movingAvgPowerKernel q a t) := by
  let F : ℝ × (Fin q → ℝ) → ℝ := fun p ↦ ∏ j : Fin q, rpowPosPart (p.1 - p.2 j) a
  have hF : StronglyMeasurable F :=
    (Finset.measurable_prod Finset.univ fun j _ ↦
      (measurable_rpowPosPart a).comp
        (measurable_fst.sub ((measurable_pi_apply j).comp measurable_snd))).stronglyMeasurable
  have h1 : StronglyMeasurable (fun ξ : Fin q → ℝ ↦ ∫ s in Ioc (0 : ℝ) t, F (s, ξ)) :=
    hF.integral_prod_left'
  have h2 : StronglyMeasurable (fun ξ : Fin q → ℝ ↦ ∫ s in Ioc t (0 : ℝ), F (s, ξ)) :=
    hF.integral_prod_left'
  convert h1.sub h2 using 1
  ext ξ
  simp [movingAvgPowerKernel_def, intervalIntegral, F]

/-- Borel measurability of `ξ ↦ Real.movingAvgPowerKernel q a t ξ`. -/
@[fun_prop]
public theorem measurable_movingAvgPowerKernel (q : ℕ) (a t : ℝ) :
    Measurable (movingAvgPowerKernel q a t) :=
  (stronglyMeasurable_movingAvgPowerKernel q a t).measurable

/-- Joint strong measurability of `(t, ξ) ↦ Real.movingAvgPowerKernel q a t ξ`. -/
public theorem stronglyMeasurable_movingAvgPowerKernel_uncurry (q : ℕ) (a : ℝ) :
    StronglyMeasurable (Function.uncurry (movingAvgPowerKernel q a)) := by
  let F : ℝ × (Fin q → ℝ) → ℝ := fun p ↦ ∏ j : Fin q, rpowPosPart (p.1 - p.2 j) a
  have hF : Measurable F :=
    Finset.measurable_prod Finset.univ fun j _ ↦
      (measurable_rpowPosPart a).comp
        (measurable_fst.sub ((measurable_pi_apply j).comp measurable_snd))
  let G₁ : ℝ × (ℝ × (Fin q → ℝ)) → ℝ := fun p ↦
    if 0 < p.1 ∧ p.1 ≤ p.2.1 then F (p.1, p.2.2) else 0
  let G₂ : ℝ × (ℝ × (Fin q → ℝ)) → ℝ := fun p ↦
    if p.2.1 < p.1 ∧ p.1 ≤ 0 then F (p.1, p.2.2) else 0
  have hG₁ : StronglyMeasurable G₁ :=
    (Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst (measurable_fst.comp measurable_snd)))
      (hF.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
      measurable_const).stronglyMeasurable
  have hG₂ : StronglyMeasurable G₂ :=
    (Measurable.ite ((measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const))
      (hF.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
      measurable_const).stronglyMeasurable
  have hI₁ : StronglyMeasurable (fun q' : ℝ × (Fin q → ℝ) ↦ ∫ s : ℝ, G₁ (s, q')) :=
    hG₁.integral_prod_left'
  have hI₂ : StronglyMeasurable (fun q' : ℝ × (Fin q → ℝ) ↦ ∫ s : ℝ, G₂ (s, q')) :=
    hG₂.integral_prod_left'
  convert hI₁.sub hI₂ using 1
  ext p
  dsimp only [Function.uncurry, movingAvgPowerKernel_def, Pi.sub_apply]
  rw [intervalIntegral]
  congr 1
  · rw [← integral_indicator measurableSet_Ioc]
    congr 1; ext s
    simp [G₁, F, Set.indicator, mem_Ioc]
  · rw [← integral_indicator measurableSet_Ioc]
    congr 1; ext s
    simp [G₂, F, Set.indicator, mem_Ioc]

/-- Joint Borel measurability of `(t, ξ) ↦ Real.movingAvgPowerKernel q a t ξ`. -/
@[fun_prop]
public theorem measurable_movingAvgPowerKernel_uncurry (q : ℕ) (a : ℝ) :
    Measurable (Function.uncurry (movingAvgPowerKernel q a)) :=
  (stronglyMeasurable_movingAvgPowerKernel_uncurry q a).measurable

end Real

end
